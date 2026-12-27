import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s19281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529055840) (lf 57349) (lf 57349)) (node (lf 129754989936780) (lf 108861046964236) (lf 129754989936780) (lf 129754989936780)) (lf 66526426882073) (lf 3440925)) (node (node (lf 1138699) (lf 7896017195049270280216) (lf 1138699) (lf 1138699)) (node (lf 135802102669491) (lf 12348751928) (lf 135802102669491) (lf 135802102669491)) (lf 16040911047) (lf 3539287)) (node (node (lf 12147957909) (lf 98964368785460) (lf 12147957909) (lf 12147957909)) (node (lf 1459221259480481796) (lf 8560226100085774745656) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443662515) (lf 107212584452112)) (node (node (lf 1319067) (lf 14966898758) (lf 1319067) (lf 1319067)) (lf 1062963874826322060) (lf 8389615675) (lf 107214463729710))) (node (node (node (lf 1204363) (lf 98959536390160) (lf 1204363) (lf 1204363)) (node (lf 92487031319406406267060242) (lf 12617678868) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 1827023) (lf 3326251)) (node (node (lf 1206973497100812292) (lf 109961364340760) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 66524279119897) (lf 13154058308) (lf 66524279119897) (lf 66524279119897)) (lf 1117020816129425608) (lf 3195235)) (node (node (lf 14429642887) (lf 1117010368754810966) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 9003056057440805912656) (lf 127008023109831) (lf 127008023109831)) (lf 16712114419) (lf 10939482128)) (node (node (lf 6509830173) (lf 15839518828) (lf 6509830173) (lf 6509830173)) (lf 8191291231262545068174) (lf 2105595) (lf 107214464090164))) (node (node (node (lf 882786900221427845) (lf 98962489376784) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 64324987412501) (lf 12617826342) (lf 64324987412501) (lf 64324987412501)) (lf 1990887) (lf 3506491)) (node (node (lf 44531361882121) (lf 1116991671687872540) (lf 44531361882121) (lf 44531361882121)) (node (lf 1414197357163462682) (lf 13959364688) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 8389501029) (lf 3178869)) (node (node (lf 101715631349909) (lf 12818907144) (lf 101715631349909) (lf 101715631349909)) (lf 1044949476249747652) (lf 16712130743) (lf 109961363873816)) (node (node (lf 56628540203047) (lf 1062972121565462608) (lf 56628540203047) (lf 56628540203047)) (lf 12470512451469747699730) (lf 3195139) (lf 927843788759089210))) (node (node (node (lf 7305658333200028598407) (lf 1117010363385823248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846777897163571348) (lf 101167015591986) (lf 846777897163571348) (lf 846777897163571348)) (lf 16443580645) (lf 3211591)) (node (node (lf 14161436819) (lf 1117010363385823278) (lf 14161436819) (lf 14161436819)) (node (lf 2621472) (lf 1098981674312433702) (lf 2621472) (lf 2621472)) (lf 1657385143260479568) (lf 3539325)) (node (node (lf 12550627467) (lf 1004418175557320724) (lf 12550627467) (lf 12550627467)) (lf 14027415749) (lf 13872496543863466033208) (lf 107214463729692)) (node (node (lf 1400875) (lf 114358336749576) (lf 1400875) (lf 1400875)) (lf 48934106587207) (lf 3260685) (lf 113260637192270)))) (node (node (node (node (lf 155655) (lf 136352529088632) (lf 155655) (lf 155655)) (node (lf 1360147563759845390) (lf 9395961868) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 1549304248486510616) (lf 3408159)) (node (node (lf 2885902347) (lf 7600878297068635340824) (lf 2885902347) (lf 2885902347)) (node (lf 9076653869361651925142) (lf 13154877508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15503777959) (lf 3293529)) (node (node (lf 1677910035) (lf 9150512902146787754038) (lf 1677910035) (lf 1677910035)) (node (lf 1613957) (lf 909835988997062726) (lf 1613957) (lf 1613957)) (lf 16309182643) (lf 13086605328)) (node (node (lf 1826977) (lf 13960208464) (lf 1826977) (lf 1826977)) (lf 44535523139599) (lf 16846250171) (lf 13087014958))) (node (node (node (lf 7158066364012550996100) (lf 13422149648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816485367955) (lf 114359142055956) (lf 102816485367955) (lf 102816485367955)) (lf 12986944728738332016672) (lf 3162419)) (node (node (lf 1171471) (lf 963853889181499416) (lf 1171471) (lf 1171471)) (node (lf 101717107974297) (lf 111063962566726) (lf 101717107974297) (lf 101717107974297)) (lf 7449960523) (lf 3211625)) (node (node (lf 13745439023113) (lf 13422788704) (lf 13745439023113) (lf 13745439023113)) (lf 8486430125394151096454) (lf 136905641205941) (lf 136350381572112)) (node (node (lf 270353) (lf 1004417077253636134) (lf 270353) (lf 270353)) (lf 1712209) (lf 2105535) (lf 109963377926198))) (node (node (node (lf 2617319431) (lf 100062001020944) (lf 2617319431) (lf 2617319431)) (node (lf 11363716797751741530132) (lf 127554489745446) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1925315) (lf 3440961)) (node (node (lf 1204243) (lf 13422559260) (lf 1204243) (lf 1204243)) (node (lf 138001394393267) (lf 14093582418) (lf 138001394393267) (lf 138001394393267)) (lf 1957999) (lf 3375481)) (node (node (lf 828746454143238280) (lf 1004418174752014344) (lf 828746454143238280) (lf 828746454143238280)) (lf 1044949476249731208) (lf 16577781943) (lf 963877532842246168)) (node (node (lf 15503646887) (lf 1099008066416705644) (lf 15503646887) (lf 15503646887)) (lf 1089988771729391762) (lf 3318163) (lf 107214866743354))) (node (node (node (lf 1188959098322862084) (lf 963853888912588824) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1098981675520925844) (lf 114361155321906) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1099008067021611204) (lf 3195211)) (node (node (lf 29139004465171) (lf 900819993112264756) (lf 29139004465171) (lf 29139004465171)) (node (lf 581699) (lf 7453367404769078444074) (lf 581699) (lf 581699)) (lf 202317388120144) (lf 3506559)) (node (node (lf 10477894764999764770828) (lf 14966669354) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 15906463941) (lf 141303956283625) (lf 13423108124)) (node (node (lf 10994736881380117200906) (lf 134149546344456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 47834326425623) (lf 3408145) (lf 117660831137878)))) (node (node (node (node (lf 1138821) (lf 819738698689216528) (lf 1138821) (lf 1138821)) (node (lf 63225610018867) (lf 6789203536828359393292) (lf 63225610018867) (lf 63225610018867)) (lf 12765696389844703002650) (lf 3162407)) (node (node (lf 11476787339) (lf 900822190256504856) (lf 11476787339) (lf 11476787339)) (node (lf 3825655861) (lf 1540184) (lf 3825655861) (lf 3825655861)) (lf 8121032805) (lf 3375457)) (node (node (lf 5838921751) (lf 109963645812794) (lf 5838921751) (lf 5838921751)) (node (lf 12027664488512300269574) (lf 114361826476112) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 66528306159669) (lf 107214597963792)) (node (node (lf 1564823) (lf 1564760) (lf 1564823) (lf 1564823)) (lf 100949364644900102929432590) (lf 208915598884980) (lf 109964250480692))) (node (node (node (lf 1409392645) (lf 6442827792) (lf 1409392645) (lf 1409392645)) (node (lf 6863008549520194945170) (lf 129752305074196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 942187) (lf 3408183)) (node (node (lf 3154239495) (lf 1116976278525394968) (lf 3154239495) (lf 3154239495)) (node (lf 12416622745) (lf 127556637229126) (lf 12416622745) (lf 12416622745)) (lf 16040943819) (lf 3244397)) (node (node (lf 48929945329673) (lf 113256140849230) (lf 48929945329673) (lf 48929945329673)) (lf 128106595147973) (lf 2023543) (lf 89620398440472)) (node (node (lf 1335331) (lf 1004413780731969604) (lf 1335331) (lf 1335331)) (lf 6510223377) (lf 2023647) (lf 100066497609782))) (node (node (node (lf 79187223900077411688054791) (lf 117661166649360) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 101716973740181) (lf 101166478721066) (lf 101716973740181) (lf 101716973740181)) (lf 1876069) (lf 3547567)) (node (node (lf 5570224147) (lf 1117010363385823260) (lf 5570224147) (lf 5570224147)) (node (lf 9224227823600260169882) (lf 15838576728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 909359) (lf 3539321)) (node (node (lf 1946378259) (lf 14966423564) (lf 1946378259) (lf 1946378259)) (lf 12175256455500754599946) (lf 66528440393833) (lf 83569326710808)) (node (node (lf 1908903) (lf 7231790284410349322248) (lf 1908903) (lf 1908903)) (lf 16443400389) (lf 3178761) (lf 13423370330))) (node (node (node (lf 10268778631) (lf 963853888912736280) (lf 10268778631) (lf 10268778631)) (node (lf 65424767508519) (lf 129754318340146) (lf 65424767508519) (lf 65424767508519)) (lf 7047274567) (lf 3490127)) (node (node (lf 10182836929063844724740) (lf 963880283500363828) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1630403) (lf 7748461271151486107698) (lf 1630403) (lf 1630403)) (lf 7852679251) (lf 107214463729699)) (node (node (lf 1279039888305586188) (lf 14966784056) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 15906513093) (lf 9445854497302812360888) (lf 10939482140)) (node (node (lf 15771984011) (lf 9003056017858387312648) (lf 15771984011) (lf 15771984011)) (lf 118211661586583) (lf 3195157) (lf 117658683932758)))) (node (node (node (node (lf 1138823) (lf 83568923705360) (lf 1138823) (lf 1138823)) (node (lf 63225878470707) (lf 91269397528596) (lf 63225878470707) (lf 63225878470707)) (lf 778331) (lf 3162411)) (node (node (lf 1155085) (lf 963880281621315608) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 108864805060676) (lf 8120639543) (lf 8120639543)) (lf 136904835899593) (lf 3490145)) (node (node (lf 14429659287) (lf 963883583377424462) (lf 14429659287) (lf 14429659287)) (node (lf 127007486189767) (lf 1099005865044639848) (lf 127007486189767) (lf 127007486189767)) (lf 13724936103172250681444) (lf 113260637044752)) (node (node (lf 1318945) (lf 15570108511) (lf 1318945) (lf 1318945)) (lf 131405532717255) (lf 1007735) (lf 98966985982004))) (node (node (node (lf 10000343173) (lf 109963242799120) (lf 10000343173) (lf 10000343173)) (node (lf 8929061901273685835922) (lf 8560172037099036901396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990885) (lf 3326265)) (node (node (lf 13892706439) (lf 13422149660) (lf 13892706439) (lf 13892706439)) (node (lf 1116994424628740248) (lf 13556711498) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 15772246187) (lf 3457393)) (node (node (lf 84628054252200188107210760) (lf 1117010363385856086) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 128106595147913) (lf 7986667575) (lf 819744752580083736)) (node (node (lf 1368227) (lf 1004417079669555274) (lf 1368227) (lf 1368227)) (lf 1728595) (lf 9445859000902036996286) (lf 1116992774085738550))) (node (node (node (lf 13355786375) (lf 13422788624) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447573) (lf 115460130095146) (lf 103916265447573) (lf 103916265447573)) (lf 7852630117) (lf 3260741)) (node (node (lf 10403094675) (lf 98964368425006) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 134156257230956) (lf 1564855) (lf 1564855)) (lf 131407344877774) (lf 3391869)) (node (node (lf 3959644179) (lf 1004418175020449804) (lf 3959644179) (lf 3959644179)) (lf 13893197963) (lf 66528306077753) (lf 89620399226904)) (node (node (lf 1908921) (lf 97865662087176) (lf 1908921) (lf 1908921)) (lf 2007189) (lf 3326217) (lf 136352865214584))) (node (node (node (lf 110511187370117) (lf 83571205586968) (lf 110511187370117) (lf 110511187370117)) (node (lf 11437512781245968695318) (lf 108863999754296) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 6912794663) (lf 3195219)) (node (node (lf 10268876947) (lf 963869282344288308) (lf 10268876947) (lf 10268876947)) (node (lf 178127595151426) (lf 103366441762872) (lf 178127595151426) (lf 178127595151426)) (lf 8255332435) (lf 10939482179)) (node (node (lf 778267) (lf 13154902084) (lf 778267) (lf 778267)) (lf 1941701) (lf 1153058410180968632) (lf 136350381572124)) (node (node (lf 1941675) (lf 97865930522636) (lf 1941675) (lf 1941675)) (lf 1108007568553853078) (lf 3424537) (lf 136350381572186))))) (node (node (node (node (node (lf 90117) (lf 10939760736) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 111060070252556) (lf 25841409253391) (lf 25841409253391)) (lf 66526963769369) (lf 3490077)) (node (node (lf 2885787659) (lf 810731502253277208) (lf 2885787659) (lf 2885787659)) (node (lf 135801968418983) (lf 127555697705016) (lf 135801968418983) (lf 135801968418983)) (lf 16040911015) (lf 3178841)) (node (node (lf 12147925125) (lf 109963377377334) (lf 12147925125) (lf 12147925125)) (node (lf 1646789) (lf 9002947957855609290808) (lf 1646789) (lf 1646789)) (lf 16577880243) (lf 10938974224)) (node (node (lf 1319063) (lf 13557555274) (lf 1319063) (lf 1319063)) (lf 1695823) (lf 8255332411) (lf 13423370286))) (node (node (node (lf 1335435) (lf 13422002192) (lf 1335435) (lf 1335435)) (node (lf 102816619602099) (lf 107762072190996) (lf 102816619602099) (lf 102816619602099)) (lf 1585320401457315920) (lf 3359023)) (node (node (lf 1206980094170578948) (lf 7896134288639582126104) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8120639513) (lf 127556503011396) (lf 8120639513) (lf 8120639513)) (lf 1925227) (lf 3309923)) (node (node (lf 14429905047) (lf 13422559322) (lf 14429905047) (lf 14429905047)) (node (lf 127007486173319) (lf 1099005860212703320) (lf 127007486173319) (lf 127007486173319)) (lf 136905641320629) (lf 13086965776)) (node (node (lf 2214797329) (lf 16376127604) (lf 2214797329) (lf 2214797329)) (lf 8781650092566125297806) (lf 2105591) (lf 98966986260532))) (node (node (node (lf 1105927) (lf 1116991671687872528) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 107763280150566) (lf 64325255864341) (lf 64325255864341)) (lf 1892547) (lf 3350935)) (node (node (lf 10035172900632860393480) (lf 109963377033244) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1414197357163397146) (lf 127557308317776) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 1639378441399517284) (lf 3277173)) (node (node (lf 101715094446217) (lf 9127583752) (lf 101715094446217) (lf 101715094446217)) (lf 936859236700815496) (lf 16577880279) (lf 109964250251288)) (node (node (lf 56628540137479) (lf 1099000918584492112) (lf 56628540137479) (lf 56628540137479)) (lf 12470512453668770955282) (lf 3219847) (lf 963872585778118714))) (node (node (node (lf 1122313) (lf 136347495694352) (lf 1122313) (lf 1122313)) (node (lf 1098981675520925874) (lf 12617924658) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 15638241477) (lf 3260743)) (node (node (lf 7748434236364146507923) (lf 6443188270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 21475295264) (lf 891803991590617126) (lf 21475295264) (lf 21475295264)) (lf 202317522370664) (lf 3359103)) (node (node (lf 102264984453258) (lf 12819152934) (lf 102264984453258) (lf 102264984453258)) (lf 1712331) (lf 13872496543862660726840) (lf 100066497314844)) (node (node (lf 32438747488267) (lf 9127526408) (lf 32438747488267) (lf 32438747488267)) (lf 65426915254355) (lf 3293453) (lf 113262784675918)))) (node (node (node (node (lf 286727) (lf 83564762955792) (lf 286727) (lf 286727)) (node (lf 1466419) (lf 127552744914956) (lf 1466419) (lf 1466419)) (lf 1549304248956297240) (lf 3473695)) (node (node (lf 5033517067) (lf 7896026202248525037592) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651826838) (lf 13289095238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9076870068535266164902) (lf 3391835)) (node (node (lf 1677910023) (lf 963870382258569270) (lf 1677910023) (lf 1677910023)) (node (lf 1630279) (lf 945864786016092230) (lf 1630279) (lf 1630279)) (lf 9224480056519836713138) (lf 98966985670672)) (node (node (lf 1269911) (lf 13959422032) (lf 1269911) (lf 1269911)) (lf 61028197556295) (lf 138004951548090) (lf 136352529055790))) (node (node (node (lf 872488965) (lf 113254932529168) (lf 872488965) (lf 872488965)) (node (lf 133603213615283) (lf 115458653700116) (lf 133603213615283) (lf 133603213615283)) (lf 942181) (lf 3227955)) (node (node (lf 3154255887) (lf 963853889584152600) (lf 3154255887) (lf 3154255887)) (node (lf 12416639129) (lf 114362497499206) (lf 12416639129) (lf 12416639129)) (lf 8255266891) (lf 3260777)) (node (node (lf 48929945346069) (lf 136352864632952) (lf 48929945346069) (lf 48929945346069)) (lf 8486466154191170060422) (lf 16712114357) (lf 136352529055760)) (node (node (lf 6509830161) (lf 1004417078058942514) (lf 6509830161) (lf 6509830161)) (lf 6510223439) (lf 2056439) (lf 109964250497078))) (node (node (node (lf 4764803079) (lf 1116992771199516688) (lf 4764803079) (lf 4764803079)) (node (lf 1387172460461703188) (lf 129753513033766) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1990851) (lf 3473729)) (node (node (lf 1543675923) (lf 136352864600092) (lf 1543675923) (lf 1543675923)) (node (lf 7010609527555859234970) (lf 127557442535506) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 909419) (lf 3424633)) (node (node (lf 828750302635278472) (lf 122604674023432) (lf 828750302635278472) (lf 828750302635278472)) (lf 1663051) (lf 16577650871) (lf 89620398948376)) (node (node (lf 1035927981061849222) (lf 76974940848136) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1728709) (lf 3326211) (lf 1116994973108994106))) (node (node (node (lf 1188963496369373188) (lf 1116976278524887064) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1499191) (lf 115460666966066) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 3293515)) (node (node (lf 29139004497941) (lf 819754094670823476) (lf 29139004497941) (lf 29139004497941)) (node (lf 614467) (lf 846777896961245234) (lf 614467) (lf 614467)) (lf 1990771) (lf 3539327)) (node (node (lf 1279039888305635348) (lf 12819251250) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1941707) (lf 141303956283577) (lf 13423370268)) (node (node (lf 90068884532267569981440010) (lf 7748434226463977652232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 103367511432038939215052822) (lf 3457297) (lf 117660831187030)))) (node (node (node (node (lf 1204357) (lf 109961363521552) (lf 1204357) (lf 1204357)) (node (lf 32439150206995) (lf 891816089708183564) (lf 32439150206995) (lf 32439150206995)) (lf 12765696389844702937114) (lf 3211559)) (node (node (lf 11476885643) (lf 7896044216647034552344) (lf 11476885643) (lf 11476885643)) (node (lf 31339772813337) (lf 15570796648) (lf 31339772813337) (lf 31339772813337)) (lf 1621361843598311524) (lf 3408225)) (node (node (lf 10268893331) (lf 1117002671233892410) (lf 10268893331) (lf 10268893331)) (node (lf 12027736546106338197510) (lf 1062964973397704786) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 68727597867061) (lf 102265520603152)) (node (node (lf 1826967) (lf 778328) (lf 1826967) (lf 1826967)) (lf 114912858300615) (lf 208915598884972) (lf 927840490224205876))) (node (node (node (lf 4630618117) (lf 136347495284752) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273753084066) (lf 134150351650836) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 106994141370981130044981282) (lf 3424567)) (node (node (lf 5301723143) (lf 1116976278525444120) (lf 5301723143) (lf 5301723143)) (node (lf 16711622837) (lf 134153707094086) (lf 16711622837) (lf 16711622837)) (lf 16040943787) (lf 3285391)) (node (node (lf 48932092846101) (lf 1117005965339394126) (lf 48932092846101) (lf 48932092846101)) (lf 110514274869385) (lf 8121147507) (lf 107212584484888)) (node (node (lf 319523) (lf 1004417079266902084) (lf 319523) (lf 319523)) (lf 1513262256791076880) (lf 2023615) (lf 107214598258742))) (node (node (node (lf 9597689991) (lf 13422510096) (lf 9597689991) (lf 9597689991)) (node (lf 103915996995733) (lf 107763548586026) (lf 103915996995733) (lf 103915996995733)) (lf 7315726437) (lf 3178821)) (node (node (lf 5570256915) (lf 819754091852234798) (lf 5570256915) (lf 5570256915)) (node (lf 12685107381) (lf 16375513176) (lf 12685107381) (lf 12685107381)) (lf 7449731119) (lf 3187075)) (node (node (lf 1946378251) (lf 1004410478438940684) (lf 1946378251) (lf 1946378251)) (lf 12175328513094792527882) (lf 66528440393817) (lf 107212585041944)) (node (node (lf 15637880999) (lf 7674512142180183867400) (lf 15637880999) (lf 15637880999)) (lf 16443400341) (lf 3211529) (lf 13423108192))) (node (node (node (lf 110511187370119) (lf 83568923885592) (lf 110511187370119) (lf 110511187370119)) (node (lf 30239992635415) (lf 134152364916786) (lf 30239992635415) (lf 30239992635415)) (lf 7047274535) (lf 3211601)) (node (node (lf 10182836931262867980292) (lf 109963243159604) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1663171) (lf 9002839868166017318962) (lf 1663171) (lf 1663171)) (lf 7852679219) (lf 13423370275)) (node (node (lf 270363) (lf 1564860) (lf 270363) (lf 270363)) (lf 14027366541) (lf 1153058410315284664) (lf 13086965788)) (node (node (lf 1053944578863022218) (lf 9003074032256896827400) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1108007568553951430) (lf 3277077) (lf 117660831416406)))) (node (node (node (node (lf 1204359) (lf 83569326358544) (lf 1204359) (lf 1204359)) (node (lf 63225878437907) (lf 93468420816916) (lf 63225878437907) (lf 63225878437907)) (lf 778327) (lf 3195179)) (node (node (lf 15944059559947) (lf 109961364062232) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524279136281) (lf 111063828348996) (lf 66524279136281) (lf 66524279136281)) (lf 16712016101) (lf 3514795)) (node (node (lf 12282159251) (lf 113263120220238) (lf 12282159251) (lf 12282159251)) (node (lf 113812943986823) (lf 1044943972181147718) (lf 113812943986823) (lf 113812943986823)) (lf 13724918087124272316468) (lf 113262784528400)) (node (node (lf 2214830105) (lf 15571083368) (lf 2214830105) (lf 2214830105)) (lf 113813078204559) (lf 1007727) (lf 107214464041012))) (node (node (node (lf 13221568645) (lf 927840484519739408) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 936830092259754004) (lf 1482805) (lf 1482805)) (lf 1876163) (lf 3359035)) (node (node (lf 113259295359110) (lf 6442827804) (lf 113259295359110) (lf 113259295359110)) (node (lf 1531963) (lf 127556905664586) (lf 1531963) (lf 1531963)) (lf 9224444023324234301610) (lf 3482023)) (node (node (lf 84122774184073) (lf 1117010363385905238) (lf 84122774184073) (lf 84122774184073)) (lf 128107132035269) (lf 16712130803) (lf 878301993096364056)) (node (node (lf 1400995) (lf 1099000918181838922) (lf 1400995) (lf 1400995)) (lf 50033618214931) (lf 2105592) (lf 1116999922186387510))) (node (node (node (lf 13355835527) (lf 1117005965339246608) (lf 13355835527) (lf 13355835527)) (node (lf 134702859493557) (lf 11409227818) (lf 134702859493557) (lf 134702859493557)) (lf 7315693637) (lf 3293509)) (node (node (lf 12013707411) (lf 113263120072750) (lf 12013707411) (lf 12013707411)) (node (lf 21475295264) (lf 846777896155938854) (lf 21475295264) (lf 21475295264)) (lf 7449976937) (lf 3416479)) (node (node (lf 6107127827) (lf 12819005460) (lf 6107127827) (lf 6107127827)) (lf 15772246155) (lf 66528305946681) (lf 107212585271320)) (node (node (lf 1908873) (lf 101164197019656) (lf 1908873) (lf 1908873)) (lf 16443285653) (lf 3178765) (lf 13423108220))) (node (node (node (lf 13490004101) (lf 6715425574329711493144) (lf 13490004101) (lf 13490004101)) (node (lf 11437512781245968597014) (lf 111063023042616) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 16040927463) (lf 3277139)) (node (node (lf 12147925139) (lf 963869282746941492) (lf 12147925139) (lf 12147925139)) (node (lf 178125514752004) (lf 1044938479991849016) (lf 178125514752004) (lf 178125514752004)) (lf 7718199347) (lf 10939531331)) (node (node (lf 188431) (lf 13154115652) (lf 188431) (lf 188431)) (lf 1613965) (lf 2056315) (lf 136352529055772)) (node (node (lf 1548429) (lf 101164465455116) (lf 1548429) (lf 1548429)) (lf 9076798001593970114710) (lf 3490073) (lf 136352529055834))))) (node (node (node (node (node (lf 155653) (lf 13087244384) (lf 155653) (lf 155653)) (node (lf 61026049810471) (lf 114358605185036) (lf 61026049810471) (lf 61026049810471)) (lf 1549304248956297302) (lf 3522845)) (node (node (lf 5033271307) (lf 9150395792063801491480) (lf 5033271307) (lf 5033271307)) (node (lf 7010591510958326464662) (lf 129754720993336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577781959) (lf 3211609)) (node (node (lf 810731505810817156) (lf 1117002670965456950) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 15369576645) (lf 891820490975920196) (lf 15369576645) (lf 15369576645)) (lf 16846315731) (lf 13086457872)) (node (node (lf 1319055) (lf 13556768842) (lf 1319055) (lf 1319055)) (lf 44535523139655) (lf 8255135803) (lf 113262784528430))) (node (node (node (lf 1335443) (lf 113254932381712) (lf 1335443) (lf 1335443)) (node (lf 100617462112403) (lf 108861583835156) (lf 100617462112403) (lf 100617462112403)) (lf 1585320401457315872) (lf 3440943)) (node (node (lf 1155211) (lf 927825092565123096) (lf 1155211) (lf 1155211)) (node (lf 11511308765289750364184) (lf 129755526299716) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 7315742795) (lf 3342691)) (node (node (lf 7896026202252887867526) (lf 136352864600154) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8486466157489772093634) (lf 16443662517) (lf 10939531280)) (node (node (lf 270361) (lf 16375513183) (lf 270361) (lf 270361)) (lf 8781650092566125265038) (lf 2105583) (lf 107214464319540))) (node (node (node (lf 1006706695) (lf 98964368424976) (lf 1006706695) (lf 1006706695)) (node (lf 1387139475112869908) (lf 114360350015526) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1892515) (lf 3375425)) (node (node (lf 10035389081661512728588) (lf 113263120072732) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 103916399648939) (lf 129756331606096) (lf 103916399648939) (lf 103916399648939)) (lf 1941739) (lf 3309941)) (node (node (lf 720660063086346376) (lf 14966390792) (lf 720660063086346376) (lf 720660063086346376)) (lf 1044945627757707400) (lf 16577880247) (lf 927848735823216664)) (node (node (lf 10847144912192639614982) (lf 122609640079442) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 16309215443) (lf 3285391) (lf 102265520865338))) (node (node (node (lf 13745036271623) (lf 8322285584) (lf 13745036271623) (lf 13745036271623)) (node (lf 1098979476296319124) (lf 107764085456946) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16443613413) (lf 3293511)) (node (node (lf 1220629) (lf 136347495694382) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 1044926379995103270) (lf 1597507) (lf 1597507)) (lf 202317522370640) (lf 3383707)) (node (node (lf 15944730714125) (lf 14966636582) (lf 15944730714125) (lf 15944730714125)) (lf 15906513099) (lf 136905775554793) (lf 107214597963804)) (node (node (lf 58827831894059) (lf 127552476479496) (lf 58827831894059) (lf 58827831894059)) (lf 48934106587159) (lf 3326221) (lf 1117005970372755534)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83565970915344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32439284441139) (lf 129751768203276) (lf 32439284441139) (lf 32439284441139)) (lf 67626072694859) (lf 3490079)) (node (node (lf 9597722763) (lf 819738701508034584) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 13960183888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1908841) (lf 3490139)) (node (node (lf 3691192343) (lf 9150548930943806783542) (lf 3691192343) (lf 3691192343)) (node (lf 47834057990151) (lf 945866985039347786) (lf 47834057990151) (lf 47834057990151)) (lf 2007157) (lf 107214463729680)) (node (node (lf 1269903) (lf 14966980688) (lf 1269903) (lf 1269903)) (lf 43435743043599) (lf 68727732084845) (lf 819754099167117364))) (node (node (node (lf 1409359877) (lf 117653515911184) (lf 1409359877) (lf 1409359877)) (node (lf 102816619585683) (lf 9932832788) (lf 102816619585683) (lf 102816619585683)) (lf 876647) (lf 3424565)) (node (node (lf 5301739535) (lf 9150548914451132366872) (lf 5301739535) (lf 5301739535)) (node (lf 16711622839) (lf 115462009143366) (lf 16711622839) (lf 16711622839)) (lf 7181262891) (lf 3309929)) (node (node (lf 48929945346057) (lf 963883576398102606) (lf 48929945346057) (lf 48929945346057)) (lf 8486466157489704943750) (lf 16443547829) (lf 10939760656)) (node (node (lf 794657) (lf 1004418177570586674) (lf 794657) (lf 794657)) (lf 53331750412305) (lf 2056431) (lf 927841589735833654))) (node (node (node (lf 2617434119) (lf 109963645501456) (lf 2617434119) (lf 2617434119)) (node (lf 1387172460663054356) (lf 134151559610406) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 1990819) (lf 3506497)) (node (node (lf 3422724115) (lf 113256140750876) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 134154512400466) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 909415) (lf 3449251)) (node (node (lf 828750302635262088) (lf 12818939916) (lf 828750302635262088) (lf 828750302635262088)) (lf 50033081278475) (lf 9150697582724241866934) (lf 107212584992792)) (node (node (lf 1515687) (lf 6789032397843495747592) (lf 1515687) (lf 1515687)) (lf 2007251) (lf 3350935) (lf 102265521143866))) (node (node (node (lf 1188963496839159814) (lf 810731499300438040) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 31339772796967) (lf 11946098738) (lf 31339772796967) (lf 31339772796967)) (lf 7449944167) (lf 3359055)) (node (node (lf 10182728842672787832836) (lf 9150404814656219037748) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 680003) (lf 7231952437086679138354) (lf 680003) (lf 680003)) (lf 7986913395) (lf 10939293712)) (node (node (lf 1279039888305635340) (lf 14966734898) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1663117) (lf 136905641238713) (lf 117658683621404)) (node (node (lf 12550758539) (lf 7674674271766769500168) (lf 12550758539) (lf 12550758539)) (lf 103367511432038389123694614) (lf 3490065) (lf 1117010366271782998)))) (node (node (node (node (lf 1335429) (lf 927825091356721168) (lf 1335429) (lf 1335429)) (node (lf 63225475784723) (lf 945859285236727820) (lf 63225475784723) (lf 63225475784723)) (lf 1826911) (lf 3309863)) (node (node (lf 13624500363) (lf 9150422813661565763608) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136309) (lf 15839232108) (lf 66524279136309) (lf 66524279136309)) (lf 16712016103) (lf 3440993)) (node (node (lf 10268893319) (lf 963872581281824826) (lf 10268893319) (lf 10268893319)) (node (lf 12027736550504384708614) (lf 127555966140504) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 66528306044981) (lf 13423108112)) (node (node (lf 1564815) (lf 1826904) (lf 1564815) (lf 1564815)) (lf 131405666967751) (lf 1711436586065756268) (lf 963869287243235380))) (node (node (node (lf 4630683653) (lf 8321875984) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 7231871355800711905300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1892581) (lf 3506487)) (node (node (lf 5301985295) (lf 83571205996568) (lf 5301985295) (lf 5301985295)) (node (lf 136901614280857) (lf 114362765934666) (lf 136901614280857) (lf 136901614280857)) (lf 16846250187) (lf 3375473)) (node (node (lf 48932092846089) (lf 113258019946574) (lf 48932092846089) (lf 48932092846089)) (lf 128107132035271) (lf 8121147479) (lf 107212584632344)) (node (node (lf 352291) (lf 1004417079401119814) (lf 352291) (lf 352291)) (lf 14027448521) (lf 1958111) (lf 100066497658934))) (node (node (node (lf 10134560903) (lf 13422559248) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460787) (lf 108863060230186) (lf 134702859460787) (lf 134702859460787)) (lf 7852597349) (lf 3195205)) (node (node (lf 5570453523) (lf 109963242799150) (lf 5570453523) (lf 5570453523)) (node (lf 12685099188) (lf 129757942218856) (lf 12685099188) (lf 12685099188)) (lf 16040943823) (lf 3219847)) (node (node (lf 3959660571) (lf 1004413776973873164) (lf 3959660571) (lf 3959660571)) (lf 12175328519691862294538) (lf 66528440295513) (lf 1116982327987077144)) (node (node (lf 15637733513) (lf 91268592222216) (lf 15637733513) (lf 15637733513)) (lf 2007237) (lf 3227913) (lf 13423370336))) (node (node (node (lf 13490004103) (lf 83569326538776) (lf 13490004103) (lf 13490004103)) (node (lf 65424633258023) (lf 12617973816) (lf 65424633258023) (lf 65424633258023)) (lf 7986798663) (lf 3342673)) (node (node (lf 10182836931263069331460) (lf 7896134304032744914996) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1728707) (lf 7748515314347014651954) (lf 1728707) (lf 1728707)) (lf 7986896979) (lf 13423108163)) (node (node (lf 221207) (lf 1540191) (lf 221207) (lf 221207)) (lf 1941713) (lf 1121531563521933496) (lf 10939531292)) (node (node (lf 1548459) (lf 81373255860236) (lf 1548459) (lf 1548459)) (lf 999917328870719638) (lf 3293461) (lf 10939531354)))) (node (node (node (node (lf 1335431) (lf 1116976278524854288) (lf 1335431) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 97866467393556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 778319) (lf 3244331)) (node (node (lf 15944059559941) (lf 109961364111384) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825639449) (lf 114362363281476) (lf 3825639449) (lf 3825639449)) (lf 15638241481) (lf 3539297)) (node (node (lf 14429642899) (lf 1117005970708299854) (lf 14429642899) (lf 14429642899)) (node (lf 127008023060679) (lf 1044949469739286608) (lf 127008023060679) (lf 127008023060679)) (lf 13724936101522781798452) (lf 117658683621392)) (node (node (lf 2214830097) (lf 15839256684) (lf 2214830097) (lf 2214830097)) (lf 131405532684431) (lf 974943) (lf 98962489376803))) (node (node (node (lf 10000375941) (lf 963869282075574288) (lf 10000375941) (lf 10000375941)) (node (lf 31339638579221) (lf 93469628776486) (lf 31339638579221) (lf 31339638579221)) (lf 1876131) (lf 3391803)) (node (node (lf 9346855575561) (lf 963869282075574300) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439015923739) (lf 129755928952906) (lf 32439015923739) (lf 32439015923739)) (lf 1941613) (lf 3506545)) (node (node (lf 101715094462613) (lf 117656066457686) (lf 101715094462613) (lf 101715094462613)) (lf 128106595131529) (lf 16712130791) (lf 837759151089598488)) (node (node (lf 1466531) (lf 1004418179583852624) (lf 1466531) (lf 1466531)) (lf 63228026183699) (lf 3162371) (lf 100066497888310))) (node (node (node (lf 13355901063) (lf 113258019799056) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 127554758180906) (lf 134702591025301) (lf 134702591025301)) (lf 7852564549) (lf 3342661)) (node (node (lf 12013723795) (lf 13422559278) (lf 12013723795) (lf 12013723795)) (node (lf 2621496) (lf 945859286981558310) (lf 2621496) (lf 2621496)) (lf 7449944145) (lf 3441021)) (node (node (lf 6107389979) (lf 14966489108) (lf 6107389979) (lf 6107389979)) (lf 129206509461643) (lf 66527500640313) (lf 10939121692)) (node (node (lf 15637880969) (lf 12617580552) (lf 15637880969) (lf 15637880969)) (lf 134154513055892) (lf 3195149) (lf 13423370364))) (node (node (node (lf 13490135177) (lf 900818891721572376) (lf 13490135177) (lf 13490135177)) (node (lf 101717107957927) (lf 114361557975096) (lf 101717107957927) (lf 101717107957927)) (lf 16577798375) (lf 3342675)) (node (node (lf 99516071190661) (lf 98962489688116) (lf 99516071190661) (lf 99516071190661)) (node (lf 1459221259480481796) (lf 1098981675520393272) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577896691) (lf 10939760707)) (node (node (lf 778263) (lf 14966882372) (lf 778263) (lf 778263)) (lf 15906414733) (lf 8389615731) (lf 10939760668)) (node (node (lf 1941693) (lf 12617613324) (lf 1941693) (lf 1941693)) (lf 66526963769431) (lf 3375389) (lf 10939760730))))) (node (node (node (node (node (lf 90119) (lf 136350381604984) (lf 90119) (lf 90119)) (node (lf 1360147563759878158) (lf 115458116829196) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 1549291054346977304) (lf 3359007)) (node (node (lf 2885804043) (lf 900819991233216536) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651925158) (lf 134152767569976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16577781927) (lf 3277145)) (node (node (lf 1237015) (lf 927841585239539766) (lf 1237015) (lf 1237015)) (node (lf 13490495621) (lf 945863686504464452) (lf 13490495621) (lf 13490495621)) (lf 16846315699) (lf 10939121680)) (node (node (lf 1564833) (lf 14966931530) (lf 1564833) (lf 1564833)) (lf 61028331806795) (lf 16846315707) (lf 10939531310))) (node (node (node (lf 1597587) (lf 6442680336) (lf 1597587) (lf 1597587)) (node (lf 133602945179827) (lf 111060607123476) (lf 133602945179827) (lf 133602945179827)) (lf 1585320401457250336) (lf 3506479)) (node (node (lf 1155205) (lf 9150512885654113337368) (lf 1155205) (lf 1155205)) (node (lf 12416639157) (lf 134153572876356) (lf 12416639157) (lf 12416639157)) (lf 7315742763) (lf 3178857)) (node (node (lf 1253401) (lf 136352864600160) (lf 1253401) (lf 1253401)) (lf 7896134315035445444742) (lf 16712114405) (lf 13087014928)) (node (node (lf 6509830169) (lf 16376389748) (lf 6509830169) (lf 6509830169)) (lf 8781650092016033906830) (lf 2105567) (lf 837769597188259894))) (node (node (node (lf 1543577607) (lf 109963377033232) (lf 1543577607) (lf 1543577607)) (node (lf 1387172460663054386) (lf 11140792358) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 1990891) (lf 3408193)) (node (node (lf 10035389081661512728584) (lf 117661166649372) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 103916399648923) (lf 134154378182736) (lf 103916399648923) (lf 103916399648923)) (lf 1941733) (lf 3252619)) (node (node (lf 828750302635278484) (lf 1004403881100640264) (lf 828750302635278484) (lf 828750302635278484)) (lf 1044949476249747592) (lf 16577781975) (lf 963859940656201752)) (node (node (lf 12282290311) (lf 1099000918718709842) (lf 12282290311) (lf 12282290311)) (lf 14430134419) (lf 3293443) (lf 102265520914490))) (node (node (node (lf 9739988966106397196292) (lf 109961363554328) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1098981675319574676) (lf 108863597101106) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15906676933) (lf 3162443)) (node (node (lf 15944596496403) (lf 8322285614) (lf 15944596496403) (lf 15944596496403)) (node (lf 565315) (lf 846777896424374314) (lf 565315) (lf 565315)) (lf 202317522337872) (lf 3408255)) (node (node (lf 18143888187405) (lf 12819185706) (lf 18143888187405) (lf 18143888187405)) (lf 1663173) (lf 136905775554745) (lf 102265520603164)) (node (node (lf 10994736874783047434250) (lf 129751499767816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 48934106488855) (lf 3375377) (lf 113260637421646)))) (node (node (node (node (lf 1106053) (lf 810731499300257808) (lf 1106053) (lf 1106053)) (node (lf 30240126951443) (lf 134149814779916) (lf 30240126951443) (lf 30240126951443)) (lf 12765570287405265141786) (lf 3522847)) (node (node (lf 10403029131) (lf 9150404799263056248856) (lf 10403029131) (lf 10403029131)) (node (lf 1515577) (lf 14094401618) (lf 1515577) (lf 1515577)) (lf 8121032807) (lf 3318163)) (node (node (lf 5838675991) (lf 1116992771199860790) (lf 5838675991) (lf 5838675991)) (node (lf 12027736550504854511682) (lf 945870283574231120) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 68727597867123) (lf 100066497314832)) (node (node (lf 1237135) (lf 14966997074) (lf 1237135) (lf 1237135)) (lf 100949364644900102929465358) (lf 1711436586065756268) (lf 837768497676632116))) (node (node (node (lf 4630585349) (lf 6040174608) (lf 4630585349) (lf 4630585349)) (node (lf 133603213631667) (lf 127553281785876) (lf 133603213631667) (lf 133603213631667)) (lf 942183) (lf 3359031)) (node (node (lf 5301723147) (lf 963853891463200792) (lf 5301723147) (lf 5301723147)) (node (lf 136901614297241) (lf 13288276038) (lf 136901614297241) (lf 136901614297241)) (lf 16846266603) (lf 3178861)) (node (node (lf 31337759285257) (lf 9150548944137946316878) (lf 31337759285257) (lf 31337759285257)) (lf 114912455614661) (lf 1117027414004498612) (lf 13087244304)) (node (node (lf 1319064) (lf 134153036005471) (lf 1319064) (lf 1319064)) (lf 5436465169) (lf 2023663) (lf 963877534855512118))) (node (node (node (lf 4765048839) (lf 113263120072720) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447603) (lf 97867943788586) (lf 103916265447603) (lf 103916265447603)) (lf 8929278100447367282850) (lf 3522881)) (node (node (lf 5570207763) (lf 117654187327516) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 15570108504) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 909391) (lf 3506553)) (node (node (lf 1269787) (lf 9396019212) (lf 1269787) (lf 1269787)) (lf 12175328519692063694914) (lf 2039929) (lf 89620398997528)) (node (node (lf 1368201) (lf 81372987424776) (lf 1368201) (lf 1368201)) (lf 1728661) (lf 3490055) (lf 117661167542358))) (node (node (node (lf 1188963496839159812) (lf 927825091356901400) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 31339772698647) (lf 127555295051826) (lf 31339772698647) (lf 31339772698647)) (lf 7986815079) (lf 3408207)) (node (node (lf 10182836931263069331474) (lf 927851486481334324) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1614019) (lf 7305739413381651562546) (lf 1614019) (lf 1614019)) (lf 8255348851) (lf 10939293724)) (node (node (lf 1279038238836817932) (lf 12819300408) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1712325) (lf 1153058410315284712) (lf 117660831105052)) (node (node (lf 15772115115) (lf 936823495189987336) (lf 15772115115) (lf 15772115115)) (lf 135804116164807) (lf 3178773) (lf 1117010368419266646)))) (node (node (node (node (lf 1597573) (lf 963853888912556048) (lf 1597573) (lf 1597573)) (node (lf 32439284424723) (lf 9003056020057410568204) (lf 32439284424723) (lf 32439284424723)) (lf 794719) (lf 3326247)) (node (node (lf 7453250302387237781643) (lf 927851484602286104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655833) (lf 16376103028) (lf 3825655833) (lf 3825655833)) (lf 15638257865) (lf 3473761)) (node (node (lf 12282175639) (lf 9150548933142830039098) (lf 12282175639) (lf 12282175639)) (node (lf 118211393167559) (lf 134153036005464) (lf 118211393167559) (lf 118211393167559)) (lf 68727329300533) (lf 13423370256)) (node (node (lf 8191210140627507527822) (lf 15570821224) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 114912858267791) (lf 208915598835820) (lf 963877534721294388))) (node (node (node (lf 9463472261) (lf 819754091852234768) (lf 9463472261) (lf 9463472261)) (node (lf 8929061900174174208146) (lf 7674674278363839266836) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1925349) (lf 3178809)) (node (node (lf 13892706443) (lf 1116976278794076184) (lf 13892706443) (lf 13892706443)) (node (lf 16711622809) (lf 115462277578826) (lf 16711622809) (lf 16711622809)) (lf 16846250155) (lf 3441009)) (node (node (lf 84628054252200188107210772) (lf 117654187360342) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 114912455614601) (lf 8121147447) (lf 878300893584719896)) (node (node (lf 417827) (lf 1099000917913403462) (lf 417827) (lf 417827)) (lf 14027440328) (lf 1958079) (lf 107214598307894))) (node (node (node (lf 11208302727) (lf 136352864600080) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 114360618450986) (lf 134702322573461) (lf 134702322573461)) (lf 7047258181) (lf 3227973)) (node (node (lf 10134659219) (lf 98962489376814) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 134155988795496) (lf 1564859) (lf 1564859)) (lf 16040911055) (lf 3375485)) (node (node (lf 6107144219) (lf 1004417075508805644) (lf 6107144219) (lf 6107144219)) (lf 15772278987) (lf 66528306077785) (lf 1116999920173121560)) (node (node (lf 1515657) (lf 93467615510536) (lf 1515657) (lf 1515657)) (lf 1613973) (lf 3293449) (lf 136352864600131))) (node (node (node (lf 10268778629) (lf 1116976278525034520) (lf 10268778629) (lf 10268778629)) (node (lf 65424633159703) (lf 107764488110136) (lf 65424633159703) (lf 65424633159703)) (lf 7986798631) (lf 3162451)) (node (node (lf 99516071190675) (lf 927840485727911988) (lf 99516071190675) (lf 99516071190675)) (node (lf 1613893) (lf 945859288189517880) (lf 1613893) (lf 1613893)) (lf 7986896947) (lf 113260637044803)) (node (node (lf 221199) (lf 1827004) (lf 221199) (lf 221199)) (lf 1712269) (lf 1153058410315186360) (lf 13087014940)) (node (node (lf 1400973) (lf 91268860657676) (lf 1400973) (lf 1400973)) (lf 1108007568553951382) (lf 3326229) (lf 13087015002)))) (node (node (node (node (lf 1597575) (lf 83571205406736) (lf 1597575) (lf 1597575)) (node (lf 92487031319405306755432466) (lf 101165002326036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1827031) (lf 3309867)) (node (node (lf 9887580933094851559428) (lf 1117002668952191000) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8120639541) (lf 115461874925636) (lf 8120639541) (lf 8120639541)) (lf 16712016073) (lf 3162467)) (node (node (lf 12282159239) (lf 117661166731350) (lf 12282159239) (lf 12282159239)) (node (lf 118210990497927) (lf 1098992666073038928) (lf 118210990497927) (lf 118210990497927)) (lf 13724936103172250566708) (lf 117660831105040)) (node (node (lf 270365) (lf 15838576735) (lf 270365) (lf 270365)) (lf 8781650092566125297862) (lf 1720442135784570974) (lf 98962489499700))) (node (node (node (lf 13221666949) (lf 98962086723600) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 101166210285606) (lf 64325255864371) (lf 64325255864371)) (lf 1925351) (lf 3440955)) (node (node (lf 18143082815497) (lf 98962489376796) (lf 18143082815497) (lf 18143082815497)) (node (lf 67623924949035) (lf 115462680232016) (lf 67623924949035) (lf 67623924949035)) (lf 8389501035) (lf 3539313)) (node (node (lf 88520954912905) (lf 1117010363654537302) (lf 88520954912905) (lf 88520954912905)) (lf 128107132035209) (lf 16712130775) (lf 109961363611672)) (node (node (lf 1368103) (lf 122609505861712) (lf 1368103) (lf 1368103)) (lf 12470512453668972421186) (lf 3187075) (lf 107214598537270))) (node (node (node (lf 13356032135) (lf 117654187327504) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460757) (lf 134151828045866) (lf 134702859460757) (lf 134702859460757)) (lf 15906709733) (lf 3162439)) (node (node (lf 12013756563) (lf 117654187327534) (lf 12013756563) (lf 12013756563)) (node (lf 21475295264) (lf 103365233803302) (lf 21475295264) (lf 21475295264)) (lf 7315726417) (lf 3506557)) (node (node (lf 12550627475) (lf 1004417076045676564) (lf 12550627475) (lf 12550627475)) (lf 1053955576127045770) (lf 13872496543863466164280) (lf 98966985670684)) (node (node (lf 127555698213000) (lf 107761266884616) (lf 127555698213000) (lf 127555698213000)) (lf 1761367) (lf 3244301) (lf 963883583041880142))) (node (node (node (lf 900803497552822404) (lf 7600869289869380583448) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101717107957911) (lf 115461069619256) (lf 101717107957911) (lf 101717107957911)) (lf 15638257863) (lf 3490135)) (node (node (lf 10268876933) (lf 1116991671688233012) (lf 10268876933) (lf 10268876933)) (node (lf 1459221259480481796) (lf 936849883469054008) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16846332147) (lf 89620398407696)) (node (node (lf 10551960966120767406094) (lf 13289119814) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 1941645) (lf 8389615707) (lf 13087244316)) (node (node (lf 1941645) (lf 107761535320076) (lf 1941645) (lf 1941645)) (lf 53332287348761) (lf 3391773) (lf 13087244378))))))
set_option maxRecDepth 524288 in
private def p19281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2df459d80c6890f121c3064b5b80522d1e07c8146968b172c3484b2f8b8e182a375c17f0d411ba622e8bb48dcf0c5c1fc46e58afe1aea371c0ad018d1b6e0708509046d165e35985968db3164422c85928dab0bcc5ce46d385ce2d6a28cc4550a3111de0d984768d9b00b45bc46c781162d1217ec2e705f91b0e1738b728d7710645b4469b85d22d1a079c03501e507a60da81e883d706d40f541e7836a079a347c1a91669109e20b8426861f0ba4187431585d20c520e2c1b303890d4e1758352844306dc110421f836e087a346c2f1165d194601a82fa87830bb41e0431185d20c42189c2e906250efe17683be881f106420744138832104a1c7c41d071d173e32885ce8c9f1944327417f8d3605fa028c69b00a1180e34d86028ce31a6c33846438d361a322f6c69b0bd917ee34d85fa801b190c00645e58c8617922ecc6430bb1171e34785c68d131a3c34445e38d1e178a35cc6bb0d7118b6366862c8d671b6c36c468b8db61a2a31ec6db0c791a7e372869e8b971b942e5463b8dca18ea317c6e50c5d1a9635986c28d0f1acc34345df8d8e177a342c6d50d0919ce36a86728c1f1b4c30745bd8da616f233bc6d30ced167e375859e8d471b9c2cf46a18dd2167a34fc6e30b3d10ce35084328c1f1a7c219460d8d4a10ca305c6a3086505fe306817e8c0f182c0bf45cf8c1e05fa2e5c60702fd01462e78050801b172c00645c78b8e00322e0c5c1001916f62de800c8bff068420b84270d261b6c2ff815502d61b642c085910d221b9431d82410581104620c841087db106c1f643eb88360faa1c8c41d07210d46175835086ab0bac1aa434f85d60d3a1e1c2ed0785108e20b8422978306b42124b8d883e2e32310c1bb0c412df60d58b7c970b12b45c24b778a122dda5acc2e716b1174e17485d2874f10841d3435f85e60d7a599c1bd16650e8621083a0873f10841cf43a588420e92143c2d9050d0a2e16c828a851b0b6414642d185ae0b42166c2d705990b2e16b82ca839706e40e54231837a08c211ac1bd04690f2617a83c886570bc419543fb883e0fea1fcc41f07f10fde20f83f6850b0b64142428985b20a2211cc1bd047108ce0de8232846f06f411b41f3837607ca196c2f106590ca61788328864b0bc4192432785e20c9a1f9c41f07e50fd620f83f497530bc45d44ba7855e2e9a5abc41f16ad2d860de8b60811f0b640474bbf88c214ba2fcc6cd0bf11826304817e977b00d41804bbb97020c025dcc0cf05fd2ede220852e8cff1a6c33f46338d9a18ca596cb2d04392ed628d8bb386022ec632d86c4975f033417f4bad8bea1b125d5c05700be0d125d4c05f09120cb25d3c2d90a82045c1444425882e10925d2c15502d52e8e0d0869d02d618163288604973706b45cd4429882e10a25d0c2d9022e0a12365c6cd0d950bfe173803501e22e0417f4b9f85ea0bbc1ee4b9d868a0d241c9832c9737105c2128b6505c1188617984b9089d121e32186208907121c24185b8843b06dc10e4b9988e2012c5a7c49300d6188e35685d78d1e175a2e6cb4f0c4513de055820888ef11dc27b8275086607142e686a4859f0b5c1674b978a2616425cac45709252e4e1f08408972306d404181e8872b0d241a28395065923b61a48b2f0689221620083ff124d21ee598887b052e0a8c476487b9662221414c887a971f16ac2d08576971b04641fb4b4585d612b45a28b84971700cc17e4b898302062c0a24b8785ae13fc28082cc970b06d404581e88b7f116c25382e7036a020c01985be8cb71a3c32d4b838302062c0a545f58d1e17d25c0c65d0bef190c2fb4b7f89a202ac1034b7d882e0ec421342fd88b60bf25bdc2f10842107c1964b79826203c2314c6d30c5105365528459154d05260a4818302992dde07083c896eb15e432a4b73805e0bf25b8c64516df1b943114b6d8db617fa336c4e7169e19b25b5c4b109b12da60ab841296cf105c0d68b25084e2d9632686998d361a625b1c58502ba0b025b0c50901c208d25aec43316ba130a079c241019a03ca2e9c479009e0c522bcc6d50ba515d62bc85a30ae92d7e01580c101410be617382f896bb1abc369869e86030b9c1804b5b85fa130c358c6570c331b1c35845c58b8a1b0c28e45bf83d218642df86530601023e2a581230511023604780190022023403f813f0276065a5acc45d006a0c025abc54b02460fda2f9c6b30be52d560bf868b0db618225a9c5650ad216e2367c5fb0d361b3a5a5c1350ab62072596c6290da61b02308c4931696184230bc1bd04ae2cb21d1c421074517362e6861696a31854332c68f0cc92d3e37286b48ccf1b4c333465f8b7e197a5a6c65f16971b4c3534b498da6186231cc5cd0c712ba625384a515d119ee2e2867a968f11c418946a98926170e2e186a88a33124c21785188cc3170c3304b4586a6172430f4b438986199c36986ae8c271b543094b4183f62a32335c1d914e917262e4866a967f184c36a861a8c571b4c308461d8c561b1c30e4b3d88e6124a59dc6970bd71aec2f54b39823a04840144b37823e046c0144115822a044c0144b358156031a599c25101b608d2598c29f05220a744474b2f86560ed41964b2d81b6140411a4b2b94ea2a5c11f8a6296530aac08b814885f70b9c17d4b27964e2ca401589f49653273c593c02d0062272a592c1ad05bd) (ReplayFast.packedGroup 6 0x412682c38519d1340e60e83009847308c1804cf792ba0f3c4cd8d0107ae33dc0fa89769a030f644ae4cff864e260267ec3d712f933ee32c8687172533e629b869e99ef107c210897d134e263c4c3896905ce115c01984f1060206d425686530c1e33d6239847119e725945d48980978306b41718b6517810ef62de83bd0c1d33c61dd830d0b7933be21083b699db036c11b4ceb8a02036c12b8236984719742f280a285fb31fc61182fc806f00dc03f4ce9809e11e4189492f880624ba2e2c05916f50c9e20f8421064d0cce2e28658864f0164199832699cf03c42f9c5f30cb20bea25cc84307fa23f204ac421012a12e41af491d8a0208da059c91d124d02be05780b30b79339620f8b7699c70a2414582270392113a670c19303120f5c0a34c07816a301a66fccdb084d177e34286548bab177c2ea4cdd87622df466dcb9d09cd2f1e5e3864a99b306b42bf8cd785be2ff65fe859098c7153c20f840318c5335620088fa96ef0bd45bb4cd380b20c9a5eec05f17b93346155828a90c7115c1b9486190c62182667c455190d187610f861d18f9333623f83288bc317cc2f04ccb810a0282664c085094a0d4a663c47318853316238849284fb09f411a4cc38bee03c262fc54b18bd2d0e04284a516860d4a660c1ed02c20b2a65dc1dd028d32c617085cb0c89304e0cf8c12995b035427d83c2994704c40354c9f8c9e1b42648c6d10c9e0b8a4c1c94d12c707ec4b9469b888210e4250466988be1282009c013003601fa1bec471009601a41d7831286e71574249436992c6073c1b98369128200ac4a6437399620df41b48c9f132e32ec4bc837309be26221bec36912c619a41be81cf197519a61b48963129a00ac6514369995a0da4334837d92f20df44ce436986d22674334cc9f132e32b44bc84df06e30dbc4c4436986d207e44b34369995a327c4b18c91132e25fc4bc894d06e20da4041898913060e1425683530cd2198434d804b194532fe30f85e318fd32b664f899708ae258c64883010caa170c0e6897f12de32b463b4cbd819e03c265dc02f128132e6017830116ea01a2305c6650c15121e2568487170932de017865d0caa17642e1806b05362e5265ac5d900d532ce4cb845712f132c60e7896298b3036c11c46cf821e31643678136995f0f644d14cad8aba2642655c04b00d532a6223852e98f7049c63d4ca7846608c4220801b0395329604180a09947073c4a04ca189e630a66148492993f07444b14c9d895a0d4a5d6c0cd0482324c5d686cc992711541208c9299370c5421783c0993319ec33148638802100c42f486190c220741ff8862992f107405a817e992b0a644084c9389e6321a648c2d9191f122402f81ca991b30440b54c8b826a01aa644c0590655321e2ab851a990b03842848238990707ec1344c8181e22eb428d4c7f8106028a63ec4a7172131ee2a782b898f311c4025831498ef11c45ca4c7589f603541e04c73826603c2474c8e9052e21f2638c101028d31be26884e498db160434f4beb83522faa427c84f12360ebc42a484f87620eac42745038a0e140a2c9c5810b252cee2bf81a11676109a635c049005e01ac5ba82fa979f2f3c1714c6982aa16041604267841614341334c67966e00a41128288923b0eac48e427b8536043429b827a98cb2274631c885123d3186267869e98bf048c1fd4c5d98b62484201889898b70ff41ff889e98b314d42b04c57834a0a7416f49338afe2ffa42dc85b07620ebc499485b90c60eac42d4bd9816e2f6261bc111186d31561d8892698a708ec61d8b2a98a30b0c627c63d0c8d307e60f8300989b06b41704c4b8522212a624c1a916fe2dbc32282e2988f03e407f80288c0f181c0624c4588ca14ba621c04903893106075819b02d530be617816a987f00e403f4c3d850a151411b4c3b81b608c261cc12307f12cee59d8590986f14e413c4c358d22109a5adcb5b0296052407f811496b701c403b811516b530ce00d81049863018c0634c2f8c061902616c04908e62cba615c20b051130a62e18432984f05641604c258142308e2f2865c984307a40248bf38b8e187a074c0e917e5307e2498c1d8b86195247fc58903de0b3a460c64905c5210e42188ff0762230260dc64302ae15fc0bf83e50821306608b8146981f07b46074c17862e0d0260ac68b0d25304e170816d1823180c32644138d8e104a460c8c110860674170864d0d32109c47f4c0f845a00a2606c699084d30060aa8c008c0f17ac303466f8d1619ba605c0c50bd61a5c5be4c098a8616e2281c5030b71301e2698206980b00cc0514c0381560312600c58105852ffe170859317fb1acc3234bfb86060d225e6c1ad17992f0e5e184e48bf706ac5f8413985be17ec09c4bf9966e0a2a5fbc0b507212fd60cf8bf097e705440b54bf187622f325f7c11705112f262678bc897db02ac5f5c2e1179e03125f4c4d117a22f9e5e284e497cb2db430446058c0a1b825f1c30307012f860c2818f02892f7e08b828a871f133c1c74bdd89120caa5edc57f08252f661ac809697af0c5c1d28bd58b5e0fe25e9c1a1084d2f460cf82e0979f17b43264bcd85c22f2e5b28426979302b41c74bc78d72139a5e2c64f0d7d2f0e5ce84288bf717ec3264bb5884e2e7634c86bc96f319ec32c4b738afe10425b4c18f02952cee35986928c1b)) (q (ReplayFast.packedGroup 6 0x5642de4dad894a0d5265bc4730092194c65b862b188523de1d883af11ed30be2a383f89803288c1208a648a0b05546178c0087f7150c2dc850507f513fe27f84fd0b7136ae29e853b089d2f3e0d48bce9b530abc5ef4da78a7e15ba6d2c53f1a630c5c373818f07492f3e5e780c687d7043c20083ea8853076c2ba43f183560ec4214406f9a62293a036c3f100ba0caa000c06f000201b26d1c4850b71368668a84a091b7133c26888da9b3f06a46ca4d9d83520b826cdcbcf0189366623f84a09b0f0ebc5f54d7f97fa315a07ac1cd051902be057899a81df03d400280ee95eb033c0668af49abb12f46c34d138a86357214dc29b1a252fde2698bf69a6b00bc68b4d118a9634d21dec2ed0779306e20c8c1a99e30ba467848ed9afe23b21cacd7f07293426684830097673444329451f88ba00d45d9851e976b2ed42724be797ce0b8a270c4e1084d365e08081489b2b2f9c1704c9d811632726c9c31b0685364622d845715a9363e01786e89b1b13c437449eb819a033c4f54889853222226c5ca2d025e2a025b5c39916d52dd6361802f16e9362601a86e89b0f116c0a64bc7978e2f426bac155182534ee0d681a50e9d0df61be8d3b0546223258fcd75163d103e0ab840e9aeb0a8c6ba4b9d973a13a26c2c2a305321ce26c1c1ad08522d946264d8189c62f165e282e099c70a9c5b68ce29aff0bc417783449afb0bc417783429af703841ee4d738afe055c2084d3b86fa243a58fcd730ead08e611c8268963b165c6994b03890234ea08ac18b031e025c08a404f809e07120bac2a1080605d2580cb010aae2c0a57fcaff163e156458e4d779aee35e614e829f103935de42182a3101d312e625829f053220da625cc4b108508e61698238992b304416f484b90960a8c64a484b903a0a5c4254d478b5e351c4a448e187fe238246fc4030802237a430c12710c128ee18d806093df27bc51d8afe9aeb0a6439d4d73852e1eea660c2d3044633026b8c1ed012d1b6e48e86db07b935be3158cc69ab728c41208a7098cf140411a4ae3809601245714c0b9816319a632c41b1ab528ee0978a3a98bb31746324d499a9e35226b6c47315c535ae151829f10f935362808d4c9ad31f643ea83fd0f9d0e561ca84810689359622d8cb88b6b16dc2d685b50b4a35926b3c20d186d359624181ca9ac701f46b04d4d9a9a0f72302c57f02ae18126b0c10105620522302c16b0c0a2e5a6afc52f165505d607581749abb0f141fb4d5b8a6a31b26acc03d02092db60dc81bd050d05d60cd84250d2a1a4c2fc8b6d02ea04da36bcc6d0b021b5c2c84d5798d205546174d5588f612826a3c3171a8d252626b89489aa716942d7849f0add3546324862d049115c62d285af0566148c2b84329878a04861fb83f302420ca26a7c2f505e20fca6a6c1bd05ea14242274069808a01a26a5c50907b9352659c83f89a8f0f141f94d45878a2d5a6a1c57f02ae1644302816a9a8318f4304412382460a325d1cba3084d08e611c82649a7f01641d04d3d83160a32689c10d1a2517062bc85c087d714d41f545638a6e0a6c2b14305860a14b42344d3b862e13622cbc5970c8d34e65a48b909a6f163434f4d3582460a2a699c19f05bd05c6345864682df05bc0b9817082eb05d40b54c1d972a307417c4139834a04e2698c24114352dd65ba806e9a5f012465c46018c5a1802696c537021a1baa695c5d70c3d34a62bf869e8ccb185433285d29a4300446904d27805a277a692c0db04693336080826886730ce402c8ccc9a472dd436146b78d961ada270c6970d721382690c01900fd347e27980cd043d3476066821c8d931b242b04c1f88ae307a243c2eb090d1b3e20086ce8da7116c3694b5583522d525f6c1a917d9226e0d5889a9a3700cc1804bbd88ae2ef2596c2411659218e2398862980706a46014c0b823e302a668c11719a12e2e1738b8a9a33115c36141e78106129c0f34d1788ba0c0261cc54b1871345623d847d0b71344e29b827898b7090c4f4405b80b6065a605c1c705152d5616d8b7109ed271628182368e93069409b47478e8e1d24227494b833e06a40d2880a92931354227489b81560ec46054391815a0ebc26783908c0f14ac2ba44f9899e33721f4c15707d1103e0d0816a87d306840b6437d85320a5c459421d89e6087213ec24112d902be1ea80ae834f19dc1e040ed87c231d2057cd0112ca073c1e680af19e60c2c246834512fa115c01a83010cba176432986770cbe107c0d3813112920f8406780ed123d069e32f803519e6252c677837d137d03b60d38cd5082a04c41ff8949061e0f0426783ab09ea13e434f8c34815f03940c48193028a33cc185848d068a25f422b8035060219742ec85f70ca625942d3841f0b62108444c889b112e227439f83cd015e032406780cd138a26b462d85010aee14ac13e40af861a0ba420a80ed015e16f40d08157069a103c4a589c500ce0fa41d6809b0c0d103e20a83e707c22d542074c938a0214ba596c0cd09e62cb46494cf3883e10846794c73819e31ca1e4c3c907b933d61eb895c99ab107c2108cf499a7107c2108cd29103220466a888291030ff420188809a23197c2e94cf799ee0dac6884825904e0eac4124d11934233dc4cd836309be2632687cc1d17293436278851a9a1700840824d098cba17946524d0781b6) (ReplayFast.packedGroup 6 0x143425680eb0ee6056c3bf44ad8476049c1a68b9f0a1a315c14e8d50869b009c00b8104843f1fcc3f4815b8afe35fa028c2ef05e60e043b787eb0fd20ea459d400580a2056c10f842304a629cc0ad821f084612b42248443020210ec22587470a0a094c1778a6508ba0d34278851b0dd21b0400281a68a0b100c3f544ad82b6087c211810104b2094c6e682f105ea317c58f8a608847009c00b81051b961e5a10fc1eb04a61d843cd815708360394386819d043e05ac2fe82e50b960f941ddc2f105ea2ab2172c41b07ce172a0f5c2f50845056e0288b9e8163313c63440518896009c21d850d07b217cc29787a50a0a08d411b82c50f3615fc028828f055e1cdc0d28cd680a31e94179879b0afe0aec6e687970de20b94178815b07c20f941dd85c914f228045128aa914aa00cc09980850b7e12b463987370b2a17bc0a48da90dbe2d242de8063037e014405881ea8b930bbc1788a9882b70bd43cd82ef153e1e942bf82f50b221b7c53f8a071456190c099803305f6104432e815b198514162e485048be7096c12a85048b93112c21d82f504b614bc6e687970847108c1f08a6a8a0b0bbc532834d1326287453085f318e5108e1788a66869b0bd4535430d8a820a1a10fc78101561c3200fca91003e07d452d408b87060eda00fc2f1155e0bd456482f315720bbc550801f0896009c17281b5011612b410f861f170a0aec11b8a6d15220d3406a82fb0ca6199c33b85bd06a60c3463a434d85de2a8401981fb1411087e1798ab9095a022c1788aaf05de2a8432d85c906a60e1456086f305f1007e211801f06ee282200fc2f1155e0bd456482f31572108c1d48be504760d34031801f002e00cc042821f145a033c17d865d0caa17dc2f285c301e20284093807f067e2b3c63b82a3027205ec5e7421f85e62ae40428be500660bec32e85e50142028c0ce803305e62ae417d86590d4a194c072808505e22abc17a8ac904760f64569845d043e29b41298a90843f13c428e86770cce18a40db80d5195a087c63a8cf1193a1412379c45b06ea2b42211c2ef05e22b0421183410e2e0ec43ea442383b60d321decb4917090d365f28791069a09ac4f1802f054e0bc45578a8105f6012c01786530cba195431585d90b8601ac1518c77159e07440278a46869b278c2118be50de60bc417982f5005e1d240e88ae315722b245578a4708f21f443ef8ad108b6129436186530cbe0d341de47df86ea0dfc5608a0901821c5a3a4c4230f561e443a4801f0886072c0ef4749851e0acc15887d90e8614dc0d2810d05c619242fc86cb0e92158407287de97cb0bbc550479185de2a8421182f1155e278c6e887911ba60a746e7829f03a22f945674dd397821f521a6c34d19d1374601789e29b9f0a74148829f0e861eac6d487d89afb13443c54d239a4601aa3d0c5ab0b4215ca211c2f105de0d146be848d08461c9c0d483a9093e20043c484d109ce1afc32782e305460a7c3a98d610f41108e6be83a9084635f41d482f105de0d1424686970d72139c26784d1076a1e12027c479009d2f9622b8b98976b0f8c20847df8a1a2e7a35dc1ab07622ed2337c10d17ca310208cc2f105ea106c20e874502321f7a1c7c38f0cde1aea6e6c53f1a9d372e17882f5023304641fa4c19855e3062644c36b0745152e242854b191135c60b08d709b9306845d14c0198022a9a2cbc59705bd371e26384c5089d32a621b8ca89b8b04746d34dc38b5e16942bb435d816e0d726c8cd91154a114c5514dc1959e15645694d4585e20c746a2844e9b7f2a0c2ab8a8686bb0d741d14da78a7e0fda5ddc97b1b4d03be5dd80ee8247152c0914d0f9a1e346265fccbf18f9322e0248c8a9b7b12240e6808f039536ee31184929b5315046d44be7852e2f9a60ac1a1084e3054208421d87aa0f5c13441c38c5206cc27980cd0c1e16f40e1821c9b7308345754c09883e30226dbc3af1b2917fe2ff8842990313c40678c808b9f04342e74db582ae304a6c3c0ad1b0d31465e8815518a136ce024845719712e761d88b9d16f9336e26883f10762336a6d8c4950936113a6d7c445087a1282698c43f086e128264fc29f0a260922112c225050931e603e8148930b06b44c24c25894e130a5b2c1b5010616f22f0c5e101e1269620f842106620c924cfcc250d8526661f08c78932700d450e498587e22d94171497b8a4e1484227432588fe0c921a7c34f083a106420b8930929f250c2c743579192227407588f2869f253c1a78419082e0ea41e68357062e248a4a7c41b082e106449b49438dc2193c17046e7993e157a339c5a50b4634c2202c1dd0ae50d3e20e84190836105c1d4834f126e24c4339835787ea0fcc0c785af07490d3e20c84171246105c20c87f5083a24c420d893705ea0d3c1d484051a8e0e940c78c2f0dce16bc2a1839f06ae113a355cd55094211fc1d24673880a248a228c47d0a86113a202c41d0832106c20b8937062e24c21a7c34f08a21012233c6870d55114623384df133d10161a7846313310d3e4bd89a5069e11444c9841b082e155c17c85df08090d3e6d88db31286195433986530cce107420b8daf069e0ecc060894f06da26126d9c4510d86250a6d8cdaf097a076c2344b7996f20c026d7c99908be267a33ac6870cc50d3e20e8419094a0d3a0acc5d90ce902265a4808903d2))) (q (q (ReplayFast.packedGroup 6 0x1eac3ee876b0fa214e45e981a10afe1a4401380a90d3d0b6e17782f106821f743b582db0fa1087e1d8809e82b712340ad82e50752087c35f864f1b3a1c9a10fc21f09cd0b960ad8789002e001410582ef05e60e0425e821f091a0bbc17882f30e4e02ac3ea834300c60b941d787e307420e7c0c6818f0b5e16b417a86b509c50bd63fb80ab043e106c5b78b7f041207840df82d1051a1f243db85850a721a7a172c4e90d7a17b4063819d0eed087e268878882b7123400b800504160bbc179809f173a12f41c08cdd09a213e408cc785076a1e0a054c4d10992166c20d82f105e6055c60a83e50b9602a41d38784813f0ffc1fe841b05e20bcc38087170e562e9c388872f0e0a1c8c0888539034215fc0ab80270e360ed41d0839f015213241a640278756056a00bc09f1b9a372c00b877b0e66100c3bb401785e2353c2d782f305ea0fd40c783a7004e14c46e58dcd0232005c40087fb0fca20246be84170afe0eac350869917a5005e0cd82f105e60e9c20187f70fc6201420c8157099e15fc00b8d2c82f71f5420187d882330bbc17882f30ea61d343a281190eb61d0c0d0857f02f60d041c0848d097a0eac26784e082f70ea40adcbd318c21a4204fc44b08761124221809f0fde1fac6b484030e8e1dbc1a887ea813f1fac002809f05de0bd40ad852b07ba09642ba849f0f9d056e0d6820b0f2e1fa40ad823f04820b7c326876f0c06103a0adc7e90fe6056c66c8ba705221eba04fc09f0fde1dbc225843b0892110c28287470fd60d446b4409f8ede00143f9820b089610ec2248443013e1e5c0bd87af174e1d1c0758c5718220ef20bdc2911a66193432387e90c061acc2bf82490482164204fc2ef05ea14ac1ee826301ca0a3c25640519882304462b400580a205ec3b7817b0efe05ec00282e50a2e00cc10f80850eee0bec3b986530cba15fc33385e5035a027c5e68bff075a33221aac07d06850d463f487f30342153c17782f506a20f7407281010c0a108a1a8c44b0876358c297417b80a205ec3f4817b000a1fdc1a882f506aa0f84503435585e228021a8c2f105ea087c04282e500660bec32986670cee0d546d68351086212a425583bb16162c4c1c28375161d0eee0d0841b07c60f0c06780d302d61a7c2fe42e585de0bc417a8b0707c22c120bdc051000a05ec3f5819f0f12055c17082e501561c9a0bdc05102f617ec38f417b800a05ec1dd85fb0e110eee1dd82f105e60f9c0548bcd07520e8438d451785e20bd450983e114290f9e0d0815705c20b9620c82f105ea1934322817f05ca0f9458543bb815606840ab84190776172c3488b7c87770f941f383ba881b32346ce438985de0bc424f834082f70144002838902f61fcc1d582db8342055c5d1842701ca1a4c5cf86b30a1a0b120bdc1a102ae106417882f5043e05ec28b8b0b07ca10342e582db1869145e1728385186905ee10f82f105ea05ec1c6840d161505ee0bd81a102ae106416d8bcc87130bc43f58805033e087c1c38c1b071a2a2a1c3c64d17a10d3620c817f0c121a843458bb485b7087c17882f5070a0e1c1c48b0b02fe0f8c350421f85e20bcc17a8b0907c22c32028c2f105e60bd462f8d4f07ea37346e585310b5e041c0c783a7163e009c13c863500a21d5c3fd87e50ef6066c0ab8c970f15014617882f518be37346e58b1f00a2100c3998dcb08060bc417a83f5031e0bcc6a785af074e1d143a68531020e009c13c86350342055c64b873480a3353c29882f105ea317c6e68dcb07ea2c7c083802704f218d40c782f30b5e0e9c3a987f70fc61ddc0cd8157192e1e22013c2f105ea372c6e68c5f0e761eec20187b6802f02b43934005800a08ec00b8dcd1b960d34225843b00a1005e002823b089610ec00b854f004e01462978b9e804f005c013876f07fa1dda013c005002e039414f819f05be1924326862d0c06327c12487fe802f001411d8027002e0144147821f01ca041416d82af0ef634cc326860304921fea16dc0e5051e0b6c3b784ad833e32541dec2490fd10b6e1de8c370eca067c16d864d0c0609243d943bd8c5e191416e4249833e055c0b5421f80a20a3c002823b089610ec5cf850d0a5e092410f83bd0fd21ecc61b862f0c8a2c943fb43bd800a01445cf850d0476112c21d852f0492087c14784ad0a2e1fcc1de8c368a2f336416286dd0c6630dc3f544ad8f7e33643db43bd8c6218bc3598645164a2014162c57f0b21087e1478ba7043d092611d8b9f089610ec297850d051e009c11a82af043f087c3bf875b0ffe03ac0ab82490c02310210fc21f0afe1dcc3a680eb1aa234ca10fcd7f0b221ccc370864f1a65056e225843b0892110c10f874680a30014028815b03d71dbc38f8bf50fd5056e225823b004e08dc16282bb03d60f641de82ef05e20bcc5128a991552056c52a43bd85de0bcc17a83e1153e28ac55b8a5902b7056c32841eb889608ec0138237058a0aec17a81eb077a0f8456643bd85e22aca0f5c3bd05de0bc41798a99155229540f58a00877b0bbc17982f507c22a7c55b8a0714b207ae22e8d1b02b70ef4329405183d600143f784490886056c21d844b0e8e01441ec8ba70f5e0bbc17882f50fe60a445798aed14222bbc578851719f6346a028c7eb173e1fcc2868ba70f5e1dbc0d08051097a0a442cb415b800a08ec093834d173e) (ReplayFast.packedGroup 6 0xb5415d8bd10f32193432286470afe24cc321867116de1a7c359859108b21b945fb8c0708ea13b4138405d8886108a02dc05d00b5183605c80288c170ec40d5860c8a870fcc61c854304690c4e30583128c13031c062804b0056021403585d501451816332804e8c0300b465145fd8902368a002c0051b8d17e60028bba8be700146d845df800a25ea228c00508a117260028daa8b8300145fc4115800a04522cbc00519c516560028c0e8b1f00146a34517800a302a282c005129113e60028c4689d300145ad44e5800a2cda271c005167100a60028028889f001422744d583fa030a264c03305f50ca621c8328895b134427344ab80be36f215ec53b057908b60af822c844b046c112435d89aa0d72243c34f13150ca62208d4c857b11041944271836a121a137c0b91475099e5b784f682ef01f413341739b0a145c3dc4137989a2dc41044111857a112a061c29b01860a3c09b872d09a206a417181110762200a09bc137033e06a43814137837a06ec09b857b0afe160416687c4826f030c14782e30c8a0764226843d026e0aac15882b70a5e05cc0bb826f0e161ca429b8513135e1a7a137c645053604441a7869f04de13820b9c6470d66191414d82710f721e3426881110a26163c26f8b18826f030c14782e30c8a0a6c0b9813704e2134414782e3053602ac322864d037a06e4088834f07621a7c0bf8531020e0a343da4271853606f40dc870f09a2048c27183e30e3a1c4c6328728826f030c14782e302e619240bb82710dfe12ac1598729026e100c39244ab8c9a180c3858c410e0509c61718645053604441a784e10d3d05de268829a82e70a6c268864516de05dc14d8207037a06ec0a782cb04de05cc389426f8c8a2dbc0bb829b040e04441d881bd0376053c16587c702e70af453141118c961ae432685ed053606ec27284c91805030e088817301860a6c0de81b9037613a438587950352367420d84d10c9a19145b7826f029e09c4165828709561e3a137c29b0e1602ac0de81b904de12b40bf44e9837a06e459584e90a1a0c342ca8168822305cc061829b037a06e40dd87a30e5a1fc427480ab0352106c18687bd0522044417186490c9a18cc0bf8d67029e0b2c3e64173818606f40dc81bb024625d4282814f059605cc3d187bd09f21f320b9c1bd0376030c0dc812312ea14140a782cb02e60b8432282710b2a1e9c0ae87b08b2b0a4453a427196de06f40dd814f05960a6c385878d0f1e2dfc2688581057a1a7c27b827115d514160de81b90246030c28287a30e5a1ef40d4829105c616543264505837a06e409180c30a0a067c5e8864d0c8a191c5b786b304de2cac28682c50f62165614d81bd037206ec1488aeb15b62b9c139820302fd09be14d81bd0e161e3405584d102fe0824139826f15d514160de81b90246030c14d875f0e061d8c1f280ab03520a44326817f15d609cc56d44e18c8a2dbc32680ab035213dc13bc27702fd030e0de82610202030a1f2cd9d17a21c0a0b4c7bd09c20f943b140c3818606f4131850d04c203944a5852b02d20b8432386b314ea145c27084e30a0a1cf228bc29705321d52282c1bd0372048c27187c30f960a8c36744e1858a1ec20b4c29b0e5a1f343ac88070156138c27087bc818706f413080e5053606e40dd80c30e5a134405581a91b3a1934301877d02aa05a404c8201097a36546c0834f091a05fc3ed81df020e01f41428759021a1ef2061c1bd04c6143413080e50a0a030c370864f1b3a1c0a061c1bd04c20394131850d0a0a16040dd858f097a080438184c10352026414d870317da0d3c26880ab0dde1604170864d0c8a17b45b7863b01861dc4104804918da057423bc2c108ee0b0a282c5810376067c5e881550c9a191c30186b302d213242c744f9852236e2274c44d037a10f411d8d5e87c706f40dc83e289c706f40dc81bb059a0b2c2d58d3c89c30a6c26881bd03760b3416587fd0af6053c20c8d2c899312f404c820088ef079423b44ad820e0a12255c53118d912a624681de84cf06e4133444b857e09cc13a86ea889314c4146442388461c92221c3b1075e1f8221dca6914fa08f451444318bf62f34211c3ab0e31103e0568bce87cf06a41714119835204621f2c6e10c9e2f4214dc78705361d721f1c2ad06190a6e5fa870684cf0adc24f81de845b08b416841378a6e04342fc86330d9604dc14d856101ca099a1dec45d005e09b402786150cb60c021ddc54b17bd0e2629e848a86ab2ff416e435183ea0b4200fc02f0da50016002801e869b0e9c1db42f389a20bca17ac49f0c0d0bce0df820885e3134410442ef82ae32c2172c54105150b6e0178d22843f170403541eb969a33120bdc2d3044609820adc2a31a6504662678db6800b0464002809902b61c5c44d878282b71f5408cc00502320ddc17782f106a9046608c81eb000a056c1ff80990e02226c39a415b823207ac0028753080220041bb838882330bc400282ef06ee04641a081db068504666e58dcd02f61d0a054c18b028d027e1ec8574804f102c00bc5df05f5001617782f102b600143ea83410752056c00282ef05e20d041a283b500c61c9c3f18777033a02b406385eb0c962f42002c017000a082c17782f1043e0b6c013834500c6027c0d58b7d0d2e17ac06380ad01560462013c3ff08360f7c6b48743174e)) (q (ReplayFast.packedGroup 6 0x10645b1858502fe112c34f810708921ef200ac0150f46009600a80c3053606f401286ed0e160b4c38183e50e26067c324864d0c8a191c2c081550c66180c31d86b318a20b040f181e50b2613042c88d7502d61434072803104ca329415982b1054e176c39486ff0e1e070c13d40258186017400a813905a600943b38bf50f8d009614d84d100ba00540928139015606f40dc858103520b8432686450c9e2dbc27b804d0ee210640ae817f0d3e00940838531051a1d8a026c29b015606a426882e10c8a2dbc27b804d02aa191c3598581037a10342c880e50a1a099415882b3054e1d2c3fc87b1090e34b2026c15505c2191c35986450c76193432185810536134420c82ef0dca1a7c36c804d05d611da0bbc3b1042d04e614d838303520b8432686450c862dbc5bf80c305aa1d7c15d86c70dca1e62092c05d076a0ea409c410f837a06e41558ba0804b09dc2cf4015802a030c15d801d84760b5200ac29b09a200940878125002a02ac00e81bd037605dc3de87cd03520b743fe864d0c8a1df420c815709c205fc34f810d0af61d6416882b708522e0a0bbc23b01860b54012810f024a005402e8383037a06ec0bb817d029e0b442bd85ad02f20a6c26882dd0c8a1a7c29c820d02ae1db40d883a91b4a1da20d8c29b189213440558bed1b3e2f3c0158cbe82ef0a6c3d8876305ba05dc624417d824a005414d84d105ba05f42ce84e082fb0b743248633053613445aa81c10c8a312405581b1042a05f420c834f04f21dc437c8bed1b3e2f1c5e784c1041d085614d84d10d3e15fc106c77117ea1fd2012c10f024a009400a829b0f72134410687f908320b74403864509c234a2106c025041908462ed8c7e841b1fe40ab8778821f0494012829b002a02ac02e8383037a06e409183e3041a1fb420d81a905ba1934087817f02aa1de2087c1b9037a048c1f187ed020e043c14282ab0ea9083614d83e305ba31243fc8779100e05de32681570afe190c2094125804a06f40dc828f024a0c345d0829d0ea9049614e8025024a08340bb82910f5108361488738824b0a443dc4025853e0a6c00a801d018600940eb81d903fa07ec09284d104e208541088b2305261adc10642118922123c108420f8092083a10ac9f3042a27c2149ca170182139a138c29b015609c417482e70dea283c5538ab301820cbc5634271979e27cc26f89f0841b08342af8491091e08444f9821589be0a6c0558bce842308540248210842b06e45264211837a06c40dd8a73141e2b6452f820f8056020c2538215198e083c1088b2e842b185430985c7042a10ca106c55515ad0496061802503f607f40ec81d7002a017428a85110a260e0c0d881b9037604944f28ad51492297450580490182129c5a18ac315760e4c55882e908f20c4a092c3830aae28245688a4714b6278c5a18473094e01240608ab915820e4c55782e90625009609285150a260074012801500ba0e0c06181bd037207f40fd8a3f14c22a144fd8b4314f630943578b490c5631f4106804f14f20e4c53e80c113b6076c6df8a80824b007454340258376294200ac1bd03720494012872904e21c3c5d086ff05420052138c721004a1ca414a872d0a2615fc1aa402587c61c3c092801d04e2076c14980150f420e3a00ac7030476009400a86ff020a03ac50f438f837a06ec5c182d10e260834530429387c60a443874271824a00742ba4125851e0b7432686470c061acc0928729056e1bfc390870302d3055c62041258e5a144c1628720803b08ec21e844d0a5e00740928139979a1f4a092c177093e0f8c00e805d07aa0ed414d834900c6075c53e812505261c3c10c87b4824b0a6c37f82190e9d03a60758d42803b030c13881fd047607ec1d4850d00ba1084012801d07c603a424f817706060d241a08d3b0702018c18b81af02d20b541cd812505ae04e40cb814f071d04e637f829d02710e3e1a7829b01560ec43a7866f0ee909c611d844d087a14ba09cc0e90752017439286ff0e1e043409c83ff0e3a0c0c60b40e98e2a0ec43e9405d80ba03a210cc0ab0c15085e0d58bca81d310c414d84d1036203a410b80ab0fc21bec401841d1b3e2fac0d48d9d097e193432285ed0ce22dbc3478bc907222dfc104860900560124042838f014605fc04485da842f1c0c074c0e90e4907162e181c504d6124c63d806a81d303a406182d5053602ac26881b103722f1c6cf8beb1b3a1234229809b013a193432285ed16de18ec3478b7f0412018c02484a708e6077c15982a7056209c421186f70f821eb4634821704322cba211c29b015613446ce864516de082432685ed0d1e01245bf867117d6027404d8d9f033a06c420e8bc907220bac211815502a22fcc63e4423853602ac6ce864516de0824326817f071e1cf42218738871f0434087860484e3067414d80ab03621f343f386fd16ba201c3de875902aa10742c18d2c81d3200c06180e904e20b4c385427181d2030c16984230f2503a615d829b09a2067c07487190e42107405a81570afe24cc170838f0982193432286430ce22dbc34f8b7317ee301c23a827081d30aec074427189ea09c2074c29b015613440d88d9f17d6367425f809b013a193432286030bda19c45b780e90d1e2dfc10480491722187c2e382e907221bda221c4e118d9108e14d84d3083a1d7c0ce87a30186) (q (ReplayFast.packedGroup 6 0x1a1464580d104ed094610b8d88842b003c5dc89bd079a33944e180d3135506c63298667193a07dc4b440ed932a03b44a240f1819e13c4007867d0cee17dc36080f10a360c0c63140ed92e2085407681b104a2269c12d897684ef0f544d34251801e064c20f8189108622040a283d9134d08564b880ed0362003c0c9841f031208544218881028a0f5c10a897101da107c00781b1108622040c98189028a03940938557133609440e0821712fa00bc69a86530cba197c33b85d904ee259418983bf1b6a22f213bc41f001e06c44218881032606240a280e509720ff445f8157033e10344204251883e003c0d888431102064c0c48145079e039421081bf17520d0c1d482ef001e107c47c88fb117a055c6e4421592e2085412c8976842b085410b850d07ba003c4ae898f005a04c4067839b0bde17d433b86c50782333c1f08981134a266a107c20f12d908561e783cb042a083e4ae897d0262034a0d8c2b30361074e1e78251135907064c783cf12b906c62a781b10ada003c4d38217038225740e1cd8f19f9070610b800f0326062421080e5026236240a2887f110625f41d5833b131906c62d385b10ade340409883cd1336003c1ea897d131e340422b8bb881db003c0c985a7031216c407681b10ade0f64295814502bb070443e40ed92e206c4076815d001e2d9c15988f282bb003c20f80c110aa214441c83ff056a204a076c9710362057407681c3041e0e140e9895306ce2552107c20f06f60a4a107c95306de255a0e9c37b06da26c20aec00f083e1084477891b056a05720e1c971036215b42a7800f005e269c10b86e88383003c20f88f107fe23ca0d8c00f0326107c0c48c5d028a0404478811d91e60ff442140ed852a2602069c45d07c5017609a8c6a801f09dc02e80d3132a074c00780ed0086269c4c0894512ba00b4098811d133633540d88557169d04764d283dc81db003c0e9899501a601744d3898112ba2dec1c7846b133606c42ab8dbb0381003e0e981c301da08ec072800f12da260408e829a83a7265413b805d134e085c4c783e107ca25f40e986630cf60f040678cf483a72654069894504ee263c0e9820e87cb2654069894504ee263c02e89a7041e34d4329865f03a709f44cc81d312c9070e4ca80d304ee01740c98189024e05141eb81c3134e263c4be894508ba00bc18086530cba196432f86770bb21a1c13e80d08387064c0c480d3028a0f5c093805d134e25f44a28cf3005e34d402481c2853725441c78cf681a7075c107405d92ee083c11d83cd1a020f54069805d133602bc4c7899512fa00d422b83010ca6197432f85d904fa26040e08cd3066e263426f829a838325140e0860081a703b44b640d189e2105467982ef00960f04188840700ce034406980ad075a06ac5a284268627012413e80671302030414a8335131909de1dc83cd079e09da107c20f12e103b64bb820f01da25c20e1ccb50cb903b607680e5041606dc0ec899b03860f340578995131e13ec18983e5128a012430085d90cba34641f6c3d512f90f961e6898f05da335467f897d006a115c18086530c1e025414d42719036205c1fe881c81db25dc4ae820f12e20f6413889a7079e08ec4c7899503f6254407683d712fa1174019800f071e0f944c0400f801e30ca076c951079e263c0938143128a00ac1eb897d1a6a194c32e86770bb203b4679898100920a5419a8067018226321f2cb7901d90d3e148881085df263c1f08cf2841f083c1f289a705de33cc1e7898f069e0a3c11d81930b4e107c0c485b1132a15cc1f0855b12420fb40a58945026a22b21f6c03900fa341a1a7c34f12d9083e1ec895d05de02bc1ec896503aa0a3c0c48193028e11841e6823b083e08f44ca898f19e625b410783e11926127c44c42ef851e16c40c981bf05160bbc1f283cd047626544c7895d026608f44b68501046a006c2098461071e324c4c0854f07d9104e177828f0b62064c0df828b0312051c2d3857716610f964d3824312b90bbe14785b107b2169c4ca8573051e16c40c981bf05160bbc1f243ed84fa19d45c942ef851e064c0c482ef16610f961ec834f0476266c2ae80e519ee0f3c14785b1032606fc1458189131e25444b6803d01b6341c11a812702963384220897d0b8a218c4c0846717250f8e1208bae8737263c65e895c871f107c210832486ab00d467342ff82660bfa1a7c23f134d0c9623f832c86270f8413e8c9918e90bbe0ed814a858314ac2b942a186a20b520e9c1d313350a6e0fe89a0852b107c2108324852733bc4d9427199ee09c2146c457183903be01a80ee84fb0f842e9427b92ca26844c0897d12a2263c4ca8b8b07c22eca13cc0c1133d09de20f81c316ee263a138c1fb12a1085e27884f3042a263a04ac4a5094e261c04a8968842b33944b6420f826204cc4a3420d996e34620f2c67f07d9078e0c981890ada051a0e1c95d04fa269a0e0c049009633ca09cc04b027106c622a89a682fb14a4291844e82f305e445383fd114505e61ff892e82bb24641ff889682730f8409880cf080e1a0c32f86771935049605b80b909f1047606d8d58820f150c08e83f480bb11842b68c92809b196432a86a50b861462012c4d11b010056012872d004a030c00a82d30f9a1df40aa81a9053602ac0de81b909a22f44326864516de18ec27b8b7f0ffa) (ReplayFast.packedGroup 6 0x107c44f8299110d107e14b82a31209106e1938288882b0c9c5f7417582ea2152209c30307b9103e43a88df11c9103622e8d5d15b10ce61688587067103c623080f10a5d101e2d785a50ae510162c385890be5100623f8c2e87f316cc0c883f887f712ec22843f581f600a21f6c58705a10f962d584bb064d0f8e0788c44877f0d641d1439b801e0caa1c7c5ab05920a221c6ca8714c2090450f410796c2041a1c5c0e300510e162578587089d0d4e6048547089d05d60ba8838867b203c14b883682eb208c409817510ad0ce62c4844e864f15242a2844e84e3218413843138a6e222a187c4b501590bee1ea857485df159c2b580ac856b2a9c2ab8aa28537141c2c54295852a0a6c58c855b16290a6e2ac855d162d0a5657e8afb0aae2be2128c251145101362ab804d1a690a4e1218a9680a7014c69f411b923a08cc08d821484f7211c14c885684f30f441fa4277812e00a2128c243158d085e14b8908842b0b94145847d0941083e14c890280bb177c02e41e381a208d20eec0310bc2332a0b0c16102be00a20eac0b7076d074e2288d4883870eac40d41c1805e09e2050c0010baa02820d8c4551679069e1208d1c81e703cc5c08d168127024c04a4197856e05220bcc2a70a2d016e02d8179032704d40c4c131143d05e64ed8133139d016e6c589e2801f003c02d415d801e17f20adc00f07f504ae00789c4823b003c6d040f1801e13fa076c00f1a29034600785028167003c24140af801e2d4a046c00f011902b600785b8812b003c0cb405d8b9215ca007c42100ba02cc17b8095001e026467b8339015a12f44ae83cf015d02b64d0842100ba02540078cf7067202cc056803306d626044ca81c1130e0bec1f08085070a194c32f8667061e10b41a9400f92a202cc007845b06fe2682007c0b301a2266c04a82f90cb21a940e0895d001e26541ec89a709e2321a068c42100ba0ce41b680ad016626044c382f9070a06c2057c1d504f5025604a86510165025604a80af0caa170c059805d1336335422b899506e603b2057c6530cbe269c1e6898f132a108402e8339130209f408e409581e219542e180af130202cc22e865305ce017410b812b134202540ea896503660342095c65f015a01741b589871a0a04760ea896481e319542e180b300ba266c66a8b950ab203b60eb8970815f02cc22e805d0b8a01641c7846b1336124c2ab8994815b265402e85a70b6202bc05683e101da03c408e83cd080a0f3c02e833f0326107c0c48178823b0ddc02e833f01662564019812b12c202cc02e800f0b4e16c41ec89c7023a153c2b986e9028613cc0e9815c823b003c20f8c5d02020472095c05d067e064c20f818901ca04ac0ad8179997631720adc52b03c60572095c0b305ee03941ee40f1815e02b41f089bd015e02b4059800f079a0f3c67289c31356257c27980d308023622076c0f106ee04ac1e7895d0b4e16c41e6856f0166266c22b80af015a0c2c17b80ec825702bc05683e1131d03c605780ad07c203c44ae8cf7079e2562078c0b3015e02b41f080f11336003c4d3855704a103c61e6898e81db0d044428214815f01744c08cd3066e2632056c05d083e03b4056812b123e03c4059841f123e0c2c17b834106c6266c059815b015e174c32f8653177a34020adc99b0b4e107c2d8856f1376155c49d412b81da02b44c380b305ee0c2c20f812b02b631740bc8363068105e620f812b02b6317402e80f1867e0754078415b8312064c0e1800f083e05e408088f08257017400785a7083e16c40d385730aee0754078833f0a5623c2078c0b301da02b44dc89a906d60db42e989c112ae197c3298b8a81db003c2d3841f0b62108447a892d123203b429581a70ae503b602e807d01d902b620f8415071a0e2c07880ad03ba04ac1078277034e2f4c348869d0c760a4c45688a90afe056c0c9841f0b620a24105822318d2224a149c1a10326107c20a85b1080624e40ab85cf121a0a24105822318d2245a13bc8d1080621a2107c93f080622ba0adccf9111504ae0c9841f082a16c449d88ab126e24f4467857f02ae066c696890b02560a24147815b19ae19142a9869e8257066c20f893702ae10541058223122a355c634812b1a8107760568193083e06240ee885f18e20174031828f081d07760568193031204040e1c1a7028d05e603e805c815b003c20f88fb015a20f2078c05d001e169c20f85b101e223c447d88bd17a61a7432781790aee0cfc4c64179851e34ca078c05d0b4e16c42958178816725f41bc80b281db107c21080ed125902ce4ca805d03b6070c078897d07da169c2d88421133615bc2ab83030165070e0e180f112fa0d9c02e832707da107c21089b7139226ec1f0838512320cf426f899a838725f41e5898e81e325f41b783ed138627044df845901e20f2c4de40f187da25f41b789c309e20dec4ab805d064e26d41f083d712be033c01880f10781069e1478b6682f315cc0ee856e82bb003c0ae40ed883e10840bc40ad80ba018c056860a81a311e4307405d80ba25741ec805d12ba25144ca80ed001e269c10b855b038501764a2899501ca034402e83cd19ca083c4d3405d928a03b44ca813501a225f401680e5001e263c1cd80cf177201742f7842b05de069a068c945005a26540768135001e0f2c4c78c730bde17c432f86770af2))))) (q (q (q (ReplayFast.packedGroup 6 0x16660198c22816302c45e84597978a12b229ac4990bf114a61208d1e88f311e46b68b1a816b231405a88b8860f0c1c02044c389a23652245c9e5026228ba240c48116d511e6238847915c9115656784df15a1103625384548373356c56c414d881a053202fc1b900be00a21c2c0c30709115622c84c30d622d62199c45d066511362268ad508b22b5a226c45508a62b621e3c4db1a6d0c4e29a8312804300841e3844c820f30e4083445f88d60cb2000c0c100010ece28a81e2872731ac52641e38766078a068c1fd01a10c762ae8c1e81a30e8418184c50b320e4c06884650a1a07fc0fc84bd002a0dd41b58d630a4a0f3422f844f063a122c306806300f6165c345827107fa02ac305837d14fa165458e85288b330e4c06880150b3a16642edc3d90291166600a80d108ca0e4c64984c50b3a122c0e884b70b3116762328c93098a073c25b807d0b3321ec53a448b83be0d241a283b50be10e4e24f80150a9e03440ff84c50bbe11ac1ec859d1526307c544415988960b92068c159091601f46b081ff02b2122c03e8b83029207e4068837501fe03e41b58015022a0e4c2ed8a8c82b3127c2ba40d1802a06fc0e881cf06d22eac2ba8349068a122c2448c8f098a131c0ac88ed01a22fba10bc2a3042d151e6298078863b151c18e44778b3211da08dc501023503f62d780fc899b0c0c62e44cb89961334307445f88be1a0e24b844e80c30cd40304597864e165a33fc0791a4a2caa245c3a10d0609a411d81f9098e13141bf837906ea0dac00a867f00f6076c0e783cf09161a1433d8a748cff0e84131837f06ea005433f868b152e27f44ee8a75151a03045a5468b958219ec5404683874207e426384c506fe0dac00a868300f6073c53a887b0d0b112c2b3468387420dfc1ba8a7513fa2a346bb80c113b919fe31a82270009025e0c5818f012d16562ca83b1104919ee1be83b1109500460088d0a81bf08d406f82328ceb029c020428988960a22337c133026a274a318c1bf03bd122e2458ac7153a281455f80331b19165e2258596852718c4421407994ea0a4c510407380f201cc01445938b46164a245caff1602156c2ae8b2086330c9c2278505092e072418c848a870b0e141674667864e165a332c44b0509198e0e88d108ca307241454635892e18ce0e481de8c630a8c436431d863a0fca07ac0f5057118be26784d110dd183618c84d7073d0e861bc85b086570e8c1d084d70655182646488c707fe219a288c5150a2112162388c1e881f0a0416480ac877f17541d243b385ae08c21a9c0290baa0efa0acc5a306a612143464001800205641d943fd881e18241fe88768c13103c46f88e08bb7176c28b439987320d0a302c8bf076220821fec3fd080621c22ffc02f006a273a2f8c5f1191d17f65ee8b57191d0e5e1a4839706890f765b083dc8beb2a4c5488557152d0e4e13783928be335145d445ef98d627722d8c1fd03b20dd40eb81ff039a16c22dcc1d70b71070e0e183af1149178626886a08bb714a442d8513152d175605b860c8ba707f454645c59ade194a1fbc59307ed170641c83b111e516e60ec83488b6327742d38a41152636cc5444097812e138a1c9cbd9005109de18d8397072609da2d6c0c1128103462dd80d0884b23ac46b84251105169e4fe80c115190d962d18352869b0d941a643538b5616bc1a940d1898a0c7458180d10009167e5a8804e8b3b110c5444595904e0ebc46645938b5616bc2d983528b1700bc0248d22841f083c493429991860a6446545898a7e210c14c88ea8a7f0a4414f890e81270c9c5ef40918122024a224c0db02550e6e195839b0032058a1a7c34f06790d761ae84488a7b14f429f45438746150c05c832a892335ac24888428897063c22545878b0e161614e85848b0f210c15188828b0b0a7c459457b805e276a0f7c1ef089d15be1318c5904d106464f68131146d061e0c38191029515b60c28b688ad711fc1cd413789a204da2b3c327051514fe29f832a896f0c9c1434017802e10221aac0cd06a912ce25984b7015d15661da8da487eb040c1fa455389a22f0a06fc0df059d10ce21982368a8b08d45b08dc48a8714141cf4539849e0802294c52910ca0ebc49a452987560ec442e427f84fe0b1c04a452389be2a8a28cc4df151912c61d881c287cb16bc1f24467886a2eda219c0dd08cd01be0378a5e834b319c28080df01ba10cc11940e9834a03a2187c4b1061d145e47b883b0756210228ac0db1af5070e0e1881482b72f540ad45119a960f22221c0330885140e2d585a10add13fe28283a489eb0c9c24944b989ca0a12212c1a5097103ce01a80f285fb00cc17e4329888e0ca2115c587045506860d0842489c3005401440b3837e02ca269c02f133d12e62688be6811306d404441bd837a1652154c2a917bd12d61288a7c86bf0d7c1c0441b883606e414244af850a0a2c0de832689272db42e04491853a227a241c48311060a444464483852e0a74475447d91d211d6148829d110d119e06f8094845708ac16642cb84520b2a228c2b305a9113627183f687f724ac46585ff12250d4e1a980ac81fb16ac1fd40f781fa03dc01440b386d202ca225c18b012e1392224c0190659056e0ad8c2f089d110e01a89f488670b5c04a443184aa324a214c31f0051108e56081311451108623e854c883f) (ReplayFast.packedGroup 6 0xe8e34d8bbe8657075c1eb81db07aa12c2092c07904d2170208ac125022a0e8c1958d130a090a261f28288896309a4258400d801a0802258c2950aea1a721c4cdc307110b2e1658d34894b288453a823d14c50e9e1db8359074d11162ea8444824b049422540858056114c04242cb8cba176416541918b8a34620bdc9ef02f606421d2c34d0749126e0e88da889330f6450f44878a6615f428783e30d91070e25881c288db00d4693412b979a165c43a40ad815a0b24095415d836630b2076c0ed02ba0d1222ec07d170511461f2828683d707ac4cc4449806600bc4e5443789e609046c441c793b6316c4e7411f838e047a21ac435086e14d20c0c405171d02a60c080a8888b0d841d342c18b4a16bc16044338a2e0a7c42d439b87361782022c39b0089011e1cd8046878f0e6c1e341118736044220ec39b0dd510661cd86d6882f0e6c636417f873605fa208c39b0b95103e1cd86a087c70e6c34f41c5809211cc0e2405580aa30fa1dec01509f10e6e20c84171246106420b841d12620ed4243437f88ba345c3748655085e1aa21b8c2f116e234ca1b4c6e71a650d9e0eb8b2680ff073c668807e812328bc01a8aa2801b00340484365801a0d9213fc00d04fd0cd6006840e866700341cd430f801a10ca177c00d0ad50b6600684b285af003418740f1801a03c2161c00d07c509b600682ee801f0034007415d801a0572095c00d02550476006811c81db003407640af801a02ba056c00d015902560068094842f0344100417b8cde27ba02ec5770936017207bc17b198203da0eec00d0b4616ac2d782cf089100de0e881db07aa16c426a836b08c20f641ba837f0082131406881f90d0a00dc0dbc5210be500de0a48461094200dc427841f14f906c62ab8a32834f00fc683416d8afe055c0cf864d0c8e180c32186b3049205b45ed8411172e033c0ee419b8bf23704540419588e6160a079c07100ee0582030c33f00c1021604284a5185900360798371001903ce0ca85b7075203cc1d18367001904be10b8889114d03ce04d800c81cf01c403b8028801b03cc4cb80e703ae00344a040e7833625ba006c98312f203cc6598973132e018c097836908e6012401782e703660b640fa81fd133a259c6b280831a32343c16d85990cba153c093800d01ce0ae412c895a833703cc659897913060da40198991030f340c431412f81e618c41b440f392e6076c079812f034e25ac4bc8963129a12341b489410336030405f81d912de09b40c3823f195d061e16c859711a503ce0ed812f04b225bc12f89a3034e25ac4bc8963129a0da44a0819b077a03cc0c3897e834f0b5c16c82531875061e4b785a905b216cc19a81870ae6107a0cdc1f500660da44a08967194a07642ee896f0af20b2c4c8412f83b607644bc836912b625044b78049025e07f40f4899c81e716b44c4409b8606213a043c0490c02155c31181b0808b1164279802d06662d646c4858d0ca619742fb80f301a6066c314852902aa069c27980cd036e00d417386cd01360b0c253860f008a11142368d2c808b011404385bc813714dc31f863d0d961a8c26d8562801b026c032800c888b173c368856286670ccc68b43f988b214745d88b8a83cf030401585d90bca019c0038b5e82cf03ac1264165849a092c1478c2a817b0acc2ba40478106116c0e082e702ce059401586c309a6194c05e8b4903ce134427386bd02fe032c0238b64859700bc645408d92c60232140c5af0501057e0af82ca873f14142a1411b88c2046a144cb6d0511056e1fc815a8647167c67443218ab616420bdc2a702f506161488846828f0adc2ba4145893a1a0a012c1a9004900ee29384990ae900de1c1803b028e00dc54681f514ae0c8c55a403789ae0e8c0a3803b006e0e7c190847f0c1a0e0c2228455056617040c2818f028a0fac30480eb1442289c0fa82d505761b1c50d4445874200ea1f5c89d0762204a191c6c7057611420a3c60d09ae0e7c18583210746061401b818f028a00ec1478c5d028e2f04493889d07d61a04327860a828f21444c2891e807700dc26b839f08fe12240ef403789ae0e8c05b818f030a0e7c191860d088a00dc01d802900fe075c5a340378d5a00dc26b839f08fe16c42ba80370d5a10d421f84d7073e0e8c2d8860d0912063c2228567030a14ac1ec814703fa1aae23e8a74806f135c1d180b7031e06141cf83230c1a075c3558037028e111427c46ab8c1a135c1cf83230746061405b81d7088a1aaa356c4d7074602dc0c78185073e0c84191860d03ae1ab424481fd087e10d4222856709d23174540867b16211ab622286ab006e111427446ab870200ec274807e8d4f2e3c6e184ba8c23129c044442988ae10a22ebc6ab109d084e109800c88570304697420d95ba083457b411f823e0a120e2c6530cba195431585d90389000e00181b083d3116c16d40038d4e1ab45a485d703d2000c0354373885e10ac1b945838c22331a10dc5830436309a358c44f0392024a06cc0d902091abe54184df14f91a7603c88428d2f137c54143f384a60a1a140c5a30502078a1b2c36507e5112e0c2818f028d0a2e22583e505151a4e2558bdc8d1707f4595454b8a960a1a214ccb9000e134a149c293053e0a7443b40219a920084214460b92960b8a2fccdbf0aba156c56b45f186962f8a2cec4a703d1)) (q (ReplayFast.packedGroup 6 0x4c409c84f1019e0f841e0867d0cf217643308067075a0c4209eca8d15162a4419589dd13fa0f2c1eb8a8f1442033c00c8131152e079c33e813c808f020c22d80470b31083e09a81e883e704c451041ef84c60a541c641a1835202ac29d82e081ef06ec0f7828f07ca0a7c2e081a10446047c07b41a183de0f940dd81f3035a0ec442688590b020b8432686470d321acc0d0882283e7215448888dd09a207cc3228b6f09ee06fc6688531082e24a20f9cd9d10a9068619081a083df0fac15183e481ef005407b41bb841e0a645fa827a82b7005462e8d2109c6056a056c0db015906de0fe8a628357208c42c817110a5062615b83d70292076c17d41098212042c2e3417b806634220b9cd110a72048a028c0510c1104ee156865082571244243411d97161b0c4e6411b9b0622d2061cbad15b102be1eb8a9c814f07cc0f7823680bb1854621403787f6249a014c0ab0951008e13e83cd14fd008623188a0803300640ec857303b60ea4246894b07b2016c095401983b6005401b8029004601742308431003207442b981d901e2097c0fd8307097201742308023006e07642b981d101e207ec0148525028a008424b80d10a9a2f8c2dd82d6804301742308023006e00a4053825f0ae601740ec846103a234440b98431003212340fd80210316063408d8bd7061602ba01bc05d08c200dc01180a704be00a4061818b031a2f5c0ec8a8113b6287c0988573038629f2061c48d0a1a15cc02e81d908c2074401b8d111502276c01180a704be287c09880c3005210c400c81fb00430c1c271802102360c7c1f7838a823709e41a140c38e621d5408d8738814f10c429781f505aa344c0c583ec806f07644ed8a81006e01742b9850d014e21ac45b8d330c8e1acc16288b0814f008c0ec805d08c210c40e885730a1a1234053855f0da2193c16e40a78a620a1c1894029804601741d1825f08c207646d781d1086234c425b85731296107c02e85730a1a12340c4889f0ade221a011c66b0046030c00c805d0ae6076423081d101e214940148145083e029c27a40298ae6008c1ea846103b20174061866b03a203c40ed8d31023a08941a18019151a2a44061857313ba04d405380290636070a08ec67b151903c66498ca90a0900de098849880470f540ed803708c201740118c9304ae1404061801900820e042dd80f11a6212846aa811d06be0a6c23f8229077d03c601b8461092e04ea011c0f106060f6c01140f1806e01740ec85bb07b2008c13083810032017465480f103b60e641af402380ba076413083a2803300640ed81ab00ba008c23081d11a6205ec2b981d9036e317420f84b708622a420dbc17b0ae6006402e8c39083d06ae1ea834282f707645408019004601742b9817b099a0c0c2308d3107a20d920bdc57303b60064011805d08c20d0c6988c5d079a0d9200cc05d08c211fc08984a1006e0064097c0a50885046e29b83688033017400c8325047e0c2c2b981d90a1a12340578a8114fa216c0e1894b08060b8c29a864d0a6e19c44838391109102be097856b1096133c336839080bb0f64295849f03b6046c0c48573015e11f42b4856505ae111c00a805d0752125424f8461047e0e7c42740af802a06da02ec52b00ba046c0ed803703b20f640bd8377015e08020c4c1d9031102be00a849f03b2118416a83b7030202ba02ec4950aca15a40ec81bb05b2017208dc49f0ae60fac2be80150b0614ac2bc840503a2127c0ec81ab023610ea202c573091a3374268886c835706ac2b98461091a10122bcc49f0ae6204a202c405015e15e221dc3d90875160e2be83a90ae616244a5848d0ae6160c40645898afa0ea42b9850d091a06ac2c48879096621ca2c4c1ab0b07134466f457d893e15cc44e45798c5e337a0c4c9db03122a022bbc25f054115ce0ed81d90bb515be29b853484af095c64945359922157a290c5211895141625b887a89cf133c273446d88da288a27fcac113c228a45638ac3010e2912231c0b1112110862398c1e8227118c1988d9881c7044c07143e98a0a0d3427f43e598aa215a1cec00f073a0cb207ec0fd07ca10821c3c3870c06190c29a83e8895312a4601453b8c9a143c2f68c308a1714ec28541f3888e08bc0f9456b90960ebc097456782aa160420e42338ade08ca2b1c47f0cd1058e0b1800e871b15d4421423f83b2198a110c221049508f61c6823f047905c65e881710dc910fe27b8c21040d0d7621f835c8ab707d413444d7987a2f7a221c359076a0e0221ec4390ab510d603e84d6850710f421a410f821e0a0a018c44300610a0e15586b083c708ec33f40ad83c60a0c056423f847e090c50e423d946629cc11e838c8ab7111c28084148a871abc5424535813217c4372453388e230a204ec09d09822e62294c2431461061e22b81868a430ec42c4451d81560bce66d83f1091a0bcc348450f815606a46ce85970c8a1234179cb6f05e6077a254c4d10bce17b45b786bd05e2139c0df84a889f3080410b866889af127c1a444d58566181a09ec4f107c20f0204ac13d02820252224c44913be00ac4ff413b8c42080202ac13b00a90d9e59381db06ce110c17d8030888b005422283b6806327fc0188a228927150424940af8a421414057448798ba2a021f1c3e30d210906243860e808b090402242eb85d60212259c9430589) (q (ReplayFast.packedGroup 6 0x844055815502a210fa043c4a7010600ac035821f0ba22d24307821b0b3902165058a0f13ea272c04389f680e3045c26b4067831a0e72029c1b714e100de0d9808480670a740b3401383aa0e9a002c02500ce07e40ff80d1098a131c0098309016600cc00283c51a2600dc090403381a2004c0ff8025006604f4059806703f21224617836b012d00ce01280d1002602cc26384c503fa07fc0fc8067074200640e880531a2201c4220847b08fe1004119832703a603840c5818f059e0e9c42787a1006501c6068800509f2344c01b82bc80cf00940fe83a100ce0064134805301b6131406881f9199a06bc038856308fe0ccc11582d680e307f41d08067003209a402980db01a2004c05980710626131c19c83a505821a6a038c0d103a2006400983a1109e0edc0578a7d13c22b1c52282cb0169019e0688013016601c406883b700cd02ce081822280e30e84068801303be131c26281fd03f201c40c780b701720c4c18f830702be072c1348261053614ac2dd80b280e303441d0801303be2f7426381fd06720e94292857100a6333462e8227024901660cf81ad0675014e1d081fd04c6009201bc18b17b2095a012c05300b2034401b83a103fa2cac24684bd11aa009441c405983fa016401b8053074207ba02cc3a100a600dc345405380e2034402981bb00b101c600c83a11b86014c06881fd00260d4c6478071069a15b4355407187422a342e0820d14e9014e01b83a1011e119406884c5064a106c1758bdd031e014c06883a10255014e06883a1003207f46e183a5069a213c5464037806e014c068847d00b30e840fe8a7480a700dc02982350462034421c84410742004c5c181fd03f20e12029c3a1006e014c00d81cb194e16d422081f903fa037c2d0818105860de41d9405386f203441d0801306a6145201bc0d100a60e8426284c705b200dc0e882151a222f7c0c58183031e0bbc02c8407074a0d34033c84f0ba5016626383a1097a121c62e834f0b0e0a4c4a58552806f07f402983a10aea01640e48005045e0a5401b40598742004c0ef405380260e8400c85010c660012009c3a100a6006400980591b8601c403b81130752213c18d80f90226213c1d4805300320e8402c8dc300ce004a089c37503fa014c00c84bd02262c42033c44b191101661d08013098e131402c81cf012501661d0805903762a0202cc1cf03fa014c00c84bd00cd00ce0dd8a7c8027014c00c81fd00c612f402c8013022a00cc092c3a1083e2a0208ac1fd0742004c0e78d1118ba2a42009c0530742004c00c860680b3004c0e78053003213141d08c3f00b204541c4817c822b004c26384c500aa0c7c02983a10b760f4c18881148027073c0298019098e13141d08013187e016407885bb024903c61c482c48027014c00981f903fa131c0e780f100320e845c7813b123a14342628063097a00cc1b4413b898e131414c8b87059a0b3c0028235031604ea078c3a101e229d2092c055007230fc257805910f6056c5404115883e121a029c1fd0742014c1b58375098e07fc0fc807100ee2a3408a884e80a70dac1ba81fd07422a34427812500a630fa1b4c94b074212f419284a50b8210945e185530b36253c46c436590b60a8c0e1403787ca00da1a7c3a90bad0cf619e829d069d0d7e0168a8886a700640ef434383120d12106c20d03090cee0d4882680e717fc2364015802a01ca053c015014d03c600a80f081cf005407340fd802a03f219cc01507d10cc600a843c851300541444115802a04520c0c01503010cae00a845081e700540794145802a05120b0c01502c10a2e00a828a864f00541b24097802a025a0acc01502b10c6600a8318864b005425b4321802a199218fc0150ccd0c7600a83be863700541a94313802a1752188c01507ed0c2600a8592860f00541fa4277802a09da179c0150671024e00a809285d7005420a42d9802a0c9a0e9c01503a505f600a817c800b005400242d7802a17ca162c0150bbd0a6600a85c8852300542c74179802a05e213dc01509d109e600a84e484af00542714241802a113a11bc131139508a612d8ca884470c2433a40e1802a038428485d507d1061e01a8186844324a42598922841b0ec4148890283cf10643694113839e019e549832b152a2a2452083a108e629d42ae828c80672a4c4ee832b1442019c0198a7480cf0e8454a4033951200d40c3806680172e2c329845705ce06d4206848f0225001e4ee812702922e2c32a85c30cb21a1c32e85e50ca619dc019845316ea0b6c06080bf000e0024024800b15b62b7c1b9855d063a10b42378c050da6079c0728ae11a860f4c1e1820c83cf102c1e3869117a5002e0a4812700662e2c32e85d9195629d422982db008600240058b750caa170c31c86530c520b9c0728a9115160dcc2ae831d0912072c265842d08de09ac1528d9d0da61924322862d082e0f1c11040b5897a02d40cf88db17862fa446e40b58742208c45c80b505e6232209ec3a103bd044e26d8112827306cc1754113897e0902010c02110cd019e0e78a40805b0f541b7802d15220cac4ee806715260dec1eb813d0b4e288408981310312204a033c3d7091a019a016c02d07aa0f5c033ca9715262a4419589dd144212c404381cd148100b6548832b13ba0cc419d8a8b151a012c1eb83d50796288454b8a8f005a) (ReplayFast.packedGroup 6 0x122c09881b0828729cc5198baf154d030e52d8a5f14362eb4527404595aa0114551405395a2014c0618a30822327d450789f914162eb4504410580fe249c289822081eb173425640d9840a044206bc0d903b2041415080d70b56140c07a405f80be12046b8413f83e6277209ec67b025101a6268806881e728e451a8cc713a102362ba813d07a62d5c36a405d8b76136419a82d480af017444e40558b0e0ec40d0400d83b604fc0a18055004a2e3c02b85750c2e0234006813f028609ea046c57701e60b52006c08d001905ae0d08270825306844254125824a0c72085cb6f05e1031e05584d10252031c2f385e916de18ec20b84110d660824085816a825302ac26880650252189c32086df073608240b5c6d908ed04a6301817f02522e920a9c1e116fe024204dc3a906920d1c2668317013504ee05585971b3a1574229848f18920dc45e780490275046626880ab0d76086444d8b7d097e00ac3488b6f05e2081c0248b911a5601aa050c4d5006902766ce864b0d72193433885ed03520ebc08c8d8707221b8c04e84e68123024405088dc821f117447f810e825f02f401a40a18122239c4188d9d0c8e1acc32686430c0622ec471824901ca05f2048c0a10bf62f34097810701222e6a097c3a91052062421a40a18bf620d42fd88330142041c1518403178102862fd8833014200d46b188288143144c14f8cd9105d024641480a107fe024441640f78c0e00d2050c3ab076220aa000c01509360ea44278383004a00d4093819303f60e041a581ab041a0ec40004015802a064c0fd80250752049c427838307020d2c07b8001076206aa000c9db000227ea00ac3a9032602840128149025e0052050c14901ca049c219859500b2276c16f864d0c0605ac0b78153018200ac05041a387ae31e20c9c303032502c643588b7016222520c9c01903b20f5c0ed8149035a06dc0c982f7004200d41f581a280430454105802100f106de1eb8115041601e40ed8149038e06dc01a41ad835a0f5c0ed81d9029201e408a8a810416016c0ce802185a600820d6c3d703b607640a48079022a082c0d681b785a6016c01041ad83b607641eb8035038e052403f84911502287c098889f0a262a1a04bc0971b4d068e1b780ae833f111418e419d893e00d44a582e1053a041c0bb889c8323076c00c80791706049c012815f01b60744668807103ba06f402189dd029a0b6c1af41019b2e00d207cc101006902be05784b4802b03e41de80151b250636288811483030b4c01a417d8afe35cc2c883b90a1a104a048c3b50121011612d8259049e2b5c517804514dd05c6007832c819f033c10f4167856200d20b1c52b0069057e1318b2b0069056e183803482af09842528034827b1a9c1624133897611a4120411584ca08f401a407980f204361348034821309641f941079032202c40f8005103605c46da8bcd069602641d48be307d501761f58bcc806b017401a8bcc81df0fc466d86950d220f1c3658560810f2e3c00c87a080bb017401a8841010e220c07782a3052e235c059c4d103520b8426185970c8a114c0ca8266810f23cc02e828f006a235c26888410352021c0df84f716de1914170408780fa077c246859680bb235c083884107ce192c35c86450c762dbc32685ed035200d43ce879f09a202ac3478c49095a13dc601802b0106129c22984730092021c0598411021a042402e40b389ee0124041802b0165041e42083e70c961ae401a8c6f11ad03be42081a301de17ac32582e081df210401a868f11ad032e01189da819306742b34035806a20e406883a91082211441f83870c0902462ac867305060a4201ac3b111fa17041d4860502ae00d40028be30132304a01ac8fd069605c44804027954a0644525401793ae28f452e819114a5002601180d100120454181800907520d0418580d10336008c09e8017004e137c5184027802e113401384df15b1009e01a83010cb21a1c3528d0d0a3613b4277845509ba0bfc099840f019607942044017889a2b3c5518a2f15ae024417f8d890266005c06484eb01dd0026181819b01a211340118027159e2a8c5178ad71586056c5ac82ff1b120cdc3298009019210bc2758ab10cbe0c54077c3df0791009e18180270046094419b823b047a041c28840278606066c068844d0046057c19b8a9d14522b145608ac7006a147c6c484db0266163427680ef004e0f8c5e9415f8606066c2ba884304ca0ca428a8511187208e208ac11509be056e517824315ad05565688acf09be2b02011c0630172055450f803515020344542845b0602194c32a865f0b86073c0ed8a3f150611cc26f8b9514fa17e419b802314f1055603180b902aa116c540815b066e0cfc53c8a8308e20be414686530bf2197c1e98a7f04fa073c51f415b81a2076c2a1415581a22a1206ec2e5037a037467686da82a3145c14e81c282970d6c120413d8a462a92034c2f109ee01a203fc07f125104ee322863b0c9a17b43478c03010e2fa2095c2a71a2101fe2fd885880af0abc6d481170a82052c60c8057007201fa05fcb8b0cae186432e85e50ca62d2422c817b18fa31fc61280bf1aad04960b184e0824309e414241158a522b62089c27117da0ff2070c47313a9037e11d8d58817329dc05bc36f14fa276c05b81db0d2d02de1bc8a84816b127c1a140b38112)))) (q (q (ReplayFast.packedGroup 6 0x323c1eb8344801731e402d8115041602c2001c1d70006002c11d80408007003c013802f0a9e07ec005823b01ca252c001828f039a00cc2248017010a0914126820b0a1a140c11d82d506a2053c0c58057079e369c0284033834e00fa017c003001608ec00782b904d6073401381fb051e0b540fa82bb00660f64017403380fe144c16e88cb113e19343018169124900be56b89e915b229345078a5f198e129c59f8b90804f009c2a78003001e002c147807f039a182c32486450c5a00bc4e78a31145e2864126824508a6065413a83c6805f08ec1ab8177020e03ac41140278016003c001823b051e05d403f860b02ee1924464889d124e18b42898032801f009c01b83d71b22002c11d81cd06be2774017800e808300b41af89dd1b2200bc0224027806e01040134045839a003a020c02d006f049c001800b04760a3c15b805905aa01fc08282bb01220464411885710a605b4699401b810a091a001c1d70005005e08d8ace801f2a4c00d835e8007000c18183770b71000e001800f039a0f640224003801e0394005828f0006082c122862d0c920b72001c00f001608ec00182d5057607d40e6803f0b7211241ec8363079e005c13582b90a9e354c281850b026611ac01b8c1f00ba282a01bc9df15462a9452189ff153e299454d82ed09f6035401b40178892364400b80410602194c5a48b85157a16fc501404193be2a845518a43056a065201fc03f07b6035a001c00b04760b5400781410556000c06d8b3316c20b1c1408441012a2e341eb8345072e05c2001c00b0476049c16a82bb001e07d40e680410b7236441ec836308d203fc037806708d60bcc0b0804300e6000c550407380ba0b6c070406f939627dc63589fe80cf019c5688aa10b7e296a033c00300ba0a340c485570725017656a85bf14b9000e4ef8aa3154a290c5538a5315d20ad4024800280830f5c007c00f0606009e6c881cd001601cc11d8a931512006e4ee8a41038a0c02007c1fb001e0c0c02083450b72002c11d81f505aa020401382c70592006c11682ad04ee08a4233805c804f0204005823b05aa0aec00781f5060601041a285b9039a009c2a78363079a0ed404b80671412272c4fb89ff028631aa033c0731b2201bc060806706020a342108653085a34e451e406f813a01bc033804308be0a32013c23b05aa0aec1d482b908ce09ac09183cd06c623b400b8043004e044c504402780de030403385bf004e279a037cd9100de0272040c00b04760b540fa800f0a1a0c0c2dc81cd051e2ca40cb8be108ce0f34040820b034a091c0cc80858c5a2302040c127013a2e2402083451b220b4407185ab04ee2e34196804306c601bc4e589ff03d22832037c07300ce0b9c18082db0ca6273c4eb89eb16c9019e4ef8aa51446290c54d8a9f14ca2bd427d81388037140415c8c670a8a09b400d8394801f0734042830308d2002c11d81f505aa0aec03780c3035e003c15683dc801f0d14163800f05920aec042807304760ae42dd826b04fe08bc19a80ed072e02ec12080670102128c1ef80171722187c30d85e30cb61a2430980a3099203cc55080eb056a1022061c085057601bc11d8b2907b901be60081b90b7e01ba042c085141103062458ace813b2c9c4f28a2f149229745058acb0366012404182ed019d026e28c8a9280a728344f38a4b158a10ac552400b83ae00d4005825d04b22a4c1af89dd0bea2a5c017837e808b00b4549835f148217d422484208017073400581fb00a607ec0224053827e2902005c1670016011410081e10139002e01a8b270016059c04882a7056607344a5828f049e096c0fa82d3089a044404d8053148e2b3c56889e3145a296c5368ad3019a020c25384f30272057455c82e715420d840774053889a122c060816f0262030c0298a19143a28cc0da84a70fae11cc65040c193ce273c4f489d713aa276406684f3165a080c06c861c8137044404881070192062404d80c109fd032608380ab10d602c444788b7112a0dc4268827504e6032204dc1110312026c5238acf15a228b45368ad3019a034c2798aa102720d8455c409b875202444338be9020e252c3a088670e7e04ea005c167006a0acc005815506ee026a0aac94b051e2fec0488107015602641d48d9a813b0244147809c827f17bc1af409b813604fa0a1c23713e9002e005828f02ce085c0f08045013a024209fc42313c103be0aa848b026228c426f8a28813b31240834045827e2a42005c167006a0acc0e6824f04b607d40fd809b09fe0ed4005809d008a273c4f489d9060610dc4ef4045806a2c9c12d824f02fa0cbc02280ef0262046e5238421154103be519837f14450276083886b116e0274453400b806a096c1598b27049e044404d84ff0312002c083803504b6093c048828f0286291c5678ad1023628b45368ad314b606cc02480cd0aa2020c0778751043d050e01a825b089a093c18180450aae050a0bec1a90355026e04d8454801705f4197825b0312096c127828f008a05bc02980c3145a2b4c0058aa0822304444e541ab889a291c5678ad108f22abc5368ad314b606cc17484f3094e30a20d4c44d091604c402980c3143a28cc51281b5094e13cc174853282fb05f40c4c9e513c6155c4f4417d889a05bc5238acf15a228b45578a6d15a6296c17484f3019a129c041815c82df) (ReplayFast.packedGroup 6 0x45464281bb14fe287c6408a86801f052403b8063024e02dc0dd826b00aa017c1dd82a501ce16bc31b819f002618ac4278a45009e2aaa005c1bb143e29841aa80b880070e840ec8002800f002c0ed800680170054007800b003e001c00c802302be036c06f8015001e001c00f849f01a2002c00c802314ea2cc40af80db093a125c1008011011d008e00380190016007c03c4015802a07dc00f8007001600640af8023007200f40228007093a127c06880a5009a0db407e4015803e001c24f800b001e006400a80d114ea057c0118045028a024401c820103e2026c01b815b04f209bc1b280288047007c003849f0016003c53a809109a2212c2468cdd06f900560e88006801f007c005800700462e0c0a481270326034400c814d02be036c24e81d1008e003c03888ff0125003e00f815f000e127c0f1854700a2141c16781ed02a609ec3138199011a303429f400b800e006401680e5000e007c0c980d103ea07ec00781d1002a00fc003849f1af2002c2c2403f889205340658a8514ee2a1c4fd8a51023a28fc17381b50b7e02fc041865d0092084a00ac0d1000e007c0fd800f005a127c00a809103ea064c0a681d1024e011c2b6849d093e03fc01f811701260a2c1ad83bd0086018402980af1582083c4f0403f8a1e0142007c0d1000e064c00f849f005a07d40fd80230122074424e894b007e0174007811f064a0cac1ad815a80bb11240a680cb150a29dc54389fb14a22984023811d147e0b9c279842b07f20bf42df817b094e0afc32980490112031a023c0cb14ee162c51f402d800e006401c8007003e127c0c9848d01a207d40fd802d18f22cc411f818c8073001c00c8023003e001c24f8193091a0344033808503a200b4007803581360632016c0cb143e2a1453b8a51008e27ea011c101003f07640034009807200cc2ba4007800e0344001809f005a03440018023000e00d40e7807b00ea02442ba808700c6002400f815705f60172032ca9114422a4c1af818714810176280805d05ca02640c58183031e0b3c032405d80ba0864039402d800e0344001809f0059009e5418a8508a6009a016c0d10012000c0ef8091000e007c2a7805b020e27745498a95005a137c1a28c8f04d602ca01ac0d1000603dc003401f800e007c06880030aea002403e80b506a6323c5d3833119d6149c087401f81a2000c63c400b92962fc2003c0d1003e001c0048003001600d403180231af2024405680a7168102b66bc894b040207845bf86270bda2cd4053c3b10b0900d65fd800b81a2007c003894b0012000c1d4800b00c6008c6bc809101562cd426885e716de081c0f083770401002e1d480d1003e001c4a5800303be02440df800b1af202ac17886270d32109c2c2400b81a2002a00fc01f0069005e11d80168043008401a400d8476003200ac23b0029000611d8000804b08ec01240a38476067204ec23b0321026e0958034813308ec06e4097821200d204ac1730069023e11d80a6811b08ec2904071847601c2042c55b0069020611d82a080e708ec241401184760042037c23b0921019e641803480cb08ec187405f855200d202ec23b06790156112803480a308ec625404d82f200d2022c2270069010612a8034807f094c01a403b81f600d201cc259006900de08180348067097c01a401f8012007c04d8a94803f007c0e78003000e002401183a9012200cc1d48128806704ac014c16b1521007e001801f03ee0244004802d06920ea454989dd06be27f42878428803f002c0038009042e007c1a483a90132000c0ef81bf012200a4017c9dd026a2a42014c94b020e02ac062810b0bcd007e00480030439001e00f80090006049c6c8807d069202441d48007013227741af802916e9001e03e8a9306be2a5400389fc803f000c0d1400b800629d4004c003003e15d41ec80030016008c004801f012201ec03e81cf0aea07d40fd806306ce0bec017830d092634440ac850100660d041ae807d0aea153c011803b058a0c6423581511586307c54e40338aea0cdc1ad80f0805f0cf410c8482803f00240058003004601f4048801780aa35da004c1f503f6002c0018023002e002401c81cf04a6097c05e809107ae11a409e812106420d6c192400980060bd400580030012095400b81f503f6008c0e7807b012204f40908321050e13f42a4852d0295005e03e800b801607d40018017068a077c5d58489191e023400f8003002e02441a483a900b6143c083401f8006002c0fa801703be0d146478489175602340a4401780060bec005c1f503f6002c11d800306060d241d48091005e007c1ec81df037e01640cd8017053a066c2248d9113b62a0c5428a51150227ec53b8a870106129c09682e7023a01342698c1f0b1a13443298065015611bc044841c803f077c0df805b020e005c055801f0b0e1474178855d01e9007e0cd850d13b62a0c5428a51150227ec53b8555094e16fc00f84db083100be001800b03f607d418181df068a323c2dd823b029215b45c182d5022e0e3c150822d015a03fc02f402793b62a0c5408a7903d629fa00bc107015604dc459400b806a000c17a80350016000c12a81df002e0d241a28bab09561224346401787aa002a007c13d0121002e001819b006a0b4c0fd81f50016094c1828103001e047c047863505120f5c36a400f83be)) (q (ReplayFast.packedGroup 5 0x5fa006c00b0006001c0008091001a0024003800b0122000400180110026003c0c9805b0066066a007c001035e001c00180910012004c0058011030207ec4a5800500b600cc0a6819b091a074400a85af012e06ec00b4009801602440008003000e0024006ca75005e0042004c00b0002252c00280910006001c0fd81f5001e002423a801113b627ec528805b0056020c006848d032600640a68a770382165a006c54f03be15d464783db001900260fd800b0002252c0488003000e06040d7801100b600cc0048407091a064c00ac005007600dc2cb83a9109e0e041ac8124801f07ec0058001129600140488003001e0054246819300320744051814d002f276c53b89fb147e10ac2cb40158016000c00380010122003c008805b01ca153c4a5800503be15d400d820b0d260f4c14e80268023204c1f5850e801f150400580010006001c050801903a2025c02d8020801b11d453b8a83090a29e2005c00d0016001c0ed809100060052006c00b039e076c001809f0021002e0e780070002076c03180050122000c0fd81f50016003403f801309a2066c2868041001e107c54280b913f629445418a810b7e155420c400f800e001413580950a9631745578a4708aa2b040458322801b002c0ed80a0801700040fd80030122018c0058017000a2a140ed8a830172137c4fd845703ea29440d0817a8017000400381db0122000c03f85750a1a018c4a580570442086441180e910a50006006800701221344007800b004a049c001819701ca000403f89dd152a0d7c2608b7505b6162c27b8043009629043128a8b03a217f4647862d091214f42ba806d0a1a0592000c00d001e065c072800300b22e0c04380910016001c040820b0036051c246800080371434125862d0c920b82006c00d03b6073c0018011000e002c001800f0122073c6d481db0aea0034054850d00fe021c0938059003a020415d820b044204640c2801a801b003c00580070019003e003800f03b6000c0488015003e001c04884d1001e076c031800b004a000c0fd81f50026066c286829f150a2a0c54080b914a21abc2aa836f150a129c01889fb03ce16fa00fc00f000e02440ed8003003d003e011800700321a6c0c980030016003c01481e301fe0272014c00700460164048848d0016000c000c0010b2d008e00380910006003c00fc01307b2066a005c0f9001500565498a7515221574009c3e50342215a005c00f039e000c005810d003200460328a74801f000c0a4400b8006002c0b1814903b604ba005c007000607ec0fe81810292076c0e7800f00822e8403181270015003e0938007089a066c0078031006a) (q (ReplayFast.packedGroup 1 0x240008007001a01bc00589db000a2a144a5809114ee0b9c22d857b0d86194c32e85d915020b8c326864516de01a4024806b197204b40558c490c22) (ReplayFast.packedGroup 0 0x2000c003800500120034037800b03260dbc2a1400b8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19281 : (runProg 6 (evenMask 217) (s19281,get4 s19281 0) p19281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h30 h32 h36 h56 h82 h84 h86 h88 h102 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s19281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4716 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z6908 u18 18) u82 82),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,Z2252,Z3454⟩,⟨⟨Z194,Z4973,Z194,Z194⟩,⟨Z1371,(R (R (R Z7233 u18 18) u82 82) u108 108),Z1371,Z1371⟩,(R u113 Z2632 113),Z3724⟩,⟨⟨(R u106 Z501 106),(R (R Z5583 u112 112) u126 126),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1737 u38 38) u42 42),Z7670,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2947 113),(R Z3976 u72 72)⟩,⟨⟨(R u79 Z742 79),(R (R Z6200 u18 18) u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u102 Z1973 102),(R u63 Z3128 63),(R Z4316 u87 87)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4754 u72 72) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1261,(R (R (R Z7042 u18 18) u30 30) u82 82),Z1261,Z1261⟩,(R u127 (R u79 Z2447 79) 127),Z3525⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5020 u36 36) u126 126),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1410,(R (R (R Z7252 u18 18) u82 82) u108 108),Z1410,Z1410⟩,(R Z2694 u120 120),Z3767⟩,⟨⟨(R u79 Z556 79),(R Z5777 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,Z7831,Z1808,Z1808⟩,(R u106 Z2994 106),(R (R Z4030 u72 72) u109 109)⟩,⟨⟨(R u15 Z762 15),(R (R Z6228 u18 18) u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2025,(R u127 Z3248 127),(R Z4408 u112 112)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4822 u72 72) u112 112),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1298,(R (R (R Z7177 u18 18) u30 30) u82 82),Z1298,Z1298⟩,(R u113 Z2531 113),Z3595⟩,⟨⟨Z366,(R Z5113 u78 78),Z366,Z366⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R (R Z7273 u18 18) u82 82) u108 108),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,(R u56 Z2764 56),Z3842⟩,⟨⟨Z603,(R (R Z5962 u18 18) u82 82),Z603,Z603⟩,(R Z1865 u108 108),(R u127 Z3051 127),(R Z4083 u36 36)⟩,⟨⟨Z935,Z6648,Z935,Z935⟩,(R Z2107 u42 42),Z3319,Z4482⟩⟩,⟨⟨⟨Z139,(R Z4892 u72 72),Z139,Z139⟩,⟨(R Z1335 u82 82),(R (R Z7215 u18 18) u82 82),(R Z1335 u82 82),(R Z1335 u82 82)⟩,(R u113 Z2569 113),Z3644⟩,⟨⟨(R u65 Z452 65),(R Z5497 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),(R Z7352 u30 30),(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64)⟩,(R (R u56 Z2880 56) u64 64),Z3879⟩,⟨⟨(R u79 Z658 79),Z6148,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u102 Z1951 102),(R Z3094 u64 64),(R Z4136 u78 78)⟩,⟨⟨Z1023,(R (R Z6757 u18 18) u82 82),Z1023,Z1023⟩,Z2191,Z3376,(R Z4634 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4732 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z6912 u18 18) u82 82) u108 108),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R (R Z2266 u36 36) u42 42),Z3462⟩,⟨⟨(R u1 Z211 1),Z4983,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1390,(R (R (R Z7238 u18 18) u30 30) u82 82),Z1390,Z1390⟩,(R u113 Z2636 113),Z3730⟩,⟨⟨(R u15 Z513 15),Z5630,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z7697 u30 30),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u113 Z2958 113),(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R u79 Z746 79),(R (R Z6206 u18 18) u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,Z1981,(R u127 Z3165 127),(R (R Z4356 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1267,(R (R Z7046 u18 18) u82 82),Z1267,Z1267⟩,(R Z2479 u64 64),Z3553⟩,⟨⟨Z300,(R Z5042 u109 109),Z300,Z300⟩,⟨Z1423,(R (R Z7257 u18 18) u82 82),Z1423,Z1423⟩,(R u49 Z2712 49),Z3794⟩,⟨⟨Z567,(R (R (R Z5785 u36 36) u112 112) u126 126),Z567,Z567⟩,Z1814,Z3006,(R Z4042 u72 72)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6268,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,Z2030,(R u127 Z3252 127),(R Z4430 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4834 u72 72) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1311 u30 30),(R (R Z7185 u18 18) u82 82),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u113 Z2535 113),Z3616⟩,⟨⟨Z406,(R (R (R Z5153 u36 36) u78 78) u112 112),Z406,Z406⟩,⟨Z1480,(R (R (R Z7278 u18 18) u82 82) u108 108),Z1480,Z1480⟩,Z2806,Z3858⟩,⟨⟨(R Z615 u108 108),Z6008,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1870 u108 108),(R u127 Z3062 127),Z4100⟩,⟨⟨(R u84 Z952 84),Z6712,(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2135 u109 109),Z3326,(R Z4500 u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4915 u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1340 u82 82),(R (R Z7220 u18 18) u82 82),(R Z1340 u82 82),(R Z1340 u82 82)⟩,(R Z2593 u82 82),Z3663⟩,⟨⟨Z465,(R Z5511 u36 36),Z465,Z465⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7445,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R u56 (R Z2885 u24 24) 56) u64 64),Z3885⟩,⟨⟨(R Z692 u30 30),(R (R Z6176 u18 18) u82 82),(R Z692 u30 30),(R Z692 u30 30)⟩,(R u102 Z1956 102),Z3108,(R (R Z4150 u36 36) u78 78)⟩,⟨⟨(R Z1048 u22 22),(R (R Z6763 u18 18) u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2204,Z3393,(R Z4676 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4738 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1239,Z6959,Z1239,Z1239⟩,(R Z2318 u46 46),Z3498⟩,⟨⟨(R u65 Z232 65),(R Z4992 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1395 32),(R (R (R (R Z7243 u18 18) u30 30) u82 82) u108 108),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u56 Z2658 56),Z3758⟩,⟨⟨(R u15 Z531 15),(R (R Z5668 u36 36) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1787 u36 36),(R (R Z7713 u30 30) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2969,(R Z4000 u72 72)⟩,⟨⟨(R u79 Z752 79),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2002,(R (R (R Z3200 u30 30) u46 46) u64 64),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4809 u72 72) u87 87) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1282,(R (R Z7051 u18 18) u82 82),Z1282,Z1282⟩,(R u49 Z2518 49),Z3574⟩,⟨⟨(R u15 Z317 15),(R Z5049 u109 109),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u84 Z1434 84),(R (R Z7262 u18 18) u82 82),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u113 Z2738 113),Z3813⟩,⟨⟨Z580,(R (R Z5828 u109 109) u112 112),Z580,Z580⟩,Z1847,Z3018,(R Z4050 u78 78)⟩,⟨⟨Z811,Z6540,Z811,Z811⟩,(R u56 Z2050 56),(R u127 Z3258 127),(R Z4450 u109 109)⟩⟩,⟨⟨⟨Z113,(R (R Z4862 u36 36) u72 72),Z113,Z113⟩,⟨Z1317,(R (R Z7190 u18 18) u82 82),Z1317,Z1317⟩,Z2541,Z3620⟩,⟨⟨(R u1 Z421 1),(R Z5181 u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1499,(R (R (R Z7285 u18 18) u82 82) u108 108),Z1499,Z1499⟩,(R u63 (R u56 Z2815 56) 63),Z3864⟩,⟨⟨(R u15 Z619 15),(R (R Z6036 u18 18) u82 82),(R u15 Z619 15),(R u15 Z619 15)⟩,(R Z1893 u38 38),Z3073,(R Z4107 u112 112)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z6738,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u106 Z2170 106),Z3351,(R (R Z4572 u36 36) u109 109)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4960 u87 87),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1350,(R (R Z7225 u18 18) u82 82),Z1350,Z1350⟩,(R u49 Z2597 49),Z3686⟩,⟨⟨(R Z483 u42 42),(R Z5545 u36 36),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2920 49),Z3918⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R (R Z6188 u18 18) u82 82),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,(R u102 Z1962 102),Z3119,(R (R Z4170 u78 78) u109 109)⟩,⟨⟨(R u86 Z1059 86),Z6882,(R u86 Z1059 86),(R u86 Z1059 86)⟩,Z2230,Z3413,(R Z4690 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4746 u72 72) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1248,(R (R Z7037 u18 18) u82 82),Z1248,Z1248⟩,(R u63 (R u15 Z2417 15) 63),Z3517⟩,⟨⟨Z247,(R Z5015 u36 36),Z247,Z247⟩,⟨(R u32 Z1401 32),(R (R Z7248 u18 18) u82 82),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2687,Z3762⟩,⟨⟨(R u79 Z545 79),(R Z5762 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1797,(R Z7731 u30 30),Z1797,Z1797⟩,(R Z2986 u42 42),(R Z4018 u72 72)⟩,⟨⟨Z758,(R (R Z6223 u18 18) u82 82),Z758,Z758⟩,Z2015,(R u63 Z3237 63),(R Z4402 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4816 u36 36) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1287,Z7134,Z1287,Z1287⟩,(R u113 Z2527 113),Z3587⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5092 u36 36) u78 78) u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1443 u96 96),(R (R (R Z7267 u18 18) u82 82) u108 108),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u113 Z2745 113),Z3829⟩,⟨⟨Z590,(R Z5855 u109 109),Z590,Z590⟩,Z1854,(R u63 Z3037 63),Z4070⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6604,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2083,(R u127 Z3263 127),Z4462⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4867 u36 36) u72 72) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1326,(R (R Z7196 u18 18) u82 82),Z1326,Z1326⟩,(R u49 Z2546 49),Z3637⟩,⟨⟨(R u65 Z437 65),(R (R Z5430 u87 87) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7292 u18 18) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2855 u87 87) u120 120),Z3874⟩,⟨⟨(R u15 Z630 15),Z6080,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u102 Z1901 102),Z3086,(R Z4118 u126 126)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R (R Z6751 u18 18) u82 82),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,(R u110 (R u106 Z2181 106) 110),Z3359,(R Z4584 u36 36)⟩⟩,⟨⟨⟨Z182,(R (R Z4965 u87 87) u126 126),Z182,Z182⟩,⟨(R Z1364 u31 31),(R (R Z7229 u18 18) u82 82),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u49 Z2610 49),Z3699⟩,⟨⟨(R u106 Z489 106),(R Z5572 u109 109),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z7638 u30 30) u108 108),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u49 Z2929 49),(R Z3955 u109 109)⟩,⟨⟨(R u15 Z734 15),(R (R Z6194 u18 18) u82 82),(R u15 Z734 15),(R u15 Z734 15)⟩,(R u110 (R u102 Z1967 102) 110),(R Z3123 u108 108),(R Z4182 u78 78)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z6904 u18 18) u82 82),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,(R Z2240 u108 108),Z3434,(R Z4702 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4718 u112 112) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,(R (R Z6909 u18 18) u82 82),Z1141,Z1141⟩,Z2261,Z3456⟩,⟨⟨(R u1 Z200 1),(R Z4975 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1382,(R (R Z7235 u18 18) u82 82),Z1382,Z1382⟩,(R u113 Z2633 113),Z3725⟩,⟨⟨(R u106 Z505 106),(R (R Z5613 u36 36) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z7672,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u113 Z2953 113),(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u79 Z743 79),(R (R Z6202 u18 18) u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,Z1977,(R u63 Z3137 63),(R (R Z4332 u36 36) u87 87)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4758 u36 36) u72 72) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1262,(R (R Z7043 u18 18) u82 82),Z1262,Z1262⟩,(R (R Z2475 u46 46) u64 64),Z3536⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5030,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u32 Z1413 32),(R (R Z7254 u18 18) u82 82),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2700,Z3773⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5779 u36 36) u109 109) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1810,(R Z7847 u108 108),Z1810,Z1810⟩,Z2995,(R (R Z4032 u72 72) u109 109)⟩,⟨⟨(R u15 Z763 15),(R (R Z6230 u18 18) u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2027,(R u127 Z3249 127),(R Z4418 u126 126)⟩⟩,⟨⟨⟨Z88,(R Z4824 u72 72),Z88,Z88⟩,⟨Z1304,(R (R Z7178 u18 18) u82 82),Z1304,Z1304⟩,(R u113 Z2532 113),Z3613⟩,⟨⟨(R Z374 u24 24),(R (R Z5117 u36 36) u78 78),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z7275 u18 18) u82 82),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,(R (R Z2778 u22 22) u38 38),Z3847⟩,⟨⟨Z605,(R (R Z5963 u18 18) u82 82),Z605,Z605⟩,(R Z1866 u108 108),(R u127 Z3056 127),(R Z4084 u36 36)⟩,⟨⟨Z937,Z6652,Z937,Z937⟩,(R Z2108 u42 42),Z3320,Z4490⟩⟩,⟨⟨⟨Z141,(R (R Z4899 u72 72) u112 112),Z141,Z141⟩,⟨(R Z1336 u82 82),(R (R (R Z7216 u18 18) u30 30) u82 82),(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u113 Z2570 113),Z3647⟩,⟨⟨Z455,(R (R (R Z5499 u87 87) u109 109) u112 112),Z455,Z455⟩,⟨(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R Z7365 u108 108),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64)⟩,(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3880⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R (R Z6170 u18 18) u82 82),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,(R u110 (R u102 Z1952 102) 110),(R Z3096 u64 64),(R Z4138 u78 78)⟩,⟨⟨Z1037,(R (R (R Z6759 u18 18) u82 82) u108 108),Z1037,Z1037⟩,Z2192,Z3378,(R Z4636 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4733 u72 72) u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1235,(R (R Z6914 u18 18) u82 82),Z1235,Z1235⟩,(R (R Z2268 u36 36) u42 42),Z3464⟩,⟨⟨(R u1 Z213 1),Z4985,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1392,(R (R (R Z7239 u18 18) u30 30) u82 82),Z1392,Z1392⟩,Z2645,Z3735⟩,⟨⟨(R u15 Z517 15),(R Z5639 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1765,(R Z7699 u30 30),Z1765,Z1765⟩,Z2961,(R Z3994 u72 72)⟩,⟨⟨(R u79 Z747 79),(R (R Z6207 u18 18) u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,Z1989,(R (R Z3175 u109 109) u126 126),(R Z4364 u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4805 u72 72) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1268,(R (R Z7047 u18 18) u82 82),Z1268,Z1268⟩,(R u49 Z2511 49),Z3557⟩,⟨⟨(R u15 Z308 15),(R Z5043 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u84 Z1428 84),(R (R Z7258 u18 18) u82 82),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u49 Z2717 49),Z3797⟩,⟨⟨Z569,(R (R Z5788 u36 36) u126 126),Z569,Z569⟩,Z1815,(R u106 Z3007 106),(R Z4044 u72 72)⟩,⟨⟨(R u15 Z767 15),Z6424,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u56 Z2038 56),(R u127 Z3253 127),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4836 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1313 u18 18) u30 30),(R (R Z7186 u18 18) u82 82),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,(R u113 Z2537 113),Z3617⟩,⟨⟨(R u1 Z408 1),(R (R Z5155 u36 36) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1494,(R (R Z7280 u18 18) u82 82),Z1494,Z1494⟩,(R u63 (R u56 Z2808 56) 63),Z3860⟩,⟨⟨(R Z616 u108 108),(R Z6012 u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1871,(R u127 Z3063 127),(R Z4102 u109 109)⟩,⟨⟨(R Z969 u87 87),(R (R Z6714 u18 18) u82 82),(R Z969 u87 87),(R Z969 u87 87)⟩,(R u110 (R u106 Z2167 106) 110),Z3327,Z4506⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4919 u78 78),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1341,(R (R Z7221 u18 18) u82 82),Z1341,Z1341⟩,Z2594,Z3668⟩,⟨⟨Z471,(R Z5517 u112 112),Z471,Z471⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7567 u30 30),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2912,Z3886⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z6182 u18 18) u82 82),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,(R u110 (R u102 Z1958 102) 110),Z3110,(R (R Z4152 u36 36) u78 78)⟩,⟨⟨Z1049,Z6812,Z1049,Z1049⟩,Z2214,Z3395,(R Z4680 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4741 u36 36) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1241,(R Z6983 u30 30),Z1241,Z1241⟩,(R Z2319 u46 46),Z3500⟩,⟨⟨(R u65 Z237 65),Z4996,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1397,(R (R (R Z7245 u18 18) u30 30) u82 82),Z1397,Z1397⟩,(R (R Z2671 u20 20) u36 36),Z3759⟩,⟨⟨(R u79 Z539 79),(R Z5670 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1788 u36 36),(R Z7721 u30 30),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2978,(R Z4002 u72 72)⟩,⟨⟨(R u79 Z753 79),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2004,(R (R (R Z3201 u30 30) u46 46) u64 64),Z4390⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4811 u72 72) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1283,(R (R Z7052 u18 18) u82 82),Z1283,Z1283⟩,(R u49 Z2524 49),Z3575⟩,⟨⟨(R u15 Z318 15),(R Z5052 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u84 Z1435 84),(R (R Z7264 u18 18) u82 82),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u113 Z2739 113),Z3823⟩,⟨⟨Z581,(R Z5833 u112 112),Z581,Z581⟩,Z1848,(R u63 Z3019 63),(R Z4052 u78 78)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6544,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R Z2052 u36 36) u38 38),(R u127 Z3259 127),(R Z4452 u109 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4863 u36 36) u72 72) u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1320,(R (R Z7192 u18 18) u82 82),Z1320,Z1320⟩,(R u49 Z2542 49),Z3632⟩,⟨⟨(R u1 Z424 1),(R Z5418 u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u86 Z1531 86),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u63 Z2826 63),Z3866⟩,⟨⟨(R u15 Z620 15),Z6064,(R u15 Z620 15),(R u15 Z620 15)⟩,(R Z1894 u38 38),Z3074,(R Z4108 u112 112)⟩,⟨⟨(R u84 Z1005 84),Z6741,(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u106 Z2172 106),Z3352,(R (R Z4574 u36 36) u112 112)⟩⟩,⟨⟨⟨Z176,(R (R Z4961 u87 87) u109 109),Z176,Z176⟩,⟨Z1355,(R (R Z7226 u18 18) u82 82),Z1355,Z1355⟩,(R u49 Z2598 49),Z3690⟩,⟨⟨(R Z484 u42 42),(R (R Z5547 u36 36) u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7577,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2921 49),(R Z3934 u36 36)⟩,⟨⟨(R u15 Z726 15),(R (R (R Z6190 u18 18) u30 30) u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u102 Z1963 102),(R Z3120 u108 108),(R (R Z4172 u78 78) u109 109)⟩,⟨⟨(R Z1075 u87 87),Z6883,(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R Z2236 u108 108),Z3417,(R Z4692 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4747 u72 72) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R (R Z7038 u18 18) u82 82),Z1254,Z1254⟩,(R u63 (R u15 Z2420 15) 63),Z3519⟩,⟨⟨Z249,(R (R Z5016 u36 36) u109 109),Z249,Z249⟩,⟨Z1404,(R (R Z7249 u18 18) u82 82),Z1404,Z1404⟩,(R u84 Z2688 84),Z3763⟩,⟨⟨(R u79 Z550 79),(R (R Z5764 u36 36) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1798,(R Z7788 u108 108),Z1798,Z1798⟩,(R Z2989 u42 42),(R Z4020 u72 72)⟩,⟨⟨(R u15 Z759 15),(R (R Z6224 u18 18) u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2016,(R u63 Z3238 63),(R Z4404 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4818 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1288,(R Z7153 u108 108),Z1288,Z1288⟩,(R u113 Z2528 113),Z3589⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z5098 u78 78) u87 87) u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1447,(R (R Z7269 u18 18) u82 82),Z1447,Z1447⟩,Z2750,Z3830⟩,⟨⟨Z593,(R Z5858 u112 112),Z593,Z593⟩,Z1856,(R u127 Z3045 127),Z4072⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6628,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2096,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),Z4464⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4881 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,(R (R (R Z7197 u18 18) u82 82) u108 108),Z1327,Z1327⟩,(R u49 Z2547 49),Z3639⟩,⟨⟨(R u65 Z440 65),(R (R Z5465 u36 36) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R Z7332 u30 30),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,(R u56 Z2860 56),Z3875⟩,⟨⟨(R u15 Z631 15),(R (R Z6102 u18 18) u82 82),(R u15 Z631 15),(R u15 Z631 15)⟩,(R u102 Z1907 102),Z3087,(R Z4120 u126 126)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z6752 u18 18) u82 82),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,(R u106 Z2182 106),Z3372,(R (R Z4586 u36 36) u126 126)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4966,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1366 u31 31),(R (R Z7230 u18 18) u82 82),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u113 Z2621 113),Z3703⟩,⟨⟨(R u106 Z495 106),(R Z5573 u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z7640 u30 30),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u49 Z2932 49),(R Z3959 u112 112)⟩,⟨⟨(R u15 Z735 15),(R (R Z6195 u18 18) u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u110 (R u102 Z1968 102) 110),Z3124,(R Z4184 u78 78)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R Z6905 u18 18) u82 82),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,Z2241,Z3437,(R Z4704 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4720 u112 112) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1142,(R (R Z6910 u18 18) u82 82),Z1142,Z1142⟩,(R (R Z2263 u36 36) u42 42),Z3458⟩,⟨⟨(R u1 Z201 1),Z4977,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1388,(R (R Z7236 u18 18) u82 82),Z1388,Z1388⟩,(R u113 Z2634 113),Z3726⟩,⟨⟨(R Z506 u78 78),(R Z5615 u36 36),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u106 Z1752 106),(R Z7688 u30 30),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2955 113),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u79 Z744 79),(R (R Z6203 u18 18) u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,Z1978,(R u63 Z3140 63),(R Z4340 u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4760 u72 72) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1264,(R (R Z7044 u18 18) u82 82),Z1264,Z1264⟩,(R (R Z2477 u46 46) u64 64),Z3539⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z5032 u112 112),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1418 u20 20),(R (R Z7255 u18 18) u82 82),(R Z1418 u20 20),(R Z1418 u20 20)⟩,(R u49 Z2706 49),Z3774⟩,⟨⟨Z562,(R (R Z5781 u36 36) u109 109),Z562,Z562⟩,Z1812,(R u106 Z3001 106),(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z6231 u18 18) u82 82),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,Z2028,(R u127 Z3250 127),(R Z4420 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4825 u72 72) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1309 u18 18) u30 30),(R (R Z7181 u18 18) u82 82),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,(R u113 Z2533 113),Z3614⟩,⟨⟨(R Z377 u24 24),(R (R Z5149 u36 36) u78 78),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1478,(R (R Z7276 u18 18) u82 82),Z1478,Z1478⟩,(R u102 (R u86 Z2789 86) 102),Z3848⟩,⟨⟨(R Z613 u108 108),(R (R Z5964 u18 18) u82 82),(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1868 u108 108),(R u127 Z3057 127),Z4092⟩,⟨⟨(R Z941 u20 20),(R Z6656 u108 108),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u106 Z2112 106),Z3324,(R Z4494 u109 109)⟩⟩,⟨⟨⟨Z146,(R (R (R Z4900 u72 72) u112 112) u126 126),Z146,Z146⟩,⟨(R Z1338 u82 82),(R (R Z7217 u18 18) u82 82),(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u113 Z2572 113),Z3649⟩,⟨⟨Z459,(R (R Z5504 u87 87) u112 112),Z459,Z459⟩,⟨Z1659,(R Z7389 u108 108),Z1659,Z1659⟩,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3881⟩,⟨⟨Z676,(R (R Z6172 u18 18) u82 82),Z676,Z676⟩,(R u102 Z1953 102),Z3099,(R Z4140 u78 78)⟩,⟨⟨Z1038,(R (R Z6761 u18 18) u82 82),Z1038,Z1038⟩,Z2193,Z3380,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4736 u72 72) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1236,(R (R Z6915 u18 18) u82 82),Z1236,Z1236⟩,Z2312,Z3465⟩,⟨⟨(R u65 Z221 65),(R Z4987 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1393,(R (R (R Z7241 u18 18) u30 30) u82 82),Z1393,Z1393⟩,Z2647,Z3739⟩,⟨⟨(R u15 Z518 15),Z5641,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1783,(R Z7706 u30 30),Z1783,Z1783⟩,Z2965,(R Z3996 u72 72)⟩,⟨⟨(R u79 Z748 79),(R (R Z6208 u18 18) u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,Z1990,Z3182,Z4370⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4807 u72 72) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1273,(R (R (R Z7048 u18 18) u82 82) u108 108),Z1273,Z1273⟩,(R u49 Z2514 49),Z3566⟩,⟨⟨(R u15 Z309 15),Z5045,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1429 84),(R (R Z7259 u18 18) u82 82),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u49 Z2719 49),Z3799⟩,⟨⟨Z574,(R Z5824 u112 112),Z574,Z574⟩,Z1817,(R u106 Z3011 106),(R (R Z4046 u72 72) u126 126)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6428,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,Z2039,(R u127 Z3254 127),Z4438⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4839 u36 36) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1314 u18 18) u30 30),(R (R Z7187 u18 18) u82 82),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,(R u113 Z2538 113),Z3618⟩,⟨⟨(R u1 Z414 1),(R (R Z5168 u78 78) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R (R Z7282 u18 18) u82 82),Z1495,Z1495⟩,(R u63 (R u56 Z2811 56) 63),Z3861⟩,⟨⟨(R Z617 u108 108),(R (R Z6034 u18 18) u82 82),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1886,Z3068,(R Z4104 u109 109)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6719,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R u110 (R u106 Z2168 106) 110),Z3328,(R Z4510 u126 126)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4952 u87 87),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1343,(R (R (R Z7222 u18 18) u82 82) u108 108),Z1343,Z1343⟩,(R u49 Z2595 49),Z3680⟩,⟨⟨(R Z481 u42 42),Z5519,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7568,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2914 49),(R Z3895 u72 72)⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z6184 u18 18) u82 82),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,(R u110 (R u102 Z1959 102) 110),Z3112,(R Z4166 u78 78)⟩,⟨⟨(R u86 Z1057 86),Z6822,(R u86 Z1057 86),(R u86 Z1057 86)⟩,Z2215,Z3397,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4743 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1245,(R Z6986 u30 30),Z1245,Z1245⟩,Z2401,Z3505⟩,⟨⟨(R u65 Z239 65),Z5000,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1398,(R (R (R Z7246 u18 18) u30 30) u82 82),Z1398,Z1398⟩,(R u84 Z2682 84),Z3760⟩,⟨⟨(R u79 Z543 79),(R Z5694 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1789 u36 36),(R (R Z7724 u30 30) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2980,(R (R Z4010 u36 36) u72 72)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2009,(R (R Z3202 u30 30) u46 46),Z4398⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4812 u72 72) u87 87) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1285,Z7058,Z1285,Z1285⟩,(R u113 Z2525 113),Z3578⟩,⟨⟨(R u15 Z320 15),(R (R Z5053 u112 112) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1436,(R (R Z7265 u18 18) u82 82),Z1436,Z1436⟩,(R u113 Z2743 113),Z3826⟩,⟨⟨Z585,(R (R Z5834 u112 112) u126 126),Z585,Z585⟩,Z1850,(R u63 Z3024 63),(R Z4064 u87 87)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6576,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u102 Z2057 102),(R u127 Z3260 127),(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4864 u36 36) u72 72) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1321,(R (R Z7193 u18 18) u82 82),Z1321,Z1321⟩,(R u49 Z2543 49),Z3633⟩,⟨⟨(R u1 Z426 1),(R (R Z5421 u36 36) u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z7290 u18 18) u82 82),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,(R u127 Z2846 127),Z3868⟩,⟨⟨(R u15 Z621 15),Z6072,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1896 u38 38),Z3079,Z4114⟩,⟨⟨(R u84 Z1006 84),(R (R Z6748 u18 18) u82 82),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u110 (R u106 Z2179 106) 110),Z3353,(R (R Z4576 u36 36) u112 112)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4962 u87 87) u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1356,(R (R (R Z7227 u18 18) u30 30) u82 82),Z1356,Z1356⟩,(R u49 Z2608 49),Z3696⟩,⟨⟨(R Z485 u42 42),Z5560,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7591,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2926 49),(R Z3935 u36 36)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z6191 u18 18) u30 30) u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u110 (R u102 Z1964 102) 110),(R Z3121 u108 108),(R (R Z4174 u78 78) u112 112)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R Z6884 u18 18) u82 82),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,(R Z2237 u108 108),Z3418,(R (R Z4694 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4749 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1259,(R (R Z7040 u18 18) u82 82),Z1259,Z1259⟩,(R u63 (R u15 Z2421 15) 63),Z3521⟩,⟨⟨Z258,(R (R Z5017 u36 36) u112 112),Z258,Z258⟩,⟨(R u32 Z1406 32),(R (R Z7250 u18 18) u82 82),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u84 Z2689 84),Z3764⟩,⟨⟨(R u79 Z551 79),(R Z5766 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1799,(R Z7824 u108 108),Z1799,Z1799⟩,(R Z2990 u42 42),(R Z4026 u72 72)⟩,⟨⟨(R u15 Z760 15),(R (R Z6226 u18 18) u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2022,(R u63 Z3242 63),(R Z4405 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4820 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1291,(R (R Z7173 u18 18) u82 82),Z1291,Z1291⟩,(R u113 Z2529 113),Z3591⟩,⟨⟨Z354,(R Z5109 u78 78),Z354,Z354⟩,⟨Z1464,(R (R Z7270 u18 18) u82 82),Z1464,Z1464⟩,Z2753,Z3831⟩,⟨⟨Z594,(R (R Z5859 u112 112) u126 126),Z594,Z594⟩,Z1860,(R u127 Z3049 127),Z4074⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6632,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2102,Z3317,(R Z4466 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4882 u72 72) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1330,(R (R Z7199 u18 18) u82 82),Z1330,Z1330⟩,(R u49 Z2549 49),Z3641⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5469 u36 36) u87 87) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),(R Z7347 u30 30),(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64)⟩,(R u56 Z2865 56),Z3876⟩,⟨⟨(R u15 Z634 15),(R (R Z6104 u18 18) u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1913,Z3091,(R (R Z4130 u78 78) u87 87)⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z6753 u18 18) u30 30) u82 82),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R (R u106 Z2186 106) u108 108),Z3373,(R (R Z4588 u36 36) u126 126)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4969 u36 36),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1369,(R (R Z7231 u18 18) u82 82),Z1369,Z1369⟩,(R u113 Z2622 113),Z3706⟩,⟨⟨Z499,(R (R Z5577 u109 109) u112 112),Z499,Z499⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7642 u30 30),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2940 113),(R Z3971 u126 126)⟩,⟨⟨(R u15 Z737 15),(R (R Z6196 u18 18) u82 82),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u102 Z1969 102),(R u63 Z3125 63),(R (R Z4186 u78 78) u126 126)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R (R (R Z6906 u18 18) u30 30) u82 82),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,Z2248,Z3451,(R (R Z4706 u109 109) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4730 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z6911 u18 18) u82 82),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R (R Z2264 u36 36) u42 42),Z3460⟩,⟨⟨(R u1 Z206 1),(R Z4981 u36 36),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1389,(R (R Z7237 u18 18) u82 82),Z1389,Z1389⟩,(R u113 Z2635 113),Z3729⟩,⟨⟨Z512,(R Z5628 u112 112),Z512,Z512⟩,⟨(R u106 Z1753 106),(R Z7691 u30 30),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2956 113),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u79 Z745 79),(R (R Z6204 u18 18) u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,Z1980,(R u127 Z3163 127),(R (R Z4354 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4764 u72 72) u78 78) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1265,(R (R Z7045 u18 18) u82 82),Z1265,Z1265⟩,(R (R Z2478 u46 46) u64 64),Z3542⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z5034,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u84 Z1422 84),(R (R Z7256 u18 18) u82 82),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u49 Z2707 49),Z3793⟩,⟨⟨Z565,(R (R Z5784 u36 36) u112 112),Z565,Z565⟩,Z1813,(R u106 Z3005 106),(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u15 Z765 15),(R (R Z6232 u18 18) u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2029,(R u127 Z3251 127),Z4422⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4828 u36 36) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1310 u18 18) u30 30),(R (R (R Z7183 u18 18) u82 82) u108 108),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,(R u113 Z2534 113),Z3615⟩,⟨⟨(R Z378 u24 24),(R (R Z5151 u36 36) u78 78),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1479,(R (R Z7277 u18 18) u82 82),Z1479,Z1479⟩,(R u102 (R u86 Z2798 86) 102),Z3854⟩,⟨⟨(R Z614 u108 108),Z5984,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1869 u108 108),(R u127 Z3061 127),Z4098⟩,⟨⟨(R u84 Z951 84),Z6672,(R u84 Z951 84),(R u84 Z951 84)⟩,(R u106 Z2113 106),Z3325,(R Z4498 u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4911 u36 36) u78 78),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1339 u82 82),(R (R Z7218 u18 18) u82 82),(R Z1339 u82 82),(R Z1339 u82 82)⟩,(R u113 Z2573 113),Z3661⟩,⟨⟨Z460,(R (R (R Z5505 u87 87) u112 112) u126 126),Z460,Z460⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7423 u30 30),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3882⟩,⟨⟨Z682,(R (R Z6174 u18 18) u82 82),Z682,Z682⟩,(R u110 (R u102 Z1955 102) 110),Z3101,(R Z4142 u78 78)⟩,⟨⟨(R Z1046 u22 22),(R (R Z6762 u18 18) u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2198,Z3392,(R Z4646 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4737 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1238,(R (R Z6916 u18 18) u82 82),Z1238,Z1238⟩,(R Z2317 u46 46),Z3467⟩,⟨⟨(R u65 Z225 65),Z4989,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1394,(R (R (R Z7242 u18 18) u30 30) u82 82),Z1394,Z1394⟩,(R u56 Z2652 56),Z3756⟩,⟨⟨(R u15 Z519 15),(R Z5648 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1786 u36 36),(R Z7712 u30 30),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2966,(R Z3998 u72 72)⟩,⟨⟨(R u79 Z751 79),(R (R Z6212 u18 18) u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2001,(R (R Z3199 u30 30) u64 64),Z4374⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4808 u72 72) u87 87) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1274,(R (R Z7050 u18 18) u82 82),Z1274,Z1274⟩,(R u49 Z2515 49),Z3572⟩,⟨⟨(R u15 Z315 15),(R Z5046 u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1430,(R (R (R Z7260 u18 18) u82 82) u108 108),Z1430,Z1430⟩,(R u113 Z2731 113),Z3810⟩,⟨⟨Z579,Z5826,Z579,Z579⟩,Z1845,(R Z3013 u126 126),(R (R Z4048 u72 72) u126 126)⟩,⟨⟨(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R Z6531 u30 30),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112)⟩,(R u56 Z2040 56),(R u127 Z3257 127),Z4448⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4860 u36 36) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1315,(R (R Z7189 u18 18) u82 82),Z1315,Z1315⟩,(R u113 Z2540 113),Z3619⟩,⟨⟨(R u1 Z415 1),(R (R Z5179 u78 78) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1497,(R (R (R Z7284 u18 18) u82 82) u108 108),Z1497,Z1497⟩,(R u63 (R u56 Z2814 56) 63),Z3863⟩,⟨⟨Z618,(R (R Z6035 u18 18) u82 82),Z618,Z618⟩,(R Z1892 u38 38),Z3071,(R Z4106 u112 112)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z6731 u18 18) u82 82),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u110 (R u106 Z2169 106) 110),Z3347,(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4958 u87 87),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1349,(R (R Z7224 u18 18) u82 82),Z1349,Z1349⟩,(R u49 Z2596 49),Z3682⟩,⟨⟨(R Z482 u42 42),(R Z5543 u36 36),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7569,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2917 49),(R Z3903 u78 78)⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R (R Z6186 u18 18) u82 82),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,(R u110 (R u102 Z1961 102) 110),(R Z3118 u108 108),(R Z4168 u78 78)⟩,⟨⟨(R u86 Z1058 86),(R Z6864 u108 108),(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2229,Z3412,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4745 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1247,Z7035,Z1247,Z1247⟩,(R u63 (R u15 Z2411 15) 63),Z3506⟩,⟨⟨Z244,(R Z5013 u36 36),Z244,Z244⟩,⟨(R u32 Z1400 32),(R (R (R Z7247 u18 18) u30 30) u82 82),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u84 Z2683 84),Z3761⟩,⟨⟨(R u79 Z544 79),Z5696,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1796,(R (R Z7726 u30 30) u108 108),Z1796,Z1796⟩,Z2983,(R (R Z4012 u36 36) u72 72)⟩,⟨⟨(R u79 Z757 79),(R (R Z6222 u18 18) u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2010,(R (R (R Z3203 u30 30) u46 46) u64 64),Z4400⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4813 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1286,Z7111,Z1286,Z1286⟩,(R u113 Z2526 113),Z3581⟩,⟨⟨(R u79 Z341 79),(R Z5056 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u84 Z1440 84),(R (R Z7266 u18 18) u82 82),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u113 Z2744 113),Z3828⟩,⟨⟨Z588,(R (R Z5853 u109 109) u112 112),Z588,Z588⟩,Z1851,(R u63 Z3025 63),Z4068⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6600,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R (R (R Z2081 u72 72) u112 112) u120 120),(R u127 Z3261 127),(R Z4456 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4866 u36 36) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1324,(R (R Z7195 u18 18) u82 82),Z1324,Z1324⟩,(R u49 Z2544 49),Z3635⟩,⟨⟨(R u65 Z434 65),(R (R Z5427 u87 87) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7291 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2849 127),Z3873⟩,⟨⟨(R u15 Z622 15),Z6076,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u102 Z1900 102),Z3085,Z4116⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R (R Z6749 u18 18) u82 82),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,(R u110 (R u106 Z2180 106) 110),Z3357,(R Z4583 u36 36)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4964 u87 87),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1361,(R (R Z7228 u18 18) u82 82),Z1361,Z1361⟩,(R u49 Z2609 49),Z3697⟩,⟨⟨Z488,(R Z5562 u112 112),Z488,Z488⟩,⟨Z1712,(R Z7637 u30 30),Z1712,Z1712⟩,(R u49 Z2927 49),Z3943⟩,⟨⟨(R u15 Z732 15),(R (R (R Z6192 u18 18) u30 30) u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u110 (R u102 Z1965 102) 110),(R Z3122 u108 108),(R (R Z4176 u78 78) u112 112)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R Z6901 u18 18) u82 82),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,(R Z2238 u108 108),Z3420,(R (R Z4696 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4750 u72 72) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1260,(R (R Z7041 u18 18) u82 82),Z1260,Z1260⟩,(R u127 (R u79 Z2446 79) 127),Z3524⟩,⟨⟨(R Z269 u38 38),(R Z5019 u36 36),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u32 Z1407 32),(R (R Z7251 u18 18) u82 82),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u84 Z2693 84),Z3765⟩,⟨⟨(R u79 Z555 79),(R (R Z5775 u36 36) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1800,(R Z7826 u108 108),Z1800,Z1800⟩,(R Z2991 u42 42),(R Z4028 u72 72)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z6227 u18 18) u82 82),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,Z2024,(R (R u63 (R Z3247 u31 31) 63) u64 64),(R Z4407 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4821 u72 72) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1292,(R (R Z7176 u18 18) u82 82),Z1292,Z1292⟩,(R u113 Z2530 113),Z3593⟩,⟨⟨Z364,(R (R Z5111 u78 78) u112 112),Z364,Z364⟩,⟨Z1465,(R (R Z7272 u18 18) u82 82),Z1465,Z1465⟩,(R u56 Z2755 56),Z3832⟩,⟨⟨Z602,(R Z5862 u126 126),Z602,Z602⟩,Z1863,(R u127 Z3050 127),(R Z4081 u36 36)⟩,⟨⟨Z917,(R Z6636 u108 108),Z917,Z917⟩,(R Z2104 u42 42),Z3318,(R Z4468 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4890 u72 72) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1333,(R (R Z7201 u18 18) u82 82),Z1333,Z1333⟩,(R u113 Z2568 113),Z3642⟩,⟨⟨(R u65 Z449 65),(R (R Z5495 u87 87) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R Z7348 u30 30) u108 108),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,(R u56 Z2871 56),Z3878⟩,⟨⟨(R u79 Z656 79),Z6144,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1923 u109 109),(R Z3093 u64 64),(R Z4134 u78 78)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R (R Z6754 u18 18) u82 82),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,Z2189,Z3375,Z4628⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4971,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1370,(R (R Z7232 u18 18) u82 82),Z1370,Z1370⟩,(R u113 Z2623 113),Z3722⟩,⟨⟨(R u106 Z500 106),(R Z5582 u112 112),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7668 u108 108),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u113 Z2943 113),(R Z3974 u72 72)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z6198 u18 18) u82 82),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,(R u110 (R u102 Z1970 102) 110),(R u63 Z3127 63),(R (R Z4188 u78 78) u126 126)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R Z6907 u18 18) u82 82),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,Z2249,Z3452,(R (R Z4708 u109 109) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19281 ok19281)
