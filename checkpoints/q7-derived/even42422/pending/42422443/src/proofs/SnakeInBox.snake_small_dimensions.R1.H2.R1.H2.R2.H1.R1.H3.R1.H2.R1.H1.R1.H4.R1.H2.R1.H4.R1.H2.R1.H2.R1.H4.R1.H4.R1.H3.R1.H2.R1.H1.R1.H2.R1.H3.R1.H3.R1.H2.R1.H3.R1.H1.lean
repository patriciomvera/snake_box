import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s36455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 111057050353712) (lf 57349)) (node (lf 2214830097) (lf 878307492667850806) (lf 8560226075896518934540) (lf 2214830097)) (node (lf 70922862534705) (lf 981902372551442456) (lf 70922862534705) (lf 70922862534705)) (node (lf 53332555702301) (lf 1008919572671742028) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 756683911430455428) (lf 3440955) (lf 1044942878508122180) (lf 756683911430455428)) (node (lf 57728185999397) (lf 1135020368882270286) (lf 1044926379994693668) (lf 57728185999397)) (node (lf 58829979639883) (lf 954848890963263516) (lf 58829979639883) (lf 58829979639883)) (node (lf 8929278100447367282850) (lf 1135026961187274842) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697043081) (lf 3178869) (lf 6936642379230459625480) (lf 114908697043081)) (node (lf 1466419) (lf 6862972500923845558288) (lf 7674692304856976687146) (lf 1466419)) (node (lf 7583965201) (lf 963862687287787560) (lf 7583965201) (lf 7583965201)) (node (lf 1076488969238724782) (lf 909804096918732812) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10537361555) (lf 13087146008) (lf 9002893888271801679880) (lf 10537361555)) (node (lf 66524279021593) (lf 819747494782369816) (lf 7231970454783723536440) (lf 66524279021593)) (node (lf 1098995421161226388) (lf 100063074943030) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846250203) (lf 111057050353700) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1335435) (lf 3490065) (lf 1004410480989077554) (lf 1335435)) (node (lf 303139) (lf 927843788759089210) (lf 7674611227969055965204) (lf 303139)) (node (lf 1630403) (lf 6715371533333206204444) (lf 1630403) (lf 1630403)) (node (lf 123709890928797) (lf 119854284357708) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 13624500363) (lf 3342663) (lf 1044943972181205062) (lf 13624500363)) (node (lf 1400875) (lf 1008926176385433690) (lf 1098976173398310948) (lf 1400875)) (node (lf 44535388921869) (lf 7600842277067709333544) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047274535) (lf 1004393985495842824) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403094675) (lf 3383707) (lf 909801896485879816) (lf 10403094675)) (node (lf 12416606357) (lf 864770298393133072) (lf 990889780730806320) (lf 12416606357)) (node (lf 102158438020455122562727954) (lf 837765193303277614) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 860280997248581652) (lf 16846332147) (lf 16846332147))) (node (node (lf 51129237020685) (lf 954870333855924252) (lf 7231790286609372577804) (lf 51129237020685)) (node (lf 94905178124558541550665770) (lf 954858784151683096) (lf 8560226100085774745656) (lf 94905178124558541550665770)) (node (lf 8120967255) (lf 963872580610654266) (lf 8120967255) (lf 8120967255)) (node (lf 17249050845) (lf 860288695038050342) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 909832140437930040) (lf 10000343173)) (node (lf 56628003266567) (lf 963877535526600768) (lf 7305739396888977145876) (lf 56628003266567)) (node (lf 98531217821735768159698950) (lf 783712104586002460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1827023) (lf 9298122896727891165262) (lf 1827023) (lf 1827023))) (node (node (lf 1140973575) (lf 3293523) (lf 990906280049344592) (lf 1140973575)) (node (lf 1400973) (lf 756683904919994384) (lf 1044946171204288548) (lf 1400973)) (node (lf 131405666967755) (lf 837761897184313384) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121032745) (lf 936823495659749384) (lf 8121032745) (lf 8121032745))) (node (node (lf 10182981044251920580612) (lf 954852740864573456) (lf 7674611221371986198536) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 8043708236831480463376) (lf 1044942872669356080) (lf 31339772796967)) (node (lf 6241820755) (lf 95665028431918) (lf 6241820755) (lf 6241820755)) (node (lf 139104664576213) (lf 909832138022010900) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121508719730837) (lf 878304193193394216) (lf 882782497342357516) (lf 121508719730837)) (node (lf 1423172670715281436) (lf 102259682131992) (lf 8560199080687033729084) (lf 1423172670715281436)) (node (lf 1794139) (lf 1135009369001164858) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 1004423674323501094) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 1098981670956818492) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 119859854393420) (lf 8117450179329202356244) (lf 8486322024707295297670)) (node (lf 581641) (lf 864776898415689756) (lf 581641) (lf 581641)) (node (lf 942187) (lf 9298167936022699835476) (lf 942187) (lf 942187))) (node (node (lf 13892968591) (lf 3473761) (lf 1044957723861254236) (lf 13892968591)) (node (lf 1071961176664260750) (lf 6862891436130552741904) (lf 7674692302657953431590) (lf 1071961176664260750)) (node (lf 62127843434573) (lf 1008898681950797864) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943819) (lf 860278797688422412) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 100066497314840) (lf 6936804508817045258248) (lf 5838921751)) (node (lf 135801968418983) (lf 79172891181072) (lf 7231952437086679138354) (lf 135801968418983)) (node (lf 51132995510293) (lf 1135002771931398190) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 105014500835364) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319067) (lf 107214061273134) (lf 8560136003903971360780) (lf 1319067)) (node (lf 139101174472861) (lf 117653516156952) (lf 8560280149878373056580) (lf 139101174472861)) (node (lf 9224371956933029675162) (lf 9298113881832055013440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 909820589593149482) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 115461539381296) (lf 155659)) (node (lf 4362346521) (lf 927848737836482614) (lf 828743699055018004) (lf 4362346521)) (node (lf 96718788228421268019740704) (lf 1135024762163740696) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68725718556701) (lf 963886874261880908) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1138699) (lf 3350935) (lf 1098986069003329604) (lf 1138699)) (node (lf 57727649128457) (lf 116559172206676) (lf 97859890708516) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 8265123215508996046876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047258149) (lf 138546787582064) (lf 7047258149) (lf 7047258149))) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674512142180183867400) (lf 7674566190327676371080)) (node (lf 11289920813158002606098) (lf 7895990169053459496976) (lf 7453367404769078444074) (lf 11289920813158002606098)) (node (lf 123159329751184) (lf 1008898683024703528) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577312605488242360368) (lf 990896930777956364) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627475) (lf 756694358065217564) (lf 9002902895471056437256) (lf 12550627475)) (node (lf 12953526455) (lf 927833887449874456) (lf 7305793459875714990136) (lf 12953526455)) (node (lf 135804116164807) (lf 9298113876334496874550) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 115455096930340) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 936853737799548978) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1008908582051905594) (lf 882786895388868628) (lf 1368227)) (node (lf 5704884293) (lf 7600815248872875294748) (lf 5704884293) (lf 5704884293)) (node (lf 1008927827197329564) (lf 123153356161100) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 9887580933094851559428) (lf 3293515) (lf 1099000917913403462) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 1135026965952036954) (lf 936849882931986468) (lf 10994736874783047434250)) (node (lf 51132727140421) (lf 783718701655769128) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257863) (lf 860288693024784392) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 3539327) (lf 1098953083654012936) (lf 14161207443)) (node (lf 16443138197) (lf 864770300809052176) (lf 909828284765110320) (lf 16443138197)) (node (lf 118211795902611) (lf 864786791067549742) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 801722103908155412) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127537679366701088780) (lf 1008913529384468508) (lf 76969035464716) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 95665028186136) (lf 7674728343549600366652) (lf 102816351084699)) (node (lf 8120885273) (lf 927843785336537146) (lf 8120885273) (lf 8120885273)) (node (lf 139104664395965) (lf 882810541465698342) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 1044940129259290680) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 105564055928896) (lf 8560117993903508357140) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 7822239228152575868956) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123709890896033) (lf 9298140911126400680014) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5301723147) (lf 3359067) (lf 1098992671106433104) (lf 5301723147)) (node (lf 26941189349415) (lf 864770297587499024) (lf 1099005860212703268) (lf 26941189349415)) (node (lf 131405532717255) (lf 7600923341861002149928) (lf 131405532717255) (lf 131405532717255)) (node (lf 128108541542568) (lf 990866691188293640) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117108525670547) (lf 1008913528579162128) (lf 828737101985349640) (lf 117108525670547)) (node (lf 30239992635415) (lf 7896161305839299887120) (lf 1044943972181000240) (lf 30239992635415)) (node (lf 51132995625029) (lf 927837188803641390) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549861) (lf 936830092729516052) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117414157133615939732) (lf 927848736896958504) (lf 990868890009862156) (lf 8117414157133615939732)) (node (lf 12953559227) (lf 1135009369000722456) (lf 8560280145480326545468) (lf 12953559227)) (node (lf 104575551798932480008470554) (lf 963875879145537600) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105535) (lf 1099000915765919782) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13356032135) (lf 3195187) (lf 909834889686761540) (lf 13356032135)) (node (lf 22542605918217) (lf 13087146060) (lf 9002902902068126203924) (lf 22542605918217)) (node (lf 5436383241) (lf 963856087936237596) (lf 5436383241) (lf 5436383241)) (node (lf 1990885) (lf 8265123247394833252438) (lf 1990885) (lf 1990885))) (node (node (lf 26939175837705) (lf 3162467) (lf 1099005860212703327) (lf 26939175837705)) (node (lf 26941189333009) (lf 702640714223419408) (lf 8560199068592405823526) (lf 26941189333009)) (node (lf 5436465169) (lf 7822347321140702724136) (lf 5436465169) (lf 5436465169)) (node (lf 2072811) (lf 105012756086796) (lf 2072811) (lf 2072811))) (node (node (lf 14429642887) (lf 105564055535640) (lf 8560117987306438590472) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 819740897712504856) (lf 7453367409167124955186) (lf 9076653869361651826838)) (node (lf 134705007206611) (lf 7822257256844736544822) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121131065) (lf 12818186276) (lf 8121131065) (lf 8121131065))) (node (node (lf 1826977) (lf 981891932828155950) (lf 7674728317161321299980) (lf 1826977)) (node (lf 16980091037) (lf 8053686296) (lf 8560226107782356140102) (lf 16980091037)) (node (lf 53332555817045) (lf 963875881427320896) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 1004423674591936554) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3457291) (lf 120952655151152) (lf 1204357)) (node (lf 6510092321) (lf 107214598438966) (lf 1044916484390027284) (lf 6510092321)) (node (lf 1153027620231151776) (lf 1135026961187029016) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 105181121531399715726917660) (lf 116556286296140) (lf 105181121531399715726917660) (lf 105181121531399715726917660))) (node (node (lf 80396297311661228071944203) (lf 3473729) (lf 936857586962661446) (lf 80396297311661228071944203)) (node (lf 128104447402121) (lf 1008923975214694486) (lf 108856349163556) (lf 128104447402121)) (node (lf 129207314768011) (lf 1008892086491807772) (lf 129207314768011) (lf 129207314768011)) (node (lf 1908965) (lf 127556167467103) (lf 1908965) (lf 1908965))) (node (node (lf 936836693155217544) (lf 3219847) (lf 747672307484622856) (lf 936836693155217544)) (node (lf 16308953267) (lf 783705508053106704) (lf 7748542331546732412970) (lf 16308953267)) (node (lf 15034097808) (lf 1134999473396514856) (lf 15034097808) (lf 15034097808)) (node (lf 1990771) (lf 1044957718492545036) (lf 1990771) (lf 1990771))) (node (node (lf 14698373275) (lf 878301993364799516) (lf 8560226073697495678984) (lf 14698373275)) (node (lf 105565532897448) (lf 1008898681950502936) (lf 8560172056890246201400) (lf 105565532897448)) (node (lf 1108007568553951382) (lf 1135007169977974838) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658288700) (lf 127556167467044) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 1004423675128807474) (lf 2483101701)) (node (lf 1315106069458231330) (lf 107214866939962) (lf 1044916484390125588) (lf 1315106069458231330)) (node (lf 116561454579844) (lf 756690506821730332) (lf 116561454579844) (lf 116561454579844)) (node (lf 1826911) (lf 138546787582028) (lf 1826911) (lf 1826911))) (node (node (lf 9731940491) (lf 3490125) (lf 1004418179181199434) (lf 9731940491)) (node (lf 11745452171) (lf 123158389522528) (lf 1044938474622779428) (lf 11745452171)) (node (lf 12249052440094493458500) (lf 7822239234749645635624) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16577781959) (lf 882810539452432392) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 756694357259911184) (lf 7674593206973476683784) (lf 7748434236364146507923)) (node (lf 16443220117) (lf 954842291477512208) (lf 1098979471933243440) (lf 16443220117)) (node (lf 120410953375891) (lf 864786793483468846) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 846758100181942292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86322065875085) (lf 107212853674012) (lf 7231871351402665394188) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 864791188308672536) (lf 9002893916859104002108) (lf 9224227824150620029082)) (node (lf 991317) (lf 963872582892437562) (lf 991317) (lf 991317)) (node (lf 1056879) (lf 891803992060379174) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 1004410481660166204) (lf 2617368583)) (node (lf 100616656707719) (lf 1135012670153392192) (lf 7453331363877431509012) (lf 100616656707719)) (node (lf 5436399685) (lf 8264979100320919928860) (lf 5436399685) (lf 5436399685)) (node (lf 9445746397716005126304) (lf 1135020364117442638) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9731956875) (lf 3178845) (lf 1004423677276291154) (lf 9731956875)) (node (lf 25841409253391) (lf 963849490866044944) (lf 828753594659766310) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 8265006128515753967656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925227) (lf 1044957718224109576) (lf 1925227) (lf 1925227))) (node (node (lf 14295474325) (lf 107212048367632) (lf 936823494652854280) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 963849492611383312) (lf 945870276460675120) (lf 93696104730989123407855638)) (node (lf 64327135158293) (lf 8265105211006091182126) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 1004418175557320724) (lf 2023543) (lf 2023543))) (node (node (lf 270363) (lf 92369916395560) (lf 9002812825677532119052) (lf 270363)) (node (lf 16980091067) (lf 963875879145439256) (lf 7674755369545411149892) (lf 16980091067)) (node (lf 138003542139091) (lf 1135012667535753280) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 1004400584847409194) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1677860873) (lf 3359031) (lf 936856481008582724) (lf 1677860873)) (node (lf 57727649128487) (lf 963883583041880142) (lf 9003001981259928535060) (lf 57727649128487)) (node (lf 860241) (lf 85769960652828) (lf 860241) (lf 860241)) (node (lf 1990887) (lf 1008923972329013334) (lf 1990887) (lf 1990887))) (node (node (lf 82209907429028706310520840) (lf 3211625) (lf 6936606350433440595976) (lf 82209907429028706310520840)) (node (lf 62125695688721) (lf 756683907336044560) (lf 891806189405732906) (lf 62125695688721)) (node (lf 6510223437) (lf 9298086847040151207976) (lf 6510223437) (lf 6510223437)) (node (lf 7584211023) (lf 860290892316508172) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677893641) (lf 113262784528408) (lf 8117414143935113560072) (lf 1677893641)) (node (lf 35737953558553) (lf 927827290380009496) (lf 7453376416366379712562) (lf 35737953558553)) (node (lf 134704470319253) (lf 8265006136212335362102) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 105015977410596) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826971) (lf 107214061568046) (lf 9002893890470824935436) (lf 1826971)) (node (lf 516151) (lf 1008919572671741976) (lf 8560280156475442823248) (lf 516151)) (node (lf 51133398294605) (lf 1008911877701107776) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969217) (lf 105015708942384) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 134148203995184) (lf 1204359)) (node (lf 12953329809) (lf 864793393975787578) (lf 6789167512429386874900) (lf 12953329809)) (node (lf 581699) (lf 8053981208) (lf 581699) (lf 581699)) (node (lf 139103053766869) (lf 117655261069388) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 13624254603) (lf 3178821) (lf 1004418178912763974) (lf 13624254603)) (node (lf 127554691580040) (lf 117658683899990) (lf 120952453464100) (lf 127554691580040)) (node (lf 1053962173196812426) (lf 1134992876326813724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1876165) (lf 666607518017028104) (lf 1876165) (lf 1876165))) (node (node (lf 3422724115) (lf 3473789) (lf 828737101985251336) (lf 3422724115)) (node (lf 102816619585683) (lf 819734304535265296) (lf 8117504234619358806058) (lf 102816619585683)) (node (lf 50033618214931) (lf 7822239238048180518958) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896947) (lf 81370236092436) (lf 7986896947) (lf 7986896947))) (node (node (lf 33537051025429) (lf 89620667269148) (lf 666609713080860684) (lf 33537051025429)) (node (lf 67624059232299) (lf 819750793317302296) (lf 8117477220718175928376) (lf 67624059232299)) (node (lf 712789) (lf 8265006138411358617658) (lf 712789) (lf 712789)) (node (lf 16980599029) (lf 860280998456541222) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 882810542673657912) (lf 2483200005)) (node (lf 1368103) (lf 107215269232704) (lf 7748434233061047418900) (lf 1368103)) (node (lf 1630279) (lf 7084333436405832597532) (lf 1630279) (lf 1630279)) (node (lf 778319) (lf 954876378217087054) (lf 778319) (lf 778319))) (node (node (lf 10537246853) (lf 3539279) (lf 1044946171204460618) (lf 10537246853)) (node (lf 102816082649227) (lf 138549404860528) (lf 1044942872669356068) (lf 102816082649227)) (node (lf 61028197556295) (lf 7084387486198430908456) (lf 61028197556295) (lf 61028197556295)) (node (lf 1908841) (lf 1004411577682149384) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 864780748316999696) (lf 6789167505832317108232) (lf 46731190542357)) (node (lf 134152768077972) (lf 79172890886160) (lf 891820483057057840) (lf 134152768077972)) (node (lf 8929188018558074372242) (lf 954858784151928878) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250681428) (lf 1004410478975811604) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 121506840682645) (lf 878297596123529256) (lf 7453250294686092181516) (lf 121506840682645)) (node (lf 35738222026781) (lf 100063074762776) (lf 8560181066288524214332) (lf 35738222026781)) (node (lf 794649) (lf 1008908578629353530) (lf 794649) (lf 794649)) (node (lf 1007711) (lf 936853736994242598) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 936852082962071612) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 116553870311459) (lf 8560136008302017871892) (lf 6715398561535624495238)) (node (lf 663623) (lf 7822284264148849655836) (lf 663623) (lf 663623)) (node (lf 942181) (lf 8265123246295321624660) (lf 942181) (lf 942181))) (node (node (lf 11745222795) (lf 3342685) (lf 1098993770618060882) (lf 11745222795)) (node (lf 96218744414351) (lf 79172890460176) (lf 6936777503711955402790) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 927833887450169384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958123) (lf 860268902083624972) (lf 1958123) (lf 1958123))) (node (node (lf 1677910023) (lf 107212852920344) (lf 7231925392399170682888) (lf 1677910023)) (node (lf 101717107957911) (lf 981863891120898064) (lf 1044956066809086000) (lf 101717107957911)) (node (lf 7852433477) (lf 1008901981559586862) (lf 7852433477) (lf 7852433477)) (node (lf 16577880279) (lf 1044916484390510612) (lf 16577880279) (lf 16577880279))) (node (node (lf 778267) (lf 837765199141748782) (lf 8117396131735627300876) (lf 778267)) (node (lf 12953559197) (lf 105561169854488) (lf 8117504248913009967172) (lf 12953559197)) (node (lf 138003407855819) (lf 927847084408291392) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 1004410480452206634) (lf 1958111) (lf 1958111)))) (node (node (node (lf 92918464454791) (lf 3211577) (lf 1004418178778546244) (lf 92918464454791)) (node (lf 31339370061861) (lf 113260637323342) (lf 846767993437601828) (lf 31339370061861)) (node (lf 1663051) (lf 927827292662120476) (lf 1663051) (lf 1663051)) (node (lf 1925315) (lf 1008926170815397978) (lf 1925315) (lf 1925315))) (node (node (lf 79724190736521) (lf 3457393) (lf 8559919828922833928200) (lf 79724190736521)) (node (lf 62126769446929) (lf 756683909751963664) (lf 9002812842170206535722) (lf 62126769446929)) (node (lf 53331750395921) (lf 954855487496159272) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 891817738975625228) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 119859854393368) (lf 7453367386077380771848) (lf 1269787)) (node (lf 66524279136281) (lf 1008892084880637976) (lf 9002947954557074407474) (lf 66524279136281)) (node (lf 134704470204565) (lf 954863182198439990) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599003) (lf 108864469516324) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 1135014320159031342) (lf 8117477196528920117260) (lf 1564815)) (node (lf 1564855) (lf 1008922871206674456) (lf 1564855) (lf 1564855)) (node (lf 53332555767885) (lf 1135012667536113728) (lf 53332555767885) (lf 53332555767885)) (node (lf 17248821441) (lf 107758515421232) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 114354578513968) (lf 155653)) (node (lf 4362346525) (lf 100066497495094) (lf 9002956940865608237068) (lf 4362346525)) (node (lf 96718788228421268288241712) (lf 1008923970718318616) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68725987057693) (lf 113257214492748) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 92368171745412) (lf 3506491) (lf 1044942872669577284) (lf 92368171745412)) (node (lf 57727112224777) (lf 963886881576763476) (lf 1098969576328445988) (lf 57727112224777)) (node (lf 99739700883462732043010058) (lf 9298113862040845713436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876069) (lf 123153356292192) (lf 1876069) (lf 1876069))) (node (node (lf 114909770817677) (lf 3277173) (lf 7231790284410349322248) (lf 114909770817677)) (node (lf 32439284424723) (lf 7084333429808762830864) (lf 8117414162626811232298) (lf 32439284424723)) (node (lf 62128917192721) (lf 8265123222106065813544) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 936825694683004940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537361547) (lf 10939727896) (lf 7453376393276635529224) (lf 10537361547)) (node (lf 11511308769138242404392) (lf 837761893560287256) (lf 7453331383668640809016) (lf 11511308769138242404392)) (node (lf 1098999269653250196) (lf 100063611813942) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846250171) (lf 114362027737124) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3522833) (lf 891817741525762098) (lf 1597579)) (node (lf 319523) (lf 927848738104918074) (lf 9002776801278559600660) (lf 319523)) (node (lf 1663171) (lf 6862945485923151052828) (lf 1663171) (lf 1663171)) (node (lf 139103322218653) (lf 119854821228620) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 1044957722384859206) (lf 7453250302387237781643)) (node (lf 32438747488267) (lf 119857707090010) (lf 846777889042399268) (lf 32438747488267)) (node (lf 51132458688581) (lf 7822203205952626606120) (lf 51132458688581) (lf 51132458688581)) (node (lf 6912794663) (lf 105012487651336) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3408255) (lf 936823494652755976) (lf 12013707411)) (node (lf 16443187379) (lf 7822284257551779889168) (lf 1044932977064558640) (lf 16443187379)) (node (lf 102158438020456222074355730) (lf 7822257252446690033710) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 105013292957716) (lf 16443662547) (lf 16443662547))) (node (node (lf 51131384569877) (lf 963877533110681628) (lf 7453151215494289850380) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 963865983540641816) (lf 9002947957855609290808) (lf 94905178124558541550665754)) (node (lf 6510272537) (lf 1008908577555447866) (lf 6510272537) (lf 6510272537)) (node (lf 17249050813) (lf 1004403883113906214) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 936853738202202168) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 981891934036115520) (lf 7453313349478921994260) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 783712105122873372) (lf 127008023109831) (lf 127008023109831)) (node (lf 1843297) (lf 8265123242996786741326) (lf 1843297) (lf 1843297))) (node (node (lf 3154255887) (lf 3342675) (lf 990906273606893648) (lf 3154255887)) (node (lf 1548429) (lf 783705503086870544) (lf 990906273405468708) (lf 1548429)) (node (lf 114912858300559) (lf 837761897721184296) (lf 114912858300559) (lf 114912858300559)) (node (lf 108807751488355205487820840) (lf 945860934235734024) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10182981046450943836164) (lf 954870333050617872) (lf 7748398197666958622728) (lf 10182981046450943836164)) (node (lf 31339772796951) (lf 8265069165716397735952) (lf 1098986069003108400) (lf 31339772796951)) (node (lf 5704933445) (lf 95665565302830) (lf 5704933445) (lf 5704933445)) (node (lf 16980549875) (lf 909808494965243924) (lf 16980549875) (lf 16980549875))) (node (node (lf 121508719730829) (lf 864783498371137576) (lf 909804095509233676) (lf 121508719730829)) (node (lf 1423205656265465914) (lf 954865381221548056) (lf 9002920938456868274236) (lf 1423205656265465914)) (node (lf 51133398278219) (lf 1135009369001230394) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 1044940128051331110) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 891820491177246788) (lf 13355835527)) (node (lf 1384489) (lf 123156241842252) (lf 8560172037099036901396) (lf 1384489)) (node (lf 7047012361) (lf 9298023790048298139676) (lf 7047012361) (lf 7047012361)) (node (lf 106994141370981130044981282) (lf 116556286525524) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1187857) (lf 3490145) (lf 1098999268176199772) (lf 1187857)) (node (lf 1071961176664227982) (lf 7084252365015470014480) (lf 8117414160427787976742) (lf 1071961176664227982)) (node (lf 44535523155985) (lf 92366493548584) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943787) (lf 1004393985764278284) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 107214597963800) (lf 7231952413996934955016) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 1134986279256981520) (lf 7305739413381651562546) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 1135002771931463726) (lf 64327672045589) (lf 64327672045589)) (node (lf 1112522164304265398) (lf 122606686879780) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1319063) (lf 927848737299611694) (lf 9002857861673805905932) (lf 1319063)) (node (lf 1548445) (lf 119852807847960) (lf 9003002007648207601732) (lf 1548445)) (node (lf 9224371956933029609626) (lf 8043744292016778559552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 1004413778987139114) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424519) (lf 115455096930352) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 1008906383028650038) (lf 846758097832935444) (lf 6509830169)) (node (lf 869299194305118368) (lf 1008926169741606936) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68725718491165) (lf 981901273039798348) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 2885787659) (lf 3375425) (lf 1099000917779185732) (lf 2885787659)) (node (lf 57728185999369) (lf 116561319755860) (lf 101158828245028) (lf 57728185999369)) (node (lf 129207314800843) (lf 981870488727535644) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852564549) (lf 105012756471820) (lf 7852564549) (lf 7852564549))) (node (node (lf 936828446616682632) (lf 3449251) (lf 8117233999950018412552) (lf 936828446616682632)) (node (lf 11289920815357025861650) (lf 8043564121643404345360) (lf 8560172049193664806954) (lf 11289920815357025861650)) (node (lf 14027440272) (lf 1008898683561574440) (lf 14027440272) (lf 14027440272)) (node (lf 13577380161132323012656) (lf 990868890211549196) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14698111123) (lf 878294296783290396) (lf 8560199052099731406856) (lf 14698111123)) (node (lf 12416639145) (lf 954855485616750616) (lf 7453367412465659838520) (lf 12416639145)) (node (lf 118211661586583) (lf 1008906380142968886) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 122609640030244) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1089541) (lf 3293461) (lf 936846585403932722) (lf 1089541)) (node (lf 1400995) (lf 1008913531397734458) (lf 909808493555744788) (lf 1400995)) (node (lf 6778626117) (lf 7822176177757792567324) (lf 6778626117) (lf 6778626117)) (node (lf 1135030266232520860) (lf 1135030259721961548) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 9887797105876965343236) (lf 3342667) (lf 936859785985917002) (lf 9887797105876965343236)) (node (lf 10994736881380117200906) (lf 123156241973344) (lf 1044936275599491108) (lf 10994736881380117200906)) (node (lf 44535388872717) (lf 783718702192640040) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 828737104602660872) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013756563) (lf 89619861536784) (lf 747672308155727880) (lf 12013756563)) (node (lf 12685090965) (lf 864770301345923088) (lf 936849882931986480) (lf 12685090965)) (node (lf 133605361361107) (lf 7822284274044454305838) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 1004400583371014164) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280084) (lf 89620667564060) (lf 828739301008506892) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 95665565057048) (lf 7748515319844572790844) (lf 138001260109995)) (node (lf 794709) (lf 8265096210403906191418) (lf 794709) (lf 794709)) (node (lf 16980353213) (lf 882796792805621798) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 882786900221427845) (lf 3227941) (lf 1044936275599810616) (lf 882786900221427845)) (node (lf 100617059377319) (lf 107215269527616) (lf 9002839851673342902292) (lf 100617059377319)) (node (lf 1035941177349128326) (lf 819740902141902876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153045214564942032) (lf 1008919573745631310) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3154239495) (lf 3391835) (lf 1098992666073096272) (lf 3154239495)) (node (lf 26941189349391) (lf 79169937670160) (lf 765703199339659302) (lf 26941189349391)) (node (lf 113813078204559) (lf 7822284270745919422504) (lf 113813078204559) (lf 113813078204559)) (node (lf 128108541542568) (lf 1004423672310235144) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14295408787) (lf 89619862257680) (lf 846751500763267080) (lf 14295408787)) (node (lf 65424633258023) (lf 8043735258429244735504) (lf 936859778536783920) (lf 65424633258023)) (node (lf 51132995624981) (lf 954858786031042606) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 1004417076045676564) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414157133615939724) (lf 963877533915988008) (lf 1044912086343614476) (lf 8117414157133615939724)) (node (lf 12953559227) (lf 105558217064472) (lf 7674737355146901635140) (lf 12953559227)) (node (lf 104576584825608357357961242) (lf 1008911876090331200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 105014769352746) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 909834883244310596) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 13087211596) (lf 8117504222524730900500) (lf 57727112241189)) (node (lf 860229) (lf 981870486714155036) (lf 860229) (lf 860229)) (node (lf 1876163) (lf 981902374027870294) (lf 1876163) (lf 1876163))) (node (node (lf 44531361882121) (lf 3260771) (lf 5460866824533992112136) (lf 44531361882121)) (node (lf 62125695688745) (lf 6420223621556246741008) (lf 8560226090190170095654) (lf 62125695688745)) (node (lf 62128917192783) (lf 8043708250025619996712) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072805) (lf 76972189679628) (lf 2072805) (lf 2072805))) (node (node (lf 14429905047) (lf 107215269134360) (lf 7231970428395444469768) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 837755296490422296) (lf 7674728338052042227762) (lf 9076653868811560468630)) (node (lf 121510330785941) (lf 837769594302578742) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121032761) (lf 6375735332) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269911) (lf 1008901984982138926) (lf 7748515293456293724172) (lf 1269911)) (node (lf 1564735) (lf 138546787221528) (lf 9003056051943247773766) (lf 1564735)) (node (lf 53332555817037) (lf 9298122889031309770816) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034785) (lf 1044940128319766570) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 127556167467056) (lf 1335429)) (node (lf 10805813393) (lf 100066497855542) (lf 1098959680723779604) (lf 10805813393)) (node (lf 1153027620231119008) (lf 123152819290136) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709890978005) (lf 1135023662652096588) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 9597722763) (lf 3506497) (lf 936857580520210502) (lf 9597722763)) (node (lf 128105521160329) (lf 1008923977362178134) (lf 111055640854564) (lf 128105521160329)) (node (lf 1053962173398212802) (lf 9298167905236374257692) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443580645) (lf 860264503768612872) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3375485) (lf 765686706262540296) (lf 1204243)) (node (lf 12550824083) (lf 9297942718657935556624) (lf 8117477213021594533930) (lf 12550824083)) (node (lf 1728595) (lf 1134999473396580392) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 1098983321835044876) (lf 7986913395) (lf 7986913395))) (node (node (lf 8043618171440365453450) (lf 837759151358033948) (lf 9002947931467330224136) (lf 8043618171440365453450)) (node (lf 1531963) (lf 92366493253656) (lf 7674737348549831868472) (lf 1531963)) (node (lf 1108007568553853078) (lf 864793388137316410) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227422780) (lf 127550328922148) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 1044940128856637490) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 1135014320964337722) (lf 1098959680723877908) (lf 10773348921001831055364)) (node (lf 125357547602052) (lf 756690507358601244) (lf 125357547602052) (lf 125357547602052)) (node (lf 794719) (lf 7896161339924160348238) (lf 794719) (lf 794719))) (node (node (lf 10537246859) (lf 3408207) (lf 990902975072010314) (lf 10537246859)) (node (lf 15772016811) (lf 1135030264486920288) (lf 891820483057057828) (lf 15772016811)) (node (lf 12249052440094493409292) (lf 819747498674798632) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16577781927) (lf 882780300131205128) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 878297594512916496) (lf 8560036922513145774088) (lf 1220629)) (node (lf 103366442500244) (lf 981863889644388368) (lf 882808885621522480) (lf 103366442500244)) (node (lf 133605092909203) (lf 864786794020339758) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 1004406080929234964) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230805) (lf 1134996726765027356) (lf 8560036924712169029644) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 100060658843672) (lf 7453376421863937851452) (lf 9224227824150619963546)) (node (lf 696345) (lf 9298122885732774887482) (lf 696345) (lf 696345)) (node (lf 1056863) (lf 1004411579695415334) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 1004411581171810364) (lf 2617434119)) (node (lf 127005875314855) (lf 1135012667535679552) (lf 7674692292762348781588) (lf 127005875314855)) (node (lf 581701) (lf 837755300114546716) (lf 581701) (lf 581701)) (node (lf 1153045214564843680) (lf 8265105231896812109908) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9731956871) (lf 3244381) (lf 1044950575089516626) (lf 9731956871)) (node (lf 61026049810471) (lf 981863889643962384) (lf 846767993437683750) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 864783494948585512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960491) (lf 1098953083654234120) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295408773) (lf 1134996725959720976) (lf 990866690986606600) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 963849493148254224) (lf 990906273405468720) (lf 93696104730989123407757334)) (node (lf 6241820741) (lf 963865985285799982) (lf 6241820741) (lf 6241820741)) (node (lf 8121147479) (lf 990873288258060308) (lf 8121147479) (lf 8121147479))) (node (node (lf 270351) (lf 107213658914856) (lf 7231952416195958210572) (lf 270351)) (node (lf 12685107357) (lf 981890277923356696) (lf 8117477227315245695044) (lf 12685107357)) (node (lf 121510733439131) (lf 7896134310629814681664) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 860288695306485802) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2751602697) (lf 3424567) (lf 1004417079266902084) (lf 2751602697)) (node (lf 31338833174537) (lf 981897979403911246) (lf 9003056024455457079316) (lf 31338833174537)) (node (lf 663561) (lf 1134992876326453276) (lf 663561) (lf 663561)) (node (lf 1892547) (lf 9298167937122211463254) (lf 1892547) (lf 1892547))) (node (node (lf 82209907429036952849072140) (lf 3285391) (lf 7305541231908302716936) (lf 82209907429036952849072140)) (node (lf 35737416572945) (lf 7822176171160722800656) (lf 936842186350526506) (lf 35737416572945)) (node (lf 7583965261) (lf 7896161319033439420456) (lf 7583965261) (lf 7583965261)) (node (lf 7584210991) (lf 846753702135431180) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410069) (lf 116561319460888) (lf 8560136001704948105224) (lf 3825410069)) (node (lf 66524816023607) (lf 954848888546885656) (lf 7748524321546269409330) (lf 66524816023607)) (node (lf 134705007206597) (lf 864791191529979958) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255135803) (lf 103360468844580) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 95668451344430) (lf 7674737324360576057356) (lf 1237135)) (node (lf 516143) (lf 113257214492696) (lf 9003056057440805912656) (lf 516143)) (node (lf 68725718605901) (lf 9298167925027583557696) (lf 68725718605901) (lf 68725718605901)) (node (lf 8657838145) (lf 105015977410608) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 860290894866645042) (lf 1335431)) (node (lf 15100813457) (lf 878307492936286266) (lf 6936741465019331723284) (lf 15100813457)) (node (lf 614467) (lf 138546787516440) (lf 614467) (lf 614467)) (node (lf 121510733455517) (lf 117655797940300) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 11476787339) (lf 3260741) (lf 990900776048754758) (lf 11476787339)) (node (lf 1044936279962468488) (lf 117660831383638) (lf 127550328537124) (lf 1044936279962468488)) (node (lf 8634058124478159274122) (lf 6862972514117985091624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547845) (lf 1004384089891045384) (lf 16443547845) (lf 16443547845))) (node (node (lf 5570207763) (lf 3506557) (lf 846751500763168776) (lf 5570207763)) (node (lf 133603213631667) (lf 819734305072136208) (lf 846774590507466800) (lf 133603213631667)) (node (lf 102158438020456222141603906) (lf 819750797209681966) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332435) (lf 122605478903828) (lf 8255332435) (lf 8255332435))) (node (node (lf 18143888187405) (lf 107212853313564) (lf 666609713886167052) (lf 18143888187405)) (node (lf 32439015923739) (lf 837765192095219736) (lf 8560199078488010473528) (lf 32439015923739)) (node (lf 8120885333) (lf 864793390553235514) (lf 8120885333) (lf 8120885333)) (node (lf 16980599005) (lf 105014500917286) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 882806688410271800) (lf 4630683653)) (node (lf 30239724216359) (lf 927848738507571264) (lf 9002812830075578630164) (lf 30239724216359)) (node (lf 5839118407) (lf 783712102170083356) (lf 5839118407) (lf 5839118407)) (node (lf 1843423) (lf 8265105228598277226574) (lf 1843423) (lf 1843423))) (node (node (lf 702640716170477700) (lf 3162451) (lf 1044957722653294666) (lf 702640716170477700)) (node (lf 8633913991695749628042) (lf 138551552344176) (lf 1098986069003108388) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 837761894768394280) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121098345) (lf 909801897895477256) (lf 8121098345) (lf 8121098345))) (node (node (lf 10182728842672787832836) (lf 878307490117713936) (lf 7231889363602151653384) (lf 10182728842672787832836)) (node (lf 134153036513428) (lf 1134986279256686608) (lf 909834881834975280) (lf 134153036513428)) (node (lf 8929206032956583854226) (lf 963865983540887598) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724918087124272316500) (lf 891817739512496148) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 121506840682637) (lf 819747502097350696) (lf 8560054939110678544396) (lf 121506840682637)) (node (lf 68723839311931) (lf 100063611633688) (lf 7674755365147364638780) (lf 68723839311931)) (node (lf 8120967193) (lf 1008908579166224442) (lf 8120967193) (lf 8120967193)) (node (lf 974943) (lf 945860936248999974) (lf 974943) (lf 974943)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 990895278490615868) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 116559171977292) (lf 7305793440084505690132) (lf 8486322024707362447522)) (node (lf 7047094343) (lf 7896071240443822080028) (lf 7047094343) (lf 7047094343)) (node (lf 827459) (lf 981901274516242516) (lf 827459) (lf 827459))) (node (node (lf 13892706443) (lf 3318163) (lf 1098993765584724050) (lf 13892706443)) (node (lf 131403384971431) (lf 1134986279256260624) (lf 9002812839971183280166) (lf 131403384971431)) (node (lf 1712209) (lf 954855485617045544) (lf 1712209) (lf 1712209)) (node (lf 2056427) (lf 666609717040283660) (lf 2056427) (lf 2056427))) (node (node (lf 3691192343) (lf 107213658325016) (lf 7305712368694143107080) (lf 3691192343)) (node (lf 101717107859607) (lf 981863891657768976) (lf 1098999263142838320) (lf 101717107859607)) (node (lf 5704818709) (lf 1008901982096457774) (lf 5704818709) (lf 5704818709)) (node (lf 16577880247) (lf 1044957719029415956) (lf 16577880247) (lf 16577880247))) (node (node (lf 188431) (lf 864786796906020910) (lf 7305757406889440149516) (lf 188431)) (node (lf 16980123837) (lf 1135012667535654936) (lf 8560226106682844512324) (lf 16980123837)) (node (lf 120410684874907) (lf 8265096213702441074752) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 1004411579963850794) (lf 1958079) (lf 1958079)))) (node (node (node (lf 92918464454789) (lf 3277113) (lf 990899682979577924) (lf 92918464454789)) (node (lf 26940786647049) (lf 113262784806990) (lf 882796790993436708) (lf 26940786647049)) (node (lf 50033081294923) (lf 8043735265026314502172) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925283) (lf 1008926171352268890) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059469) (lf 3482023) (lf 666607514057605128) (lf 114908697059469)) (node (lf 11215908654132681310224) (lf 756683910288834576) (lf 7453313361573549899818) (lf 11215908654132681310224)) (node (lf 62127843418129) (lf 954855488033030184) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 891789698409218060) (lf 16040911055) (lf 16040911055))) (node (node (lf 3959660571) (lf 123156241842200) (lf 7674728314962298044424) (lf 3959660571)) (node (lf 35737953443865) (lf 85769960259608) (lf 9002956961756329164850) (lf 35737953443865)) (node (lf 1098999269653364932) (lf 963870381587398710) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980598971) (lf 108858027065380) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 837769597188259894) (lf 8560199054298754662412) (lf 1826959)) (node (lf 1564847) (lf 116555749425176) (lf 1564847) (lf 1564847)) (node (lf 68725987057749) (lf 954876376337989708) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304157438144) (lf 108858027065392) (lf 141304157438144) (lf 141304157438144)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 114362027737136) (lf 286725)) (node (lf 6509830173) (lf 107214598144054) (lf 747678904554389524) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 117655261069336) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718556749) (lf 113257751363660) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 92368641532038) (lf 3522875) (lf 1044957722250641476) (lf 92368641532038)) (node (lf 31339370061833) (lf 1008922875703066708) (lf 93461709930532) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 8043744272225569259548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852597349) (lf 1135030259722092640) (lf 7852597349) (lf 7852597349))) (node (node (lf 114909770817673) (lf 3309941) (lf 7305577260705321746440) (lf 114909770817673)) (node (lf 63225878470707) (lf 783705505100316688) (lf 9002857878166480322602) (lf 63225878470707)) (node (lf 123709085573265) (lf 981877085797302312) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577380161132323209296) (lf 945860934504169484) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12550643867) (lf 13087211544) (lf 7674737322161552801800) (lf 12550643867)) (node (lf 11511308765289750265880) (lf 864783491727163416) (lf 7748479288848530505784) (lf 11511308765289750265880)) (node (lf 1761367) (lf 1135007169977614390) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 114355585286180) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3178773) (lf 1004411580500721714) (lf 1335443)) (node (lf 352291) (lf 954870335869190202) (lf 828743699055116308) (lf 352291)) (node (lf 1728707) (lf 7084306414808068325404) (lf 1728707) (lf 1728707)) (node (lf 139103053717661) (lf 1135026961187029068) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 1155085) (lf 3244363) (lf 1098987173548294214) (lf 1155085)) (node (lf 10994520702000933650442) (lf 119859854573658) (lf 882806686598234148) (lf 10994520702000933650442)) (node (lf 42336231399437) (lf 8043564134837543878696) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927463) (lf 74773166424072) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 3473791) (lf 990866690986508296) (lf 14161191059)) (node (lf 12685041813) (lf 7896071233846752313360) (lf 1098976173398310960) (lf 12685041813)) (node (lf 120410953392339) (lf 837765195719196718) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 81370236190740) (lf 16443662515) (lf 16443662515))) (node (node (lf 51131384569869) (lf 981891931620196380) (lf 7674512144379207122956) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 981880382318559256) (lf 7305793462074738245692) (lf 94905178124558541550600218)) (node (lf 991319) (lf 102262098198586) (lf 991319) (lf 991319)) (node (lf 16980549853) (lf 860290894061338662) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 936849883938816056) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 1008911880586788928) (lf 7674674278363839266836) (lf 88859811120685952419553314)) (node (lf 118211393151111) (lf 7084369465202851627036) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194929471084095471648) (lf 981897975981359182) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 5301739535) (lf 3277145) (lf 1044949475577888848) (lf 5301739535)) (node (lf 12617859212) (lf 819734300642705424) (lf 1044949469739221028) (lf 12617859212)) (node (lf 131405666967751) (lf 9297996775047603634216) (lf 131405666967751) (lf 131405666967751)) (node (lf 15638249700) (lf 945830694914506760) (lf 15638249700) (lf 15638249700))) (node (node (lf 10182981046451145187332) (lf 981874338628845584) (lf 8560054936911655288840) (lf 10182981046451145187332)) (node (lf 65424767508531) (lf 927820696129224720) (lf 936857579513495600) (lf 65424767508531)) (node (lf 7852433491) (lf 1135002771931103278) (lf 7852433491) (lf 7852433491)) (node (lf 16443662549) (lf 1004413777510744084) (lf 16443662549) (lf 16443662549))) (node (node (lf 6936696433977169445004) (lf 878307491728326696) (lf 936825693676109836) (lf 6936696433977169445004)) (node (lf 1423205656064114716) (lf 981886979388424216) (lf 8117504244514963456060) (lf 1423205656064114716)) (node (lf 67626206978123) (lf 927847081589702720) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 1098983323579875366) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208417415) (lf 3326257) (lf 891820484734795844) (lf 11208417415)) (node (lf 26940786663461) (lf 123158389325900) (lf 9002893894868871446548) (lf 26940786663461)) (node (lf 663621) (lf 927827290380402716) (lf 663621) (lf 663621)) (node (lf 1892581) (lf 1135023662652325972) (lf 1892581) (lf 1892581))) (node (node (lf 9346855575561) (lf 3514795) (lf 1098999263142862940) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 702640711807500304) (lf 8560136018197622521894) (lf 8781505959233624260750)) (node (lf 6510223439) (lf 92367030419496) (lf 6510223439) (lf 6510223439)) (node (lf 16846250187) (lf 860280996711710732) (lf 16846250187) (lf 16846250187))) (node (node (lf 14429642899) (lf 102265520603160) (lf 7305739390291907379208) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 756690501989793816) (lf 7674692309255023198258) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 7084387493895012302902) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131113) (lf 105014769303588) (lf 8121131113) (lf 8121131113))) (node (node (lf 1319055) (lf 954858789453594670) (lf 7305793435686459179020) (lf 1319055)) (node (lf 2072765) (lf 123151745384472) (lf 9003056050843736145988) (lf 2072765)) (node (lf 9224371956382669815962) (lf 8265105220901695832128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 936842187357421610) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 122609640030256) (lf 1106053)) (node (lf 4362346513) (lf 1008913531129298998) (lf 882786895388770324) (lf 4362346513)) (node (lf 1153027620231151800) (lf 119854284357656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 105180088500219139439820828) (lf 1008922871206674508) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 5033271307) (lf 3408193) (lf 909835982755938374) (lf 5033271307)) (node (lf 101716168335497) (lf 1135023667417153620) (lf 103358119936036) (lf 101716168335497)) (node (lf 120410416439435) (lf 9298140883638609985564) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852564517) (lf 105014501302310) (lf 7852564517) (lf 7852564517))) (node (node (lf 936836693155233932) (lf 3539321) (lf 8559955857719852957704) (lf 936836693155233932)) (node (lf 12550856883) (lf 8264925050528321617936) (lf 7453376411968333201450) (lf 12550856883)) (node (lf 123159329751184) (lf 9298167911833444024360) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279995991730552880) (lf 1044940126306500620) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12550627467) (lf 783715955829489692) (lf 9002920909869565952008) (lf 12550627467)) (node (lf 106115288719529) (lf 963862685005709336) (lf 7674728341350577111096) (lf 106115288719529)) (node (lf 1108007568553951430) (lf 9298167919530025418806) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227619420) (lf 120959097602084) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 872488965) (lf 3326229) (lf 945860937054306354) (lf 872488965)) (node (lf 1466531) (lf 102265521045562) (lf 936830091722620948) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 8043537106642709839900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135028616763703452) (lf 8053981260) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 9887797112474035109892) (lf 3440973) (lf 936859779543466058) (lf 9887797112474035109892)) (node (lf 90068884532267569981440010) (lf 123158389456992) (lf 1098979471933243428) (lf 90068884532267569981440010)) (node (lf 51132727140365) (lf 9297942731852075089960) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911047) (lf 860290892048072712) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161240211) (lf 107212047581200) (lf 6789149491433807593480) (lf 14161240211)) (node (lf 16443220153) (lf 9298023783451228373008) (lf 990893079265738800) (lf 16443220153)) (node (lf 120410819158163) (lf 7896071250339426730030) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 860288693830090772) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736280076) (lf 107212853608476) (lf 909804095509135372) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 1135002771930857496) (lf 8117450201319434911804) (lf 7010609527555859234970)) (node (lf 8120967253) (lf 954865383637680186) (lf 8120967253) (lf 8120967253)) (node (lf 9445872513900345000124) (lf 1004410480183771174) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3260709) (lf 882810542942093372) (lf 1105927)) (node (lf 96218610196615) (lf 105564055994432) (lf 7231970434992514236436) (lf 96218610196615)) (node (lf 1035945575395639430) (lf 7084387479601361141788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714698912) (lf 1008919574282502222) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5301723143) (lf 3473755) (lf 990907379560972370) (lf 5301723143)) (node (lf 61026184060971) (lf 927820693310210064) (lf 7453250308979743342630) (lf 61026184060971)) (node (lf 131405532717199) (lf 7896071247040891846696) (lf 131405532717199) (lf 131405532717199)) (node (lf 15638249640) (lf 1044940126038065160) (lf 15638249640) (lf 15638249640))) (node (node (lf 10537312389) (lf 107212048302096) (lf 882780298319101960) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 954842293356625936) (lf 990902974870536240) (lf 93694038668630720082395158)) (node (lf 64327135158341) (lf 954858786567913518) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547861) (lf 945860935041040404) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117414155484147122316) (lf 1008898686447255592) (lf 7231925394598193938444) (lf 8117414155484147122316)) (node (lf 1548475) (lf 927847081589604376) (lf 8560181070686570725444) (lf 1548475)) (node (lf 104576584825608357357895706) (lf 105560633081920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 93464864096298) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122313) (lf 3309875) (lf 1004413780731969604) (lf 1122313)) (node (lf 31339370061863) (lf 138549404860492) (lf 8117513229723985657876) (lf 31339370061863)) (node (lf 565257) (lf 1008892084881031196) (lf 565257) (lf 565257)) (node (lf 1876131) (lf 981902374564741206) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398541) (lf 3309923) (lf 630578717038575624) (lf 44533509398541)) (node (lf 35737416622097) (lf 6862945479326081286160) (lf 9003056034351061729318) (lf 35737416622097)) (node (lf 53331750412305) (lf 927833889731887144) (lf 53331750412305) (lf 53331750412305)) (node (lf 16913350884) (lf 860285394758287372) (lf 16913350884) (lf 16913350884))) (node (node (lf 963870385950048390) (lf 10939367448) (lf 7305757404690416893960) (lf 963870385950048390)) (node (lf 1515577) (lf 864776894657298456) (lf 7748515314347014651954) (lf 1515577)) (node (lf 134704470319301) (lf 864791189114060854) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950943288) (lf 105015306240036) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269903) (lf 1008913530592428078) (lf 8117450174931155845132) (lf 1269903)) (node (lf 532543) (lf 963883575726948376) (lf 8117504252211544850506) (lf 532543)) (node (lf 68725987057755) (lf 981890279936835648) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034753) (lf 1098971775352168490) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 127550328922160) (lf 1597573)) (node (lf 12953329821) (lf 107214598504502) (lf 8560036929110215540756) (lf 12953329821)) (node (lf 1597507) (lf 123153356161048) (lf 1597507) (lf 1597507)) (node (lf 139103322218715) (lf 981902372551442508) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 10403029131) (lf 3522881) (lf 1004417079401119814) (lf 10403029131)) (node (lf 101166412513416) (lf 117658683834454) (lf 114354578391076) (lf 101166412513416)) (node (lf 981897982089117834) (lf 85769960947740) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638241477) (lf 630578720997998600) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3391869) (lf 74770012209160) (lf 1543675923)) (node (lf 16308986035) (lf 7084369458605781860368) (lf 8560199070791429079082) (lf 16308986035)) (node (lf 50033618231379) (lf 6863008546213539004462) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 1098955282677751820) (lf 7852679251) (lf 7852679251))) (node (node (lf 1286173) (lf 864780749122306076) (lf 9003001974662858768392) (lf 1286173)) (node (lf 33539064487979) (lf 92367030124568) (lf 8560181064089500958776) (lf 33539064487979)) (node (lf 9076798001593970114710) (lf 7822284280641524072506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675216444) (lf 134153237332004) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 1098983324385181746) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 105564055633984) (lf 7231925398996240449556) (lf 10773348921001831055364)) (node (lf 1026937276495052932) (lf 9297915703657241051164) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 778331) (lf 8043735292514105196622) (lf 778331) (lf 778331))) (node (node (lf 9731940485) (lf 3457359) (lf 1004423676739420234) (lf 9731940485)) (node (lf 12550758539) (lf 10939727984) (lf 909834881834975268) (lf 12550758539)) (node (lf 1695823) (lf 819747499211669544) (lf 1695823) (lf 1695823)) (node (lf 15503777959) (lf 891817738707189768) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496403) (lf 819744752043212816) (lf 9002758780282980319240) (lf 15944596496403)) (node (lf 134153036562610) (lf 1008885487811264528) (lf 936852081955274800) (lf 134153036562610)) (node (lf 8929206034056162730178) (lf 9298023799943902789678) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 882810540257738772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121506572230797) (lf 1135014318951071772) (lf 7231889365801174908940) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 954863182198259736) (lf 7674737350748855124028) (lf 9224227823600260169882)) (node (lf 8120868889) (lf 981886980865081402) (lf 8120868889) (lf 8120868889)) (node (lf 1007735) (lf 909832139229970470) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 909830485197799484) (lf 4765048839)) (node (lf 100617059360903) (lf 1135014321366990912) (lf 7748479269057321205780) (lf 100617059360903)) (node (lf 7047012421) (lf 837755300651417628) (lf 7047012421) (lf 7047012421)) (node (lf 843877) (lf 963886876006727764) (lf 843877) (lf 843877))) (node (node (lf 11745239183) (lf 3277149) (lf 1044950569250971730) (lf 11745239183)) (node (lf 91277957943850287122169870) (lf 1008885487810838544) (lf 936839987327270950) (lf 91277957943850287122169870)) (node (lf 8781650092566125297806) (lf 864783495485456424) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255266859) (lf 1098983321566609416) (lf 8255266859) (lf 8255266859))) (node (node (lf 954848892909928580) (lf 89620666875928) (lf 1044909887320358920) (lf 954848892909928580)) (node (lf 93696104730988573316399126) (lf 9298122862643030704144) (lf 1044949469739221040) (lf 93696104730988573316399126)) (node (lf 7852499029) (lf 963865985822670894) (lf 7852499029) (lf 7852499029)) (node (lf 8121147447) (lf 1004423673115541524) (lf 8121147447) (lf 8121147447))) (node (node (lf 778273) (lf 92369916461096) (lf 7453313345080875483148) (lf 778273)) (node (lf 16980091067) (lf 1008911876090232856) (lf 8560199085085080240196) (lf 16980091067)) (node (lf 138003542139083) (lf 8043708263219759530048) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 882810541734133802) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2751668233) (lf 3506487) (lf 945863686705791044) (lf 2751668233)) (node (lf 57728185999399) (lf 1008919577168183374) (lf 91262686642212) (lf 57728185999399)) (node (lf 7047094281) (lf 8043708243428550230044) (lf 7047094281) (lf 7047094281)) (node (lf 1892515) (lf 117655798153302) (lf 1892515) (lf 1892515))) (node (node (lf 82209907429036952849072136) (lf 3375473) (lf 7453115184498247565320) (lf 82209907429036952849072136)) (node (lf 62126769446953) (lf 7895963147455695224848) (lf 1044928579018031146) (lf 62126769446953)) (node (lf 5436448785) (lf 8043735271623384268840) (lf 5436448785) (lf 5436448785)) (node (lf 7449731119) (lf 882810539720867852) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410057) (lf 117658683621400) (lf 9002857859474782650376) (lf 3825410057)) (node (lf 31339772715033) (lf 963856087935844376) (lf 9002902918560800620594) (lf 31339772715033)) (node (lf 121510330671253) (lf 864791192066850870) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599027) (lf 107764957872164) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564823) (lf 107214061633582) (lf 8560181039900245147660) (lf 1564823)) (node (lf 1581247) (lf 113257751363608) (lf 1581247) (lf 1581247)) (node (lf 51133398229021) (lf 105561170247744) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050849) (lf 103360468844592) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 882810542271004722) (lf 1597575)) (node (lf 15101075617) (lf 102265520750650) (lf 7305676346494193844244) (lf 15101075617)) (node (lf 680003) (lf 138546787581976) (lf 680003) (lf 680003)) (node (lf 139103053766813) (lf 1135024762163740748) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 11476885643) (lf 3293509) (lf 1004423676470984774) (lf 11476885643)) (node (lf 1044936279962468488) (lf 1135024766928781398) (lf 882803388063301668) (lf 1044936279962468488)) (node (lf 44535388921925) (lf 7084333443002902364200) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 105012487553032) (lf 1892455) (lf 1892455))) (node (node (lf 5570453523) (lf 3539325) (lf 882780298319003656) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 7084387473004291375120) (lf 882803388063301680) (lf 8929061901273685835922)) (node (lf 102157552558725185994768402) (lf 819750797746552878) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 860278798225293332) (lf 7718199347) (lf 7718199347))) (node (node (lf 33537319477269) (lf 927831143905607708) (lf 6789068428839538032652) (lf 33537319477269)) (node (lf 67623924949035) (lf 864786790262095896) (lf 9002920936257845018680) (lf 67623924949035)) (node (lf 5839167513) (lf 864793391090106426) (lf 5839167513) (lf 5839167513)) (node (lf 16980598973) (lf 860285396503117862) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 891813887665029176) (lf 4630814725)) (node (lf 30239724199943) (lf 954868679756505152) (lf 6936804515414115024916) (lf 30239724199943)) (node (lf 47834057990151) (lf 7822203199355556839452) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827035) (lf 963883577471844430) (lf 1827035) (lf 1827035))) (node (node (lf 1171471) (lf 3227987) (lf 1098989367538212938) (lf 1171471)) (node (lf 12684976269) (lf 138551552344184) (lf 936857579513495588) (lf 12684976269)) (node (lf 100949364644900102929432590) (lf 7600896320263237877800) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528037642281) (lf 1004413776705437704) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980732527781374738436) (lf 89619861962768) (lf 7305676339897124077576) (lf 83418980732527781374738436)) (node (lf 134153036562580) (lf 7822347307946563190800) (lf 936856480001851440) (lf 134153036562580)) (node (lf 8929206034056095482002) (lf 981880382318805038) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798484) (lf 891794096455729172) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 103914386137229) (lf 878301994170105896) (lf 828739301008605196) (lf 103914386137229)) (node (lf 68723570860061) (lf 1135007169977434136) (lf 7748542341442337062972) (lf 68723570860061)) (node (lf 991257) (lf 9298167921729048674362) (lf 991257) (lf 991257)) (node (lf 909407) (lf 1004418176765280294) (lf 909407) (lf 909407)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 1044940129527726140) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 116561319460940) (lf 7674728321559367811092) (lf 8486285992611741450374)) (node (lf 5436399625) (lf 8265006121918684200988) (lf 5436399625) (lf 5436399625)) (node (lf 876647) (lf 1008922872280514644) (lf 876647) (lf 876647))) (node (node (lf 11745222791) (lf 3375457) (lf 1099000918718709842) (lf 11745222791)) (node (lf 855780147877691534) (lf 6198808649475800924176) (lf 7674674288259443916838) (lf 855780147877691534)) (node (lf 5436465229) (lf 963862685006004264) (lf 5436465229) (lf 5436465229)) (node (lf 1925323) (lf 105012755988492) (lf 1925323) (lf 1925323))) (node (node (lf 5838675991) (lf 95668450738200) (lf 8560090965708674318344) (lf 5838675991)) (node (lf 135802102669479) (lf 1008885488885170192) (lf 1099005860212703280) (lf 135802102669479)) (node (lf 7852433429) (lf 9298167915131978907694) (lf 7852433429) (lf 7852433429)) (node (lf 16577781975) (lf 1098983322371915796) (lf 16577781975) (lf 16577781975))) (node (node (lf 778255) (lf 878307492130979886) (lf 7674692288364302270476) (lf 778255)) (node (lf 12953559197) (lf 113254932774936) (lf 9002947964452679057476) (lf 12953559197)) (node (lf 9224371956933029675210) (lf 954868681635692608) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 909820588183773226) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 756683911430455428) (lf 3359035) (lf 990899676537126980) (lf 756683911430455428)) (node (lf 57727649128485) (lf 113262784872526) (lf 909818389160312868) (lf 57727649128485)) (node (lf 50032947060747) (lf 8265096193911231774748) (lf 50032947060747) (lf 50032947060747)) (node (lf 1990851) (lf 9298167939321234718810) (lf 1990851) (lf 1990851))) (node (node (lf 114908697059465) (lf 3506545) (lf 666607514862911496) (lf 114908697059465)) (node (lf 11216124826914795094032) (lf 9297915697060171284496) (lf 7674674290458467172394) (lf 11216124826914795094032)) (node (lf 7584096337) (lf 9298113868637915480104) (lf 7584096337) (lf 7584096337)) (node (lf 16040911023) (lf 1004411577950584844) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107144219) (lf 123158389325848) (lf 8117450172732132589576) (lf 6107144219)) (node (lf 66524816023593) (lf 1134992876326060056) (lf 9003001997752602951730) (lf 66524816023593)) (node (lf 990909030104334484) (lf 981884780365316150) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315739) (lf 122608834625572) (lf 16846315739) (lf 16846315739))) (node (node (lf 8191210140627507527822) (lf 878304194132918326) (lf 9002920912068589207564) (lf 8191210140627507527822)) (node (lf 1581121) (lf 116556286296088) (lf 1581121) (lf 1581121)) (node (lf 53332555767837) (lf 963883575726948428) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162371) (lf 122608834625584) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 114355585286192) (lf 155655)) (node (lf 2214797329) (lf 927841589735833654) (lf 801722100888141844) (lf 2214797329)) (node (lf 96718788228421268288176160) (lf 117655797940248) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 51132995575837) (lf 1135020364117164108) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 92368641532036) (lf 3277117) (lf 1098986074036666436) (lf 92368641532036)) (node (lf 57728186064937) (lf 1008922877850550356) (lf 909820588183601188) (lf 57728186064937)) (node (lf 99740291233316286277107722) (lf 8265105201110486532124) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7047258181) (lf 1135030259722158176) (lf 7047258181) (lf 7047258181))) (node (node (lf 720655664502898824) (lf 3342709) (lf 7453151213295266594824) (lf 720655664502898824)) (node (lf 11289668611578869858322) (lf 7822203192758487072784) (lf 7305793452179133595690) (lf 11289668611578869858322)) (node (lf 15034097870) (lf 9298140890235679752232) (lf 15034097870) (lf 15034097870)) (node (lf 13577380161132323209264) (lf 945832893937762316) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14698127515) (lf 138551552344088) (lf 8560181037701221892104) (lf 14698127515)) (node (lf 11511308769138242289688) (lf 92364077334552) (lf 8117414170323392626744) (lf 11511308769138242289688)) (node (lf 5839151175) (lf 954863184614424630) (lf 5839151175) (lf 5839151175)) (node (lf 9298289549712696230074) (lf 115461539381284) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597587) (lf 3195157) (lf 1004413779524010034) (lf 1597587)) (node (lf 417827) (lf 981891933633462330) (lf 846758097833033748) (lf 417827)) (node (lf 1613893) (lf 756690504405811228) (lf 1613893) (lf 1613893)) (node (lf 1135030266232520916) (lf 123152819290188) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 42333143965709) (lf 3260747) (lf 1098987168514957382) (lf 42333143965709)) (node (lf 10994736881380318601250) (lf 119859854639194) (lf 891813885987192868) (lf 10994736881380318601250)) (node (lf 51132458688525) (lf 8264925063722461151272) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577798375) (lf 860285394489851912) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3506559) (lf 1044909887320260616) (lf 12013723795)) (node (lf 16443220147) (lf 8265006115321614434320) (lf 882806686598234160) (lf 16443220147)) (node (lf 133605092925651) (lf 837765196256067630) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 860285395295158292) (lf 16577880275) (lf 16577880275))) (node (node (lf 85835946946058649289785356) (lf 1008895937198424092) (lf 747674506507878412) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 1008901980485435416) (lf 7453367414664683094076) (lf 103916399648939)) (node (lf 712729) (lf 102262635069498) (lf 712729) (lf 712729)) (node (lf 16980549821) (lf 1004406082137194534) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 990896933730746424) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 1008913531800387648) (lf 8117396136133673811988) (lf 88859811084653856798556166)) (node (lf 1035945575865442498) (lf 819740899189112860) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 141302345474257) (lf 981897976518230094) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 3154239499) (lf 3293529) (lf 1044949469739343952) (lf 3154239499)) (node (lf 1433647) (lf 837748699420622864) (lf 1044956066809085988) (lf 1433647)) (node (lf 114912858267791) (lf 864783492532666408) (lf 114912858267791) (lf 114912858267791)) (node (lf 128108541542568) (lf 990896930509520904) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10537312403) (lf 1008895936393117712) (lf 9002776794681489833992) (lf 10537312403)) (node (lf 65424767508519) (lf 9298086833846011674640) (lf 990900775847247920) (lf 65424767508519)) (node (lf 5704933397) (lf 927837188266770478) (lf 5704933397) (lf 5704933397)) (node (lf 139104664461525) (lf 936853735786283028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117288054694580748428) (lf 107213658619944) (lf 945832893065068556) (lf 8117288054694580748428)) (node (lf 1423205656265465884) (lf 102262634922008) (lf 8560226102284798001212) (lf 1423205656265465884)) (node (lf 51133398212635) (lf 954868679756578880) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 1098969576328912934) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355901063) (lf 3162419) (lf 1004411581708681284) (lf 13355901063)) (node (lf 31338833174565) (lf 10939662412) (lf 8560181044298291658772) (lf 31338833174565)) (node (lf 7047094341) (lf 954848888547278876) (lf 7047094341) (lf 7047094341)) (node (lf 1925349) (lf 1135023662652391508) (lf 1925349) (lf 1925349))) (node (node (lf 26939175854093) (lf 3539297) (lf 1099005865245966440) (lf 26939175854093)) (node (lf 35737416622121) (lf 8264843985735028801552) (lf 8560172046994641551398) (lf 35737416622121)) (node (lf 7583965263) (lf 1134999473396219944) (lf 7583965263) (lf 7583965263)) (node (lf 15772246187) (lf 765688908842614796) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159239) (lf 107214866432024) (lf 7674674271766769500168) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 783712100156669976) (lf 7305793456577180106802) (lf 9076653869361651925142)) (node (lf 121510330785989) (lf 837769591349788726) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 93464864047140) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1564833) (lf 981880387217866798) (lf 7453367388276404027404) (lf 1564833)) (node (lf 16980091037) (lf 7516815384) (lf 8117504250012521594950) (lf 16980091037)) (node (lf 1810525) (lf 963875880890449984) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 1004418177033715754) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 120959097602096) (lf 1138821)) (node (lf 6509830161) (lf 100066497790006) (lf 936830091722522644) (lf 6509830161)) (node (lf 9445602264933595545760) (lf 119854821228568) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 105181121531399715726983196) (lf 116555749425228) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 5033517067) (lf 3440961) (lf 1004413780866187334) (lf 5033517067)) (node (lf 128105521160359) (lf 981902379597906006) (lf 107756703318052) (lf 128105521160359)) (node (lf 129206509461643) (lf 1008892085954936860) (lf 129206509461643) (lf 129206509461643)) (node (lf 6778560549) (lf 105014769737770) (lf 6778560549) (lf 6778560549))) (node (node (lf 936836693155233928) (lf 3187075) (lf 9002677715489687502856) (lf 936836693155233928)) (node (lf 12282388627) (lf 783705507516235792) (lf 8560181056392919564330) (lf 12282388627)) (node (lf 123159329751184) (lf 92367030714408) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577380161131920359472) (lf 1044912086343999500) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14698111115) (lf 819744752848519196) (lf 8117504215927661133832) (lf 14698111115)) (node (lf 12953526441) (lf 981877083783626776) (lf 8117450199120411656248) (lf 12953526441)) (node (lf 999917328870719638) (lf 100063612108854) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227619388) (lf 120952655151140) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 990896933328093234) (lf 1409359877)) (node (lf 1315073083908046852) (lf 107214866874426) (lf 990873288056373268) (lf 1315073083908046852)) (node (lf 125358554259650) (lf 8264898035527627112476) (lf 125358554259650) (lf 125358554259650)) (node (lf 1135030266232471708) (lf 138546787516492) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 86321394720907) (lf 3457357) (lf 945866978798223434) (lf 86321394720907)) (node (lf 12550791339) (lf 123156242038880) (lf 936852081955274788) (lf 12550791339)) (node (lf 51132458639373) (lf 7084369471799921393704) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911015) (lf 846751503112175624) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 6936723444023752441864) (lf 14161436819)) (node (lf 16443187349) (lf 927820693310636048) (lf 1044936275599491120) (lf 16443187349)) (node (lf 133605361377491) (lf 8265006131814288850990) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 860290892853379092) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736230924) (lf 89620667629596) (lf 1044912086343516172) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 837769590141796376) (lf 8560172059089269456956) (lf 9224227824150620029098)) (node (lf 6510256153) (lf 9298113878533520130106) (lf 6510256153) (lf 6510256153)) (node (lf 1056891) (lf 891817740720455718) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 882808887433527356) (lf 2617319431)) (node (lf 127005338443943) (lf 107215269593152) (lf 7305757411287486660628) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 7822257242551085383708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564941984) (lf 113257751642190) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5301985295) (lf 3490139) (lf 990907373118521426) (lf 5301985295)) (node (lf 61026184060967) (lf 954842291477086224) (lf 801731996492890150) (lf 61026184060967)) (node (lf 131405532684431) (lf 8043645199630836695080) (lf 131405532684431) (lf 131405532684431)) (node (lf 15638233256) (lf 1044909887320743944) (lf 15638233256) (lf 15638233256))) (node (node (lf 117108525670533) (lf 89619862323216) (lf 891787497708060680) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 8265105194513416765456) (lf 1044946171204288560) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 9298113871936450363438) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 945837291984273428) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414157133615890572) (lf 1008913530189774888) (lf 7305712370893166362636) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 954868679756480536) (lf 9002902928456405270596) (lf 12685107357)) (node (lf 121510733439179) (lf 105561169952832) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 860285396771553322) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541666230281) (lf 3326259) (lf 936856487451033668) (lf 22541666230281)) (node (lf 26940786663433) (lf 138551552344140) (lf 9002956945263654748180) (lf 26940786663433)) (node (lf 7046995977) (lf 85769423781916) (lf 7046995977) (lf 7046995977)) (node (lf 1925351) (lf 1008923971792142422) (lf 1925351) (lf 1925351))) (node (node (lf 82209907356971112272592904) (lf 3342691) (lf 6272523563778688778248) (lf 82209907356971112272592904)) (node (lf 62126769446959) (lf 7084306408210998558736) (lf 846770192460939306) (lf 62126769446959)) (node (lf 62127843434513) (lf 927833890268758056) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 860288693293219852) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 13086851096) (lf 7674692286165279014920) (lf 31337759285257)) (node (lf 35737953558569) (lf 85767007469592) (lf 9002893911361545863218) (lf 35737953558569)) (node (lf 117112149942421) (lf 7822284278442500816950) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 105015708942372) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 95668451278894) (lf 8560172032700990390284) (lf 1564827)) (node (lf 516155) (lf 981897974504865816) (lf 8560226109981379395658) (lf 516155)) (node (lf 53332555816989) (lf 1008911877164236864) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 105015306240048) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 134153237332016) (lf 1138823)) (node (lf 15100813469) (lf 1135014320695902262) (lf 9002758786880050085908) (lf 15100813469)) (node (lf 565315) (lf 1135030259721961496) (lf 565315) (lf 565315)) (node (lf 123709890977949) (lf 1008923970718318668) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 11476770955) (lf 3547567) (lf 945864786217418822) (lf 11476770955)) (node (lf 127555698237606) (lf 117660831318102) (lf 115454224236580) (lf 127555698237606)) (node (lf 1053955576127045770) (lf 1134992876326748188) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007269) (lf 860268901815189512) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 3416479) (lf 801715503818375176) (lf 1812111379)) (node (lf 16308920467) (lf 7822239221555506102288) (lf 9002920928561263624234) (lf 16308920467)) (node (lf 63228026216531) (lf 7084369475098456277038) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 105013292859412) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944730714125) (lf 878307490923020316) (lf 9003056017858387312648) (lf 15944730714125)) (node (lf 67624059232307) (lf 1134999473395925016) (lf 7674755362948341383224) (lf 67624059232307)) (node (lf 6510272597) (lf 7896071256936496496698) (lf 6510272597) (lf 6510272597)) (node (lf 14020102025498824769596) (lf 134148203995172) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 860290895269298232) (lf 4630618117)) (node (lf 1315106069256880132) (lf 105558217089088) (lf 7305712375291212873748) (lf 1315106069256880132)) (node (lf 1026937276495052932) (lf 6862972507520915324956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 778327) (lf 8265096221399022469198) (lf 778327) (lf 778327))) (node (node (lf 10537279629) (lf 3490127) (lf 1044946177043005514) (lf 10537279629)) (node (lf 15772115115) (lf 13087211632) (lf 936856480001851428) (lf 15772115115)) (node (lf 44535523139655) (lf 9297978760649094119464) (lf 44535523139655) (lf 44535523139655)) (node (lf 9076870068535266164902) (lf 891787499385962504) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944596496389) (lf 837759150552727568) (lf 765686706665242632) (lf 15944596496389)) (node (lf 1098981675520901268) (lf 79172354015248) (lf 990895278289027120) (lf 1098981675520901268)) (node (lf 8043744303020015894674) (lf 927837185985052718) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250681444) (lf 882786897200971796) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88521223348365) (lf 783718705078321192) (lf 7305676342096147333132) (lf 88521223348365)) (node (lf 1548349) (lf 1008906378532012056) (lf 8117459208518689669180) (lf 1548349)) (node (lf 991329) (lf 981886981401952314) (lf 991329) (lf 991329)) (node (lf 1007727) (lf 1004413778718703654) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79187223900077411688054791) (lf 3162411) (lf 936853738470637628) (lf 79187223900077411688054791)) (node (lf 127005875364007) (lf 113262784528460) (lf 8117414150532183326740) (lf 127005875364007)) (node (lf 4765294601) (lf 864776895462899740) (lf 4765294601) (lf 4765294601)) (node (lf 876645) (lf 963886876543598676) (lf 876645) (lf 876645))) (node (node (lf 13892722831) (lf 3293533) (lf 1044957723190165586) (lf 13892722831)) (node (lf 91277957943850287122137102) (lf 79172353589264) (lf 1044926379994775590) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 9298023796645367906344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7181262891) (lf 1098953083654496264) (lf 7181262891) (lf 7181262891))) (node (node (lf 1237015) (lf 85766403489816) (lf 1098953083654111240) (lf 1237015)) (node (lf 101717107957927) (lf 8265123208911926280208) (lf 1098992666072973360) (lf 101717107957927)) (node (lf 6241820693) (lf 981880384332185646) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 1044940126843371540) (lf 7986667575) (lf 7986667575))) (node (node (lf 221199) (lf 107213658980392) (lf 7674674273965792755724) (lf 221199)) (node (lf 1581245) (lf 105560632983576) (lf 7748569367438147846212) (lf 1581245)) (node (lf 121510733373595) (lf 927847083871420480) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 882798991828877354) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79790579942186610048679940) (lf 3522871) (lf 945863680263340100) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 1008919579315667022) (lf 828753594659684388) (lf 57727112241161)) (node (lf 860169) (lf 8265069172313467502620) (lf 860169) (lf 860169)) (node (lf 1990891) (lf 1135024762163953750) (lf 1990891) (lf 1990891))) (node (node (lf 82209907429036952849055752) (lf 3408241) (lf 8117197971152999383048) (lf 82209907429036952849055752)) (node (lf 62125695639569) (lf 8264898028930557345808) (lf 6936777505910978658346) (lf 62125695639569)) (node (lf 62128917192781) (lf 8265096200508301541416) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943823) (lf 882782499154460684) (lf 16040943823) (lf 16040943823))) (node (node (lf 84626873552489231146975240) (lf 117660831105048) (lf 7305793433487435923464) (lf 84626873552489231146975240)) (node (lf 66524279136297) (lf 981870486713761816) (lf 9002920932959310135346) (lf 66524279136297)) (node (lf 134705007206549) (lf 9298023804341949300790) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599019) (lf 107758515421220) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826967) (lf 1135002774548742190) (lf 7674755338759085572108) (lf 1826967)) (node (lf 1564859) (lf 963886874261880856) (lf 1564859) (lf 1564859)) (node (lf 68725718605853) (lf 1135012667536048192) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050817) (lf 107764957872176) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 882803389875388466) (lf 1204363)) (node (lf 1008911880453062800) (lf 107214866579514) (lf 7453250299084138692628) (lf 1008911880453062800)) (node (lf 1614019) (lf 6420223628153316507676) (lf 1614019) (lf 1614019)) (node (lf 139103322218709) (lf 1008926169741606988) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 13624369291) (lf 3342661) (lf 1044943978019749958) (lf 13624369291)) (node (lf 127555698237576) (lf 1008926174237950042) (lf 891810587452260388) (lf 127555698237576)) (node (lf 51132727140427) (lf 783718699239850024) (lf 51132727140427) (lf 51132727140427)) (node (lf 7047274567) (lf 860278797419986952) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 3359103) (lf 891787497707962376) (lf 10134659219)) (node (lf 12685090995) (lf 837748703044780048) (lf 936846584397054000) (lf 12685090995)) (node (lf 102158438002440724053245970) (lf 7084387489496965791790) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 1004393986301149204) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537050976269) (lf 927848736091652124) (lf 6936642381429482881036) (lf 33537050976269)) (node (lf 94902964506261946789871642) (lf 95662612267032) (lf 8117504242315940200504) (lf 94902964506261946789871642)) (node (lf 794711) (lf 9298023806540972556346) (lf 794711) (lf 794711)) (node (lf 17249050869) (lf 1004400584578973734) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 1004411580903374904) (lf 9463472261)) (node (lf 56628540203047) (lf 954870336271843392) (lf 7231952420594004721684) (lf 56628540203047)) (node (lf 56630687883271) (lf 8264925057125391384604) (lf 56630687883271) (lf 56630687883271)) (node (lf 1827031) (lf 963883578008715342) (lf 1827031) (lf 1827031))) (node (node (lf 1140973579) (lf 3277139) (lf 945870277333106768) (lf 1140973579)) (node (lf 1548459) (lf 702640708586242064) (lf 1044943972181000228) (lf 1548459)) (node (lf 114912858300615) (lf 7822257249148155150376) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584161833) (lf 936853734980976648) (lf 7584161833) (lf 7584161833))) (node (node (lf 10182981046451145187346) (lf 927831143100301328) (lf 7453250292487068925960) (lf 10182981046451145187346)) (node (lf 1499191) (lf 7896134284241535614992) (lf 990899676335603760) (lf 1499191)) (node (lf 1744981) (lf 1008901980485681198) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250566740) (lf 1004411578487455764) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 121506572181645) (lf 837761900606865448) (lf 846753699786522636) (lf 121506572181645)) (node (lf 68723839311901) (lf 864793387331960856) (lf 8117477222917199183932) (lf 68723839311901)) (node (lf 12691900407449786155032) (lf 102262635364410) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 115457138689183988937637950) (lf 990896932522786854) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 1044938474623066172) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 117660831105100) (lf 7748515297854340235284) (lf 8486322021408760414342)) (node (lf 860231) (lf 864776897878818844) (lf 860231) (lf 860231)) (node (lf 942183) (lf 1008922872817385556) (lf 942183) (lf 942183))) (node (node (lf 13892706439) (lf 3408225) (lf 1044956066809110620) (lf 13892706439)) (node (lf 1071961176664260774) (lf 6420169578360718196752) (lf 8560118003799113007142) (lf 1071961176664260774)) (node (lf 53331750412365) (lf 981877083783921704) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925291) (lf 76972189581324) (lf 1925291) (lf 1925291))) (node (node (lf 5838659591) (lf 107214061027352) (lf 9002812823478508863496) (lf 5838659591)) (node (lf 100617327796375) (lf 1008885489422041104) (lf 6936804531906789441586) (lf 100617327796375)) (node (lf 64327672045637) (lf 95665565597742) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 1099000914557960212) (lf 16577781943) (lf 16577781943))) (node (node (lf 86441664369572614215221262) (lf 95668450983982) (lf 7748479264659274694668) (lf 86441664369572614215221262)) (node (lf 16980123837) (lf 116553870311448) (lf 9002956971651933814852) (lf 16980123837)) (node (lf 8191345281055680184474) (lf 954868682172563520) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 909832139498405930) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79174032212100) (lf 3391803) (lf 1004423676336767044) (lf 79174032212100)) (node (lf 31338833158153) (lf 1135020366734786638) (lf 936839987327189028) (lf 31338833158153)) (node (lf 58829040082955) (lf 954848890426392604) (lf 58829040082955) (lf 58829040082955)) (node (lf 1990819) (lf 119854821408858) (lf 1990819) (lf 1990819))) (node (node (lf 88520417976457) (lf 3539313) (lf 6789068426640514777096) (lf 88520417976457)) (node (lf 11216124835161333628944) (lf 6715398548333900709904) (lf 7231970447087142141994) (lf 11216124835161333628944)) (node (lf 6510223377) (lf 963862686750916648) (lf 6510223377) (lf 6510223377)) (node (lf 16040714415) (lf 909832137485139980) (lf 16040714415) (lf 16040714415))) (node (node (lf 6107389979) (lf 10939662360) (lf 8560172030501967134728) (lf 6107389979)) (node (lf 66524816023577) (lf 783718697226534936) (lf 9003056040948131495986) (lf 66524816023577)) (node (lf 1098999269653364884) (lf 1008906378532192310) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315707) (lf 111063492804644) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214830105) (lf 864791194952532022) (lf 8117504218126684389388) (lf 2214830105)) (node (lf 35738222010417) (lf 1135023662652096536) (lf 35738222010417) (lf 35738222010417)) (node (lf 68725987057741) (lf 981897974504865868) (lf 68725987057741) (lf 68725987057741)) (node (lf 3219847) (lf 111063492804656) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p36455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96e114825a84c308a4130453d884a14f229bc4250a6d09661148258889b108422645958c7e16522c9c63f0b25164631f859086c70fe41b1436787f20d9a18ec22d06390aee11582ba889f1084227444b8842112a223c421088d11262108448892f108c24b44998846126229dc4250a75163631f858c8b1f18fc2c7440d87ea1032207c3f5081d102e1fa840a8c9f18ec32745e58c7a17922f0c63d0bc1177e31e85de8bc718f42f153ff88464ffa326c63b0c99192e31d864a8ca318ec32854e9884253a2a62c4252989525610a9494a87b18fca1e544b87f2512aa7ec047283150c61149430a9f7012445f54f9821e018412e54f792021cea418c90b10610b8612c825f0d5e0b82a7ac2dd01ba035403e4873921621caa79c06103f950a6a148308a9e31cec44e8904a9df085420854ed90562412a75c18f010d53a603486b5089d539e06e80d90051539630f864ea9c748bc99b819f239153862a2855d0ab2497aa6fc7790c3a1eb2a6ec2030772536e0bd81aaa21703440fe50f78d221b2a41dc897107514560bf87730a2a172a878c77b075d10d60218434976316d42d6859b18052e065d890f1170a0dcc5c050f186fe0de46574bb187020ddc1be8bb0a1d743c487b81a3034a43aa87bd10b033e43daa67c6ab0d8d43c688090f1034245c29efd2650a8e4f7a65accb5299d5366212841f0b015346a6889b0a9af060c05981c49b6337a41dc8db0a9ab2fa40538ad8a9a72f641dc8bc6a9a3293c1dc8a309aeb108c373868087630fdc1d84cb59aea0dec1b88cb49aeb33541ba8d74a99f2eec5ca836f17b15336092853aa997005400e807ca9930c7401482b9031a0ecaa63c05d04bd531631e863f0a69530e35986af0fb9530615783ae8613089c18454bf85e234ca29cc425024a14e2a5ec77b076152ee6e78c710772369aa5cc7f7081d52de2128538901f236c407541b84521aac12d485fa836217aa5ac0c305ad0ece1fb83b2a9670fdc3bd83b2a96306140e554af842602dc08642e387f60b8aa56c3f5042a102aa55c2df29531bf437c86808557089404582aa88271fe420953d3895a12ac25093d2a43348940b89148a27344e40b89218a94f1f8c3c854a5844a023c155489d91b62272a51c11b00721544a1f9439028120ae46d882aa943227c416c8891059502635a940889ab18ec28280d709a9527e1fa87f9043a103aa4ec7f9043a1042a4dc6f307e60bc406182d4a9331f8c3b785f30f261c2c47bc915122e23daa4bc0d5021952561f094938fee1042a48c7e70809523e31987ef0a061912a46c21908214fde05b80b327ee0184014548b90ae211aa44c4210c8218fc2275487843651da329c7f90ca552160b8855d0281520e04782a890cf0ac415984988223243c433410b82220794085548185d60bd458146538c760874329547f81ae0422a3ec12f0a790d461f88350a8bf0fb4a2f546981321252a30c3ed0fde5184a34888b28f7248442f41a98c6619140d4947991be20de48b88368eef1ddc3ba8680a8ef03540875475a52a4b54134915084bb08a412e54738132125aa04c229281151c61fa8412a8df1a4c363546d82fa1732a35c6f305d61c32a34c6f304760b5aa12c64101c25092a33c099093114ae3be852b0bc15196319821128be1914a31c89311c72394471546187e20dbca2fc211081151761f8823b0de60b5c0ed8352a8b718ec310864e8867012421941cf81aa086408341cd839a07840e742358d1208d2a2cc09d0cea19cc33782bb031200a2a2bc849101b2444406545582020202a29c1010175514613e8232a89f19ac332844a846f088401a8236a89b088411b544b8ec205ac1b354498046003c2195447802e003ca22c10100fd510e345803b0aca10b2a20c5510236050aa1fc68d046d50f63b0816b0b2150ee0a19439909a20a647988289147228c4878812a86f011c219543583ca078c17187d306d1021e3bc85e0810b021c0068084a86718ec329542f884650baa18c6ab051e0d6c032825ea85f1b9c0508496a85b1e0c1d7542b8242047c0fe542990ce243c4805427883e1a6421954258dfe1352a11c3fb05c1508632086ff09b14fde0d881b7016607f408f8229017600a40d881b727ed507e32084d4a837248447a48f1921e228a002c00500021a8412348af91f622ba45fc41f2835215e48788569007200c45f47ff8ffe23c2434c8a5121222f242ac855122221a2a0ec91110a9506e34d8579086d506620f869508650b761fd82dc9153107c2194807900e22a2a0bc85512222162429c90f10a55056435885b9212216aa09c8e1103f23ec40f541182ca05a4014540f82ce058c014441187ea1042a06c779030e1782a05c0c305da03d2a04c06904bd501e43e89211225101e1f68406a80b01e403d8028a80716bc2d68597180d4e660f181eb03954e2e9c5938f094a4e629c5c4a7095e4e2aa00cbe91c52168c70d53ff8306061c24c494d83ca07b40e54233844208ca499c933149624ec17889dc926724cc4f882ed12994ff617782f916012d0e5a193fb89e613f42738e0096872d0c71384ff166d2d0e27884f509ba2d0a499c2ef05f224ca9fcc06127ef01940fe526d85de0be45885199808e10da876c5430aa649b2016d0ed27ee00b40189198a7ef43b487d803521d543b60178033007243b29fac2110809) (ReplayFast.packedGroup 6 0x61c30b81caaa270844a8955bd84361fd4a194319856a0c62addd191224609ac89855b99196237aadbc4072b6b06b4ad9c839112556c637880c528b954ce3fa9532ab5f5604157841103c20794abe55ad8f9a551a18cc319005156aea02818128560712a8bc7f52a2d060e0c08183280956a615794b2ab4f0a84abcc17b2af156960c08183005155e61de9578a9270864a4955a3903e20f2459c8cb1165568647a870aab3f1afc0398822ab3b06040a481c8ab3747248e084a3238556663ac87dcab2f11ecacac6f509751ca639487dc8fff1ffc42455938f8a0b8aabfc1852afd564602f807eab1f563c25784a72675563e99f84a526995636423944cab17030c379945cab130abcaa381ed2965561e0bd83b9035956161df87e7080d52161009583077a5212ac1c6030fca1912ac0c2af0f821f141d981ed2a8d55fe157957daa8e55ee3e683b2aaf31dc41d255778fce55d620395738f2655c6479888caadf02f40eb870eaadb011c21855458fe25512ab5c1d72a9d55a6428889eaacf185432755658ee611ec2e6556380f602d40855561a81e0da2aafc0cf0979557626d864aaab71e142f2555984720d4aaabc2c30215555605a80b1005152163b886030fca5212aa9c2ed0186553aaa8c0450175553e203951b01e55536069810eaa971bcc1779544aa930354aa3c2af28455516a8f9543aa121c2aaa0c7e30c1605f43b7847b0f2654942e6553f8f2620ee41d891caa7b05fc3b983a4aa770354a57553980ba0972a9bd4850c8954d634c842eaa67085c3118650aa631aa4268552f842e50caa96c1870bc554ae35a844caa5307b408455278ede1732a92c8891235548e0c887850bc5548609c81aa8f631f4c2c9470f874a0a84a1147098e1e1ec4384551f840654763f88406aa372084449551981aa508aa8bc6232a0554563f98406aa271fcc2039463a8c61912a88c8f90e19543e99f84ab239154360d694790c89542e3bc85e2aa13225447f55078436193aa82c21b2865540e10b864eaa03519404054e58c8a532647188fca9831bfca1154b58dea0b5aa55c695085d208e07a88230e19528e401889a8b971dbc2e5549191e623aaa42c79311e6237aa41d41301e9520613b929a88270fd4209546d842a51c2a32c05900b607f2a30c1df11d15176079870b1047208c47f54558ede2422a28c0d905b950fe44288e6a86b0a841d2540b845a53229fbc04527ed0b8611482e0a7eb0feca5541a9840a06a29efc2eb28b932d6a7093de925300bca42492785ea5182492c3ed28c9248e31d94e48a2b18d428a492187e652d248fc3fb2981245e5c08cb4922b0bdca40491187da5242487c2212945242e36b948290cf108c43349098c6a51b2481c1e7286923ee01c943e91cb1a34a264235844208d246dc03f28a9233e3449450860f089c183422f844208ba204c3ed08110b561f982d4854f089415342ad844a0ab2154c2250551122620d8488912f0834a0546458c6619121a9c3f106a509261118248848b088c12242478446091a121c22304850b5e1f982d6890b106c242435587e20d521a7c3f1069d0d361f8834c87430fbc1d04231844208c2152c22505490c2e113830a8a3f0fb49fa440587da1012201c3ed080510b620b842c8883107428f44198832110228dc41d0a35148e20e85228a3b107428e45c98c6a17222e6c6350b9912ee31c84ba9023225c4084895912e2252442c897110921de44b88769047225c41141df91ca077a41cc8e5107122c647288b0916f239445b488991ca233a410c8e5104120ce472883280172224005486591122192428c88910a12066444881890df2224437480591b6201246bc8db11ad231e46d88c6902f236c40b48c191b62302048c8fb012123e647d88f8916b23ec45a40579216015a479c9171229232e48b88ca90ff245c43f484592422112404c9211011232649088c890fb248443e4871924221c2477c8f31205235647988d4918b23cc462488791e6221a43dc8f310f5234e48488d2914b242445248639212218a40ac909102921e648888789087243c42147fd921e1ff245dc90f11751efe49287be91db24a43df48eb92461efa474c9270f7d211648f87be8cc723ac331484391d2198a420c8ef0cc520fe476866283bf210c0ef483d9082077a408c84503bd202e41f81de901320f40ef40919022024202bc80b00ad002e404800a900b201400548019002002a3fec7fd001553fe0248575086d0e7e1f7839e87470fbc1d143a587de0e922e5c6350b9512f631c84bc8907106c24144878836121a290c41d0a4143b62ad90eca9d718f4a7550f187ee43c221ac41f0869021e31e8086a9730fd4a5c4413843a104aa63c229298d466620f91989aeb08ac6ba54bd87ee52f2a66c4252999523e107948ea8bf1fcca2f54a58dae5292a34c42328d151f6397947ca8cf108ca335443882e510aa2dc21728b5513e02f944ea8e7108ca394433883e10caa1bc41f286d14ae31e852aa85b0fdca16540d8c3a503216fc3fb05bd0b961fd82e489b3190426c45dd8c7a1772218c41f086110de20f8436885f107c217449b8846126a24ac4230929124e211849289a7190426944d18c82134226bc64109ad0d961fc836486d30fe41b4436b87f20daa29ac4250a690ed61fb83b4875f0fdc1d743ad87ee0eb212fc22904bd)) (q (ReplayFast.packedGroup 6 0x2134477884711762c0cb648fbb0aa2243c08d96cb8e765b162d48440ad6b1ccc7b083970072513442688ef02663e8419c8b032d923eec2a8890f0e7a05bc3c48e9f2d8a5ad477056c987ee0fe4b63c12f0e5e0c72b62c6912d423ea425296bd1f695b0634a96a0ad6b3d841cb80392d6a51347d0884d11de1ccc099833916065b0ab5ac53f0aca3ea434a919896070fdc1fc87110e2a0c740978fba872f3c74b608397064a3e741988fc50e2e3d84346832b289a21344778b030e7614fc16183e32d6a01040aa81250a8a3eeab5acf9b1f420a54b5a4b03872e0cc47e2832b0ed23e821cbcf6107ee0fe41cb8f9d06420ca40918fa11f8a0c74346871116065b04a26884d11de5b0e3b4873aad833d84015803d28323ea2581c3f707f2048c18e872f1f760ca42a28fc487870de45ed43979f4a0e5c1808f6107ee0fec1fa869107860b0436f8ee11f360aec01a8089002e02847da8b032d7e213c40b96c1066a53ec7d484a5015a06941de8fbf0f4a3742b60c0410526020ab5fcf61289a08bc34682791f8a0cbc7d056b3902a02aa581c3f707ea364c25384a52d663efa1e1cfa50d220e5c0208f611f320e54a0c8fa90d1e00f4a268847109a215c44383c2872f0e5c7cd48779bea0de46b943979ec23a7c0188fa51d1a0fdc0fc83eb03ce0fe41fd83f504f608bc42588632d7e3b8408380e9163a2c5458182ff072e1bcc5648b2b0eaa594c3f48876ad7f3d8474f803104f608bc4268887108e215c7d282c11f320e5434883c3a94a0f0c7da87892d7b1b7437656bba9fa3ea2b5bd6b71f495ae60b78b84ad6f0ffc7cd54ed828253b439d56b59dc207e40f383f51d3e041c074828515dd5acea7f8fa8902b205442556b180725abe0a0943904695ab601c8141287208cab55c6a908995aa638e811d08815a9ea2696a58e765a8e477884cad43010c454569f8d3610d2b4ec7170e755a6e13e8f9aad3309ec7cd56978d2a10d2b4ac3f907f65a4e02e8258abff1bccaff569187de1dc4422568f90e2222aaa7c7f1041a0be4aa75569aad208ca299c671089614ca396c22b04520b7a299c5330b291ca63968728ad1b1dc43c955d58052539caea568b807208bab44c0a7040206b2b43c69b286d5a163a0874729515a0ea1182e30566093c34056818c9e1f0c2c95679acf23672b3fc5052cfb1f14a19567b83ca507ab3cc5bd177d59de36f86ecaceb07ac2f25595819e56520e8c8e3111219140e885cca8af515c119567381a2034c014551baa361022b38c17b0ee20e8aa59c3d52965578610e95e0acdf1d7c1b5566d8fca17b4322566b8bd611ec26f93ecacd3142ca19565b87ba10420e7c21901aa073cb2d9422accf182ca9f5665983a54fc5e341cf8582073ab28c2192ca1598e13f929aaa7f0ef4a9f5661acc2598c955827b265d598e1448283251559868a4916904fa4462b2fc7712a6d5976a078029061e0d9ab2dc7c52c5d596618983b0acaf50442c9565584325952b07c2052c1d073e10c81cf2cab0e3cb28565386f2056c3aa8352aca30f5c20556299b763a1c64883bd2c51593e2d485b51ca5300eb278c150b4a300ab27c5a70b7a39c2b26c5b70b562ff2b25c5b90b6e2deab24c6bb1a2558fe2dc963eac8f0fbc3b886f1108959160b58594ac8717b45be56418ede54dab1fc5b72c4f167c60341cf839e58c406a87c505c60864b13962307ae0acc2058389298e1994376563d8b765002094c12d025207f2296c52d0c5532362ff86010bd63232b1dc043010558e6292858cac6f58dc2ff860316dd58de5f5860116f958d60a881c4ac6717fc30085f9190558c610c962f87ae1042b16c15b02ba35eab15c00f002e020a6dac7710ede36d2b14ce4d1d063a1c73d8c912a8238a2b13d42305ba1f1437e9471071e0e24a635625871e1f14a38562387b6524ab10c185079e0712b0fc2170c421932b0ec7e70ede17ccaba561bac3613a42808e4eac372d842738b44ac331bfc07084d6ac2f21fc446551584225452b09c4db2a66584ca5780d72c2a3a0c2798e28ac2b13f471684df1c9d584eb098b5f16c213dc59c5613ac2613e42818e2cac273a0c27d8e28ac230834a4d87f128f6222c204560f82f61dcc2f783a52bb206b2ad0c2010fc6029cac546cf908a5682366c6cd0cca1b3aad4c1852b51219e37f94c101c20b8c433824d049e113426c55b18fde083cad8560d82c21d5c0ef887506a1582e06e825505c5568ead180f2ac1314942c855eb8dfe57aab03c2dd03e60daab02c7f90c9d580e3fc945aac031dbc3c955ff85e21c2aafed5d9035557eeafd8c910c1638a2afdc6030bfe31c2afcc7cb0eb61d8429c85e0abef010403f55f582c60d8aaf9c8b511c123b60b5859290ef21dc47655378fca54daaf8d4e705c557be3e585e0abdb1bbcab755eb81c20b8aaf4c1850391579e40888b8abcb062c0fe55e380da03d2af0c7f90ca1577e3e087c50bc657760f6941e9b6f1dc43b78db6ab9f0e34a3887c30f8a573aaedc83b0359576641c8882aa7f05ec3b8953f0359575e17b806f290557561589422aba70fbc43e88090746055c1808366aba307b42f155cd84960b7c16e87d32b99573e12582e32b9b07cc1b455cb8a4a50f2ad7c3cb2b5d572615794c181c25302ae3c04128ca00a2ae2c1ed021d570e0218430ab8318f40c381fcab7f) (q (ReplayFast.packedGroup 6 0x5b360df8154ad6b5a647e186a914a63c74a7f8fa903ea1f5c2c8846d089a017c74f54ff8d2a53fab4dc08d109e205c056569994a63c742358fa92c1b01242ba84309d1b1e9419a4de9809210c2529ca531bd23a32a22c5cf28cd3eee02f844c9bd3294c29f855b1f52367e34d842e9607213c415839694a75b446cf8847022221344778f610072213c4158143028237a45818a531f892c0e165820316061cf439d83bf0fce0dfc7d284051f42223c18f88731f3a594c1844a539ec200e4b688a531f7e367c427882b0282050c423811105960fdc3d281731f420cb41918fa51f3a0ee41df830b1b5e1c742b48fbaa8871c441854de99ec200e4b688d9f109e20ac0a086830d1e3ea4b5096ce9b3f3d8401c944d0d061a3c7d496a12885294e7b082211b3e3f1447d8f612da200e4529884e9b3f5b447b080391b3e3a7ca21884f1056050c0a081a302de37a2a21ce9f1ec25a64b454de99f4a0cb47d04d9f9ec200e439b8fa90d1e367c427944c9b3f3d84b68803914a720acb5a81428e6f1a6cb50439782e60502165c2cb1f4a0b0c1cb454b80be51121cbcf61072e3f0c344873700725134427882b2da2367c0a18de91b3e1cdcb688f6100720e5c7e18689289a213c41581430a963ea45298e8d8aba3f126cfc54b1f523b847b083971f861a2439b8039289a213447781a11f7e294c7e28b03189b1d942ae873a94a70b2c7d28737065a1a6c2b984351b3d152e77082cb1f4a3d841cb8fc30d121cdc01c944d109e22741fa8f9b04fa152ca218fc5065a0a5c663454b85963e941f1854b072e3f0c7b08f9b04fa0f943448737007251344258863109a23bc2528fb50dba029c17f86ed0d2e3f1458185650d761cea2a5c3971f863d847cd827d05963e94344873700725134427882b2da20fd40a18c250aca0a5c1968fc485973d841cb8fc30d121cdc01c944d109e205c41596d102660fdc0f381ef07f60fd41db82cb1f8a152c7ce8a531dc207140cf8c4d02860e5429f8f990dbe0aec0078089014202b434b8fb5086e5b6a529c54b1f3a294c1ca82c11f31294e39b854b1f3a0b2c7e28f61072e3f0c3448039289a2134443884702225b441fb83f506160f0438e81a31f763efc2b4919914a636522a5c2cb1f8a0e5c7e18f6107ee0fd419196c91f423eec140960d0a963a32b06cf61072e3f0c1658fc506463e841db86890e6e00e4a26884f10565b4409981e703de0fe41fa8ee1038a067c622813b147b0de4630454b85963f147b083971f861a2439b8039289a213c41596d1147a050c2a7854b1f5246647df4a3d85963f147b083971f861a2439b8039289a213c0d183bd1f7e28f42a78fa923331a6cb664e8d852e32e2165c3b71ec20e5c7e186890e6e00e4a26884d11de213c415884711765b440998e8d07ee0fac1fc83fb07ea1ccc581833d06760db418096c91f7651042a88441033e06640ce873d1dc20ef46b28d1f058258347cc82cb1f351cde1cb8fc31e3a46641978fc50eca3d841cb8fc30d125a6c1318231109a23bc42788171e3a46641978fc516060c847ce832b1f4a0fdc1fd83f51b3a1cdc39d8395077a14fc7cc8c610dbe0b040a6843105763b847d48089014200d405684a51f695a6e78e9199065e3f1458183211f3a0cac7d28f61072e3f0c34483f707f60fd4b6b969b046232e4427884d072a205c4778f990e6e1cec36f82c1077a14fc15d8ee1001e02240508035086202b47da96db894a3ea2b4dc3971f865a6c7b056d9909a23bc39b56d7865e1d947e25199872e3f0c7d0876b23315b561fc83fb07ea5ae668b8379173946667b083971f863e8414083f5052e33526cfc3971f863d8474f828307ea3e8414d96b8872f0e5cb688f61007204cc1fa8d9f0cb21a0c347868d1f523f148cc96d50286209445d96d72db631643a596d8adb7079c0f794fd038d5b667df87c903ce0fd462c8c630ada193c7dd8c5d0bda1482b6bc1e703de0fd4b66857318b20f8c0e256d59ec2367c3468fc50d1e3ea434183972d6a3efcb69c573085d5ad60d081a31dc20b0c7d251999b3e14fc7b0868f1f521a0c2174de98aae3efa6cfcf61072e00e4a26884f109a221cb5a8fc50d2637a451e96d31b3e0f1c1f28fa49b3f14fc3d38fa5033e3b848cc8a538ab63ea251ec82b2da23d8401c82211d1a0fdc1f583f907f60fd40a0814303fe294c6ca8d2b1ade28f40bd815b1bbe5b54b294a5390563d8401c96d1028605040ff82211d1a0fdc1f583f907f60fd43a58df914a6367c6bb8d352ca605ec0ad96d590ea077c06580c7100937a63c48de92da75ad47e2853f0d260e5c2a38fbb2d771c8c3a74de9ad6a3f147b0839700725134427889d10565b440a081432d7637a4770819f1f4a0cb40b98fa09bd3179c0fa87d707ea5b4c2b485910b7a169c6f456d3814a07fc74683f707d60fe41fd83f51b2a34ac6b783bd02f6056c7d281ad057a20d47cc8f9b05962022b66c57323315aee1cb8f6100723efc0d0860b1dc210b4b5d56b596063d841cb8039289a2134477884f10565ad42ae96cc96071c5c5818f9cad9b0e5cb6883f907ea5b346b656d1823604647dd96c91f395b3639d8f6100720504b6883791f415ad67b0839700725134427882b2d6a5b347ce81190aba5b467b0803907f20fd40a0839105265b3e0b88e9ead9b3d841cb8039289a) (ReplayFast.packedGroup 6 0x411e165803d04ce08cc427882b2d923c1408d854f072d33ce5c0803d0d960bf4b64904719e63c1476c8eef21c60c8c7894cf3807a5b24b668cf32dd25c54871846d1d855c56191846d1da95ba62368ea899e75b340808cf308ca410a679c03d2d920c8c67990d321c6439a679c1f50f92079c3eb82930b221604a198cf2a1c7438c1194cf38ab633cc2cf8cf6ad9b11b474b810108ca3d1ab61c6910d89411e16582651e460b2c1329047202e0c8c7f850478596099401e96c9289a438c8044b818d960bf4b6482cb21023bd483a8f3500722e0482390e30466537e1328ff6a1c71c542a8811b108e213c42688bb105623bc22081410b521cea823c0e300720b2c8438323064e40e482682670466212c4318ff71fa65c347ea5041809e05bc03b4b8180725b2483a811b05960fdc1fc8ff704ca08cc427882b17023f5404b90a50cee0c7400880bb032a151c0a14b8185963fdc13280392d9241d4119884d11de211c45d88570236088c164890b20d22e042a88715206f5b2c4874b8181325b243e883f703de0fe484386930e4a0c747cc80110bc202ec3d2861b0e9d1b2e17e82cb06525bc433b866906420c943658ef5207201141338231108e212c42b8863214a3f5482682cb1702038c7fb8fd385920ffc17d4b819fee42947ea82cb04461f24164890b20d23e6404c86ed29be02ea365c321059600f4365890710a208cc381c26504ce3fc2365c3212de21c4419496c90d963c147898eef0a9a5b0a365c32506425bc433486770ce2048c19496c9045a2e048718703214a5b3436587691fa51b2e3658769206d2e661b9837f17311b2e388873d008a00f433e86690ce20b2c11188e50f16211c42b96e905925b544859049208e410436581bf0132501405d56e98ed23fc2b6ac2cb07fe0b24b6a56cd8d8a439a852c3f707f65ba2381d6c90652438cb7887110e7601b4022846508a61c0cac890a4a1c715642a190d89703011419096f10cd21c44338812306525b245c097150a7e438c2a6855f2d9a4332871d7150a7e011486c85492d9a438ab8ac73b2e2a439a5c0c3212de219a43389715059608e41fc83f520920a6c5c05715859608e48645713859608e414a50c9852a1b2a837c7670e750bf623582fc8e073b5408090c885fb0b2c13582311dea211c425885710a6218cb898eb1007e5c347ea87031fee0b2c350826b0592091c17e804d01c601fa381d70d1faa0b2c350826b04463fdc38182c920de091c485810100aa41a483184bf0a155c4e42388531dea0b2c350826b009e091cb8697119faa5c3e1648ff6ae1b0fdc1fd86df2dd15c262e18486ae0319c4130541b9dca5b8c77f509f85e20be45ce4f9d87ee0fecb7f4ea788ae11a484842cb85963a9c84f970107f20feca0d82911f3a5c22b85c67705755c2683184611d615c1e4068849045d5c1608d83f707f25b2418e872521b13db608c811b1eda5b247c35703811602347ea96e320d15c061fc83fb28360a447ce846d08a63ad2b7fc2c50dbe0aeab7ed6fd0d121a1c7ba56fda1021a3c7c856fb90e6202ab7cc66f0dd9427e1658ea7213d5bde1f286ecadeb0cf4b788334ade71a5c3a786770dd95bc61fb83f92bff048c18e492185e257fc42f8920addf0be41788d2aaddb1b74a3956eb8d2e5b963d2874e8fff1d2c37646c38ffe1b0a84fd6e5213e4202b74c0970575427e7ce8453213d5b9e04580aaadcb3e74235845f20c55b8e1fb83fb2dbf1b9c05082ba9d4f0b2c753869507f60fe4332826100ba5b7ab70c84704615b7e7ce96df08c211dc84f56df9d6a117c766563dad7e385cb1e8be0adbb16ec70b56db8dae1212b6bc2f905e234a2b68cbe92d6b5ad46c156cf96422c141778b36ad7f1614a0085a10b522f92b5bc66f092d5ad61b883791b9d5abe00688a89d4f0b2c2178ea7115139a62dd8e689f531a147d45023981e17ac60a4fc58b4639ea5a7c5a90b762d3a5afcb5315b2168c5af4fc387f20fd41c84fbf8c72033c0ef4fb9958a0dcc5644ef982325aba753c53f1f3a0fdc1fc83fb001a004401580490086011c12c826104c619c4355831d1df23a9c84f8eb51e763de4811868902323ed6119884f10563ebe0b881409d4f3a9c7ab84631d2d3a9e1fb83f9063a14fc2308e9d1d9a3a9c3448119045e213c426882b11de050c0d08ec70ae63b547d4c71718993be67868ef908c63a4a7d2c805109d3e8618e83389f3b0fe41fd8f9b8d6a01a41304f998dba519a78ec53f086d294e34a84328597294c78e82cb1f523d8634c84329dc301fc74fc01701750b2e7e18fbf14a63c741658f610fa20fdc0f783fb007a5ad425784a31dc23ed436e80450132519c15d85e11f325b247ce8f9b2d7e21344438e9f017606540de8fa507fe0e547d083c5065e1e2c7e24e9f9f863efcb5a84a31f6a12bc77086dd09523ee4a3984bf1f5e040422b8e9ead6b3f0c7df8a531e3a0b2cb5a855f2d6d5ad67b09699807a1a3c216889f10a251327e1cfc31f725a642328fa8ad33294cb068f1c9f87294c78e96991f8653fc7d496b508a63ebab5aca531e3a5a647e194ff1f525ad402f846d1d3d5ad6b4c8fc314a63c74a7f8fa905965ad42ac96b79f8a0cbc19896b71f415ad6b4c8fc30d52112c25f8fb52d6a294c78e856b024a3d84a7f8fa9007a1a3ca26884f113a10b42528ee1008a)))) (q (q (ReplayFast.packedGroup 6 0x3bbc402c32d19e63c4a151c2cb04460fdc1f583f907f60fd41a082671ad234646b7823307360b2416882a307c60f9442788051892362402982032b0a353e404888a9a47080cadb4cf38d1e00f4165822311f61c5c08c884f109a20ac47781410b7a1cea486cec7218221060808ee0860b0474182483d8d1e00f4a2643058e3a1482048c6cb05fa02448268f2f007a1a3c80d811908fe213c182833288ff0b2c11982651fe50c162ad83f907ea20ac0a0817108d60e44756829320b9024636582fd01223bd47768ed9007a1a3c08c944d108e213c4268851022220ac443833b060a0c2c38886972dd61d3c784878903460f12182c119047e156c0a1423f872a3b9408c841707f20fec1fa81a3077a0ee478487a51aee34d418280c78596088c1fb83fb047e08f442087fd0da2022415d40918d960bf40488f35203a0cec063970d0d2e3f541ca8ff702320b2c132968b108e0444a21874e818f3cd416583f703ce07bc1fd970d0f4a3f5483d81c9072a068cb878c36812300f4347833b289a213c41580911e4e031c2ad8f2705960fdc1fd869708fe1e943a78723205a3fbc08d82c90286348c1de8d4e88ff3c9c16581e703de0fec81781c9034630f41648fee818f5c347e74091807a1a3ca2688470222215c048855b2dd20e5406382a7054a19840cec0090615031e48682ca81231a3c01e8cf31e2e513408c84170596088c1f583f907f60fd4423884f105622740a18141085a06740cc8e93077235bc6958349060a08fc11e88430ffa1b4423f80c7214a0244747883c9d270fdc7494f1782321a3c01e83f7072a5134427882b02823a4e2de8dac99e70b2c1fb83fb2e1a3c841ca8d23121b0b247914703912a2432365cf751dba119423684531f063a747bc854b807e152a331c7ed08110e5e122865f06110bf61fb83f92d920bf47ba8edd1f0e0e5c7ca83290e4a0c8c1938f17063a3dbc7b8854f00220064b868f650cc63da416583f707f60fd416483ff1a3e34ac61c83bd0e9634d2331cf712e1a3d9405b8f6f1e2e0b2c1fd83f50cc63da416483ff1739198e0b7807f1d390e5e17e8edd072e5c347b2439785fa5b247c38715072e3b747ba854d0e065bc478b83f707f20c7408980190d961cf439d87e100760b2c3e881ef07f60fd43318f990b82178429085e7118620b40a1814103fe54fc1618f711ed20efc1648d1e8cc73e1c2a687150d961cec20b82cb04463dfc36b8cf30cc61a7435096c31f2133ce01d882910062196b6281408d97153438a84170596088c48088ef10ae22ec22085210b0a170443294671efe1b2c48548658596088c368866f0cc611343518f788e075b247c3854d0e2a19dc8528f6510ca33cc39e8901117614842e094671efe023c36b870299e75b247c3854d0cee42947b283170cfa0b2c1fb83fb1ed20b0c1648f710f163e34679808f1efe3e6474983bb077e348c30d8c369d270fdc1fd83f51a3e34ac1de861b187133ce16582c9082e08b411183f707f60fd46798d1f077a30e40df80b301723c5c014803b028601343fe882499e70b2c16483ff07760efc7b782a50642217478b882b0076050a432d6c900123db478b8321064a3dbc7b88677214a3d947c3854d0e2a219439d96d51ed121964838865120201148528f6505961f440f787030dae3dfc04c8f990bc206fc05d80e31ed22e061368fd28e07215c8528f6505960aa4365c2c91ed1196e4298246872f0bf41cb868b1ee90e5e17e96c907ee0fe47ba8f950e4a0c7419481131f0e3c5c2a7803b0d0e196432d82cb04460fdc1fc872506460c7400c8f911dba3dbcb868f65072e209445d84410a4216142e08f991efe023c3fe80552d563de217ed6c905960bf4347868d20ea421c191832920723cd413380392e0a5a2c427882b08fb151c1cb42fdad920b2c1fb83f905fa1b2c5c0803d19e611f47828ed90236153c3818f130e4a0c8c18e8eef002200641338233109e20ac0a0816f00fe3a4a381cb810d960bf4679847d1db25b24782803d21c60b2c1328ee888fb5b24165847d0e06434c7a08f5d04ca404a7aec03d21c53d06b6490d30a9e046c01e82cb07ee0fe4873872506460c7482480110032099c119884f105605040b7807f1d993b0e2d384408e075b24381853f0a9e15842b290d9219a1a4c39296e48e073b0c38187331e823d361f1833c9e830b2c11c83f707f23d02381c703007a0b2c11c83f707f25c14119884f1056050c0ca8f419daa0c74338866921923b8601f8ee09dab004400f80ba8e071c0c1654ec387f20fd476183912e0a0c8c01e826305263ed476a4ec387f20fd41c8803d2d92098c14990e31d86115c84b8f2d8d525b0a23ec03d082e5b24165822307ee0fe47ab8f4d208e3cb41918f5d0a9a1c54b8c831d02263f0c131829304663a5c423884f009e22ec3fe889d0a4210b42e0847d1f323d02b8cd6c91e9a411c79683231eba153416583fb07ea19dc8528f210b023c8c1648d2b160e0be46a557178cd25b3633886c4a08f0db4161833d07ee0fe4392831d002200641b682cb04720fe41fa891700fe0a52679cb810d9633cc8238ed92d9a0b2c13380e3007a0c9c1198f2f1096218c7918fd32dd35c34790504799e62e0436590472dd2156cb8282cb007a2c0e1338b0304655c160899704ae2b0ef46b256e98e665b361b682c30679) (ReplayFast.packedGroup 6 0x8043f183bf05f255acadb4b4f8f0a06441d9490f877e0ef45df490d8fce1dbcaba486dab1e566a432d19b24561294914485584520a5a243c0692a55057e1e894bc82b32ddcb218b7881970784a94405782be015ca9a81590086012487d811b0e2a14fc34c802b001e032c89084990b821484461882d2882068489286190dd910fe5a78b5e819710fc4828043009243ec08d87150a7e00ac243911b1b66209445d84410196161c88f86a9224e20fe3428c4c890f010c436885d009243ec08d87150a7e00ac006841d057e444c11286d71216445416382c92222121c461882d028205cc88c883f04c20cfc1ab8309222d20fe34e86ab107e1a1489344878086012487d811b0a7e110406585870d6a447a21fc043009243ec34c802b105636cca20911b0342121c892424190562304432419b80aa091a0afc15900ae54d434687150a7e1a64015944d109a23bc39e87890dd9056602b87152a6a14fc34c8043009200ac0ac811b21f61a34472884d11de1cf439d87890eca3ab48864159aa6a015c36e87150a7e010c024802b001a056487d910704421a34046958d0cde1b4420e88bb10861ff42208585087e37aa0acd53500ae1b7433787150a7e1a64021802b02be066c89080cb02b2230c45d9125105a24046d9911b1f520904893419b80ae1a34a9a815f044e1c5429f890e82bf010c0cd815f121a057c34687150a7e230c483903682bf010c33787150a7e00ac88b80cb118620b46d9815e8e3702342539708819714fc021800d019611020cdc221044a1b7c889415fa2360c7c0a081732231032e2c28587089a447a02bc04300ae463489482210092443c08d8ed31dae54d429f86990056004c007841f083a1b7424c85c110aa215c45d85210a3a198432c87111ad21a048ba82bf228e022c15582a90ffa032c749815f232e3624427882b0286066c0cb81df11061c6a42ad5350086015c8c68049221e046c34c802b104a1b7429f8143033e06848ba9195090f1eac376405780860124887811b225254d429f8699005600340ac919500ae465c42a88250286067c2434855811a088408d841d11761ff47498ec30cb22152761c11b02b246546b48487a2ea09063d58eac82b3023408d81a1094e170c0a1882511e222ec24386610a41015e08d86891ad245d404682211da63b5c20e82bf1b12451c423884f0dae215c3fe882b0556242c0a181410196066c0cb815903be202c441871b1086090434f80568e371c6c38e83a29d5b1bb474bc66f2d85215622085850b0e2152749c6ab0d5244d402a91889d1f1aa42254e8b9d16050a120c6d710ae1ff4421824112153a2e29088bb104937ae226910499e7144c2f38cf29b67067ca204db18ef21772679c5dd0b86129c705490f921e33cc47d4d898d1251326b4c19f2876513268cc6dd092d33ce423884d117623bcb654c9197be16ec7064b038dce1262313c627030e18ba486c85111f5236e42688ef189921ae1ab825e90b714142254855889a4622420c7612c891b2e3338665097e112c23fc017092d0f1615a818d075908fe11f8eec854f528c21642a384ca08ca11fc23f06623bc211fc32f007a1a3ca26884710ae0444427889d047e0a9c1e28ee52dc6214c16587d103de3bbc1a0826708fe0c24388871d1e0a533415185e288ff08ac1658007023a0924782869d0d4210943918f0d0d261b7c34043c5872a529477f85530a863c2478287230b9e5332153c03d0d1e51344238111109e227411f82cb07ee0fe415383951ad20cbc1a08eee854f00f4347842d1dca506c2518f0905471a5c3d29676847f14fc2b88577085a3c14784871d023a128c18583952835024636582fd012214fc151803d0d1e0a9c19d83c51dda3b647788119289a211c4278851022220ac0a181a3047e3c2418585690e3a3c121e2c3c50d1e00f429f88551e5e11fc08c884f1056050c0ca846d08ca3ab4420905690ab00f4347944d109e20ac1e2833310aa11ac236845308ca3d5c74b8f3b1e8e0a4c02f88da90ab14fc08c8143028206540d1885508da1194486485583ea1f5c2b4859107ee0fd42de85a71b610f16347803d0a7e07d43eb83f51e4e406ca26884f109a20ac44e8887085a1d2c1e2885503460ef41dc902f1bf215a42c885a51bd52156793853f0f92079c0f78143028a046c81685690392193cb2588058b7a32421e2d01b1e4e14fc1fb87c903ce07bc4028143078a046c8168569039240bc32785ff18a1201629f81f507ee1f5c1fa81a3205e15a4b3c902d0b220efc08d8db30b4e0502153c2a301221b2c17e82a70d1e00f4161853f05963bb476c8eef02322c0a153c6cb0546024429f82fd05863bb44028ed88547024436582fd1dea0b0c80e82cb1e6a0a8c08c8039209a2154a2686570cb25c347ea83952d160c2c11d886b10b60a9a42ad04d203a3cd408c80390a7e211c42788bb1056050c0a081a320f60cec08c853f0ad241d438e8ec285470b2ca6f81190072215484382a3209a08bc08c853f108e213c088882b0612050c38e81a320ea15a483d42a3807204641658cf3072d024604882a3082d2156346871704660c240888846872f0e5c42382330cb21954184885504890e5e4298111072d33ce15e9710882f0b0c77a42a381221b2c1618ed905fa3bb415182bf1dc90a8e08c8e8b0d1e00f420b855b0546)) (q (ReplayFast.packedGroup 6 0x1f640fd81711d423dfc0218fb320a608a4146805d2a7235a40148e9b012e508a25bc69f0d4214fc25b85fb1dc618a476185430b8d12de34f86a10d7215142aa855d1d8610f425b85168c5314fc34f86a10d723b8c76185470a82013421e91991d35148634f86a10d723b2c0268e9b1e363b0c29085410a86151421e85c7233217ea290c6a10d3e3c6c7618ebd0d723b2c24082810a2e013474d80450caa197c31d863d08d6171c7888c7b117e17ec75c8901120e22ec4288233000614842e1843d037e18a278dc6b91d963c2628b8f6d1ddb11ac2e34ed9a04a53a47cf4ecb8d3e1a8475e81730ed618ec60a863f2c4d3b0e31f86411f7a53a484c4eb98caa197c8374ea18c7e190475c94e91d413af631f8641207e53a47d14e9b8c7e19047614e93851a531a240c63f0c82120228bc51717d9126e31e86410132126a726c5eb1d01165e38a873a83d32064b73404d9d2601340f48bed2c1a11ac2cb4cf3806a233a2cbc63b0c8211c42839072896f15ac76c44818d421a7c7b194e91ef907a60268f4503d2120479c845517d91206240863b0c823c22240cf4b094212dc31d863f0c8237f470085871ea2165c2b38dfa83d33cfc0f48f390d3218fc32096af089107a679f8bed0c7e1904237844900be3a6a026c0a503d207c402684811eaa3d140e38cf29c4718fc32086a10d3e3c7ca748f3e99e7129c7af8bed0c761d947118c710bde38a228bc47708be3a6c7bf8f3e8903145c6798481094e3e32711c63d1c45120628b804d090233cc2538f6d17da1d9431d863d21ba170c70f863f0c7a168470a4cf397da11dc22f8ebd1efe423a63dc63f0c821a8434f8fb729d2423a52cd5e70975171e31f86410d421a7c7d694e920cd120628b804d17da3d6c836908b0eca29647d684810c7618fc31e8e6d1cf6168c60744818d42088c3b285550d0a106c2e190790a32120438885c694b318fc32094e908be419a2e3c84329ed17162e385c528c1200e020828d0bfb017404145fb8c7e19047e494e92151120631d863f0c8212047268e3f0b463d1a28cc63f0c7a3bb228bcbed08ee3b2c7bf845f213910f631f86410d421a7c7e094e9213901364018c7b29f63cac2fd907f094a00dc5f686871dc64344046841b0c7e18f432085fd1c12382c6fd8a59085a145c28c848111321ff4421804d087a3dba2fecee30a8643422fdcf2b0bf6154c25380a51e3517ee2538ee3014a1f3c31d81e903e218f483c85c319e6387c2fd85fd1c4a31ac799c3e903953cae77180a5216242d483684af0a923c6e31d81e903e218f47058e0d0bda17bc7098c670f4e072a63dcee3014a07a40f8863d1eaa3d140e38f510b863c6c2a08c7a9e373d147aa8ee31ea2170c25387cf19e618ec31e85fd1c3d200e5f688031eaa3d1404684a70a7e3e1c45d8f1b0d1200d411b884f102e2274056842d034a3ce4799856d064e3d446428f2a9f0f211c78d82378d1208da7aec281046932162e1830490072fb429f85790ae232147ae808b044a200c86890b520fe107436b8687006e12942168899113e22ec1949031023a1c74220800b1086161c0268f6f8d3a522484e480397da14fc2bc8571190a3d740458225100642c48368687006e12bc2168899113e22ec7b786611f0e0ca48134f878ae242c420e853f0c7e190408e84410016161c0268449211d3dbe45d841d011608941949027023a1c74220800b1086161c026869d2912423a401c6d71ede41e42e188029edf1b5c2538687006e10b444c889f11e2214438d8f8b119e40327aecfd91fc63f9c7f48687006e170c7b8889911760c141948fd090071c6c4538803060a0ca48104f5b88d62fb2642cbed057e15e42b880a50c7e07a40f8863d039611ac83c906d20fe41442e181a51ede3212788c63d0c8251a2768ced10c7618fc72b85a31cbd3b4631d863f1cd316ecb274bed97da3d748424bed8c823e1c31e8bed1e2251a485d86992ada5a847688e691f2a43825f6cbed1d2642ec25390e12c1a1a647ad96a102e23b42784cf090a11200640188009cd32fb473481710b863d6c7b690d69f2b2fb42ba81711eb53e1e7c68bed0c7618fc7c34f8d8c7618fca004f878b525b72734cbed0c7618fc31e8e691f8a39b2734c63b0c7e18f42d48e689f07017ca444f7f8c7e19046c44f5d9eba114c8514f798d3250da7b8c4a508593dbe31d863d191216846454f6d8ade3b6209ec11b027918a62ba86289ecb18f432080a10dce126a7aec63f0c8211b4224805f1da13d1e31d86411e8d3d0626f84eb17cd3c9e5ee84f717e52fb674990bb17da18ec3208f411e4e11ec7a3cbf10b422fd2793c63b0c7a302c7938bec9e832fb431d96be8f1f55c43c74ed38c7e18f47694f3b807a55a42164f2f895e10b2793c5a1181d3c860f481f10c7a303c2f785e916f62ff41f3815103913c5e1b383690622094c3404c118bda17ac5f5415982b23c5c605860318213c5e2f785f7182d3c4e25381a118d13c260fd81e90d325a84782d437020d3bfe77884089dfb1fbc281948f29921c32778d51111212fb6320863f17da18f46008e9317c211ec85d4eef8592091a776c1250a793b6631f863d1db13b9642882329dc71c8ca624ed9824a14da769c42528f93b1e19f83089d873bf4a748ee29d2718f43208deb8dba124a6c4c05f08912d7e30584fb014e) (q (ReplayFast.packedGroup 6 0x44441389126a043019481050478b762b5a820c5bb1619406e3f68209203540fe81f8c130b5a2fea81fc5bb0b6a397281bd189232e11548c050318b725932817c21b0a0d40b63aa815b28c1409e02e805b06d5091ea0b8246a04b1bfc285502186b6097a7dac00f1f69406eb29968f0809403622992be9ffb1da49644fe983e6041a7f3c21928e13f8e094853c9fb71304a174fd988da448a7e9c32103893f4602f8e8e9f9f0ec409394049f9313142834fc58c42143a7e0c0d505b93efe1ac81fc9f7b238447c87049f6f0b6c3804fb5802e01fa7d9c1e103da041a7d6c32307613e8e10981c49f3f017c2254f95898a513a7c6c143001202b27c5c213020d146608c851890d719a4332835710d6006418e4f8784524fda7c1c72d2ba93df6a5496829ee30bc4ac54f6f8d0a41ba11fc2fd047d07ee01d81fa9edb09cc8204d69806a35a27b2c5ed2c813be601c8ef892431bcc4904f6389de56c27afc4fb2b413d6e3f8954a9eab0834aa94e818d4a3a0245fcbb1117d17ee2f785fa9ea300d41194f4b807208ca7a3c0371ee136ce0198db29e5f00dc7974f4587e63efa79fc2f92c213ce606795969e570f4cabf4f2182fe559263dc16718f53c7e1de96709e3b0f54ad44f1b84065612788c2172b7d248e102958292171fd44914225844a242a47dc22111f50dde1bb875527bd147e3f9851e9e1318f4a064eed83c207b40864ee5acc209e414391269dc7173c24c407d807a14fc216807d113e098c77248ed8ec223b276cc6a50d4e1f72769c2152cb53b463aa83509d970abc5a74ec7812e024ca114ec38c8a57cc25e4ebd830e178275cc2170c993a86339866b0d893a6e03384489d2707ac0f181c68a6700640b285329d031b6434886809ce31ab42254e2380c607f227fce2309fe13f42788b369c47388c5ae84f31669388e28084f51c4d31ee1288368989b0a1414596629823388c6088c7b08c63132608ce23182245ec22d917e9c4739c463d8e23189939c660891769c4731ec23a93ca99174b1422e92be989b31349ed4c7b88d231ea350c6a1048d31ee237845727d1313623a845d27993046608919108aa4612608c46708a2461a54cd45700ed08fe11f8ef492ef0b2c13482651d45190632080d703f925d611484210d6a1dda492c97512ee1a02482c203041a082455f49019532168c55748db8422082460a48bfa8063054a01859d1ce1210e37b86808fab1f34a0f47cf8fe624923e3c21d2c091c3e04f85d709311a7e31e95e48c5305e40f6870e8bf705f42e3c205035915d610195868a430dcc1b88c148a331c5c18445178b0e5aa2284c05d00fd12de17b80f4809b117c026449b807250ec119443d82321c5ca148fa8883b088447d948b1215013602684771d4107dea1c88be809b3dfc20e90531efa11c484a81f70cde199431e86410d7210f407181011d363ff4026803319e6213c40b84932d420afc84790671fb61294b73443d9efe11c484a863b0c82142220ecf7f1efa07dc332841d1d3600fc23588a920cd107620e81f70ce21ae4344804d087a00e46b4853f1dc6151c761443d8c7e18f4089811b0a7a3b0a20ec1f70ce617ec21e8f7f083910f631f863d0e2a1c5c761947d096d10767be82210bf61a140fb86710cde10f435c85210aea013428b8e9b0a32126c761908f083a210c36b82c11fb515d67be85fb00721a147fe827d11b608ca290c6851202313448088471f661a140fb86650d72145c2ba8041046600f483388031d7a1d9c78e873a83ef3e0c7be81f7096e1f1c75e82810d1208847698ec3083a3e0c21e86b90c523f6c2908e9b1e22423c36b85c70a2e0ca42fd871510865b82290c1f7096e1f1c75e82810d123b4c76186b9009a00d4290462983ee12dc3e38ebd05021a247698ec31f063ecc02e82290d72171c02685171d36010409180970052107c833803d0466213c44e86290a8610b2314cf65211e12742519095213a06fc01f809728a5171e0fb84b71da63b0c3e38ebd00720a0434485218466213c415847d823611f2240c5510e7507ee2a78f7083ef3e0c7d9805d0fb207ec0fb87d5060212041b382612846148409982bf0665148635c804d05823a6a240cf831f663a4c7be85211f660a3402e863f0c7a1a2401c8ffd04fa08cc423811109021c4438e8ec30a7a0044041457584fa3ff2290cfb30d72200c28b44b78c7e190476c4481867e0d5c8128119061110f677685210d3e1a8431485fb0eca1ae425b84810a2e2ff42ba843c8903148434f86a10c5217ec3b284b7090210f42b38bfc887b18f4607863b182a10f47908c108903148434f86a10c5217ec3b284b70caa197c39d890510563b0c240811b117d1486290869f0d421a742e381711c463a843e3cf7f1f660a3402e886a8b8f1a8434f8eb91d861ae43e38629096e3b442fd87650a421f3c31e804d0a2e3a6c195815108d6171c2ba8f11087a1eb463d85c31f1a322c3058e809d7318fc31e86b9084a51f47848e238d3e1a8431485fb0eca12dc32a865f0e76240408885210d3a05c47508f7f1f66409474981191d8d18a634f86a10c523b0c771856d1dd922fe01c81408c533bb428984b70a421a7c35086550cbe1a740fb81f1065e0c8c19684811c4604c401c811b0c52050441288290222213411982831d423dfc7d990251d8e3a4a314c039083e) (ReplayFast.packedGroup 6 0x1b64b82974304365dac05b97652b625b84bab81831e671bb43118f32aed75d0cb82807900f65da4bb296e10db21f14bb593f72eee541abb5c5bd2ef15da610d87c5020203e4161976b2ed2194430f87a5045a563419d57798f8a44a4ba186d92e0a01e4bac97692eca5b842d995072e4e5dde30f86ecaedf01ec03c87cd058a442ca2c976f07615da610d87db0fb21f1408080f905865dac6cc86512aaa1e94bb45775adc21bb2a5ec3e5058a3664776976f29795dce15082c4aee31e94b794fd3830a3f4c1d857438f8a5d0abb7c22d056a0c4ca02576d8d2e1bb2bb5c6d90fb61f6407f810101f20b0c3768d990cda1a5caaa9769a85643ec19d57678e860c4419a50fb8fb61f6409390faa2171f6c3ec973d1d0e442a84ac18d21293f3e15a8fceaecb086c06b850502195d8e3f88404aec30d9c146836a9d0f0274b9e4e4d9c9a3a1abafcaaf0b72260abaec22d02565012badc59118055d6655a8a4d05de27cababc6750cf61c02ba4c7ed08093666210974898bb31746cc83bd1be53a1eafd8e869c9b57ec71895fb1c995d560928154aea71f343e286192ea31d2c3d657058db21f6c3e29751291a08641618fb31fd21904b8257518db21f143e996bf2a0e541428295e72dc21c0437686ad0c2a187cba7d19720e50d360ad834ca12f425cba8974f18255d462dd85a91cdd5d3e2d08c04ae9b0bbc6a1574b85de3572ba4c4232b625d1e06b84d29b1f034c0354bb997720dcc5eb48779b1e21daba2c0652d1d5d0e89496beacbb0844102820b16d931ee63d965cae83164c601573fae7e11ac23b916aae7f4ebc2369172a0e741cc2d385bd0b66395a839d07317fa1664603573d8dc60aeab9dc6410a0d5afeb5f85b92e5716dcb955739a0625afeb5f85bd2e395b76b6e8c5cae6f23b460157358d26565ab99c6952b2d5cc610980b7020d5cbea838506ae5b1ab42234fe983c63fa2b95d72318315b8633296e0ae530a6414f838b2d1d5c9e6ef82ef1a995c966fb8c5f077a366ab91cbd905de2eaab90c0691ce15c7e5f382ef173d5c766098bd505de2e9aa94d52917c95c6ea6f8ba6ac7f595c601d63f1805595eac19656ab9f078cae7571997aa07fc62e56798e4a59e2b82c7012dca5c12b87d7112e1e2ac2b88c5b72e195c3e2cf8a9aae1b169454957098d4a5c163578298835f08140d756e98d22565ab6ed6dd191d5b963ed87cd0fb21f1476c95972dc3199c38056dd85de30fab6ac60b0bee387aad8c6732b615a3e3ed87cd0fb21f14b4756cb8dc2125ab62c0d70a0d5afe7418df105de356a049c095012607f2b57c06308955aae39185dcad1f530c1304bf78b422fdaae2c1e12b895a0e186815f2cff07ac1b3567d8b7237c2b3cd5750b0159c62dc85b31cbd598e00f8154acb707b41da55bf83c656fab27d4072d1959360ab836aac8b0e3c2064d518b523542b21c3db2939590631c9690ac4f073c5ec561186da0a52b03c96b06f22802b02c22b045208b4b0355f38036112aaf3c6710cee1c02af2c3d92939232e31c8f210ee6232aaeac6190a5548ae3a5922aab9f07cc08755bf83e60432adbc21b2b1a011403d902eab6319e438055a9861a0ec2ad0c229045a0d92acdd6910ee20ef448987909197232c47555978d4a1b12421c6fb1085563e18a83b0ab1b1f6c3ec942b02a9562e1e783b0ab0f06140af5585808a05520b4c5910b1a05a42255583884a10842c6557f82d60daca1e9575845a10943978680871b0e34ae7824b120555ae1c79470aad30e3c1ed840caacb0c441b35553807e020a95fd2bf08ae4ae2aa5c22b04523f02293c5270b193b9677282852cc154ae39a8790a32f164c8cb858caa5316f471455119e4222ce4598f38a9f316e42de8e86a9ef17940f58594907720ec0d554df8b7a356a1d0c771074153262dd8ce4a98b16ec6a154a3974e522e2db8baaa91309f41329132a8fb4e849c984552719518ea3192c504ca4baaa34d53929f1518e13e827124fd515e144826f04f64a02a21c605085212ca30ec61d2a59510659a85bb159550ee186944aa8532dfc2de8caaa83705ac1b55417a7ca114c9f554138f565782a06c24b052d500e186833aa80307842f053f78b7a16cc73151178b72445a6c7c37f06e2363a9efc4a323d148ae31287aca3770e2c19e51b78c3e160a8cbc1650a7546561c58296a31b0c340af5189a3120a2413e91229da3056c7685189a58a09ec8c851818c0238b28bac7f328c6147a8a3c6150bc544d62378463256544a61c78fe6a24300f421651178b7a3a0a889c5052a09441e10d967ea1f704ac0fe50ef8ed24f72871c453230943860b58368a1bb43bc8db8463237543661c78412a1af00f4119465b8cb6211a869c01900fd4346a0980ee83371a8c0cd50cd88c24fa2864c20321770efc488502f820e40bc08550b591962232858c17d2bb65802854c21b2cf9429626d9432a147179c3e341af8c06248ca3c81aea13b112c06e82dca133414c03486ff1ce1425e7418c190b4639d21d3c3a7067142560c49404a11f16a4666508b850e09b4940508587022f5a83fc06504bd41e6142826d222141ce2d285b117ed41be2dd8b5ca0db010c03f506780b6165267fcb931a1e16a467f4fd99fb211cc232911c9fb33f6495b50579a1216e45c9503fa07e306473185af1d05414e034825ca0a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfca8b8730a217442c3e7954b0fa60f9416282db056252f41c5919506d2058cb3e8294ab631fc420454bd8f9e442c1f282c5055e552c37e82b10dfe0354817807b00f20c5c33e8027063a3e7c3e9963f0f8a086cba8958d2eea0ceaa2cc37306fe2eca9dfd70506fe581a885c7cf2a961bfc37e910b0a0e0f9405a80b105825d447e0824d062e1f4cac19072a4571fc4385510b8f9e552c37f86fd0fa6442c03d8f9f245602c4b1f522ba21603fc3e780d50dfe1f14328861f2b6e1eac3d282c1067a0a347e0510b8f9e1bfcaa586fd0fa6521cae7956301620b047e0824d2e420c5c212859518053cce1f387cd0f8a48aa743d0312a513a0e22d8467267135863d88c028f9f3a0c05b945907ce0b14109910b09b61f1489487cd1e6652f403c968f2dd20a5c1b68fd31ac23a1c9cc96350bce188cb3897cb0f9e3f3e9df8c149d07442c3e291291e6652f40808fcf28b23a0c6e1545987ca0b14bd2967f2f46008cb9e4e83add23a0cbc14fcf87ca442ca5e8101058a5e94082807b00f21b643e687d30a0a5d44af395b10e0239c4a1797692ede51647e791472e7a007c8cb816ca97b1b643e997090e02141426296e92e52003400b801b2c7d442e36c910b07ce52bc05b80d102160b14a5e82baaf9b048c0aa4a4d949a16ec4b4576987ca1f4c1c595a12f45442e88587c5225242a46e1510b87ca3ccc6cc87c522525ba4be6910b1d065e0c42a97a29d070db46de86ef2ed2517c2db8e82aed336f437791170fe210244488e8311f21aec734510b80f2558c1f2821b2ed20b14adf94bd22155f36ab187d32e520a64ae29709002e006c128806929e6086cb1f50f9a1f247bc22b91f4af9759c48188bd49b87370c2de85b717a95f266e684f11bdd5f1e1bf837312c14efe2d88bf8a22f445c6094e698fe21c1a72bce570b462ff25fbd5092a392ec67348bb117ee2fe278bc38b2b423c5a8c0c19303f904260f181f302113a0e44888f9277e3a0c3f9918109fa1c2a8c0d18119294efe449889111c623e474187f30c8a13f488b8c189d073a0c71487f109e61c2a9d3d3bf0952127c9d353bfa77e12749d64dbdacba08241018b7898a336f41dd83bf18a136f66de83b919255f1615797c3830a0f4c1d955258be65492be0c77102f620ea18ac3e5055e0c5487857bf8b662a2abdec0a505895eee26d9504907720ec3c94c4b98960dc45bd57b9a1f60c72bdbc20904062deabdac1012a0954ee18e833a8e63141ca9d431787ca1f343e980292f0e1d0c18b833b024a1cc2bd9c743295150fe491943f2af159f67509404a20f58243154d8b8a42362a6b5cbc706e235aa6e1d67d17b13266883898498ab32641dd83bf18a9326664c83b91b855ec65fe83711b0d3e867d0833caf5f3074bd6c3711b215b86b70978caf571b8426084929ac31f6c3ec86e305763a1c04d81fc9a6b358417c8d34aa1b083ca86539d9fa64e72bd4c6172a0554963f383bb1e425494b46550d814e1804a8657a788f647dabd2c22b0589092602a8248a90b13b4a42567f871659faae9d5d311b95e8e3ed87cd0fb21f141c597672f0e3a04a619194af4305440e6579f8cd25e32a90c6092a412b865708ae3077a2c72b27d64f2af15e760f1864eaf37187c3d64d1b8e860cea57fcd1b15fd5e6630b952caf2f00fc05d4ae187760efc570579580322c52bc8c2f905e213ec69456efadde5e446ee57518f9a1f1430f9750af2708240ff8ae29ac334d41768d60af230bb46a54d539aa61f14b22578faf1e2c8a9d1d3a10eca4e8abc7cb4d05de2c1abc6c6d90dd95e2e1e683b2925b16ec4965789853e0a5c02e8b1496272c4c59657878db25e163758680af070a7c14b805d2d1d5dee479878c9a375dec17c8d1aae8b43ec01454f38fb61f64ba294f304c143468688644af030bbc56f577f825e14eabbdd77b1ae559161eb96449f430f347d0577d85e230e2b3fc7cd0fa60f347dcc30d2cfe0ec269acdf705e234d258cc3e306692c5601f807e95ff2c5457f8b1896372c6c7dc837f06f22c5258dcb2b15b20dc458d577b85e2345abbcc76f178b1dc45e2577783c21942bb5c94b05de24e268dc2ed1a352bfe1778afeaeaf35041768dcc96272c4c1778b629bcf0b2420e4d539e662d7693685bd213d2c965ae8b2516112d466a98b5096bb2d7417882ed1bcd354ebbb82f92ef12d7669682f91aa52d46bb58b5c964b2c941778b50a97f49b4a5f97570b6e5dde6f782ed1ab15d5e17c82f10b6e34baa5fd4bf208f411c5ae54bf8b6e5daa936d75724da37d41768d5ea4db49b4a5f5757aeae2d8284fd777213e2b241778ac2aef30bc4697577797ae2b5c1768ba8aed72c341778b26aeaf49b459556718b7a59c26aac5a31aa935462dd8d50ae8704942bd572b8026008405d4e9f801a3a7ab8ec3e3028e0712a7bc7cd0fa653da5b4cb6d06e62da25d7cbbf06e62ebab82d60706e6258a883ca4f06e22852799d107016e084c36c97052e3a56c4b70975703063ccc3e28ed32d7d5c76bb587c5220e3b4c05b97652e39441eb7486d92e865cac88387010d5e4652bbac7a52a0d5caeba197052e565c1436c97650e025d5cad895e700f239c410d807b0f9a1f143e9977507ca0b14bb79459285e3f3c8a3973d003e541c0b6861f232d5dd636c97652ee95cae03c807b2ed15c76b95971caed7) (ReplayFast.packedGroup 6 0x5fee1108269009e3e967d2822eaff3075c25d4c1f983e30c41778c24afef046c08c936c98470eec61157f58c4e3e8c31757ef8342069491357938d321bb2bb4c3d72939579e21095e6acb30284b6f96590051325e6128cd7077a32e262ec3bb192d31466288c5c93e31fbc3f28df6938b27c44e25751a6b24d1c22a933ea69f4d048e584a5269d51f69c6846b2741312ea3e8c4b272211449ca4fb799560bbc66a4f6d805e3db27afc2f11ebd1b8e3718fb6ab3f1fd4bb45569840e5e4a8a3c779228d55963fb9568aabf1d6cab24ed186f23b42293c7590a4d438637a955e8a671d64299461d8ef21872829c76121c13f2635a905280fb054c03e45c58c6a171252cc63914b1090608d82409d5b1a4475647d98a02567a18bc7cf07ca0c5c3ec87c52fee03f40828fc92a0e545cba8958d2fdd3f267e4801b2c561f4cbfa963eafef1f3c18b87d90f8a541400d962b0fa65fd4041805f2c7d5fd61f280411b160cf2833c05f20cd4b5e96b826725355fce2628e70afe30ccc3d38338afdf1eac3d2833cafdb09ac96857e386f60df45fe572785ea0bbc64f55e78d5a1a02a33d4631c59397ea3395e71cbe373aaf3c37d07022f2aabfc21b0ca1518e71385bb17cd4fee25784a923ad4d763b4876b26b9397e1bd8be89caf004400c80829523395c72f4901952224044c14a91a7f625ec2d48a90a7f716ec2d08924a30312a424f933a8ba7174c0c94f33a30215642ad92329c9737346d283b918dd1b8637084928fb31f3c18b87d90dfe5f8c3e291130df61bacb1187d30db20e44abf8c028fb31f6479995171f9d1f6618b83e52c461f3c3e28e4b04365d44a82950701fa04043d286150fb1398eb938e62a7d34fa49e5845f27b54fa6235845327d1392e3e7831726b6588c7254fbfa8c6579a725d73707211f663ed87d90722563419d97ef1f7d1396bf693fb1c96139470157ef858a0cec04e83a90256064aa70c3152951006e009801b01054d6e02f8e70a643114c235846527d149be1048e68996b32d4a70855b0a8649ba21ed35926b64c8421e922eafdb4fec7258e26afd713cc68457e985ce3502ac6c0412b19392e9fd84f109ba392abf3c6992d415f9635684c91f3d5f8e02e9342afc307ac2f057df894647da2edc09f0bb6064ab90c4ad095e4cf26a5c2e705ea352aaf3d29526aa09ac96a4d4785ce351a6b0c37d18290c5e18b8d6104365f74a3f95e707ca5d443e287d32a0e1854b90974ea8ff086c282947eafbb035408357db8d5e096abecd4d316f55396157978a9cd339a4ad849f193e20b9c17a8d58a0a31fbca72870a9bdf41446f7573b82163ecc7f4973a938b271466857d797262e141778b7eadb75b6cad857d5861a43c26b0c31702163fa47e48d609f7b1fbc7de864493a7274c6694fb78d5e3edabe9c5831f9d1c0635684c50e0139a6a848e68afa35b6ca8e53eb88de115c9f557cf8d821afc73157cd8d821afc60c56dbaa1248aaa75c08f2db542a600990a8a91353ac68c54579c1e38342758dfaa0a3515ca449050aeeb328c66582ef19f144468888390aea71a2c964548185d60bd44ed5467970e33941bf8cc6a25709fc89552e5867a5f3419a5133867a44461ab833a84ef09dc8999127222209d488c5133a5ca0a041339132a5cb4b948b4427784ee0a2c139827f250109dea33927704ee4aaaa33c28304d24b7a9a1c6af04b94b96135912ca4f31c5c39e5181a68615749144defa25e45546f79114a25f44bca409274a25f0a0c13492d6a133455414091149bdf0a0c135912a9b3336648b9911b04d644ba6cccd99256209dc93c4d9984d20a0c9724d2f9a5e11cc232914c9a5f4544236933c86b316942d88a82862f1f3c1ac83e5062d0d6635290f6862f0d6418b85070dd650dcb3896230dfe5afa608c2eb173927c66f782eb1a5d274e66083b91861271668482ef194d26e64dc89c514960bac4ee49c585ea0b9c4f849b993a626e417789c4862f1b643e786eb058250dc18b918118210c5e05880b52eea1d2cba995cf06b21f3cb1186ff28ce366437d90990fa65f3c1168317088a300abe7c33506d60e428c0c6ad21324602bbac3591f9d42a6012822d02aa0cea1acc7c52eea1f343e287ad0c461854ba8821b0f9e588c85480fb016a02c41ac51819f821c021acc7db0fb2563419d833d21f60e44186835923015d1eba384f109fa299aba3ca6309e62aaaaddc391063e506aa33c6f728ce5d1a975d2eb2b755f262738cd8af474e348b3846f27415dbebb797838b6e5dfe2dc8b94aedf2e442de8d0aaed3187c32857458d821afc71652eba5d609dc141927ea5d74b1413492eaae5308b4ba257219ce24efc00c853aae331cbcbbf5709902a08bab82d44b180559feb3f934908a64d02b3fc45f08d64ce2b38d67122aa11b49a0567d87de232ab38c47708d64532741d6711d064d042289348ace34cf49a2845526a9581e7f497409b7b36f4b03565daf9213cc27e8dca9de31fc4778951e98f331e427984e718c931e663784dd18f1312ea3e846708b64e225b4cb691895581eb2e9718ab6f04a429b4b6986fe2da2a5ec6bb0e194efe3e986ad02d25cb26c5c74b1f9d2ede108820912f514862908d8b06fe2eda64cd3bf193140c63a5857a9f9f40c4b388fcea217283453b89a914ca28ac55087550bea232a3e7c7cf2216)) (q (ReplayFast.packedGroup 6 0x38cca0f4b55b07a37f439a8e771c0e0764c2586390c6e1fd47208e1d16aa1354719d4f70a4d37f626d8e0703b218e431b8e551c66184c326821b167f38f459f84fb1bf9395670381d93096136c72a86132a36192cb5e95de9cab18dc70484f31ca939de70381d9307a18dc26d87c50c96541430a86132eee61b45aac73516aa13ec73b54f78a7e10dc024855530b6173c2ae85451e9d062e0c580288a4f15642aa854520fa173c83b44918a4a149cb1c858f0f961d740f594110d0212442f24e07b096381cc3096a108b211cc75b4e079c0e11c4c2586a929ed381e703984b08963e7cad958219086134426b848b03e660d43404e079c0e0764c37852530966084217986188b211948325821b0de381c0ec8525309610bcc37844330965a263629888aceb1aa47dd952eab670034454952f88e611947594e079c0e61ba3eac1eb03e61f542f24e0783b2136c73d8e070fa61f3426496750b21381e238984b1c0e53dec4496a108e63b3a703c4db1cf6381c0ec81f3283e12340b2844508861084ba380293096136c364956309fd381e26d8e7b088610840ec984b0b221f2c3ac84cb283e122c34080131152622426d8e7b309616440ec848b084218cc7038aaf0c664ffe2de897a899707b426585e49cf7163c2c681f30fa6135a72dce5b1cf507660ec8e6b8c6a18cc73d86350c66396e2de8c0a83b3076471ac6370c6a39ac2798e1483b360849ff8471309660f426d81d90a7e38d4a7b84430d8a61820ecd82109b6194c9ff87b90c7218d40ea87b303b216440f1864d0bce396c310952f1baa31d45f78e471c920dfc1df9573aae61012a97c1d909b64ffc2c881e328661f140f9984b0c6a2d64c4794372d4251fa72dc6351cb613cc70541d9b042136c32987c30fa6192ca82952f2866179c0f295b3283e0762ad9d3ff09b61f0ca1981e30b1e10843ae87590043612c36e802083b318e431a81d903aa1ecc6ea8c75168237fc5f78e471c920dfc1df96892b661012010c0210d01608626d86350fea622aa8dc7f5304138d631c86352a36078c0f285930fa6135c71a8e470b6a2fbaa8dd4330f861f143fa85932a36621a9ffd3ff30d6621431a84db311a1f145ac821b0c9a159cc47d84b0c7218d426d98890d8a1aa426b8dff09e63912c44c47131116236c3584db0c6a622ea828b58a7ff18d426d983d30d662149ff8b59b1162d642798b32b11713d42808e20a7ff18c4a82821b0f8a1f243fa864d0252621c31685370a76135426b86770b164ffc0fe588988ca420ac43c6390c6a53dc71a5885b10a18e431a84f30a0237fc06b8b32b10b18e431a8e451c42035c27a8b58b1075a8408558818ab2420ac3fc5b3181561ae319863530d561f6a0f8b5781ae2d5c27a8e1eb0c314fcc3055d189a2134c3e695d0abbb17742ef87cd2bb961eec25842eaab70644aad5879928e13d4531587789e6385a8a3c7f5228d618e27d8e54aeef386c70e87351c1153de31c863530c5451e30a9777228d1e06a7b84d08efb1df43c08680ae9b5d347165875a1421144841587381ae135ac38c049086d61be31b86331c2e13cc7374b5596aa1cd45a9586d89ea2d22c35ce1f09e639e2c34d5970d8a1aa426b5867813e1262c32c7d309921652012c013004a0552b31c00f2cc5381e35387590d01381670387351c09618e72387351c91618686a842f0a9a420ac2fc55520f9617624181a1114e2354306585b8aba3d4ac2cc6dd0d01023e31c8635011e1b5c244584b8d32612ac2bc7f50c95615600c8154b0a71da4b5344838c7218d424158518aca000ac27c56b2999613631a86370e2a146ac25c4650d2211c48415849813200a2c23c2811e95120e0468482b07b60f42329088b07b60f423896c121d161160d0860cb08718d431b811b0a39610624188f111a160fe0928028b07b11cc76b583b8e3a0c22c1cc7f7081960de2a4969885471a3c15153f98fde19128bac21122e94c1e3a887d306a608e41714b0381422c0a95fc069306d44ee9fc8260a26b4c1c98584632275447688e9135257d60de35a844aa23b449c88e8455223d60d63ae8592b067114c8a755d982f655e4aec9688ad4f1a34b535159a2b6114c8ac55fd82f657f4abc47278e561c9c3ee58318eb21f743958594b05f3464a17982d81b2508ac15c5672a6960a6355825eb04f1c8438f87dcb04b051c0a694e6a96b033ca5a57858dd25e1207ac20d01e9608e1db949cb043187c325551b83e6135a07ad51b01e9369617c95b0997732ec17a8da48043008424c581f81ae52babf6c0a501215e3e2c5806708992bae5758ca915f20bb466956efadde5e3a96bd7ed25ae0a0413a9274b03b1ac43ee581b9db21b12c0cd8070d99605e355829495d7605c17c82ef15d5605e64e82f115dd605624382e30dfe5cb2c09c72d0052539c02e82e2b023335457d82f91a1d4b7e132827925bd603e11482e4b01b0834be8406380c61122c05c20d080d217e37982d710be52f63f494bcb0131f4c1b4413b807208cca1c813ab00f0a54c02c6ab0d8957ce33a95f2b00719c4b574725867a0ccc392831cafdb4cbcbf6928ab003017c04057ff99f61aec67c570783ca07b405b8fa32e3a0534b3955438dca124a5f6c2f50de2139c386404d809a2fb20a2c7f12a86100a09fc0e92e0e01da001c145000604fabfec6a90d91) (q (ReplayFast.packedGroup 6 0x4fe23c8c03d0076481a3c7c6992d79195604582478f1e195c32a824705511e3e119865b108e197442b82a88cb7196c11947819f92038495f471f830e085c30b81c88bb30fec37e87dc8997084c05b81ca83b30e3ca4f418fae0e52ba084c3272895008608481d909b6132c010871f0bb21a6c32681e1031e1c86391856d0e9d1c7e26581d9021200843098d9e8043132c0ec80210c6315cc6cf40218c72008431a84db0212194c6ea81d90e661ee40ea87b30c9a3ae4325821b17de31d43fa8b411c8e391472482f906fe0efc3c784088bb31fd430a864a831f17843e0864a8317063c0c54527807e6122084c4cb30f618cc0108639309618dc71d86351c86076426d85250ae62d0cb5094370212032caf7960889970084a9798891fa26182264d5db0f210086c2580210f8618c4ac184db0bb2132c26487c50a4e5d1c340848b283e035c27f46318c6e18cc2ec8b591cdd176626580210fea076426d85d90c26577c245976c8bb300843fa84c903b2612c3a744d5a8965c64a1e44cd8432102a265d86b1c6a00843fa84c90f86076426d984b0e9e132cc30988908861b12265c56d0ae62d4c2c844c983b21d140ec86690ce2367cb44402183b2136c4a08b4900421c8c38f84c91cd61f542c844c983b200843918b490c62136c4a184c91cf50086c2584db1692008426689410c625d1c26544cd884a108c21087808997210c29398210efa1a04245941f03f2132c3ee4021899a2d244a0802103b218d431984db1542396454f85691cf6110cc2588430a5e61f2266cb491282076431a86310c66133454f85d909aa110c26489430a5d13565a481d909b613543918e7a89ab136c31a89410c6613345508a9f1692135442184d703e617640ec98350a5d13560ec869b0d2613522ecc941099a18d401086331cb207643a28941099a612c3198635153e2a844218633099a250431a84db30f913365a489410042076431984db099a5774ae884250e4614942c48443150a1c842ec941e8e43076437b95e7168a296a266cb49128200840ec86310c661c840f681f9099a609c2ec87cb0eba17842928a85168d1c862458b491282076426d8b3f155e1c84ba3842303b22cf43404aaf8c6207645a48b5b09b62cfc4a080210c661a5c2978013150a22a45574b5b8e4617840f581ef30ca609a557cb4903b218c429285e103d607bcc32982714b62d2426d8b3f0916108c4a086330d024ffc5574b598c6618dcc3b4b4b8efa1a0424585e2969361bc4a0d55d12822d243098e3496932504010863709b62d2ca828b48969718dc010894130c638224a0c9412aba008427a85011c1e038c31a861316b12506aae863509b62504309950516b616f456949418042076431a863109b650cca8281e303ca079c5a58b3d1281300631a86371bc60dfc6004e0583ce50ca6fec389293d35d62da8be096af18dc6344b558e421c8c75e476d83221e141d84021804214fc0ec8d9f30c259d4c4444cf8d523eea010c4cf00421db431a863316ad1db601081e52149133e01081e509b650cc01081f90c620764267982701ae18cc26d85d909961344211987930966082381c7030ed92d1e29781d889971f2c2c484ca8bb3035c0fc81f30c62136c3ee85d90842110c0ec863330f21a5c3be45d98b2a176426844cf804207cc3e984cf0b252d1634d843700261a0259fc6fb0886135a26ad87508ce116c832402183b218d431984db09aa00843e98b3f0e4616440f1943330fd2cfe3e995830dee14fc0ec9197088a2cfc34d84370026579a59fc1d9167e296c421402189aa076431884db283e135c4a1844300412cfe31a863309b6004c54f952f2a0a01fa010c423004114be211869730b1135629f81d90c6218cc26d852f283e135c211848b0886612c21784d512861a046ba822905ca10a47eb8fab167e27ac1648ff8967f5bac3254943b04e1c8c59f44d589b6135c221941f0916108c0ec86310c66250c26a8681168a2cfe38f81f50b21135631984d49287108c39185cf0d02192c531452fb096076426d89430e461f4cac186f70df614bc3404b3d8d36296e349988892871f4c73d859109921f52297c4db2e8e192c30a978c89ab136c5318a672a0a140449e41d989b660f4c25847103b2381c59f864b2866184c0f28b3d09aa38cc217941f2b2e620226acb3d1c0e136c59f943303ce07940f181d90c96184ca8284d5309618c44a084f514ba296c297494192862504297c527168a1f4c421852f0b212d163be87dd283e1d642458680967b381c0ec84db167e192c30995050c722d1459e84f51bf52d1670384db167e076432586152a0a60f431c8b451c0a13ec72887351c9d2d165a3873516892cfe26d81d91c0e13543e18b55167e11c4c1e86391bfa3874c4098611fa254ba70ece3909e637ea6fec4db03b2381c26a87c330f62d56309960916a7078c3264b3f89aa381c0ec984b167e10cc21786130a4a15fa59fc4db3096076426a87c32b065a24293c6710cea110cc1044d59c0e612c31c863716aa149c3e287f51c7e39d470d84fb16a65af426a452789b6381c31c86372a0a2cfc70381d909b6192c30995050c6e149cc368e088a4f381c26d943303ca076432586130c2a612cc1e842f0a4e507c37b86ec96ab381c0ec984b307a18e431b84db1cee37f439a8b550c9650cc30a81e51c82) (ReplayFast.packedGroup 6 0x303c1068617030e132c56c43158b9a30543e687c5130a260c18a86230f5a1a5cbd945fb8dd6538218ac6ff17ea30645f484e10bd22f645bd86fd130a260cbc385fb062a534a2fdcb7b0dde551417c831715b117a62e6949d182917362e68c1d0bf638242f445fb8bf6190c1db8e1d07ae2f622f4c5fb18321bfc5fa84eb0f8a1bbc828820504222deca778bd88b9b17ec60c86ff17ea13ac3778e390bd24144107821115b2524c5ec41d388f61dcc0bf8f210b9a23340e988b5097517a671c8e3316f61f343e289851306179c3d686972d0a52a45fe8b550bd2303a71cce3316f617ec32183b707c238745ec4e33840a17ec60c86ff17ea13ac37790510c022fa22fdc5fb1c7230722fdcc190f8a17ec56c82f905ee2f64b228b948bf730642fd8b9505ea589a2fdcc190dfe2fd42758e3316f638f47e0892311ce225446f88f3106e180c10287ef0496390c5e395af17b20efc48885fb1c8f0f341624e438c0639061de968c9c7b0a84157943f178d38ce60c86ff17ea13ac32187cd0f8a3b4cbe28bd9178e236c71983bb2cbd38e660c83171c6b2b6417c82f717b255945ca4e3398320be456c82f5172a305470487cf1839387660a86ff17ea306427586ef11b65f42704c5ff17d135d66ba8bd91c0f0f74a568c1905ee0e3c5ca4d7585f230626b9c5831dc61602603c715023653b2299cc1d0c162dea1f3cbe909ee2f6410883e727f2237c479883711ba21f432189831932245c1b683ff05de2eac06a85fb03062da46b985071dda167c6038d750a6640ba6bac7cd062e539460e8b3f178d14ce03d807901aa260caa494231f062f1c1508533287e3df43758c1c9ae71bfca60954905422f1c0bd94dd287e0e7c0998c1d0e630c04bf8418381aa084c39897310dfe01e403d81832e3a3e0a2fdcbd9014a02dc5b485758aea17ec5e38c0f1a530f3476543e78c862f642f385f90bfe180481197b1183a2da40c3815107ce084c0e44d1790ee306268ac11b1ad2196474540f7808260fa078c0f103a603da679c3f102b6204263ac3e52f1930de7a08f2697df0b2c74e826f1ed12d6e0f583b096b31f9c0be85f71a452d4e3ad831106d5173632295b90b992d261eb949d1f9d2d1e27689228eff1dfcac74b4589f254325a0c3df30712cfe3f1968c967b0e242054b0181aa3f04a1181fd0dfa41fa134c26704d24522542d12b25a125be4b7896d005121661f184ca907f1a2411848158dba126211fc23f1db91ff625584a521551c463888cc71a520bac6e64711ae4e5fa467146c78cea19b436246a18d0e5d4a2cdc5430ab2480a20dc035289a2054054441786fa42121f5cc1906f637d2181c30307d6386c2ce8be887d7166c6ba430397be38242d48e10854b19d433686c6848f19ec33686ec848719e433586ec847b199422642238456603a0cec8ed1f92414a063d5a50389014e25f8fd0800b00147fb83f707f6014c54286df05820aec77a819d1eea00d454282cb04ca08bc423884f10a220ac40b8243203a088c11e8195034a41ec08883fb07ee5b7c834841b2cc60cbc2b5908720ea1a3438b811d018e60ea11ecf75006a0fec1fb8a852dbe41a404680a901c603a47da8eb084470fec1fb8a852dbe41a4046841b076e0b2c11181e707f20fd479a94d7033e046405487fd05da08f4622424387ee0fe4b638323064241d48438db31e6906761fb83fb1fee014c54286df0576007c1608ef5000a0edc1fc87251fee0b2c7ba8265006a001481c822f109e205c1ff83f707f62a14b6f9069011a0edc1fc83f5048602a40d2907b033a40741a0971505960fe41fa830106823a346bb42439eea001481c8ff707fe00d416583f907ea0bc40ce901d068235ca0cec3f707f25b1c19496f120ea421c388854530a5014e7fb82cb1eea0994002823907ee0fe41fd83f500a63f54b6f86df058241a415d8ef508360234121819d20720ffc68b8c9d06820a5c80e97172de1090e01a82cb04ca0edc1fb81e707f60fd479a94d7033e08bc61c8c37048e0be4620419d9dea00d47fb82cb04ca0c8480e819d045e0e5c423800710a6090a0cecef5006a3fdc1658265045e211c4298111054a06741978717210d0a961658265006a08bc18197fb1d62091c0718fb4848f212c431884f102e0bec1dc80a8833b3bd47fb82cb07ee07e40f383fb19360c2c00386a121020a4c758810701d22c02029cff705963dd413283b707ee0fe41fd82a1058a029417e8091203a0e5468a834120720cbc843868d0e2e08c442388570222067415240059fee413400282bf150a3f5416582c31dea3dd4123803504ca41a41128857108e08ba002d04d059608e48408005052e0b0c77a97031fee0afc5428fd51eea33cc1968847109a421c42b88ef05521984195883f1e69001682684171fee0b2c8408271209a0afc5428fd500a641a4112885910ae50744238f75000a233a029d703014a3fdc165908104e20fdc0fc83eb03ce0fec1fa84792dc63f545428c9b193a3dd401a88cf0caa211c427805500a6014442b881720c60aa43698aeb01c6043405484db097e080c0bd8a591941091eb718f75006a5c0c1658ff7048e01547969062848f3f541658a8504ca091a557c6912ff92a7e34696d904652a1616582c91fa9296e104820d15a9250ebf7919b034646fa4a0cc671c26180c70647d589ee)))) (q (q (ReplayFast.packedGroup 6 0x20c0208f7ea20f1e843cd87dc9eff0afc8994e8da20e18ba684c72316531a5c83f4b0f877a593a40cc02b07f63dfc02f95eb1ce20b8c0f681e501aa54040218e8d0a162062015c02b01092bde25f8d18903311947df48138e4e14ea242caf71a1109c693e836880573f2402f80e3155e020caa9802b0086445c90a8219250612d406b810d097e5e0c5878e8d1652023425280ab1026206413888f1113e3d1c32b8484a5074854b11805f210e112a940c30d06d549f635887611f75445e88b9215a42a3edebeb85bd1f6d49eebb2976ea22f5da4bb7976924f60bac88b527ba4f65da4b8d527ba852485602f962b2aa62abc7e48e39242a3624bb28c02a42b0e443b08bf52b76484618696fea40f0eecb464fb79f6e343a902c603040a54da8d6d205235a00dc95a5205806a00f48f3508b88d60012724c46b261138e671c908b1c91480e02f963aa36717443c351a79d1a2ca42528b0fa34e099458751a7a36609f48d345f98bfe17e467e51bf93a226dc17789c2994f0c741994af795ee0bc465351af8db21b6c3ee519b938624c417689b6a2572dfc1788ac0a16339ec20850a583c607ccac98410a10f1994b7c50859d160be45784fd59faa0bdc17a8ac89bef335466183bb1a252bd656085a915e92d8e5b182f31bed391e1578e46a1030bd4591507fa9521a0436f9422a0f70f8c0e64ff79fee2e4a83ac32b058941a63cc879b0b0537063cf87a10b05317636c86df2a31314eb928c5d18a60efc6e04c5d8772317275cc1bf1d714076af596cb2039418e17a82f3166d3a2e5908e8b198d2ba657482ed188141360a3903987c60cea811c1e50f8a508a80ed42f05bd3fde56b82f317ad3f565608b8505f22e4a7bad6df079a5962247c0db091d3d0610d810c9e6b49b484f85b52ddd3cbec088f2f05ee0bd45954f2f96c20bcc6fa4ddd969a377467c4f27abd650ba6eec2f31bb93bd617b82f919953b7665582f115f53b4e67094c9170d3af6932855524c1352ebab8b3684e33a342ad855904e2352c143827d1c92481419792829a9709c4940921525da0cbc71c427184da09c41328e4924220cbc9644d2b9a9634ac1758ddc9d6318bc31585cf0b0114b6296862e9d3b02340554e8d9d1a49ec13892b89d1b09f413292e696532ca413e826525d12ca6960827124f92c3e13891ae922b24545948b0e9d170bdc6e64e7b83ca0b8a594c2e905ce2ca2587cb0f05e634c273bc30f289539d61ec94ac9cdf035c06884969cab4e8424e939a9c9338e493b8271255538f62dd8b869c7309f496f4e35a5561d949564e338e4614ba704c0b32cc52f3e5a48bce8483151c120448f891e507a703c7a52ed935d63b29356982b03541714c0f840a17bc32248f789ee180482847078f1a23dc3834bf58ec2506a48ec56912392f6658194c109292f1e2c393668bab1754aa14bbb8a8a4dba5aac6cb097e22a4006800f2d6e112a596c7152d4d247639185cf0a75236e0ad96fb1da11dce1b882ef2db518f60bd83bd035917362fb90b08aeb15d457e82f919ad15d617a82f716590f9e0e4919903890d16a7d8004862b1a4437641838abe3cba076c345062a15d406a94230dbe0b8c60c80ed130a260ca498bd905ea2e5412795490dd60b0434083e729a62dec2e6818287cf03b460c857529262f645f48983130a1bac18a80d528461b7c17182f5172a093c34082c10496173460a83e709ee45d4300818316f5173606a82e307f618ec3fa97650b9a0a348174575983238d4076434587ca03b2026c04d304d05fe31f959881db30741a28c1501da2f640bf8ad90c7a2dec30183bf0ee603845fa84ed1246237c41b94d50ae91dce30183152846551c1508bc72bb22fa231ec17f1aea2b621d2c5ff2a6d05fe1a28c1517d213c43b98b7b183a0d1460a8e0901da2f6448e88db0fca191446e887d04260c5406a942305420fec4c289832a920ac405b9731178e1dc41d2862902fe303c31e83e32e3a571c7d1491d862a0eecaa48bc68ee730740768bd9077e0d1460a8603062a0354a1182a10fca5524b278bc681db03b40e78ad881db30741a28c150fca56bc5e380ed11be23cc7038e4316f503b6ad78345182a03b47038b7a81db083c60e87e50c06248c07696648a671ca418e43458a662b641a28c188b9b609c3948334868b0be41a245338c76307418a83fb130a260c06a821b28460a8460c85cd293a2f6417a8b952a920ac45f48bc7077614cc05b95ab2e6117361db831501aa508c150954917d22f1c1f18533983a2dec2999579280e2cfa18ac5cd182a0c541a2d76917b10c5618a83b718321bfc5fa86ef068a2b641068e1c868b0d1418b8c1c868b0c541db8c190dfe2fd43778be909c20d145ca82f52fa20f8cbdb43458ee62decbdb83448ee7173460a86ff17ea2fa43e687c52f8a2f1cbd48b54868b0c5460c86ff17ea2fa430584e1068a0f345e345e98cd21bb21a2c6ff17ea30643f88315076e18e4377968d1226246448e887d2d2223e444a8f1f0e0a5d8c1a286b906da50345dd431598321bfc5fa85e917b21fc418a8c1d0ee62decbdb83bf17d2182caa08c0f1d962f1cb32968d014a244c43e95a70589387617c84ef2fa11dce37f8bf51832173460a85e917b20c5460e87cd0dde5f145e38be9077613843b982f915b202dc7888b55aa4a303a3b9d4992fa2) (ReplayFast.packedGroup 6 0x473c9b187910d1e07eca50847c8fbf107c210842526da114c9b94547884a151c2a1855b0fbe0cc419392388fbf151c2ac8543083e109465a832526f5151e20f84250a8e32d4192841f084a2eec9b64547883e10941988327246a151c9b641f183e21f72153c03d0d1e128c1538c848fb31a3c86b430b823a0e541859415294919560c283ac8387070ca2946238c6e18d429145c7881e326228ac68f1e7512e601a8654896f0c5ca8c4411861a0d941b187cb16b509263518248842b38e496b40f381e64b020aec9090f5e303a079c38d14aa08541c68a55149e291c0798023002a545c05d40f392760e3452a8a4f148e03cc0ae8623096d05760378933083e108c20840f3871a29545278a4702ba290c03789330846109407991c30b86471a208c86d147103ce5278a4701e601bc49991c881e70e3452a815d148618d403789331496277449d80c307e6179c311861f1472265c51f84fb040205f407995a310362074208947b119220dc520949b035a14540b082a1076e286cbea8a00896f28e405389968823055c502438d8f12090a037c24300de073c960806f042b1fd410d864f0c3e28fc2d9896a82bb1854537406f947626940ae838d042a24b495a841100de267c4da89ad0fc612dc3ec898a896f0e3c20989a90b7626c2037c92d0bce0f64103833f256a00743398421084a5274a5694ef21d60e3c3e187c504be42941718595017a40c44e3864511c2207c03785bb156d01be03789cb0b42275a037c20700de12da208c92d0bce4ad44ac83d912e226044c286f1293a52b44be838f12b60bdc4424215a92a256449685e7256a0f6c3fb84112aca08521c6c15d1476269449685e70b8e1f7c3fb83db09720e3495a8389042a103a3efc421084a2644420838d07121f7c54b85a9156d1f7e95a87df14e216a453e47df8fbe1f6473a898a8fb3081c3ec47df8fbe1f8ca3689b48fb30bdc06286f10fb108561038215043a267c4c589a9135a031403789c70fde287c3224991840e4ad44c88a09142e0f6450a87e1295a0e3c4de806f1422031427786f105ee1af441145c78b8e258a442c6bd1df9171e0ae8959167a28ea25cd4951321057651d89a5125a12e42e3888508421094bb4815d142e2acc42085a3153905761eb92b513820ef40ae8a09071a532c4e48a7b00de0bdc8a5415d938205ec1f79769040218e40629485141a05741c68809139e2ab440d806f09de12da4e0d7692b5e080495a8a2313fa28ac062838d09da270451795d71245287e17b9482910b171cad7892d0402179c95a801d0ce6108c212833f07e2056c1eb9769110a287c5118a2b0c720314276892311ba20240bc817d144e17943e087cd2c8a104412f8e7a943f179c95a8a1f0b7229da50fc17b02b60fc41008639018a20240ef8835110618f4abc80a52ee522161008a8114662acc31c80c502f633cc473948f1575171e49692b50b8e03144b845c7a56a2044ad7892d0402179c2e3898712c6259c3b883bd02f60f5cbb48389081a25f44c087c32ba6523a2e3d2b5102256bc2e3817b12cd204631c89708b8f4ad42e388e712e2261cbb48b4712f9171e1f8833f2b5e080433e801d0cd619e43398421084a2214408815702c2171c12f898712ce2494abc859505421f4c16f4a05884210942c745c78cfa19ac33c86730842109449285950f86591225cc1950046005405d8a3b097226920aec421084a056c0ae8a0d10822a4a27cc751108912e63fb83df08220784ad79643125a179c95a8421084610942868a0509f2029c8f991f7238a1e6c2f284b914f6288c53b82f70b8e272225cc0a70402031423d84b9154a2a843f790d108c63ef2502c201004e00740118015084210945348a5714ca287c4b78639018a523c0bd85a311ce297c6798841140924b64969769129136c60f0840e925b24b44a84b3d842a0f6459e49a5947626944a887c7125a25224d2ca3b1b622692875d0eb15621fbc55b50eb8fd21fac5565031ae1a2ac278ec41f084a05442be43e1842a0f84a5c4db1a92a090a4d2ca3b0046005405d89a48b8f05ecad780270cfa0e3418e85c7076e36c40d48133071e0cca2e3c17b0402171c41b88df0c8a36c63ef9644938f13b42818a7a934b4ad420f8423138e090c53783df293a143427c89a5014e47dc9ef91fe94df108c2128db089f313e42718a76938f4ad452b899b138e29bcad79769143e521453249c793363c744e38027003a008c20f8015084a0f6ca65896f00de43ac81881549e3b559412149a58846267c4cd89a92cd62692784c30d06693b0e15782c49477292c49d92b514761bc42778a39228e291c28687ef1d86090c95a8a3b084a3c2478e8a431436074e2f581d29d871fbc49d820f14721bc427780c50046107c00a89970176180405390d11d86115c8f45147927628ec52584ef0a16090c51c893b004600542119533228e265c05d8a43014e5e9a960ca47149f16dc52752b58dfe108421180e109b14ab6b118242a50716ec545521581c2508288bc181028e0722842d56d1bd2071a828c21507b207227bfc4f720a11e06a0495ea8c530eec3b88628874f0e9c19e402b955e017c015808501aa2064aa992bf0f0249ec0424e71a10a338a684c4a527812066af58e7105c51e06210802b103208a43c086b5090e50240b5927d0b22342495f94c100be)) (q (ReplayFast.packedGroup 6 0x1c3203ec00b00df0e3430f82428017002c013801d004600544b785bd14d5002e210859b2b061f4c21184250b1e07cc26c81eb0f96179440f83f102ae210403e85e7082a107c03790eb0b46074426f819503fe18ac0648ab1154e29f455b84f7181e11ec46e91ad1192002a064c195084610942f283010b7629dc55686f102be442a037c5470b3601f418084410b66089c2cd807d060211042d995830f861084212858f03c650cc0ab881f0bce032406681ff09b60fc420a841f084611ec8d6800b119a22d4aca85bd157a27d455b9541077e01ba220c1950842560c3e98423084a163c0f984d903d61f2c2f2881f07e21d442f38027083e00544c2897912e226043f486f11196259c1d883b72a82261c30f87a9088225ca113c61f0b7a2a2a066c421084a163c0f584232b061f2c2f285bd154d032621095830fa6108c212858f03e613642de8a7c801705f411389090b921edc08e96a914b2230c06480cd0015137e1138415083e108c4be898512f225c440887eb040a05f426f847b181e46b446e88c91012172406480cd023a2004b5445a38b6625f42d6898483a31084ac187d3084610942c781f309b207ac3e585e5103e0fc40ab87510bce168c4be895912e626144bc897110221fac31284df08f6261c3b781d110ea23a437a895f00de0dcc98345a3884210942c783010b4616ec4d48a8703c607ac1f196348b471084ac187d3084610942c781f309b207ac3e585e50bce2ac44d88aa714fa20ec46e88c91e42562c518459d8fbe16e42de8ab08a8f151c2ce85bd12b218844b9459d951618844d8459b953619f433586790ce616f44924359894a4f0a0aec3bf0fda179c2dd837f15264324309888d151e23ccb00407d82ba01f41ac89a30b331664310970e8b332a0c33e866b0cf219cc2d9892486b301f41ac85991562168c4c245998b5216844be435986b20e362d3859912e50d6631085a712b101f603e85a500fa0574b88838d153a187c1ac407d82ba01f454d444182aa32d203ec07d0881161e2cd91eb0a8a47c2220ca8b0b3a261203ec44111b601f430f858700de03cc3fc8abd14d627d4a468ab71ebe25422c3c5a70b8d110603e8441110a161c2528a6a8b0f107c21084252756161c9d248db82ba236c81849338b4e25f2496c6f305de3dfa46dc15d10392216210842523b6161c8ef481d8b3e19f433586790ce616e449245c7877e261a220c421084610949d985872779057603e85e70842108c21288412b06163c3a887c30f961f4c0ab81eb03c607cc2f284d90b8e207c1a8887510e2222c40e8985154e29f444289b103fe05f47a289f500de432455e844114d62ac423d84df02b9221621084250b1e07cc21195830fa6136453e81eb0f96179455389850ea2055c40f835110ea238c41d8ab10c425efa41dc5af04164a0c3128a6b157a137cb36481d80fa1084212858f03c607ac41d88850b7616b44b9881d2c6a256240ec5e7032a2072442c07d10761084212858f03c607ac2f3897d0b6a2a1cb1a881c9077560c3a88421084a21043e1858f03c6171c0ab881f06a221d444481f308461f4c26c81eb0f9617942f3867d0cd6110441d888511b61d3c31685bd12e625e44c389711e421cd423d939d12cd236e31085bd12b1221646d88850c42266a46dc027003a008c00a896e910b16d452e483bab061f0c21084250b1e078c3a888410b8e055c40f835110e2222c43a81eb08461f2c2f281f30fa620ec210842309b2009c00e8023002a25bc5308a5703fe05f44428f4513c1110630f84409077560c3e18421084a163c0f1943309b61d4442085c702ae207c1a88871111621d445b888903e6108c3e984d903d61f2c2f285e7107625e44c3882512e120ee210842309b210942f281ff110a20ec46d90c9293a03ca46dca811e722aa2442c06f21925d241dc9547146520ee4fc89e313d2209623d9454903f1084212884112c616f450a45c786da171a0aec8e31112057240ec7df084210942c781f30846560c3e984d903d61f2c2f288410b7626a45068a65154229dc0ff817d07e23b4431a88db10ea03140678889129227b4790954914551f7e4c285b712f9110622085478b6616c44c24441951616f44b941fb840605f40d5407d883e10840fd8441064a01f49b7845326e901f60fd84410382151c3ef807d076e04cc40e86790ce619ac33e892513462094192841f084a207c94e91cd26da00d4596481f8842207c22991cf094a297a412c1ff0bce16ec54986130c3e2a3c54e817d0ede1f8441d407d8882070440e832b064a1084212858f03c6560c3e18841083e01f4229936128e2326203ec81f2b061f0c21084251082007420f801526ce4a7c8e7936308da1a3c2528c9922b601f48948082903f107c210842326d2114c9b847df864a1f7a40ec027002a05523efc7df0842108c21285a508a64dc494f9373239e4dd4347871529e23d1a3efc41f084210945e3936c888307ec2a383b729b2110419c836d07c60f941e683d713422a3451280f3040624443c8d6171e3d1106a6c854712e6151c1f2867d004e10842118425151616a45418841063a556c1e7862c83f7151c198832d064e107c21287df03f6161c3c8929d239a48d49b080352fee11f40b988251176110432c96ad04f24c723c8c7df08a607ee20f842108464dc49b3929f246e) (q (ReplayFast.packedGroup 6 0x5860d3893302c2552c275867309da252a0b0c933122a069c0b08885045a08a4115954b0e5a0b7449887d30dde1f143e6894b017a07b40f29605076a55ac3f78939042224dc49a863303a6088c1f2895306860f8c49743438ee208441f8863302f6248c30188dd22ea21f440483430745088e1f8822d045208ac9b2930106964b820e9c939126e24fc1db88e907765e944a996ed127a18740e9894482c3058448a81a7045208ac39682dd0f8a0794111962f1385088e0d3893302c22934396822b04520b740f2962482c324cc31981a7110a08a4115822302c212ec00e872d05ba1f4c37780bd2c0a249450344bb834e24cc111816105f211e6116822b263e0e5497941618fe622143398161076e0eec1dc8ab913565e9439696ed14ce1bbc30e81d315450586062820f045208ac39682dd0fa61bbc3e681ed03e65814507816106e62ad20b0c7f307da147c8ba88930bce22dc25e84bb087211e42c985e3152a2a8c3ab81610b89088e0d38933044608b4114822b0e5a0b743e6965b145919ce4428a788447221411682f90446544c00e8a210ce629cc2f785ed133a561c53f4223910a0edc1118a212f4a02947b149338caa069c4428a75122a273455586f10c7208b4114822b2a961cb416e894709d61f4c3e287cd017a07b40f29605076a282c51489252ad62912492c3f1045a08a411582f90fe2083498f92f325aa0d2e1cd8349873a0d241a59460922b069c442954b122a2494275894b09da29e2492c22904c60a947df4915834e552c1318655045208ac0098aab128e0bdc27594f528e913ae32a81a7110a24542758946922b19540d388850a0613bc53a4909934e0ee451448e9927224dc1dc892e89d713ac49f48db8a7a15fa1d6c6bf04120dec2cd4223845a08ac1d683af03da1f3411148c98f82540a00ec20d003922d61dd980a910b038437f82228cab069caa5872d045257ac11582dd03ca1f14b3445cd82e23be21e9c0a50b99069e1e981a7131a22d40d3898d0caa0f4c1f4822d067625740a885af13c9069e1e987af13b2195444289db13de1fc4116820302f60ee41f2833b066a04cc1b68405112620e40d3481d8ef21eb21e9c9f7110a276c1e9898d077e080c32a822d119242ec4498839103a0cec09988db13b219cc4f385f703f5236e44289db077e080c0bd81a7834e0294bd2481d93ee0f4c4c688c913de0f344ec888513b6080c85d8771111a23cc1df87f1103a1e4a464c88513b625741bf89f287a7195411683d306da2c621e9c9f707a627643b8888513b60eec32a89ef0fe208b41f1833b02a225744f282091222223447987930c0a277a32ac8c9048d0f4e116822b07a61952466c4f711971804a8948c98e9627cc4f285b512b922d6a8b89ea911302dcbd24885910a26344ae89f30b6a16ec4f2960313d522161eb819510f308ac40f972b0589212611492d2908345141ca915c90771d2c1f08024903f588c123481d8c16277a339c1910ce51ebe116822b07a243c23cbc21b12150bce4e189b713a226fc4c483b91eb5025600580d707f205ac3b097610c825d7404a810c81eb1fcc17980f48f2b1e5c3d7879490231f2c3e183c91b620ec22fdc00b0bf5063e005818e90031bfcb6547df871e39d2386c1bf01325542040c04301011bd638686f508ca438a3d4c7a923024d3424e933e8f534d2c9a984a326791c3637a917708b245ea37ac46108e611b49e5467d9286538a33cd1dd278a06849294673845a08ac3c283b48cd75cacbd245c9922a2baa2e3c19f1a29168e6ee8ef521022bca2cece8b20c639c22cdc7f11dfd16667ea8ff689c313ec2708acc8a8f140c7b844df88c64e22220d16508aa45a2212c45708de4e5216bc6f305ad108e1348a84884321e4424441f8f9a1eb220ac46f261d0b5e11c82d687434e2c8ec438d8f961eb2185c3e506790a9e177837328bd090e18b8c14844f084c05b97dc83a30a8418083a083870f34186833281e7092c8ca407d916e2224270847b2ff2549a037c3cf2bd1009e1bf90c880470ef4a6d4015aef6237a005c421084a002c00a95830b1e1f0c0f1864f0b3900763788e1c802b002c33e866b0cf219cc00e8925002a3c7454d85b515050056005881d003a2a4c3e380f30cf219cc335867d124a107c21184251346005429f857b0afa2a6c3a5832f06620ca41bf8a9d077e4e049c1935f270e4a8c1539384802b00744d186790ce619ac33e89250016009c20f8015084a2a0c0aa813921da49842a0925e803b169c2d289848017002c03e859f003a002c499807c803b002c037807c8017002c0ca85470b39002e2ce800b0386560c3e18023002a02eca468421084a163c0f1884103e61f4c33e8027003a107ca1981011d420744aa3831d2e7e53442de8959088225ba0e8cea108421094420801d0ce6098414c8ea1083e089a0e1c421084a163c0f195830fa61f0c420800b003a008c20f8673002a0f5c05d82bd2a3209840e8943303863a8414c8227937259c20e8d5830f96108c21284210b1e07ac2f283e50c5501f62cc807d01e6002c0118015255a02ea03ec6790ce619ac33e8925153616d42dd8a831526187c310807d1539057e38e830a82bb141c288815781ae136203ec67d0cd619e433989251346057454d400b82ae002c03e893282af167c00540cd88e24f32064c7f105de) (ReplayFast.packedGroup 6 0x8486144bb804240aa23cc021208910de0108fe4879f00847c243b580423c0a1d1c02121590e7601090be8737008486543998042424a1cac00b058e0584a73434987e240b2179c3bd2f810b4e3389678859b0ff45b442a583fe548213ac3cf1fa509ce35794f283030604b8e41a986e2406a0d3c42324ea4a2c139911481eb09d40d38247292a03d40b081a905da0bc452441a9aed6058207ac22b034e0b1407a824702c208a497792d305a606a44a58939127a0a94be884db09ee54cc4a342a5834e091c1089517128d06a60d38247054a083c10681a8854b08a407a92d304564bbc2e28ff5014a069c12382a5059a1fbc3f881a8859b069c1238a490fe6545c55542a582c20b44152839d05a60e6c07a81a7048e0fcc1a482cd1492283c7aa843709b654cc55542cd834e091c0b0854728ba136c27d953314c50a96116822b048e43c40d38a1d04ea24dc07a8161145a525437982f109f6603450c40f581ea09d644481a683a7035ca0f40f5834e091ca4a80f48353545c52240f5834e091c0b082c72a2e03d45a8909f0b765d6207ac2f3054a069c123951703520b340d382472a2e08b411590f102c208a407a885505320db41c5806d09d656c4447889310e620840e98275073228a44a3897b1e7e0e54768439982c216ec4958503112d09d60d3824702c2584c44b894e83a7258450985bb141503d60d382472a2e08b411590f104ea074c07a4275845a08ac12390f102c209d45148937137e030c49342758fe20584276823b139a24c410897a5014a151a07ac1610452282c4fd8935137613b4061850304ea44bc07a42f3834e091ca8b8aab12fe16ec55a42a5848e06a4116822b21e205841528a2d1492252c176822d04564c8c1ca92f4854b069c12395170352058416682ef034e091ca8b84eb045a08ac878932325ea0e540e98a1913f625941b882f302c106a635c81a7048e08b4152951707320cec19a8151071606a4be54399848e069ca8b874b2f96091c3a58247034e545c35c81d30353058416384eb1e6a40fc0d482f38de639a20d4d7c70ce6284a0d3c6c70352069c43c899504520bcc1cc8d991311069e0d4866b034e207c4ca41a7845a08ac12390f10352264c4d582f313120e644aa86bf00ea069a1ccc01b05e705840d489ab05de1bcc42a97a506da26bc30e86bb1cd106a633586c707460e6440f824703521fd4116822b21e2058416397a5014a0ed44df91bf13862744179817b0fe2136c69185e72afd0ed6bd281a90436091c3fa822905320404abf959f0f4a42a21d1c3990352207c12387f5045a08ac878822907460a64bda97a4874726fc1dc89c287335e9413181a9048e1fd411482a52f6a37ba1a3c5f52a2106a643c81a9059b293452241a9845a08ac12390f1059a24240d483b90cf506a6116822b048e43c416689090fe61fac31983a3035205841f98229132626ac1da839507321bcc17792cf0d9e0d1cb6d43a389760e8c5058a45071211e225dc3a310f227fc25e84bb138512f633a838b2d8621521d1c3a303a6263a1d1c22d0456091c87882cd07720e8a166c1d30cfe0b344c7887913fe058450782ef119a280a166c67f045a08ac12390f1059a264c25e8879143112f6116822b048e43c40b08a2d05de233450e42cd835205841148757097a0b3496944bd845a08a43ab92d903520e6c33f84f90fd619acbd280e3103e02943e78995097a29240d694790fa91f3e51a881f127913e611682290eae4b640d4839d073619fc42487f304523e9c16587eb0c66091c0b083f305de0b9c33597a5014a27444d58a670f9e18040d692e3106a13e48834757835219fc3f585c502c20b44169863307e60e6c3ab83488fd708441078205132a207c49747578fd61fbc55a467f83a606a4116822b048e43c40b083f3045228a44d38a0b02f61714335881f148a2aac7ad82030fe21bcc177802125a60b441a444bd932a180451a44bb82c226545248a35040a1bcc17588f688f3091c116833510760cca21bc63302c20fcc11682290fe65454449888b03be12f442241a9848e06a4a49866a835306a40b082c7086e26544e18a45149228d410294810de623da21bc22b2f4a02940d4867f02c208a423c843704220ee44d589990976262437984f7250a4b2c13396da88f306a433f8161058e08ac4d389c507724bba0d4c67f02c208ac0d48a45134e0ee497782ef155506a633f866b048e0584116822904565e940528479132a292451a817b040a1bcc3f7860109ee3ef40d486b902660a6408093190f4a0cea23cc0a502c208a41088437077226ac4cc86f305de13dc23c96db0202584221bc24702c219b4115801325de0bbc4d58a672c1e180455193030f4a18649828a89086e156497f467f845a08ac12390f1132628a4116822b048e43c450c867b840a08b4115824721e2058450e8a2d0c0224b2339c37106e6260a32ac0312ff518761068209125602dc4aa45c582c208b4114822b25ee4c6c16492d88a3f008482c44ed845a08a411592cb072a4b3a0f4c1e9115513ae5db8a45041625a225ec7512c9912ee0b082c705ce466cbd280b713110ed627b89988747074c4fd434b8fce481a1a1c1e3081d088e45b90e0834f08b4115884082c3069c114822b1f8205820e9c22d04522fd433f866d0cf619d4480416182c2069c44286550a19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2936355899094970b6c14a4a49863e0cac0984a478ec223da522c6a93069290e3eb81f50b2529060a58028947f11b4239938c94774e343b393dc94731f5c0fa9740946b12748fc4a33807e0264293881f02521642518d44b090d28be0f381f9020d28b66f7976e9457084c0e34a29820603ec0fe4a278b421f720ddc017037528961b4831f06d5288e6b98fce944315fca9a41bb801a06ea0bfc17f0eba1a0250fc8b323ca117c8f74a1da56e11c495c48b388d622ca50dca1b2566117c95c4a1b88d640321e1c3c31bf128166b88a051be128662de8bce942f082c5644a158b0616043158525180527064e083791ad9284e2ad855d0aae4f8a508c93b08951d6e3ad9263221a115c933475b8eb611bc22a91048eb7440c231925a8b431d7c3ad8680887f10fc2d049cdad0e0ce243bc8771399283e3b2817101d9283695292ab08aa4a9a505d0f908ee117c8794a098dbe1a02503c79d0f461f72502c37917a9280e3f988890145280668e8371175527fe4ff93af08be4e924ffc45308d64ee220ad13513fe105489e49ff88aa115c8a249fd93fa45cc4ff916e93fb27f49dc845d278d27f64fe89ff88b611d48b649fd88c64ed24fdc40b081a0794ac943c3878635da4fcc0f513ef07b40f28927038927d611c82cb0e520d844f9c99f0d0127a69d389e9275127c611c82cb03fa20944c841bb803224ba0dac1bb036a07f24f7c9930e520cea4f6c041067905b60b681fc93d34e9c4f449eb8e8a0cf24f4d3c509464eea4f3c27d04f645ca4f2c7f72161278e3cf899293c30a34a9c49df87163e6a4eec98b04c1276e091802893b34a64b4c933e83ef07dcb4548e9834223a442749d7831617824e8c1e703f20432474c0331056205c7c64877813a23a2434c8771772345a2e1c68d1e95146e2e186570cb21c6c434851a939f207c2c749cd824e07f24e5c0351d39167e4e585a70b3e2de460b83bf17a9272e4e589cd077e30242dc8e72939b2f442dc8de493972dd42dc8c8693934aa4995826525b909b6136827924fd178e3be85e2831b06340c48028938f1a44b5e49c38ada367a4e0c37106fe360a4dfd1c1267a128499d49bd9ef21a64c4149bb82c604c24dcc6f305e252f21a1c30d07920d0a15cc2b9031a55f24dbc699127126d630996090f86193a4d9c7f52acd26c63479120935f019403081fc935b06c40fe49ab8e8a24da4d4c09d03f923de1c588f68dcb125c24a86e50bc1269616d973c93471f4c35889a183a6112a31dd6cd0e9d019e31d806692d718ec4b5493b8c7624ea4cfc63b235d204e31d8812933b18ec88345338c7614ca4cdc63b1601176631d85d8933318ecadb49978c7660c24cac63b3035024e31d80928e4f18ec39349938c76609a4c8c63b2275263e31d8ed88e5318ec39441298c7604a2424c63b1091263631d9464931718eca6148358c7620d24c4c63b28551f7631d87dc83fb18ec0fe498786da31347729098930b1f84a9549838c761c9c7f149738c76019c2254197991a25ca0a1c117032e050a31fc3bf22e911ee736847b1c7d08deb5982368c7718ec31f8c028b432b5456885a115b1260601a96a692ff1a3493c497d8d761afc619497986e235fa4bbc15120a117b667385ed19bd25ce4b88c730bda31aa4b8c5ef0c0638924b7c53b0e461dd43d6490f87ee18ec3fa877b127520464878b6b07762db2084c32d02110d0e1c488111f720d9c3e083428b5716ac2d98be492d700fca8049698bfe45d20c7c3e3031d259e7e488ec92c70a5c042496192b6091a4a9c0f512c625841f2895292c3258c07a83e307ca259c4d98ab912c229b24b3c0f507ae0f9452849658e660ce24b1c789048d25863f880f5076e058427d80a71ea9257e2fb85ca92bb14942c7495b87ca03d2459c45323e91b3e45986ce92b31bcc2cd48bf976222fc548406780ce388a4aac1910f0a0f34ad449518bfe1f524a7c0df0051252e05c80b3103d172e0be85cb216a43224a4c699128f1aa436246758d1a0a047b796a3046100060008007028101ae33a86ab0d5201ac01449458fc65802110c2211f49250e309864f03c6582249fc3e9039924f635582910d9124ee356981c8017002c7ba4939801641fa49bc00b165124d600595f081ef002c07b45278016149a499c00b2f0924c60058b4a8efb002c3be4491801612420c5c00b0315031e00580c6925f002cc09492d80165692495c00b2e0d249e0059824924b002cab0491580165ca2484c00b1e2d0c6600583189203002c84a48f7801631ea474c00b2eb9210e0058842916b002c740489780163e0a444c00b2ce522160058f7c90f3002ca5448498016571a422c00b2aa92106005940a9077002c9fa483580163e1a3bbc00b0eed2096005940e903f002ca0847f380165012014c00b00511a0600586808fdf0efc86495710f2901f62f986f10fc61dbc03e891b0f191b86a178bd90dc260b23f5c0390e2e5a9a3e7cc8b224d07c60f781f085a719a416947578fce22d2367c5f31049032637980c887ab0f54ac446af877e2d62026c2cb009909a61328268854700f415146a192ee2fba345c03511c9060e34581828cff1a3c350467b8d12611a339c21114b519ae1068da48c3b1fcc4f843d187a25f52247c6f7091d17160108f488a8f008480344f9804241c2276c0211d8113ae01090c6897b) (ReplayFast.packedGroup 6 0xec43e59280887b199433796f686073efc76942158d9a5f9c10a42e1ad2a0174b4980d505c10856042843d06062b9c10a8c3599ca16f45c34ae7ad2a0174b4994c718ba035433282e12dee0abc5544a6584ae1a02181c43d1cbe2b9c1818e3914c90c0e02e82291cbe021421e8ae700561c444768c5d01aa095cb1e83031356323472b80830dda01043348c3495cf4c9c53fc46b265d29968298a98887b1b3421e444f867601044018a8f14c910f621e839106da113c0429765191a31ec645907500820c8436f86ed0cd21a64b158e57010629fc81383030fa614fc0a8892f0e2232145734c8b991a31ecbf38c8a991b086c1fc87f512160c5ca8383030ec22672645d76506760b14188830f0dbe30d4376944f11d9321629f96ff18c6255429e857b0bce321464586bd0eca331c67387ef184d322e7188dcf077e31c2642cc6f1c5e0efc6e64c7baeda1b7c16245e98cee17a2631d3412d324a6a227c43d07220cb418f832b189a0214bf3844f11da395c61a444faeca017c53f844f186a53a435881631449313633b86692ded30d61818c2f8b061604309853c976f38bc6e6895f1c41299649787d306d510f621e839114ca0c8c16286df2c7a5db44768bf512ce1d0c35a82d9126d299621e80f507220fe4b1e88ed287a1d8402f802b24062edc0428317133a299419080f712ce0ac483a4a659e66160c5324bb7872258f4476805f0ec250f421e80f507f21fec4cf86ed058a02145db832101ee0ac44b34bb78cd258f44769203005605ac3b080f507f244cc799928114ca58242c187870c561f747ca818e887b0f9419583e3063e0cb41c8833f2c7a23b43b0816b0056480c746843d1e662eda616c3d707212c6699491bd094a4c9a4dcc30d075d26de0f181c492e3308c4db4939984624e249bcc23126d1dce1048772818f03d4063413f84f604fa24fc4db093d050e28089b8806700cc0a149458c0225c249ac5f3128917ee3d785fa8e5b1cb449a48858fe22c62169c67705a520ee61188848573308c41d40d981b20ae2611d54b12a5262e11c898a8e0f1f8c3834c0792f658fa5f6c6dd1ae515462a88c0693370fec4cd47738de61dca09fc031027d171e01c85c696331afc5f64a73877a57f218cc22d063116be2d78b1918f926fe53989bf269612948e24c0f857e5302605c3811655293e0a895508dcf154c527400b8dce2aac0054a1394263af2527c559149d2fbe6678c9d19722fbc66449e793ce446c14492b098134d4c8c7827b25852eee6e8860318ad2a0e5418bba94c329841148362946b127c9f691ff094a4f6224fc49f14692fbe26e9510978f459c13d92a8977f0dfc6124bbd99f6332c1bf8b8a95072a0c1bd83811be12eee6688d0b06fe2e425dcc27d27412ede2c18940924b56844924bb18e2a19d22f1c5e50ace178a5bed4fd053d2da6230938896b754a42dc8b58967b2a6c59e84ad23a525eebaf85bd0b6e25ea502c37f06e62ef2290c521140925e64bc8be4825704ac0fe4b5997ca2f045f5943f16dd26364c68b8a86df0dec1b78bb49697065c8ba4b47ad324e42596d32b264e12ac8de4b29965a2ca259eca9b271d2aa6a6386711cae17f40208aa8965b325c1df83b919892ca661a8c2318492c66303860b1cc106260c488449603080c2e549018776172e3f39572813b240404e4159982e2de460581590b952bce2d58e0c95d7129428a4ab3903e164254bcbdb177e1f94b46409d813a0aea2d7c6432c6616ba54ac5ff0c02318a495d73107c624aa00ac7e5002a191251acab327a628d22d7d6370b5e2502519c3011e3d27267478fd12a99108e08280fd03f905fe0bf87dc84df09a4945911904de49da134c42304d209ec13c912c892b1f0c3e48a3284db2a5454b409f813e1252133c9c904da099a573d28d2d324cca55ec20308112aee0a38ab9829a00a2201c7ed08052a2655c847315112ae68b78461276909c67e48270846f00d411b4ab78082395c0aa498b8596262a54eca9d00092ad674d8fc92cde111a4b3c96717e92ace9ec93d323d92ac62319122925b03d40e581cd008224b2051c1eb01462092556c5eb0c0230b211fc23f01212aae0c5986695530e44653449d893a47ea553c33b2c420c72552c477229d263666583711961127e256849f0952479a0b6c98d02d908ee11d94b49547340c2fa8c2e930f261cb304aa193261d3a066d3e9264211640664a9d88ca11ac8624997932e60d4340475d8eba1ada54dd3fb273e12ac8ec4a9999ca2e1c2d48cdc952f4d14229933c84cf4a5496a826726552a56232845926711abe5b28b97170a1abc5c74a9380622a6223ad7a3152611d423493909527458c2339168952326240948580951f20941c84a8d8cca19c43a74a8b88ea447a22dc45b08ba449a542ca85257a11848914a8988b245b2543c38106f63182542c47308b2447a541cd6117a92a0600b825894ff2fd495f88ec94fb1a9c3b14a7b90222df253bc3130fe529d6c1a826094e726fc255849d238529c64448f8a94df11c49a04a6d82a23f3a535d6d1138251645e549c193825ad2534c0ff14a9299e0b9817521f929966488e1094c7081c5734a618b420d9a52fc1f328620b8a52ec07115f5296e2d0836a94b316243ee4a4d949a0a5252bcba71aa2356a52ac0f913121fca528c21907ea5cea527ca1324e1)) (q (ReplayFast.packedGroup 6 0xc4468d4cd78f3e1e645134ccd895e5f7a4dbc1eb136d322e27897ea8037322c7bc801a9917021400d86cd2aa6017c08080cc804b03d40de802497af0fe409395f48fd74d546ba87ea94575f5c5158ba905ce2f5a095c029024f049c0954c1187f2245c7f84a2b85ea30421d4c18714550e86b7f83a905890b869c583a105c2128c8ea48cd919a322a515c61b145532b6ba28ce30d76339228bd291252e145c9444c9d8b5238b264dcd730b0219dc245853c992f44ac5c94c8d99c613f46704c41af92338a5dcd1e9094e4f4258cc7a72ed92ade143827925892aa6109962094df4f6c62093ee944b36247dd86fb03a5265eb3b82c4916722cc537933c91671194401c46b26a91fbeb1186ec8f632ee495445378a6e32d22fecacb17ce140c5f2444f8f62265a00dd7e700350fce36f8c9685c34e2c8e9408381064e442299394842b1884bd0419399720bbc64d408388be11ac9c4401b810a113c3668083005658ac00d821505c217f471c81930d2e33141f98f9d2dfe0b1463d82b70ef61e7c3a5874f82fe41ca1f9c6970e6659441db843d189a0f941e683e30e9e14bc60f83f311da245c6258a2509b65d943f7938b1166474a3f7c5e70c262fbc3f78cb7195a2e5c3b98d1083270b842fe8085089e594404186cd0056395cb15801b042a064c7ce83352dfe0b1419e83a90822212448b81051895064e3668e390056395cb15801b010a0edc62683e5079a0f8c1f99053122e3e846258041156e041440f895d2cae064c3eb884887e7307c4018c9d19aa335c6668cb919a60fcc37987e90c1618dc3a9877129225a322fec44f003602142fe95392d260104337843d1b620cf2170c44f1cae58ac00d808518ba0b8460a8fc1062e331415f82af2eda19a419a833d063a010464642e1810a020c0158e570bfa010455482c519220b8467f8c4d0d2e23b458c4aa98bfa01040428c5d089e594400d82bf055e0cf46d88aa899ff0214041802b2e6e0b82642c03d1ab52a5e27984dd19d92a0e6bb8314944b271430e84f1076e0f341f18c1f1b7a1804322917511be23cc2dc8a96919b1b046428df4889f58ac042844f0dba3464bb28a82889f020c0158085119a03f422783892ed2289428387c509b1200e4018cfe9917321466949d18c161dc4580444f842a020c0158391089e1b344e891a711da33fc4018c59970a2cb62de8cd490070bbca14444f810600ac1c888ed010a58ac46680fd1cae006c62e9215165a141c40182e31f82331415f8669089e0c8458c4803919a020c01592150a0e021400d839118ba2cb44768e57100644cc6268b19985e41ca4e8c01b010a200c4f0866f087a2cb489948cd8d9a358404142718f6e55da041c9d10d9a2334138962b042a017c57b808316324d3c6ee8041050221943b5817317292a0e00d8a8314462cb6196976d0f3e36c45124a8386560c844018c490589233646689d0944b0e44616948c93a31b34b3f49bf897e5adc7cf48cd84e258ac57b805f010601041388085020a03f472b962b042a21b446683f50712073cb1183d72ed2325cb7f8c7b06765fd428383a90b0219040b6c58b02d92336042839107f249f46e388cd2eca191ca27897d933e1bb2466d27d07f2017c04180412fe658ac04285070ff6267c376976d0cca322c7dd816b144909c610a8e1d165a0214adf89d12c5626fc68c8eed0c82084c10c976500361b346f2891707d62a0c62c8e83190a25f435d82712fca2334aa486eb18a9387604295bf13a258ac10a89bf1a323bb432082192eca0e44b9b80852b7e2744b158215137e3464776864104320e4436e801b00be49f4bf28083008228946d88c8a944b0afc51295191f91290e521817e944f0fe45134df1a78a47fc0cf926a9bcb26fc36e8e6f1e822744b5e891707d62a0c2d084f71b8e4714b9093529bbb46a494784a5252531669a091cb09564d52624d01d1a4531062529200987b312462c8b7318fe1dcc61e47818f02586261cc6e90b42371a60fcc4118720bd460f4dc7862e26726d8c3f90d2e31ec3cf87990b420c5c3ee4da59d621362645d133067657ac9084b47ae160c72532c2b314c9105e5a392aa87d70fac5c98c8b19a50fae20b83ea9aef19bc33386c89ac300ac0664d2b9a565dd26adc035007246823f5d22d252a4d5c98f855d0fd52ede5db8c6e9a73141c26c8d2396061db4b6f4c419882317a68ecd431a7e16ec5cf498d8c062dca1bacb8307762e5a1b7c98d06de35bc1ba8bce9a2f332c67e83bf1855345636f976c99a3389c17a8dca998b0c5cbc64c83845604bcb6382b50051313e1968c7a8b57313c64183bb18b107160f381c4860734e47078dc71af21dcc5ef4215842a0214b2886cd042a02140e783890432588c1fa85ab00560f5cbb4948d192e1f1436f83032c565bfc72b962b01fa5f9c07a802b18f6141c26c8815032221245114303842a02140e7969307ae52343e2976930e613941814c6392fa32543608c308b570854bb497e71da65d142d58c6296c32d846624cc9a6ba4cbc3b2933096c32d8417582f716212d866af82e916c1331676e8d0e9963210c26b4ca790f20b8a64cc77b2dfd2cd65658b390b762cd264bc3d70589324662e9519062e1bb2646ce57104a17f4c04892e99170dfc6874c858d7e1aec66a4c41983e0b9c6204c39983e0bac61c4ae7861a) (q (ReplayFast.packedGroup 6 0x263a7dcc1e70c9d39ce3fa83fb194e26740f286509aab07943274d51836e39ca522ca452d85295e71585f51cf927de52b948b14ae35446aa41b3856227dc0d94fa7834606948d24fa58d221e643cf89949f475d0c2c14c07ad861a9c35480b50162301a7cad6e92d861aa43538a07013757ac16296ff1e4e026a0d9c14d103e06ca793cf272dbd026e04d84d8872b0e5416e4f8d849a00a27c5cd131a16180c6194f87851209f4892431986320aea7c2d42f0589342607095c11ee92c1e17b82e91ab10d661ac876523c234249d74a598e4e2962181cb0706052c865db96d716422b921acc3592761273e4e790729e7f086c08380d31e7d3cee10d823905963ecc79d4f8384365f724bec64712f9296e16082db14b52ae6162894f03020ac455c4d1b9a360b127bfd5eb182a142a2fdd42f28a10f562fd83d49efb57ac121850a9eeb530458192149ee3546c07a8f47155905267d981491f453d8e15882c1057e08ac7b14bed8a0e035c15f822b1e8e277c18b84d91a7202841908bec9edf371c3d08b7a9ebf29044f74d1b856208ac7af42d392663f3c1698a411a35296e52d81cc9ec726ac7afca4100960cec64185809b8306cc7504a5b828e053444b470f8bd2421c34b852f2f1a13622edc3170e961ba437580fb01620b0c05285db0122160419d8bed20d23704aba893b09b1176e18b874b298202dc05a80b101ea0c840a590f1108a176c14c8a5a8bb7040c07d823913be019416584d914521c3c2ed857a9eab26244224f4b81663d2605c8028962f335c58b4a5b86422a3c52d83909e8f1e643cf87431d99314611c82cb18a1277e4ef8fc89777121ca1e8f9a952b2a545dd4e85983e0ee474289d305ce3492742c2f503251346ba58e8481bf134c26880df26852b866298b290aea0bdc57042b9a9824afc15c980305b93d162af924c927f189449f4a7194e2543c9a94a71ae42470425491c4829f08e416541498292053c5384f3fa10e097279dd08713210a0e8c4929526aa0a0c8a84f21969e0f1424c4e1b8b4e386a5bacf1d014e2dd20dcc1b91e4211ac79cc47722f53c860dc93db08da46425bac5bd0b4a2dd278ec5bd0b4a2b426c8c8110b7a284a60ecd911bf2358c3b98c1c954f3f2412c97db00c213624a7c181154d036e06d894e8e03267c38087dc883f1f1420f4aad8c3e1fd448591b70af65e6c77c81e302961de43ba853d306a110c78b42d386420b4a299c1270a652a8e5568aa296432cdc5908f5b16090e363e1838c9e2f5cbc2854f03a91237aa3aec4430eb93b6637986f119413b364c5893298930014236846b1d991c3e3878c48828b1bcc0a24b4d96f6164257cd377094a47421acc35923c506e6239846508e245fa0d9c1b9036607f2395c79b0e5646ca27ac4f309ea2be2591c6a713392966c2785d114b23b62583c0a7160d2c5e0bf873e960f2b3c5918b4d162e1dcc5834b319c1e2cc4280830298730fe43758c389dff338c19d44a1a7aa12848f74efd902216d45094ef981ea1bac3bb87ac9deb20941b5467f8cfe1a3434493e49dbb16f45b74a0b941644744d4841501161a3420d4ed98e4e14e2768d6491a213b0674d95b09bb7376c63e83bf1cc13af61c8943d117d3ac635e870892831af4a3545af8b5e2502750c00d30a903c605380f09d3b0eecb0e4e9baa121c22745d19f094a49426bbcd7714393a060cf8c629bcb24ec4994b7b8f961f4c3eb817e86fb0df45bd4d65af4205442b491ba93731e0c4dc49a9a06e4fac9e7846327c9137e3be85e488ff0efca894447813626a21bcc3791ac9110622384490cde11fa212c4df084a1102605cc0b1bc939ee2d985b117d1361e6c383711bbd35be1bc837f1add312626181fc92f325e46e54c458142312251ec1bf2aa10b361668c45147a2db226fd39109be458a051c1f3014539ce0a481b100ce00a2738c20115a939a61078205157d305ea7c8c170b6e30726f0cdcf1b9616ec5e547478e821d1c340458b8b02162c6f04925817202cc492437586ea2e126d7c5a71a012ef683986a90d4e29148cb858d1486078c2e8864e87032ef4bf18bcf0702377a605cdaf06f6302a6d7cac906fa2b62357cb65014e1aba57acaf515f50ade15b978a98ab0cd4aff833c96d336bc5b4916298a3051c41a428584f20a148914bc98d2a61c253dcc51102216ec5094811902229ec5ed83b91791284e62a8a129caf58343274e3f8d365b4c3e34421870e10841194e3997ce13be56584ef17b9389e99784772291387695f8e1c9c4b121c2084e2388ee45da137c6a909b109a694a915104fe4caa0d3c1a704de09a483c4e1da0a6111c74d86b106d137b637f80e105c937965608afb06fe2bba6f0c5810b0616247464a6794ce486239fc7dd12761d8a2e9c0170032174c033431d824e0c7239cc9892b09196639f86590e71377610495b09483054c5204dd9a742459c14192a89b6301d48a44daf88da114c8b24b3d8d2a5ff254dcb3d15364e326cac84309a1338e299979f0639284e6718d9d077a37e2373c6e714252ee69f09699258d16ae5dc85ab1bc20ef46ca4d7788d64b12666c3bf16012ee62d583bf077236ba51ac3cd2805127e24f8a35199a2ee26bacb2109de37126b9c18b013d356e6ec8d331bda54446ce4cffa33e128492844ab824e0cea24ec4ab0939338e62a8c608623) (ReplayFast.packedGroup 6 0x14fc2c1857b1f4603dc4228889295e0f941c58321058a0f1400581d3093e13943b981491b8635dc1e885152751002e005877b2dbd05b64bd8d8b0a0e12fc12d806101fa0414080801b1f9e0e2c29f801b051a305413186e90dd60f94162809d02da001423590b71f222bac786416d80d62a440fe816d0af51d6e64c87ac8b2b1ba4375859484b7018400d828d1f6a254c37486eb0eb61fd4a8b8ee104b6200c3259433019a1eac0f081e500be579c40c877f2dfd200e28584c50a6f1bfc28ccd532cfd096e030801b051a1d6ca8b8ee10fea3ed437486eb07ca1464433825b2dfe1e943cc864f03c23eb228cc5190199096e7da95171dc23e74b2187f512a61ba4375850b10ce5bfc3bd817f0f5a5e6c30a825b093259fc26c96ef00b214dc03f475b92a61ba4375851109fe2a74066805f00fe01043ad84150ee7200c99e475b80d65f4c3cc879f13c62c5a29bc011008214da2edca4320e5026e4ad80610a0e040408280fd09b2006c03c807b051a1ba455583e501360b143bd82b5076221dc3f9459f92a63b5429345958f563e7403545198fea192ca1981e700d71eac07a806a89971fd4485853b169911ee3fa805f08f60b0c3ce9765142111ee3fa86e90dd603d40359506882b00ac9ad95eb1aa50ebe02f8b1484b7017cbf9806b8f361e840bf893b1f7501860308eb51e5a59c4030c061162601aa0d9c7f52afd01ae0dc806180c201ac07dc3e51d5901ae0308ead00c206cc3488d3504b603ec05a80b1014a1b1435386a901ea0ebc0fa80911b1e01ac52081250b2a41ca1d7c06103661a4469a825b075e14143fa96e90d8a1a9c4ce8f1687a3392c1dc82ef1a410ebe60381b284b75ba434886c50d4e28bc4ce825b05731fd4a83425b8d221b1435396e9145e26747d282c51f663fa460a86a90ce2141c06b8f9509b234e415a8b03010e04bc2c9806b296e054c64d4149988e315c5b78c6f0ee630ea030c06107ae0184a4e8149036652343e282c12a32588c843838f0712096c516414983660184a4e8a5080c3052415f82c30366038c1d7911d00c230b483a831f065a0cfc3ad8a0b135223ec423884f022220ac28c83d1145604d4494915880c3052414c82c3075e0afc15c81b306560cb41c5908707a2354c1308f3b002e018428384d90dba288a1e8c0d5298240ba1d7c1b302920b0c15f886b075e30b47e4831f1bde49ec55a43af82920afc4358a5a80ef00c403b42d390d63e6a0a4c0f5057206cc1698149058202dc05880b5020603ec20a839114561c4454783f92e7e36444aa830d13720ebc79089670f961f043e6898306d62eec26c85bd0b4e11ec1e844158366052407d8103016a02c415c908705a603d414c89f1016e5cfc13182c114b6447420a8d91072606447cc83d1294a215c423822f046220f4018868922fd0f4668d847708da4f520a4c2b905a603d40d98149072224ac7d98fe92e7e36441868ae712ce3cfc2cf414985720b4cb9f80f503660a641c58f3b182e3f3c6e18149077e592cb6e42d381ea06cc1fd80d518ba0f441c882d30582040c7e0976d04aa3d5489943d181ea06cc1fd80d518ba0b4c16080b1016a040c14c95192eda093448a884513120cea169c1b3044e3ecc7c182d314f65cfa169d549055e55ea15cc3e505a60ae40d984cb07210b4e07a82d318921ba437581b305320f4416285db0fea3dc4a838f6f20e5176e0d985070bb65ce2265c8ed2e6e1e5c83943d183660b047f482b9189203d437486eb07a21fd47b8844f889e41ca1e8c1b317da5ce2169c6eb0366035441d8671053209341258c9105823d8c7c18fce85730f9415c973f0366277c52d84cb072228ac1e88def058a02dc16944cb8572296c4ef973f058237bc0d98fb31fd203d41c88a2b18722b9c26582d39d0a2cb215cc0f50dd606cc06a82b908920b041588f83205e110c22282d283673424753869103663a5c36296e90d521a9c5568a0706293ad675a846d30653ad68a6846126713a9e6848e97062a342434886c503661a9cb7487ab0f46281c7dc85109a6b0a3ca674d099a1206e21a4c7e10691346e8c1918b08aa45e2684c1b32ce234241eb8b5c956b2fd455a4d0983660afc68d4aad800a2ab422884691d692ab60028ea71d7d06ce0d98aad16271a4436286a90de92ab60d98aad0d992b862bd8fa30a792ab65568ead03652ab6285851103661a4436286710d521a9c5708fbd155a5d3a570c6910d8a1aa4b74828f1f4a0cbc1fb8091014a026a52dc9df053106ce0d98a5b1f7d2ae669a8b1294b752745ae967090d753047e941b3836606e2224d81501ba0384224486787f6254c37586e90fea142caf586ff01c2093c41d877713c61eb40bf861510cd06ce7df8ae1042e2ae43ba83fb12a6421c2f4850b298257ac07082c1055e408449c89371a1221ac0348487067606cc52d4ab9842e0e2c14c824d049e3f544a985e90a16530407082c1126e2ae268dd4c10a152b867df8d1b0eea527428594c1055e59c4570973e8eeb52744a986eb0dd21fd42858f7d29821bfc1c88a650eea289a68dcfbf07160a64126824f1faa52742f4850b2982038416082af126e5cfc68d8efd0b553f5612783fb12a61bac37487f51e8e1ddc77c850b0c2a219c37f817e84eb0b0413a96fe9fa70ae495f866521393efe28881b89f7b1fd44d9877903ce)))) (q (q (ReplayFast.packedGroup 6 0x530405dc4592f1a508c76381ed03ca02ec0e48fc52c3d11663fa87772f3510fe18180c712a6018434c82ff087e0afc1f28c4d2dee1e3c49c86d103ca07cc45494c10a1621ac01694330c9a1f0c2b3859108b2125442b8847045e2a1222cc50b21ba1164265817100ae450a265c0ed0b4a2dd45f04459a442116490e4495858e0aa4112808b23f647f48d18a0f21e910fe1fd82c50dbe0ac416d86ed0d021fd47af421f849a093c03086990606031c4a9836d1ef20bfc27f821f076e0afc1f283cd189a5bdca60878f12721b6c0f685e302b318ac2bf8dc30a262d2c0ac85bd2c51087e10f83fb06760b1436f82af05b20b6c37695750a66106e3d0857e87a33e9c33c43c58aea2d8c68842ff80c241ec1f182c50dbe5e4c3cd87a105fd0e8617c8c56860754d403042ff87ca08e416589dd131624cc16d89ee848f093444b4181a2a611849a340c79ec20182055d1570eca4552030c06100d6026e149801a80d7018400d838f00c2060403c807b01560cbc196806b016e084c063406b81560cb4191809b00d6091c160976d285a162a0c0c1810789091e1d080aa83030184035809b01560cb413a8c7b12a600fc28580db0e1d051e2b18f44815710fc12380ab07160184146809b00d6051c20d80f5031e09d42f487db0f9a1f143e983d12f8a060477f42758022434a0c0c18f00820544493807f00b63704a9694cd20ce41ca0a3c06b0bd2091c07a80ab0fb61f343e2838b00c20a340a3833b030209d416297c3016e5e546714275858209d4109830283031bfc17f84950a160b041098180828f01ac030828d01ea1f6c3e68147092a5b8426582c5016606c40db88488997054413a85051f9d09d60308fb50a22085c13a44958dfe0bfc28582b10fe510fe15f80ab00c20a3404d80cd0a320bfe7e09024848f02ac3ed806105fe3b8407a807901fe10fc123833a8837354c74142ff85fe0f1604d80cc85ff018416280ab071e0e2c04d806b0bd20bfc19d83c500f601e408280fd122a0ad4bdc43c58a161bfc24a42ff871e010419082ff00f2041407e83c485ff14dc2854247814a091a055c41b00c2132c03d80790156084c05b83e3018d02ae04d80ab0199091e07c88450122049a055c061051a132c60a80e300d6091c20d838f0716098c04d836d09b6040408280fd0b2a0edc15f83cd2cfe286c33f8c850462213c425881710c614c429f85810b06144c2f385db0c2614146f582ff0a2a001454887f3011202ac8f391b5234247c46f391b085ff59fc07182630bca0bfc2de8d5b1b6e5edc2e542ff8bf60bfc3418bd32a822f32341cb0112be2f122fdcb7116d62db4a928b768bcb17ec2de85e48bf72f6c5d682ef18350bfe6da8b0105fd179660e8e888a6359fc1c785310dce1792298c10100f201ec316818b0bca32d42e78a030a6241ca2f2ce630b7a2f3c5fd82ef1741176e6d285068b2b03f4082810100f201ec12385e906760b1464186df013a16047e78505285e165432785df20e61f0c8cb45958c5a191c2f2955b0fa214ca265c38f00c20a3404d80cd1efe12565ae967e88370cac1908061071e026c0358495019a01e407180f50082040408280fd058a1b7c3768683078a065482687f30112286c20d8a1e878b03d42658a41078a162e6c889fe89970554b318f9d13111256190832b00c20104146809b1f6a01fc0668059003203d4288850b09b21b7423d84991d3e1c340c382172a061f2442443d1abd60f4223dcc45058910fe0588a68882b4cf428a92948137026c356806126b61bfc4f080f7082a22ca1cac2b107290f462fd880081ef017cbf9409b80c2026c02f806b01ee1a5c1e890872d7a26821e8c0f70136018408083a180d6313a1acd5290b6e16e45f440f786b2018404d805f00d6421c123844b089a063c06b81d301ee0e8410d9505092a3d0207bc01b00f60a34190832b188a0b1405880ff14aa207c07b87d70b210d6604d8061020a040400d838b00be01ac84385e908961134282835906060e862c58fce86b3018402f809b00d6421c22584bf0a0a091c00d810109b60e3c1b6832b058a0a841ac83a102a2290415a8b5a8743017c843844b0a0a3a1a1acc101058a136c02f8fcf02a229046de82b514f60d6460b8dc32bf6172c4b487711b750c0e1f1894e84b727dc21f82f1212d026e030801b051a026c02f806b07160e3c58a807f00220104627825b16ba22ca12dc8192bd6600c43582af057e54ea04dc06100360a342888f7f00c2017c0359087089a01fc0208b151f6a006c1b6838b189e5da457b830307a25da457b85e9210e136c323864907420edc1e683e304b6160430985130b121cac04d87008743142c263894f06763e7412d83a10b025e3c0fe4303aed21b7c16283b707c60c0c1e8c58307a221b47998b3087a3160c79a430389b6191c12d85810c26144c2c4899f0137001404d809108d62c8425290b684b7136c79a8f33166230f49a7830308d64702035c06b062e096a0b6cf99058901ae12d806b0fea1ba4a8387ab01ea1bac3cd80610436242c2ed87f52a0e1eac07a95bd0202086c4d991130dd21bac23d8f9f1b1216540fa8671003e132a04dc00508d6404a035c25b00d6033451c809a80d705b454e897b00d61e643cf89e31bc901ae03086eb0dd205b454e806b0036096c1468c1500f201ec13196231f9e) (ReplayFast.packedGroup 6 0x14944a1864f0f9650024c1d7e700c125ee5e5895f8b7a373a456c05f2bed21de43b88ad2d0e01822c9c4430b251b6e235846d0db522b643b80610d2e0cb46cf874b132d22267ba8a8109311bee37d877c90ef00b4bb485108eff16f45b246db88a6461a359cf7900c10d761ae86b28c3b3f2455a41538b7a343a032c06502a637a4030415380ca054c0c088a900c115feba68dce80cb019430e8fe90afe25ecb6186a70d525d0230ec06529fa01822bfc3e51d5a0192289ce110b7a2f7a259c21b01ae14140874491942a3f3a11ec23d11510196032834f937a01820c0c69900c1052661b85bb2c290196030869905321dfc07a895f07160e3c66280650dd205243cd87a11ede22220a4c95f0efe0a641c5838f00ca01841c6814913be3de4b0341498dd20cec34c8299049e55d4510406586760c040308699198a08e421380f509b60db484397930ff617a43568c5d0db6267c43b89dd058a1ddc4ef8751001a019405280b70922163c6de862b032e144c2bf8181029212cc45688af10e623841a7861d2dba35c41df8d8c829305245db8de1077e0bbc6a2477f8586018415f89830d323ecc14c83e50efe33144ef878f03ca136481749838d3232424afc95f12f7086c0308f79284e54d4bee82c5001e1b7c15d979312d31dec395495f84360b0c7d997dd05321dfe1c5843d132119163bf845f1549187630e864489a313446f9495ba81220624a7c6671961251649d844c92730bd462b492b99163232493d7cf2ffd2456526829e921308a403480288aff4edc2bf93c8920b11247ba46b38dc61f722ebc9c90de90d9e6b088b286c70d8c1b386b328d1027e2eb809e85cb121c1728ded2e5919ce339810a8e23307c388860113891dfe8aa8461269119ceb628106856f03d43bf94b3056e421c340420f8ce6083a460c6731182081c59348cf83fe39c2460c673041e2f5241ac835267914a600f85291565225e12595ea841f083c50b4889931621da372c6e50bbd21de4f7876313e5207640e96ce90cf24145b648358ab648b224ec49d14dd2076bc88d4a9007068416642858c6618dc31c8e3a84d309a41428bc68fd707ccaaf47b18fd62adc3d847eba6aa4a54140932a8fcb182c17947d1865a00b23d7c851119d1e0e4c582608eef55b416244df97962f9c17c8aca81df081c077441d951a5aec26f4197883a065c6368c930be632223bad4731f091d76b808c548943382451e449d893a1282145cdd905164644140912285170a2c13f92c48eb73a2c92647418e821e643cf8ecc8b3f3a7c2cf441d928a1072397c2291e8d1cae3fa979a8e1b308c65346fb8df61d7215bc783056d1b9e05b8aa88d5f08b44ed46ad84562822341c7e51c85178e3be85e28cff08a44f84679845a27d231dcc23135517ee349863a8bcb1ebc49945db81ea24ca2caca011a65162e20690230815160e206840b0f8a59ea2bfc46322e10f461e88df08aeb028c1b3420b841639a22b1c7f50c2a207229ec24b20a514de1788b1c8a6708e416588348a631f0c5bd45178a2e4e8a28cc987299e069a28bc7690ed64fca277ca3b27b513862d0890889a70ac47c644cb8f865e7224acb1b014e0b3222cc56b14b110fe59c82f91c591076b6a8a56883710cc217862103990c466ba8dcc85ff1384277421f8d3210cc49f412fa83e134c37d844c81771cbc09780ba83db2cec6e882f91c5d037e17c977c8103017404040dba812485455340c7a84a3f2406f40bb81b6210ca0f40aba6ae1e2c9a940478a26257a016c02d0d9a018401696c1018e1a64454842f001e004402386c50d4e1aa43388e97062a5ba414789532a3613fc51c899d0afe02aca5f915108c24d12055cca7203a297c0f6950b148a14f2023c02d1d2e0c5403086991152003cb74842f1ef20a3c2888f7f0c3e1fd41f2875a805b0c0c06380610d3200b400d8391008e1e3cbc686ed210e1b6c36f8f79058a0f8c18f80bb02b2142c3f5961b08e602aa0accf2f0b7a166205dc8a9001a254ca6085c904ba37bc5fa844d153213640f685e315ea1abc2de8dae808f00b41c883f90606031c4a980610d321ba41f285a101763de44548a3522660c4449f800f12665bfc37e80472bd639cc4ce8b430cfa318c9aa40bb80c21a64016839112a61ba42d083e507f2006c18180c70b9216741ea80471ef244cc18882c5127e37bc43c8ca71e4e13d4739899d03da542c55193c523fe49ac74093f0808f0f943ba8510805b00b40238060805b00b4146838b00c21a64454800f001a3de406389531f365a3c130866f087a421c05d875b0fea144427f94bf22a24d142319354817708e4165879b0f4226744c589ef02fe1d8a016c061005a092c023402d80c200b4023d7e7053100b60308699058e0c0c0638953049e087c01682c10586011ca6096ed017614345a192f3245a4d5c94a841d269500b610f824d049e0a340308699058e098c18180c712a60db417f841b058a53041db83e5079a0c7c62696f718ea60bc49c86d10db607b40f285e30a1621ac0ac802d0a7e19342b38459087e44dc97a846325e1116642e88571182211c117851682b32d0c0ac443f8552089404591c28837254c06380610d32093412783fb057e1b7c15882db06761bb4340957508363d7a10fc24d049e0a34030869904c60c0c0638953043e10fc16082c3008e)) (q (ReplayFast.packedGroup 6 0x5563e481e71cae011421881f50fae15bcbad407f865e3fc2012c155004a0cbc03f90491d5211bc1a24025804a1b1a03fc02507f20fd41c8807f00160094a7d800508da1b1c7544155804a006a03fc025065e0fec1fa85c91821009601285710aee079c3e4864f03ea1f5cbad4025865e0b2c11c8025037e0a540228155124a09d2012c02503f201143289713020201fc02f8ea100d61c3c2854651a9f6252cb8981e70f921944002894d218213fc1458925801624924a6c2cb047207e425484a321561a5cb769869052d252e0f387c90ca23a1a0a7c00b029e108a492c0ff01f21ce40a7c14f13b9247e58a805d13b9209e06a87908bdb156c2a9922e8bd717ac68685f319c117ae2f585ec8fef1124b0c440f8fee103a407c065053d103e10c840e901b00d4b73412b845a5b8c050812a8d93182c59f467bab5a247a240c7150901165e2cb867b07720a045e5467b85022f022cbcedd29750a062de94ba827f242c972413d819a3e7c0dc407790821aac0d3404fa50e013c966813d261201dc140913f027e11dc98a428180ee013c966828d003504fe14789e480ef01dc98a804f259a1aac09e93090d2a1b1203bc13f243e4bec33d884f10560a0435c8039027a4c2403b8597262e1d9c0b997e7053e2e522cbc56d08fa4c4203bc077262e04f46cf930880ef04fc90f92fb027a4c2403b8597227d01de33d80771099165e09e95c3261104fe97d813d261204fc89f800b262a570c29f85790ade4c5c5d89310827f4bec09e9309027e11dc5e49314827b11b489f800b08d64c52027c04f00164c54bf38e48809f08e4071913f0b2e4bec0279317027a11b4984413d827a209c4068f6d1ec2487a2cbd13f0b2e1b2209ec0310d3618c4a1b931323723d84a9a89c3243e14fc9888171034204f22cbc477262a1a4c2cb86c48d9344fc7ef80650d924c54236846126122cf498646c9a62e44fc11c846f26121ccc7ef913f009e019423b93150d2a1b242cbc6a908c24c3209fc579262e1da4943853f027e1354346921f109a15bc477859726210e1e2ab81a3000504fe03b884d09a901de43d882911de05bc0178fe11fba1da42ae847d1252196400180012622045c08a8077250e09fc3468a93070e11dc10087e7262a53f48dc813f01ca353cc05407783460efc9898567179d013e07192fb09aa213c407827f259a013c0ba807689ab1a34018827f0465116626a937f08b211c49bc44d589aa24948af44d589aa11642329378924b11649bc892508d24dba492d6c122be252c22cd325129a4b6c22c892505920b0497c4925929a4b6c4fa89cb254224949b782a3108e214c132819b26ea27dc55749f593964a844a692db124a4dbc151884710a6215c22c826505824be4164819b044a4dd4029937693974a844a692db124a4dbc151884710a61164132937f08de457c4c182c1052e4be401582c903364dd2492cf7908b347444fa845923a2253457c84af26fa272c36e83150f5611ea22cd1d108b224944fad36f1ec2253496d97e722be013c950923b02e204fa492c94d25b64a84151846d109e11ac229915f102e4dfc9ba8053124911664a692db2542099481a80e301d2457cbf3936f0a2a154c229855b0a864df49ba923b26f603dc288864708b127b60308334929b25348af97e726de24b44e5c46b26fd2536496847726fd252e2399378925b1aacb614925a3a24a849bb8af9139522fe148801a8c4b173c58144d5ad824dba1f4d43900050f860bf8944843f1dc41de92048427135445f41f1924a4e641b4414d81ea252c4db406b87d2545c0a681f100d6144410980b700f224b43128fce80d70f840f8814d043e02e403583e9052e017439785d993da01fa1f0c3e901ea063a145c4db09ca607c27f41f18036053605c821f00d60a7ca8b814d09fe087c05c806b0a220a2cbb7414daa2e084c05b867281730fa407a95170dd61ba405c87a50f3e1e640a6851109fe087c03083e12d865ba44ca86a70bb2335c0f881e70596410c0e48329200a40a41a08afe829b02dc005894d2e6102e610f89f5017227fc0a6421f843e54d24ffc6cd13ea0fa40208293067927de030829493eb0fa4a0c80612a2e29b419e49f38b4616cc2cc49f1a31a0e420e2c1ef0389087e7bc821e93d301c457849e58d2a533a4f0c6370c6a38524eec2970035047e08f8a2893b700d4b4d8f509083098c00d89868757315419a8313075621024e4ce350ed63ff20a6c14d0095142600d8509052d26e614895ea86a70d4c11c95ea93671414c3949ab8036042a3c8c01b021d1b1e1fa83f9122d1a763c88f1a81930bbc5fb80c88cb74c9c28a928a8017006c14889a90cb6141c080807900f657ac3638e970d225b0cb7486ed0d52055cb7b800b0589196eb6097171d2e26a400d82910526098c07186912d865ba4376869d0d4e1aa4c3984e50cb626ac4dc89b30f525bb453849b99c0e26743d596f4936726ac37687ef30e628e4503877513d20ffc6e149ab8fde26aa32dd32b20864b749c692a92726281c4ce8055054600f43478775273e196c42793970592205c25189cb25fa0b048eb49abae6e29aa4d4c6c72e2e3a5c10d86912d865ba437687f512162ef21a3cdd31a5a365c6f1834718b515fe2bf85bd2e3e2f2a054c0352e1202a24d0c7e70f25265e7e8826c87bf0f7c4f249918c26) (q (ReplayFast.packedGroup 6 0x3c342528091216d001e07d80ad000e00cc000800507ee07e41fd82c52dbe1a443fe811184de142a07dc00105fa08fc4f64091adbe0b12019c001012200cc07d8feb015a3c341fd83f72dbe42dc82e83f503ea3e44b7e89db032a165a07dc0ad000e0fec1fa8154815b02943a04033812200047e583fb07ee5b7c7ff800501f600947748037011a04440ca80ad102e213c00281f5006504467f983f707ea165a07dcff307ee0fd42cb97ed0389024607d82a100025ef404840fb8542000401282c480a3138479140338fb23da2000c0fb0001001e0058a2e80030004165823906560a5c363904880030b2c00290131f220a8c42688ef109e20ac423811110a6215c13296fd1eae1d3c01b8e9107c60f9416790e70aca00cc15f8feb01160b2425c82a9000e0144000865d0cc21b4c36a849b03fe09144c083490e790b3e16590131f220994748823907f20fd43998327065a40cc14b904902320d041838397061230846578cb7059e1c640d084012b351d3e3a08f0c847f08fc3a0c02501211b8e3f88abc8a93493492b92550a921452331c07300ea2b2a2bac57520de0bac82045758b762c1a294c2030cc513860cf8ff289a733fc9294481952e310222dc931241e00bc891437791ea51ec4388376889f10cc19e4447888e48c479187a8888f5f9c23b90fc886b09fcb56436186c2570a20dc84f1056000c0ca8ee0875720a442688fa8243090447d411f8242047c76a436182020544770435f9526001c0fb4241909a23bc42780390e2a09042404319804a29a2172c82728d10a760088528851708a43a0420f9182190c1074205840a233a115c1b7004a26b2109d5a10ae9070e0228d50832f01346484191a86e106a05dc22d0175063e1158a64829f06443c2978a827f02dc1f1812f809a0b12096d807053d04ae1c581c281a30fc43f087550f7d02860ff820104062b2204ec7cf013a116c545409d95624af2043c6e305390136026809d010e1b7c05086ed03020c5414f82c12eca086c08380d3210e112cbc997dd145e3fa422382bb057e527478489170105028636f809d010e086c16097dd145e3fa422382bb020e034cbb2822b0dd61fd4485877b1422113a04ec0870436013415f801b00f65f9c030809d2a2e04fa04ec00b2fce27dc0308087057e0b0410d804d0dbe421c2f480a101fa002c00d807900f60274a0683aa813b08e416580790456027413081fd06be0cd2050c01b00f201ec10d9505292e0434adf87c304c2034418c9760810f013404380a100165f9c15f82c1069e27dcadf801b2ac604b4095800b099a08ac09785171e12063c50993c708d64ea2097c00b00365034ab1805d0516139406b8f09066a4b94b6f83610a7e074c0978d531d1a572c0cb82e4825b006c16095bf057e1b7c11586eb09c2006cab1812b80ba08ac19e83350426048c269875c8143021c160810a810f013436f82c1010e1bb418a818110820284517812a8143053c15f86df010e1bb40c0804d062a5e4c2f4801b00f601e44fb85070142055c243812d0ec20eac7cd414f8dbe021c18a97931fb6053c00d807901ee27dc28392152e6e5a3a0a7c7db0dbe021c3768181009a0c54420812b901e5dba043c3170dd60afc02686df045610d43a7800b00f25a844c1850713ee08e416580870142055c4ba83e0814303f4082807900f604ac19a408784720b2c07e810500f201ec36f822b0f861e8409684d901422c0c55587f30252021a096c2390596041403d822b090e207c0a784470b220274096892e903f08ac40f816b05623e6a3a7c04d058210d4517880f00ca1d1e4968294886b0b0400d8fb32c461bac15f804d0dbe5dbc28c806113e210d4a2482ba886b0e4411580d505620b8cb059111148261c215ac1810dd9084e11582b514ed013636f86970dda1d3c00d807900f6002c34b86df04561e943cc879f13fe1a043a3872313ae10d411c828d009a0b6c371968f05825d9410944358e9e1a5c11586df13fe1d1c21a800b13ed27fe3cf87990e9e002c4c587ffafce27da3a7c7ff1a2a1a5c3cf8799058228bc36f822b198a1d3a3ffc6970dbe1ffa4fbc06113b90f7e34886cd2b2e1a44c0283fb057e0f7c1718c1501ba3e94016833d2bee0a524fad413293d272e06a883a92c716442c786b1089503ae8aa80eb26a924c601880392211119e926846724b11a1e49892c50d0e4ada498c6890d1e4f6a492c9250fe21f9c71749259b9a1f8c6e848a392c60a721d3c339074e5b1a0cdc19b13964992406c4bf1f3d1166a7588a31019066e22c819b124a443a295c52b12612796021959088b31164bf3910e93b3098c00d49cb939611b488749cbafce49940cd846b24e5116623b9272849321dc14f419b83365b04932419b8016253413182910526484c919921724960a8c423885304ea3ed4796926900aa1a8c0cd82491dde0b1c19f8341244611641d38b46929b002c042494b897e5bb2492c69108c2251c934481392160874016453b8dba173c77197ab003e14ec40986690f425af237dc6fb02fd1ea634896e90d8a2c8c84341b5962a3b8402c805b036905b6581816c8cf3512c33c905285cb1ea44ec4063890e37b403182e484df565c13786c48e1f3e6c53a4651977e30ca1a2cc5f01be2b8a0aad6cf2dae352a012c2c3004a055405282fd13d907d6131801b0d41) (ReplayFast.packedGroup 6 0x7bc2ce80d500365cc41248391053a095461189ab108a57141ad826b006e04c4524852d02923022098c17d0b3a07bc06a813128460604bc64131800205f40f7859d01aa006cb988597047e1fec124826507220a7412a8c231356211405880a52b8a09ac11e8037134a0d742d681310266052ca2b81ae82630004159825706ae0d6c4f781312266063c3c385d128de1a6c7c38bb8853b00dc366814682fb00dc0f781cf2ed208fca3182f7288100de7698001053a006c0f7859d01aa5cc411e8cc7170e0db4611821b1f06029405a80b10b4e2a3c66e817d19ce1e5c1ea83e519b61ce42cb8139006d05f611f85b52192336c44989b51072337c2fb817c853b08fcbb48e3d19c109be301863e82fb080c1df81ef0c7a06b465d817d055e053c66f426584ca3742124c26b047a09243018264847b08f4613426b99a23382132ce2f05ea339a124ca951b95091602684b6847f339411f8b3905ee38b211fcce503de38b417a81cf1b9d08f649c8c6e83f3073c5e541f5809a54620f7c57f03de5da4a3341ef83de15fcbb48d1c83df15fc1eb81ef05e215fca4e8b3483df07e40fa81ef047a519c17594c51a7d08f60fc81f503de532467041f9aed215fa0fad6550afd07be5f38b9f05d62e1a056c00101ea0c6407c80ff015907a61f18d652879071625f8440836b067c1f4868a831315642ad819a828f098c00d8dee82771e9475640fb81f61184229916a81f74e94236916c815b12ac3f94037800200dc05687a924b102b60c49101028e03ec056925329fa04ec0f741558016042a056c155015a071492640ad82aa02b4a4e84fe806f00dc7bc81b503d2494c0f7c12f0a2107a601b81e924b25b04880894908ba493a0f4c0372fce11dc88041b5806e04ec9298155afce11cc880413b9ef21a64bf39101244e482c13d919f01d2527409d812f058a2bc4b3b815507be092201bd24d006e494c0da84ff038b11a4233800b220106d601b92532bc202b40d990872d86119a056d24d0276489c40e859d08d2119c22891010522493caf58fd0806f493409d9227015a49440da8037293a0714285859d02aa57ac44b828d14d648f20e2c04d02020b1201bc13b0a0e144425a80e3009a040490d919f29d600dc0f441b581f64402056d24d015a44040e281e7036a142a0f3c6dd096639bcb76902e838b141c0dac4bf08ae493a056d24d015a141c28884bf00160712056c1e70dba527405697650ee902b692b813b244e03d4285859d02aa13041318f7f049e482c0568e330a9104ee09d91012fce49340da9257095e128c254919f24a2494c0f3c1011f32167c38f8510836b00040da879b0f421bac4ca813b22025f9c0f3846724a5079e09d91012fce496492681ef01ee079a0f7c00101ea04ec88097e7036a01843d29259066e1ba437587a10f364934513817f0e521cfc0f341b582764404bf3924d036a495c25784a30952467c92892530dba252c18a81c5a49e115492c41b582764404bf381c5036a271c3ad41b5800204ec880800b0369079e22a924e838b496409d910103135f9c235924c827703ec34c8f79058a04ecb3b414788ee496209dc0fb0d3210bc0a392570e9604ea0a3c0fb1ef20b140978699085e186430f8b030a22134a09dc0fb1ef204bc8cf84ad094e494c92885110ac605b207dc46d249902b6926920b0336051c28a40a1855e508c16e824d0f9a3b0c0c483b281231dc43f3805106da172a028d68d05e6244c099887d14660ce2012c5f70ede223447989a0800f001c6b78bb506e62f3a003cd8717f90016b25880516f100060038005004a000416582392fce21dc14a4033814255a44334007800e009400082cb047207e40f382990d2a3c12003d7e700010016012800703f2079c3eb8033000a043c03c810d0016014427290c508be4244af98d8900ff0a7442240518002010c3ed81f90fae135ca0f94370cda08f414e852680671f247024005800a0fd41fd94be804b0fd41fd80050b92006c1fd83f5000a00041fb81f903ce28bc7828a2b004a02c433382bb00361a8400282cb07f63f0c2de86c719560b2489c4007aa6a0002002c2cb1ed20014135807f202500160028ff10066405c1968033202e00047b48091015a404c34480071e4600147f883231fde04647f980510b6a126c6b481a301f501467f98033202e00047b480071e4600147f883231fde00e40569013046a213c4158689023204ec1c3805101f7403c8cc8ee8815b00cc80b80071e4600147f8800107ee079c0f783f5065a3fcc1f396c11d4605c4408874b2ada001c0f781e70066405c00083e71e4600147f883231fde04647b482cb1dd23e74028808912ae1952048c0071e4600147f88033202e00041fb81e703de0fd4048832d1fe60f9c509874b2d2e3a8c1fb83f502e25f62048c001202611dcbf38ea280673da40038f230d1a00147f883f907ea00cc809807f0b86213c120882b20125b247f7811912523a8c149839080ff0004b6086a080673da40038f230d1a00e4165826b046a213412088ef20123ea4b648fee800f00cc00390168067001403f40079ed2009400390131dd200147f883211fde000438b876513021554b06900e800f294c000400586da001480986c700020b2c11c96c10529001616586b906da08e414b86c68003422c00283f707f600040198007015a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d6000898e82530004094410780022122081c0010fb903be00081fc818311dc86640bfac121494bf04067800206c455d81b700cd02f643c9518808f06e4bfe86f4806f0c6400d4019817a25ec05e8019027e10fc2de84de804f003c0c64019820e006408180bd018224940f7804701de0fbc09b81ff02f600dc6b68d851b0658b46bd8771004e18dc3a988931116077cb48887d2bd900de08380bd017e03040818019008e03bc09b81ff124a00dc0f7889704963054377814b10fa21fc44581691b9e10141b68903026905a61f7815b1ba237146e487710c721d4c475415b86fe5d220a5c0bf03de00dc1258c150fa63f0415080ef017a03040818019020e011c09b817b073e0c041c58364826f249401b81ef18de315c6398c4718e231a4104889706fe5d2431b875318ca591c44540ef808e041c05f803703de03bc1258fc1055e369c2d48da081df006405f803703de04c46b34047803202fc01b81ef008e04c401b81ef01de359a023c15b017a041c09b8019020602fc0608925006e07bc0238c5704121014623888b04962fd443e81d11f81011e0ad80bd020e04dc00c8103017e011c0a5415b8032030401b81ef01de36120a5c019017a00dc0f780ef1ad9011e0bd803703de4324449888b107221f4152957905425304a8c8fc10fa61f1437e824b1b0635e42dd8d7f128635f40238168826f00dc0f7836d0a7a2702083c019017e02f40608925006e07bc5b78be717962ecc5f583ed112e092c5ee8fc101da18e437882a1055e2f043b8957910fa21fc44588eb21921d4c1b6853d17c1006605e80bf00322dbc07380c117d62f2c0818925006e07bc0988bc101da2f9c19f875528b2041c445976282630f34044410790fa07bcabc82a1298254645ee86ef2c81006605e895f0032040e05f80bd006e07bc1db80890b2d00661b88209017e02f4060892503de1014445887d00323f0415082af0b7a31c471895791b4d00661b880bf017a03044928209080a223c439888d11e6224c41c823903520d346388e310602000419f81ef01aa00dc0a58da702f61a0c1528e291c22086c09b8019051a0192060c1ef048a02fe05e84df020602fc17c80c0817f02f405f4103817a257c26f40ef871614f2073c203179502f60f781cf03de00dc1c780e681431d0c3a486808113035461180a08033000408180ef03de02f406a8037039e022415082af0b2e04c400880191312049c1998339057a0f940868107124a002c14b824f12be0824202888b10fa16e40d7885b026e10c404141378e8a1d344e541318562308c3f997dd149602d40984089800200dc05e81ef020603bc06a80e304c6308ca8c82dd10d612dc37c824d02b604dc4c48845020e0c54bf3958d0fe614fc0448417141a145411b91d282b707bc05e95190df212dcbb6413780021f1419e8339079a43ec671410383de02f401b81030826086c535813581aa308cae6824b17ae0ac460a87f31495040e0f780bd01aa00dc61181032b9a225c125890317ae0ac428387f328ed040e08180bd03de073c2dc8978820702f40f781f917ca2f9c27e80ef017a07bc0818c151f820a84157831716b1040e1fe803703de092c53540ef827e02f605e803703de039eab283d70b1627ec159824d049e08f41eb840b03ca03662f489370bb102f60f780bd048e0f8c06c86f9056606ec06240d983de00dc05e824700d60f8c61180d9052e093406282b115765db47a640d980d60c52062cb15058902f605e84df018316f459c40bd89be03146e680d901820dc405e40d9806e07bc29e8c9d1c31031626f82f912bd03066b682f91b0102f605e80bf89be16f471640bd89be0be46b6807109be056c1f882f9146e0994103803704c602f488c8eab018221d441980bf02ee05ec0cc8d93079a4582060c037052a08e426f82f92ca6373a05fc2071066077c0bb80bf018204dc09a8220817b137c0ad83f1146e0994103803704c607bc05e8177026604dc09a80d90502364c0bd80c505420ac4bcb80e702062204441887301de077a081c17b2af20e7c3988dd081cf039c05f80c1044246aa077c1ef0c721eec1a98dc4818b05ec10381ef29820c446e28639018a202440d891301de02940d082c507ca249472081ec81b30f3415780d92f2e0b1205ec4df02b60fc4132820703de20bc418887110fa09bc05e82af04d60b7a05ec15b07e207bc1408d9302f6040c40580bd2ade0b8c3da9558820707bc31c87b902063712137c7cd0dfe371431c80c5101605e40bd94e51b2509ae0f794c1006e0a44285886b2fce312a132cc6f07422b92123c03703de091c12796c3053d092610b862129ae56747a481cc848f0a5401b423fa57e1bd211ec315053d06be6d18c6d2af238aa0c6c01f072905f628084e7165d04c6123872c820750d4a604037806e1b3400d8ee5186900de00081ef184600dc0be859d01aa006c1c897310262521c10d8f83016a02c43668a8f028e07f412b8255031a165c1618102826305f40f7859d01aa006cb98823d072200dc1b68c2304d60a741ab825704aa052c2cb813109b6040c1f2826504de3782081c001003604bc4228103131244cca3789e6826305f40f7859d0262052602694c0826307bc0be859d07220a7406a801b2e620d5c0a5859704d600dc09883e5029245bc13d92ae82970f3433d413182fa) (ReplayFast.packedGroup 6 0xedc15f87ab1eee3f5c01a82790242211c478808f20d612c436e82fd115e0c5483b891921061c543c98310839f005c2ac985e834721440908f7683070ffc1e341218d1a09e47a8405580aa00f400b86350c663bac2a38f6b0306048480884a7095e40047fc86dd2fce2d5434c953508663a947fd853f1e4a23ec0d0884f11ae118c30790150f120c52090c1211ff23bac0c184a52002151c28584bf08a63fea0c1c68d006a060c80881211ff220f42a38847109e23c444e8483085a400429f854d05fa402a090c68d0d3210ccc1584470242402a0c1c1831ff21a64a9a84330a7e3c9447488fa8307157cb4c4055807a005c02680e31dd6151c7e6812f1ed6015480086dd03463fe441e884f113a060c80887ab2d7a0c5480a84550d963fea0d1c6dd1cde151cbf3869916aa1e3c7528fb31ff61e8c3d5879d08c64054a0c81352956003c009902f0a56205202ac63908b2023c25284a711563fe480888512c1a23ec223403d802e0b0402a85471f9a3dac01e81011d4a00c4472884711e2023c800894b1ff63de422b8ff8807b01547b580170586151c1608fcd1ef200f42888ff9202a20f4348884711e2023c8008f990ac65af202ac2c10c6601547bc8061034610dc1e784f908f220f413c884711e2023c1d186dd2dda3e64a6081cf16a212145a08ead2f11073e7bc8061058652742b185c9062a5e220d1cf7900c20b0c288850b293a53042e497890e8e3b8405c8eac80ab0b0431980550202068c16f81cf05863de42838061298213344e241cf80aa04040d182df003202dc16182c1014a18e431a81d50f6614147bc80611dca33ac6148b4f0ac632f4b338cf08347015416182c10c7218d431994fd00c213340d181cf1baa391417a81ad19d5073e31982c100aa068c16185070ac606b454141a3858653f403084cd0202068a02ac2c10c6610dc1e7805509d6002c34884ed04f600c4117884711e2023c1d186dd2dda1fbc0d1d4c1096606b44e24055879e005c161851f058210dc05a80b704fa20fc423884f109a23c445d88d711de023c1d186dd00aa1ddc03092e480ab18d4319853f309a0e74a2284bd0f16183c32c897f03461d9c25d85c5064211e201ecf791ed63fe401e88e5108e23c40479001129611547fd4017802e3c541608fed1f2e0e6c00b8f1520323de484480551dae09ec22b87d9214e211c4a588f1011e42f20cdc5070baa191c0fc4017833642f402a8ed7039e422412180551dae0e6c57b84bf002e3a3c23790e8839f066c85e839b16aa429c02a84611dad066e31a82dd21123d84a9a819b0a7e3e5c0e784a721ca60ac86d98430b8e22f483088a5057e095202ac32b00aa3cb4874828f217a5f9c8448f97007a0b047f6808f20321ebc455432b9e2a0a3c85e97e721120b7625281ce851f01541cd97e72112014c23590e880ab3e5c85397e7211218e431b828f21d21a4449e8fc700aa1a8c20c88a110a20a8c80c428fa14e5f9c22a908884ab023c7f6424388ae429a119c27b0465073e00c9018809f022c046804e835b002c7bc80610e8d05863b386c31eb904c636d813108c2117c8bf41319c464f32056cd2b0b460b1c05640fb9f92051a077c3d7067902b6122808981aa022400d973101f6073c0b080ef015a04c417a85b917fe2dcc1a484fd08fd04c62dc8bfa815b02b41fe8e5d17f2376c17a837b1c1a18bc2d79337079a0caa077c3fd01de006c06a821b2e620edc2d58ecb2b0204c2077c01b290e136c06a9731009a508c07786ef18fe2dcc17a83ac81df035400d821b1f0602d405880a528460b743e282432a0e179c0d6882504aa062c07741ad84060ff41b7899b02f206b441b888d2ec62444732424381aa508c3e2801b04365cc4098c62d0c9d03ee04481cf194633e45c580d50fe2082400d9731185604c41478cf709663e0c66d8ce9014a03ec67e860b2a8254fc67a8d29197d03ee00d80d52e623e0cab6813109660f9412192bf01f50a3e66d80d500365cc40988c2b1716082467c87f107fa13dc30093f911be239c4798895080a0dbc1228cfd126a087c67a8955197d04c661583fd1a2e0ee41ea8cbe815b08441048bf881130cdc0e783fd02620edc04480d5027e16ac0978243016202d41a992e5015a0a3c16f43538e921d0c41d4131866e09140e78131066d0d264c68bfe86571fc4bb18893111a238c47987d518fa39847208daa826304fc098832b0a260d241a6d3f717f50d261fe800706922ffc5b989d117850d261049763111a23cc2de8dad19021b2473343379a9a16f45d042af8fc6599a132c0d5257e21ac60a8819055e09949df41cf9432073a195c0d504960e2c0798c1505ba002c52541cf9bbe073c6a6431d8fda1c0c29443118ece2a7a08fc29913be0a7a000c001023d0c1e000831c85fb000429d42f380021bea16fc001101d0b3e0008fa4859700043d442c980020f82032c00100c90a960008944853b000448a41c38002070a140c00112f909be000870084d7000467142658002174a123c0011521049e0008126847b00046e342378002281a110c001084505fe000817e83fb000455041f9800228420f7c00113c507b600089ae83a300044b941bb800225aa0d7c001127506a6000899e833300044ce418d80022662049c001012505de000872682d300044c9414b8002190209bc0010d3d)) (q (ReplayFast.packedGroup 6 0x6842e38521000a0f6482f4035802e53ec23b845f1d323adc5aa8034838b023400b8e3f29f61a6cb5080b9005e00f421785730a7e270c0f381c5287a0a3c23b8ec91d32200c755428fa1be3d64401904a83cf023400b8e3f29f61a6cb5080b9005e00f421785730a7e270c31a86372a0608ac74987c30b220a947368c01209502e6017808d007a005c34d842f0ae653ec14782ab002e1a6cb5080b9034713b423b84ea8173005c71f869b085e15cc29f96a1138653ec0e2832303461f0c3e5864f03c2078c2c78b550e960cb405c81e7076201546c88f308347005c2b9853f0b1a2d5419680b903ce015474c8f4f03463ca20e2c637054a3b3c86f8f5908c23c4c85081c521710a9623b845f1d323adc0e28034851f300c04680170d3622a4009800d085e15cc4e1828f0f9614c41528e6a85570cb40e642a58bc217740f5848b12c50a3e04680170d3622a4009800f085e15cc4e186350c6616442c681eb1cb6178437284430ef900f600b808d007a0b3c3c7403d802e023401e87a7050b3a5cbc9403d802e023434d94fb005e18c421789c30a7e02e40f38055094e00f20f3c6351e8641547c085c7215d02e631a8f8f1ea6416c2e390ce811b005c0f390830d2613e405c802f011a3fe483e906b094e00620f3c08d005e079c23b8eb30a7e41f427c80170c6e117c832828520d6129c241805511563cdc428857120ee006c28d82631ea23dda142c6dd097e20340e2850709261ac44c880bf8f8202fa0f3c45f20ca11dc759808d005e079c46888f109f203dc02f907d002e1a5c14287a70f3e1e6407a8f17054a040c16484bf0b121b44835871b20ed079e22f9065011a00bc83e84f9002e18d431982850f121e9c3cf904f1e2e069425f81e70c210a16b798016811b00bc00b86390c6a0a14835808d1c0e0184368903b0912229c462813b21061dacbb880170c6e18cc29f85770b7e05cc79b4285802e1e9412ac6972d79066e25f805f0335090e22f9082845f382c2d98be28457185c0c38217038d079e253906a834718d41828461117a3cf44528b551e86129c2414183a9f6419205cc6dd2d7a381c3cc87a70f3e03d409a8e330a5e3c0c26081ee805f005c0178edb017253ec77b40b988a63bec0c180b91e15060e0178edb002e15dc0f340b98aa611ac2368f0f01723a5202dc71d023a188a017c05b005e3c020b0c6dd059e0c52017c02f1dee05841da405b805e3bdc00b805b1e1604ec117405b805e3bdc251805a805f060c29f80170ada1a6c783811b3086230c41696a11d2a00bc7d7418384563bdc117822b1dee068c7858557030602e414741838456060c77b40b9876a014c7808edf094626c444f8aaf10a202e2115cd9f002d068e0d18ef703cf005c3d285fb045d068e318801680b70064775405980b60164115409f88da114c7678eb7097e1aa404f81d082c311ac787846d02c23a520c1c46d1d29058622980531df5048646a889b13620f3a05cc2630fb1023e31c8633050a149471b4055811a18e431a84a73082015202bc0190a8d015631a8633094e611201ec0191e4900d631a86331d763b24253985c802f005c01e8055006a058402b86dd16aa509c0078d190982205400995350d325a8431b8633011e095428886132d7a1f1c2b18c0f1649023e36e804d03ce3fa47d987ef025e5464b5e895d0f3a1e8c4e295d5046e289c53e82de80af00d434c8017007a5a847b095350a7e015c76d8edf1d2a3c0447d8847109e23c445d882b011e61347738f07057e159c7798f0b02e20e1a02bc035002e0154a9a853f1ec21a64b5080571d763d0c0908f8080af00d400b80552a6a509c00c86992d42129c05c80571d8a159c76440b981d200642538f612a6a14fc0c181a30ace3d4c05c8f8e83473d3c05c8f888307023431c8635309a230c45e882d10a2229404784890cae060c78c827b1ea1060e6d988fb1ee60afc7b34161876a1a64a9a84332fce14fc2e284ed079e048607480b98d1a09ec0b8835e806b015401e803502c213ac00c82cb039d00d601a80b900c20484235904a824300d412180550032129425780b90306005c0b090df21723e4c36e8121108e22ecc2690d50b9e124c25f84532141058623580358172090c030818300aa005c0ea87b3210640ec34282870ece00640d183b7057e3ddc7eb8035024219d40458847109a198432f885711de0aa415581610cb20bc405482dd8c1601420d1c01700aa090c030903b0172420c0c1803d0c7218d482781a320fa3ddc16281210cea211c330871511e241dc312906b011a12220d1c6350c661e2c0d281a311b2183a05cc0550d22090c030801705ba5ba436286a90d4e006437682cb168202e411b82f5095e114c84d42f5a07641f4827876907fe069463042dd80aa090c03080170dba1b7c16e903b20d63f5c04781a311550b7602a80190dba090c25284531e5a4232121c2431e5a00f477b828f88a63bea12ac5312c71090e01e8ef7045f11ac78741f988d6437a0e7c3b5097a12bc27c418380c2015400b803d0ab213e40e780191dee14fc81d81f9209e0ffc0c180a7025e144420987691655060e00b85591eee005c01e80550ab240ec29f8ef7039e07e482783ff04f20484426887b110e060c1e0873507260e0c19f822f20ee5b1c19a422f8a8a005a0fcc4f90032179c01087b90f66) (q (ReplayFast.packedGroup 6 0x75487f41ef83be43fc0f3924516aa118c92041eb9ef248fc92381e7248a077c87f92250032128c921894b08ae49020f3c47321fe077e0ef97e7247e11ac9244027804e40720efd7e7247e3cb4229924083bb55d453041d588da48fa0e7c0a7003107167f384130a1d036e44480da8383414c1298678835b2ebc1bf8378834b35ac6ce41a18b2a2e64b5c419b96de16f4638418380e6098c36686bd05ee05de00d9154810f1bfc435935b010d04ee18b813b0dee0c5209dc13b0a0d058660282ef17a104ee352813b02bf06b487b413b8436141400597dd2dc904862ff8d02823b15ec0bb8ae0821b17b42ab922881bf00fcc0040d181a216f470d40d197d216945f040b99cf6144a02dc05b1115015602a8ee0813f037cbc04097852e0a7c02e878280030004068408f800233ca046c00103bd016e000880880b309341174057a9821b8201ec10d01ae1392017c18712ed008634981690d01005e51882d28003000400b8021005e3cb4767401788d6005a010c03d002e0234010854b000100f6010803f00165644000c001002e156c01e8021073200bc75b810108d6428445f8fb100ae3fec7bd841b0545015e01e801708d642840178eb7000205cc04d903c805f11b400bc03d0042005c017968720c900be01780571d6613e42a5802080af00bc23b8f2d21050006010801700ae0004b438f368003015c01080010166008404b8099008a005cb3180590af20ca4198907720d63f5c80f815f209d000600b808f29f6005c010804500b241dc194832f203e000481d40598ae25d52000c4f900b20084022811d0e3a016c461886f06120d0400089091f55023e02c8021037a03d40334059807a060c00b4057807a008402b8f3d011e0ebc02b8058811f015c2e28021020201662368e9880af11b4235805700b20084005810109d5016601e805880af00f402b80599d9e3cb475b4057807a57dc02f83990042511cbcb805580b257da029c00b115900f6229803d005e090a01ec017006b0b3c756402f802e1a6ca1b80218042114c01a4021806a008402a802f011e1924235809f0336428409d8016805f008402b8055006a00bc235845308da3d6479e80531d3100be01a812103f2023c00b80210dba02e4a81803d006a00bc31a8637095e06846338c6b017e31a2090c02102c2005a01ec057024200d2010c057006a008401e81218ab6154c7a9403d805e00840f78121090623c444c8057006a26c401e8f18824300840f78057006a00bc31a863321663d0c0d281a10c1a235444d89b11f01008604780210c2a184c2f38057006a00bc09084a5003211ac0e0855b1e4907060178035094a006400b87330f7a1ee470987071c1d048604780210c2a184c01a81e7002d008601780350242023c02a803500421ef431c863503aa07743d980191bfe14147108b3308d611b441141a580ae00d42ad8f42811f39ac04786332a51023e02a8507011e005c0d2848b1c0d069601780350243129400b813b08d642e2047c12100aa00d400b86370c66023c0d28c6d190e269c0f78429091613040b0869718fa02e4bb6828b05e506960478057005e06940e080192022068479241c1806a00bc00b84af03de416c2458b18811f048402b8035005e18e43198c771c022fc404784af02723d4a0d2c057005e067c0d28f52811f015c01a84270c7218cc047857d1c6d048602b907b002e1e942f380350e6600843de87b90c6a1ecc31981211cfa1e3448c88f91cf211ac3824121802e015c02a861b0f4a14441f197f480af073c090805703d607bc00b87a50c4e18bc0e287a50d2e070407a841c845f57dc14f41eb824218cc57981cf838a048402b80170c6e18cc2bb857103de17742ef87cb03d6582470b41c58242015c00b86350c6607142bb81ef1c3d071631a86330242396401a84291c3d048602b8035002e18d40e785770ae21f1c0f7897b003204845f189e11c4250f40e283711af9048631b95230bba02fc3e081211c3107be01a802f094a12bc85941cf80ae00d40178017039e129425790b30f4a079e23585fb2171073e02a8639039e14145ee85b31bf5073e0e78035002e11b40f383310c2e0cbc194949f0eda07ba0f3c0572a461f1c0f381ef802e3a842cb83312bee3aba0f3c8c92f31073e31a822e838b00843de81d508d6166a05fc9910f8602fa0d1c58d0996163a090c7c70c6e372400c80210f7a540c5ab859708d63bc202bc057002e1b74bb6874b002d015e00b86dd00ae02e634b879f0dd9015e01a8055002e0484260805701721b7434b81a30f4e1e6407a817e8347095400b4121a85e0cc416240578dba015400b869700ae1414bb689530fea1e9c3cc81ef0d02262c23d40b98c6e18cc70b84291ca5015e194801680ab005c02a85c5006a18d431b83290976015c1ce811d0242147446188510171015e02a8057002e1e9434b85c50aee5aea090c543006902e641e83ce80af00d421381cf00ad015600b8055073a1c8c05c85692dd502e60178035084e18d431981cf097a15840d081210c1901560178035002e1a5c02a87a500ae1294b5e83a2811b11ac2754055806a153cc2188bd11a6109c01786350c66073cc2284bc807b3e3c02a8f80806b00f400b808d0d3653ec01786350c6610bc4e196a10a7e15cc05c81a3038a300ca1e803521be3d647c990d52096) (ReplayFast.packedGroup 6 0x4afc0e99425012a5a3a0c7c55b03a905f6061820d0fe2602c064888b0d7251ec16b829a82e3029c2c34049ad7a127a020c17d00921a440209818809304ec02480412ce104ee0be800d0026003c5208041009201140b8812f064a594409d81af015a16cc515413b821659447c19705031e0a7c09d81f4831f0354085895b033e60a409d82e282e305f40068013001e2aec5208041008a04cc0b8824104ae06d470e844910d608f4af5816b08860a84aaf818f0dd643dc7728b49006602b412f83c484af0114020800d001e004c520817d02e2012412b83d713e608f479a425f84be09946128c3105f22b72132c60914e5097e5768cb905f2330212bc2412dfe08f412f86650ebe095c37e98190d6d097e87b813084b35d9c499424186860f347238f090822172439785fb053d08f61258294846b50ec1e68e24836b05c40be8041008a003cb7f832507ae512c0f585c882e305f40068013001e2904020804902e206be151829e82e31b340d781b502e2245caf5850b08e906d62098fce835f097ca0482590ce206bc5a095af07ae2a3462a41af8d9a067e48b842482fb012403041718b920a7c14a86ab04c10506196812e823705f470184e9166d046603081ae822b023420940e5811a133206fcb7f21c22e2205dc1ff013502ae26d879101ae120204dc7e30fc902361c7821900365da4359867280a75a1c19e403b8032002201cc6930d890026046803b26aa00e4004935700a648b494a8689013602ec29f856d26a2046c19187b12d5902360468053245a05c4152409b80764d54055931f0136023429f801b252a00ec9aa8053245a454414185cc817700ec9aa803900124d5c23b969f22a1023601d9355011a02ae23b9150811b023404dc00926ae5a7c01c408d811a00ec029922d22a205c40049357007215b49a8811b0a7e098c9aa96b12529023600493570e6e00e202dc1732d5900ee01c96c122a200249ab869b08c20bf201cc053245a34bc459803902e6006c149932a80734cf494a868f1a5e22cc0058053106a00249ab922d00720a4c191832d263e4cd408c8d6904da037c8e24039a52a00249ab88b30d2634bc029922d267a00ec41a932b007220a40a0847d0006044c08c9351263e0c9c99a8387033e4d4c8e2891d007e02ec4cb4039909a1f6413194cf04cd002601c8009267a11b48a8809b0ee500e6004933d252a1a34029922d0072157499587730ed205cc236915100b610542e18421109e2134136882b118e23bc26798510cb216141df88cb0b7d016e004933d08da45443b988bf04cd0026055805b00125b043d8400980a648b494a803901564cac0b9868d0ed215449a8873306720c042ae90030b861084b568847109e21340048117022a215c41588ef10f6000c32c873b070a1a741018f1b0cc21c4c19f888f11260e9c439808d25e60d5416882ac80b7014c91680ab265605cc3b492950d1a00e42ae900322a209a423b835f09aa10d42109355109e213408b8115041a53f441588ef238a000c32c80e500b63c6a055c053245a4a5413282630b86213c41580ab22a206d44949335023208f2055d2950d1a014c916826504c6170c1209351109a23bc01c855d0e665b049aa8765046a196499a982b01550996132931f063e4cd415281b580a648b494a855d02e211dc9aa94fd036a4712132d29500a648b408c83ab00a648b449482a480a73d84459826f26a2014c2a18541060a4cf2029c26f26a24a5417f932b00a64d5c38a868d0ed20bd439d9151120e010400596c110a24cf43ec826d04c66002029c265267a114c9a2846d00a64542132c26526a615dc3499870860b53fc9a942ff84ca4d4cb06806085fb251c9a2426594a634bc0058a53267a09bc9a892950bce0994c1b42f58d1a1da4b5284d484df09bc2b78bc884df34bc0058d2f115a09b2132c05514e108d611a884d11de5a7411ec31f263d016611e81af0f421e6c3d2830b0596025c02c8296847b06bc3d587a5047a1a4413281ac847b1ba411e426593ba09442ec423d835e1eac07a87a10f36289cbb388b50d02094c45141af83321eac20780f50f421e6c37486eb059608f43e985a103ea025c48b41998f421e6c0cc8691026906663d587a50dd6066422782f283331bac3d587a50332113c04141998dd61ba43d580f50f421e6c0cc8507098a05fc60141998f361eac3d081af0bb6187c17a86492a2e1e843cd819904de1314132850a85eb1d6483942f3a8fa11942389390859f1fcc07c812685931f8c1e942a385465b0a05fc613017d0aae33189e9170d0a9600d9150826b04d436242a3b02e1b32147c6952d426062142c2850d2a22a40099717116a10bc01a800f29fa24cc35586a71efe08dc09796ff12d214420e3cabb038d095627984dd1c9e16f45f941218bd6337c0908d06848717e4686860519ed08be1618fb2835b1a4414f41a5835a06920fcce3905fe2fcc2718ad683df1a54b9995310d8907ae243829483cf4c2c252931483bf010c28441d583aa0b2c0ef90ff08ee49220eac1eb233a491c904922503aa492413e81e7247e12bc2a9851483cf07ac8ce922503aa49249238019094e07bc92141d5a44a07ac8ce924703ce49140ef869103aa509ca9a8019001e129c92186dd1a321e3c24c84c3127e2d04b6187790ce21aac09a870d052a1fd438841d583be)))) (q (q (ReplayFast.packedGroup 6 0x339407880e719f6179c30a8d0503f604e45ca40e781925dfc68580af2a2e30cc0a180f119f6181c214953527590326bbf8d0b015e545c61987f502861b3466a89d50772330c3bd8ce501921eb437486eb0e861d2c6cf868119f6243c3039750819302bcbbf8d0b0c3e039c67d40af82865dfc68580d5172a02bc6fb80c90c4216cc67d40c9aefe342c0c282170d9a2754a5881c910b202cc0dd8a4f1bd2019c09840af99aa2e541048d13026e343c0b28cd52efe342c06a8b950412343c3f88407112223e444688f31a26050c09b89d519ca181449a97d10e1233ec68286ef0de20324788871f19de2bec05781c31365050e09b8cd51a1e0edc0a18cfb07ca344c5ca820919ca18140b2c2712fa1050e1db814319ca03c666a8d0f2efe342ca8b8c332a3e224c4108b95026e059457d8a5d01e10596bbf87971a15050e1db813719aa343c3f8977f1a1603545ca8209080e224447c81432fa21c2437880c919de141457d4143aefe342cb0f80d4826f050c68741279a1e335479782ef1956006c11340e78b662e5206acd1319aa30cc1df82030fce343cbb78127172a035409b82ef003632ac7c18019014a0b24305953f01cd04de09b814389e6339209bce9b1e35049e6878cd515f62d7c67240d59a1e344c66a8c33077e082406a8d0b1f1613f4a8982ef1956087c7b280e7998634a468240d599aa344c0738afb1a1e0efc10d8cad09e63d6c65580d50a0a209a06ac0e715f6343c65684f3077e3d6c65580d50c161f9c1048cef2a82341400d902f014a54fc6948cc281cf343c5af8cac81931aec071976f2ed23cbc46680850172081c03895171da216cc2d3846b124e340431080bf1a0a32b42f9961d22fa0edc34c819081732e4c35d8b94804b0cf402092e4803b04dc000d769004a2b2c000819b01722e7c00e823917ce032444888f902862fa2064c3e3179608345f380192a3a19ac1b68165082229aa00ecbe70a0200745f587e3124102e605c80010336085c012801917ce2b2c28080090a165da45e5801d17d625b4ae495eb29820b6c5e0824d05420ac43b883bb0eae222c43e953d0c5255bc5f1954f0c2e02940e340b9804a00640648be68003009456597691796000405c8bde81932e1c15586bf0d9a05da05cc019003a2fac1df86091e36223447980b9130a2fa205cc019003a2fac1df8be70a021edcaa240258002006401285052eca12ccab6800b11650096bb48bcb003a2fac5f3801917ba1bc4273813f03360efc0c1400180022b2cbb48bcb041a009400e8beb17ce006407380b917d2397c53586bb033a2e7c06480c310be0edc1dd8126833b225c285800881cf0db405cc00115962f9cbb48bcb0cd6224447c802500322fa435d87088003039c282800117961fe404681c480032f9c073850517ba1bc4012801907fa02e45f485a5297a2f8447f88f9112a100c1b68e5f14d614f400041839de21aec5f440e7804a00ea05cc01d17d60eec1df8bc103360544373402597ce136c2808acb022a2f2c012961f0335009626d8be70a022b2c10d801d17d6006478d83bf004a2f8c309864c803b067c0ce8bcb17ce007472f801900d6066c371889111f22fa45c3818303323ac456585b709b606cc5f2401d97d206d4565819d033e01ac0cd80e717962f9c35d85010172165c00e80c9039a2f745cf889714d502e65f38be90d7604dc1f2819f00d6066c0ce8bcb00321dec0ea8bb314d61d5418e80b90e661caa0eac3e52ece5a0c3af85e4839b098c00c85b1018e196a0dac137033a067c03587f52f762fa40cd80e717962f9c00c80090a0a2f7437885a50d762f84778859b0b2e50ec535419f818e01820cec3db0032524ca4e85fd032f14440044165979600645e085970eae01ac5f5413797ca16dc5f44127847210445e04001817e2f8c00c879717d61dbc78d800103362eccb0f88ed033a414c129825110b5047e37982091bba166c449845f044503ae21d93e6818f0d6406382852fce00640758413053e397c71340f9853221dc0cb838b05be09843a5908681d71a641ac88a9001a10bc06382852fce00640758877210e216c32240eb8c3e0ae443b40c7818e038c00c80090d3203ac08f842e81d73de406386990032421c07c86c52d4232b407591ca8237006433e81cd0335031e4de80f90032002434c8af109fe046c217951b15061e3c0638146823f546c27f40f9937a0064004869912a613fc08d96a1085e546c2f496770f1e365443581ef023d01fe00d807f06da002c42a80f9026e02c418c40f986da002c42a80ff00f203e40938844826f01fc161836d0665026601f80990b3e002c07c8079020203fc0ea8855052e00a418c819f160650bc0da813702ca1fda0cfc017033e2004a11419f833e19bc33b867f129e35ca0cfc029092e2aacc3989bb04e501fe00d807f0b3e04041a7819e83ab03fc11682ce836b0af4691419f81fe0404005809910aa0b3c18c89cd05e5025616180c480ff3b8400d803f00f204040cf8a251346025421894370cda01fa04ac101001602544598101001600640308e552721067e7bc81010016033204ac6b91ef23b8408080cd00363b84080809503a657cc03c80f90202268c51280ff007e02c442281291565025600d8ee10d723de403c810101fe025414680f9103204046a988b2812b01e46258297144a) (q (ReplayFast.packedGroup 6 0x2c14b8253281a0134193801706620edc1e69655027e1a5c03d88550e6601e43a286810a5e1b4436c81570146084c0ae82210f86062ca8385e701a2002c00d8297009a005c03d94270202019426d804f1ab616941a3404f809a006c03d942704c6040426d800b00fa0dfc071967f143e286c02780df0152211c067885703ce16940b082a880fb013400d807b284e098c08084db0016038c50f8a1b009e02a40538f5b1aae352403e8d62814f029c7278e7f0d9e3a22067c37f0d76029c5f98c0d0d9e306a065c0cf1a3e14dc0678d9a8103020c0248b6880cb016c165808280c30b2c02dca9b05c2016c03280610a15019617086dd1cde016c54d902f00c312fc5b4405b85c22a6c02d800b00c2016c54d82e10016141c041880d0572421a02dca9b05c2012402d8061897e020a02dcfb51a3100b60c493dd0aba4972013c0191572182c04f4013a2f605bc92e4011800a0ce2007c749006a1cbc4ee812c8007009c22d801d1fb2000c214842b0022459c13491930ed244242e18421109e21341fe882b11de614432c87890c160efc8c7800f22dd0046013801d08da000e9c693dd24ba45ec3b484d504fe1a342ae884f109a0d7c210805b105623bc08b80030cb22d7c3f383bf168a304a007c2c3057e0b2c00780050022144427f88b30a2e49b443580cc80233f3c1d48490801f00147a6862a801b093caf540058022018431894fb1ef2004c007800d20f60cb427f83d10009004600780110059004e43b800f8d660504007898300c900360c0800d0d6604bc0408653005a00d4009408180c20a14009c00f001a1acc030812f2a6a5f9ca4e82c5053200b41459676801b003c03097e7115254d40068013050a03e2009c0610ca626f43e84011871e003e007801100260c0c40980130e960c0a009c0130d2e0184390863129f61acc007808500221f1c1c88877065a41ec191943d0c9619343e187c103c2078c1b583b1090e36445444011801e032c03080810d9a004428882832edd032e00785110036004436692eb2edd004e0078061056a3de41f9802c802313fc007c00f011a0e44b9b8061011a1acc1c88181198a07d4454800d009a0b1418f843d12ce1132007c21b01960184a9a808d0722006c359947f030222a40078d19002600442198f8301aa08bc18f843d189a0cb47f485e30c3a5a0446d40d58d6604ba065c08d00361acca3f8f8300c2060402695350d9a22a430f8621001a421c225825d01aa0a04065955701ce05e46c88d9882f32ca44fe40d583020184454800d011a006c3598f832a6a187c843825d28fe112c30986cd018e179c1b687510f86541426d812f028e0edc1e681531db22fbc32280d50fe2064c650967d194905de102820b14c505b635f895882d7158c18a41399f920332088c2d32cfd04362f6810d267d025626781ea80ab2db41be8b6480935ba4013869100163ab43fa96c31f7a1a9c16582370c9e192c0b681e50221009e00580270582012474f80948093253414980270016015401a8f4c804f04e40bb894d00120a4c148816b2d82002c34882cb093e012401394be80932d040244177801613fa0b5c00b09fe006409c800882a7054c5c941278e5e57aa090c89302fa2084af1409f813e0d1206fc83f107a5a2c931409f813e2ba2067d3fd1a4a0bb458f40978f861f2c3e9876103ea025a047c67706360aea035c01b00d604542668219058619ca035c4db009a21ac21c80df1726334c65482090242141410d8e1d19da32cc06790e111722254047817903a2421c057806b121e274c0934121a0ae037e21c804d10d6051426d8b7f14562e14379922b11fa238c45b80df0a0a00745c8802f04221f52056c6a72d85029e5d48d3106fe357a044c20100e3029c157402f81ea01ac07a85e7011200bc12180ad024205ac30283c5172e2bf40c38217210a0214214807082d700bc0bb4121805e428c121407180e24532056c02f015a33f42f88d06815b18142f98cf4805f179c05687c701ea02b42f3802f024102b6bb780ad0be6022407a85e7015e05ac6678b85017e423a0b5c0af0fc205ac0a8821700de05140c1415b82a2056a0c1cac1171e16641ba8b831726083411584090ee213ec052888b2db60354aa7887d0dde55bc5bf416b82a202bc0b5815b199d05ae1bf8b8f02b70f8c38f40ad82d602ba044c089024203d42f3818710b102260ad80891da218144934089815e056c08a81830c0a022467c8b8b199602b41c086f324dd060e0ad8cfd0b6a2e5a0adc0af02b605ae2de8b9682b717cc0ad40f5aede03d4303816b02ef02bc2de8b8a82d703d42fa815b82b6051405f8b8d0b4a02ba0adcb8f028b16f405740f58efe02ba049c60b21920efcada40918412019e3058090808b3144022809300c20a141b08298808b06fc02287c714d9011605981b7036206f407a81bf008a0e44547832102a22aec03381ed1dea2d4c3e185392a063af2049c1511d723f3a033c1bd01ea06dc476816b0126019a0a1c029049a1cb209cc00b0a2103be1c780ee807b136c01e41378fd2250205ecc23017900c601882328113022419b41278412056a078c82706c5039e1e682b681ab0bbc0a240c986ce06e2057d77f1a165da46878cd5015e0bbc6558f2f024e091406a40af99aa343c3f8977f1a1602bca8b8c330406032420388931072) (ReplayFast.packedGroup 6 0xdc016800f0052042c0aa801909e613c400287ff2fce033495f8f9b090e607cbb2965d1b7a323c179801909e213cc1db840107ca0f3408484d105ba36e2014c065005200de01e80e4805300b401b807b09665d1c00c800f00ca13cc0a980b5016200a4026803b1f361bd201dca47180500de032802d003213cc0a984dd016202dc05284e518f2375c53c821b00ce00dc167803b000a0cca01dc203076e0f341f28da91ca205ec3b887e70c16024c01d84c880cf003c016801909e601940a98029009a08fa032c263003600b400c84f109ba13cc03289c50966351c6eb406584c602343668840807b58c43e2808d08260864007802d01560f7401e80b109ca5d1c0e980d7021e01943f9404780e2006201dc36d12c900b6007802d00da00ec085402980520a6201dc02d00da00ec026800f008d0136b4394fd05bd011e23680028077003c016806d1ef200ec375804680772a0c0dc402d801e00b400197e70062003c0168f79000500b6016804d007501960948098809b01ec002800f0016109c066800b00362774026812f001e56fc95f84872fca5d94c0f846b240212bc04b82371d1a4fc2026c00f084e11ac24e403b801e00ea016c00f0216003c891868f084e038c002804d2aae459c134914122de00241ff82311096218c5c082fb22620b1c016829f0271018600282a2809f003c45940318216003e002800f00621b34025400f800a003c0d7404b90825dba018c9a9001e00c4020c005053d00c6366803080731aec35f80ae806300c40028039022a14140078041122e3874322404194563b940a2403180720454020806100623edc0254031808201840078031000a013c035842480c3003c0188005009e1414032847708c201849ca4065a2d2117c8b28061a57e09da027c28500c101060028039022a141400784db003200740208db1198d010602081531a82380c2d38e19009e218445b90e10872031c040404f803252d411d823920a63602020c2090032377444888f9008200640b688851a6d012e1428005001e389a020ccd9023e327a01cc0310436003cbee4031800a00c43668031108201ac7bc800f026100c6002800f052a0a7c016c6ab02bd00ae14f80ae804b145c14b80ae8007019c0018aaf0055004e02086ae800701a4033802b06da0254012807f29820ac4a128067005601948bd800906da01f495b804f0062211c45d86a90b0a00e49ee80031212044c0098123024a4dac9eb87170a4617045ec401386da01f4012807f29820ac403380031212044c01592b70d5200e4032826324ba004c01681f68007019c01586a9004a01fca6082b300720ac4a12836d00ca002409d804b00260af424c816b000501fe033836d257e01f6033802b004a0a54032c9b91fa100960158049004a0024032802b00ce01a41b685c9052a3e6c19f92b704f2013c8bd8031109a21ec03e83850d5200e4877407d80d205d48bd402587ae01a41b68e7500fa009419e93dd0816078c20687c308262d04032800904b61da42c896090ad639349ec407d806a00aa034c005271900ae9ed806700ca002403482c700fa47a4002938d10d60a1c15f93a9256e1a1c1ff8231109a212c443886305f603a48bd802b00be0a5c03f8789039e0f1a03fc2d9049e0afc00280d880fb019c03283af037101a6034807d000a019c03482971f36121ca258065001201fc9368005064e13ba03fc07f000a019c03482971f36121ca25833f04a60a7c02f8687256e4e34131806512a600249d483ff0462213411a8259061e21ec62983831e9607a4b7984ee80ff0024032806900fa4f6c35d926c80fb0f5c0028067052e3e6c243944b257e094c14f805f00ca254c06285831f6a023c29785d880d34f6c033800900563ce2033c0cd009201fa027c68d009d0196034800b019a0194002806900ce002c04381f480cb01a40058067000a0a5c24392bf10aa01f407f8009025e086c0f1956300ca3e6c6a9927d2896074c523830d2abe0f94247848d0f0e1fec0814069800a042c058806722f601f40f1956300120a7c14a86ab00fe0254484803900d24e349ee8e7702ea1da4076870e80ff45ec23093ca80fb019c03f95cf2b8a052c002807c80ff01ec0058eed2b7e052c06692bf0ffd01f62eb829e80f702dc03f4079ab8a51dc14e406780ca002400d89ab2b9e02c405a8005271a019ca43821b14561e4400980d30d5e03c448b4067801226ac00c80b7256e006c8bd827b01ea4f6403282c3009a04649d4862b029e2ca2032c08d2ca1013e01a93dc8053002c0028294802f0a14b6195352a36421a008c189241a157495d400f80ce0064005800f0202006c026800510aa01eca138079020a03f4b28813f025e0edc1f283cd087a31343ff80170052007c04180112b9a23b4b9b9073185e04cc03e804f00c901f62d285bd02c22e8a008c01110d21aec3b4941680cf002c007810100360134002807b284e01e409f812f07ca10f43ff967f002f216c00b8325092101966df8c191bea3a240488c94809f5c8c0278d9d1bf202ec630404f85de08246b18c4300ce349a008c3e5079a21a4130830701da004409982cd034a07fc04d97ad1bf100a60148129048e273a007c1010282013c007801a809f013434b801b001601e40808297025e013cb798745017a10f4130404fade6006c080812f0212))) (q (ReplayFast.packedGroup 6 0x1fac29a401786161e94006c3e5006e000c3fa86e9001a005c0918499003e25bc0d19072802f0084001802d002e033c221803720e500863758003005a005c05d87f51aaa136200bc3e50dd21fd433880a11df1003600183e5005a1bac3bc8563001a1304b5580ba801b1fd41f285630ef200ac01b95350dd61ba4002800d0206038c0b480d70ec61ac43978297006259fa006c3e5000600342b18127005900361f28003001a0014374802d2bd6005c48280b5024a0452006c0050dd20f9400187f5005a003437f8ef90042012a064c6c1007100de3a58037000600b430f87f507ca158c77c838d083e193c08e81e30b2500de375800507ca113a001c005019200dcc2b861f018a01641f583811cbe13cc00140c787862814bd740579a5e0024063402b8d2604d200bcb0300ad002600297e71ec2005c00482850056261c14f8631005e299c05c9358805704846648987005503a610b95e8814f029c03a803e81b3063c02d4081937e59fa02dc0d50092036406a932701d20bcc9c886bb0032004c20980d3052e017404080bd01da0404435805b057e5dc408240e985e64e44952827d02a603a4076c019005a0a5c02e80130826020435a84c7020203e408d808300b6391c079863b067246dc323826a81d30d349fb85b11831036eb60812081b35f9c06ac06122d20a7c4c3803881735f3405c40718bea01c201bc037002503264fa8012818b00140cc4051877a014205ad40901b502be27b83a4815b00140e040038852000a025c035053d00a6bb48012804b001428c4013800a004c01280290cd21a5c34881ad052e017407c80831f4100a60128013000a012c14b8029168202d403d967705a60334090804280530014012804b052e002c0098fcf2d7e093c126802905a60afc356812d010627aa014c12909ca00a409e81170085012e00580252e2e02b479680d52d7e5d040f9883a804b002c00d86cd002600140188113168202d403d90870bd2032402187812d5e25c2009c0c5000a004c34b8699108202d4005807b004a032428b81b90496094405e8083015d004eb9b80c5000a012c14b940d04a2094c5dd84872f1e512c2c481dd01b206a43748013015e1fea025c0050095036695f8bbb2aea01ec24740d59d2e00145a08314818b012403040af800a0a7c09583d7021602dcb7f4031818a00c417482f102a500c60978031015e0354a4e80e881ab3edc018c0c505ce035401885bd007d035606282eb025e527406a80d881d303b407441078b6e16e45d540c5a85204bc062949d020e2c1c04b4107825e0314a4e80d9285204e417b8107175104e604285bb01b103b62dd80ec825f0f5c062412980f65862092c4432429048e25f802c80fb00b412a80028017002c03e40178016005a090c00b03bd047e00584a08197002c06540278016009a08dc00b16b904660058176822f002c83640a192c2028208ac96104b1044e0058158822325847a5402192c20082087c00b03f104364b082488067002c019410b80165e22083c00b0ae9027e005809e820b002c2ec41018016247a07fc00b13c903f6005820e81f3002c13a40f580162ae2078c00b092903b60058c9681d3002c24240e780163c72072c00b1815038e4b08a2681b3002c5b040d792c205fa06ac00b208d034e0058f2e81a3002c2cc40cf92c224ca062c00b0b91030e0058b1a8183002c84f40bd801649b205dc961108502de0058fb4816b002c27f40b192c2041a055c00b159d02a60058ad6814f002c57740a580162b1a051c00b1615026e0058ade8133002c582409780162c3204ac00b1599024e0058ada8123002c59c408f80162b02046c00b161102160058ac280f3002c588407780162b52035c00b15a1013e0058ac4809b002c56c404780162afa01fc00b159100c60058b2a805b002c285402980161432007cad300170014027803f009e00b402384f3006213c460980290016003c6d8892a801f002c007804c809f00b4b28804709e600c42788c132cba002c007837b009e24ac026cb7d0215011e063804e807f00b4232806a806300c4023803f0452086c005800f2a0a1f0cab180b111ee01e2023c03f0436002c00782e500ee086c055802c807f00fc10d802d0156002c14a403f8016069a01ac005001601244ee805d2bee247c01f80350f8e0214026940d163621a483d872f1c8e0be401982cd0786011c0d2404d80162d7201fc049009a002c0ef89dd00ba57dc01f8fb52cfe3e6c57b848710da042408d4087807a59fa026c00b03be277402e95f7021a1f1c01a8085281a093c088800705b218ea01fc00b0092247a01ac00b010a098cbf3803f265a4c9c2a9804d006a247a026c05b0cb500fe3e3800b16ba013400582751f6a02144a9803f123e5cd40a1403d899e00f202fc05f0107002cafb40398072054a03fc3e3042e061c30b807f03920544afc407f87c6072c0e491170a6607c203ec4ff032d01ee007851080e3080c1df890c80d7002c0078a3f22c5013e014800b001e34ba018c03100175f9c0058029009d01a60b985be80cf4a4422f929a80ab0154543865080cb08340618121080d01660028058809b016c00c40438182461422f9190807b121c14b403b857e0b4a01bd51b2a69005ea1380c7008613fc0028017053e261c27a40298052052400c8255005900a6014812f00ca) (q (ReplayFast.packedGroup 6 0x35da019c003139100c6001809c805f000c50e402d8006286a000c0f30001009e16380bc804b5304000402380064a6a010c0032555007e001928e8033000c88a400f8006449a004c0210011000e0018005001d000e00c80090006010200cc00300c1005e00c8a6a802b0324069400f8006098c4c386910049002e235805a80075f9c0018049010601744fb4003800a036c00980030092276400480f9016e2774080805d003a00541f1801300062764004804913ba040402e801d001e00b40058c0f002d006601980f1018e0b340d282af10d1002e1db801300062764004804913ba040402e801d001e037c42788c7082601b4a0680010016006402d811b14fd0066a0684130236040405b80870b0a042479980810c864d3c432876b00d1002e00c800a803b04ac7238017a10e0982007c049020202dc07c89d90012003c00ad6ff01e61c92007c013082600cc02489dd13b20024066803b281a104c00180cd007a042445980f5013e032c05e80270fc20142005c4db13b20024001892512f60074005837f1c5a0194048400b93b201b402d80d90a2900260a2801300125274007801f041a03440018b9702a6140400e8b5f16ca02e400a400980060edc004801f01a2003c1068b9702a6007401784fb02c900260018b97001e054c1ee83cb16ca2e0c044801c80030024a14800b0002008c1e481d8800300045ce80010b7a34ca005c00b2e35000600080372945000601b83fd0006011401f800f01822eb4106801716ce085c310815102b601bc0008ba500865de42f983bb2aed005e01b800f0062000c0ca8016808b00dc5d5403f8b620cda01bc0370026000c2de8d62806f041ca6f8031007e00dc5af8046806f011401b8031007e0be410485bd188618840a883e31a8603a474e8042808b012c2de8044809700c401f8b5f1a7a00dc05f803f00622d7c6a185a91a750116018803f05f208241fe80092852310c6ab821707c6061c30b871f1e22445c0598c51008a350c058829b00fe13ec35c81a11d8100fe03c803f0b6a0cda01fc07906fe00c40258ddd111a23cc01f804d013601c404c404d842e18840ad81510146026403785f30696010a025c07906fe0ff410480190096027c10b862102b60544051806f0be61dbc48080428097006403c837f0c1633343b7803f8b5200fa023c5bd1a8500fe04680bf014500de2d9833680632ea42de8d5e8047008c083803f174d008e0118107006e00fc6ae4023806200fc08c8023020e30fa011c043007e011c0118097011234fa011c3bd0ee202bc01185030131011e0838d588087349c2de8b9a807f002486c9428806f0024ab29428806300243ef94288017190c009400984c600a4a148031003e002c106801b00ae136c0048d41003a1afc1bd8ec0801350a401b800300620024018803e802f2eb400b8b66801700c404c80092852002c001803f950603ecb3f40378062002a015c005051d005600a8ec0804301cc03a800e802b00dc01583e306da245c010801520a60da43e1945b180500561b686cd07c600ac01b801b07d603942808015007e121a00ac1310086014c00a403f80560f8c01b804b002500de1b6891720e6512ca1e971900fe3f3a015c1511bd21b3400f801b07d6039417c96708043058c0b38111136d007e00f8c5900e6029a00fc6cd003623340899154802b085403d400f8026000c0498037043a1fe4a198003012600dcc1184db0006024c026801d01521f8c010801f001e00540239541126a025448c88f90d761c14379802b010900de00e80a90042007c0078015008e00fc1df80712a82030401580948043007c0078015008e17bc2fb80770006024a00fc05509b6008432980550152007c03b4021806e024c00a80470042030401f8f1b111a23cc445947b112620e44478873077e00cc05487e3010a1bcc02c80a5029e0f344aa876d0542013c18082d503ae076c00e860b0f2a06ac3c9873302661ed419e836d06a1016601b8093002a011c01080c1007e3c6c44688f3077e02a4364801c80ab02a401b80930042021400a804700aa01dc02c803f077e3d6a02cc0a907ae07640268dfd011e04dc1bb804e80ab16dc02640239246237c479883711ba21f43018771077a3c7c01194a7060204cc39983d7067500860108093006f000c009402180aa0054023801d0c1602a401b802100ee1f8c16385c1161e0a8402c80bf0c2601ac03194c1012a00b40754059802a011c1de860b01522cfc48d88b10fc62c3c0558429288612c404586d7044a21744038489096a54d403e40559a52029201bc015008e0074087860b00571bfc07080a90fc6005402394c12a8e0a8458780a4804302a400f8015008e34a410f80a4802b004c00180932bca02a400e804d0fc60f8c2d880ab02a200ac03b8021002a13dc47087b70ede1dc447c870b001e029476580c080570f8c2d880ab02a2012c073401587c602a4026803f00ee03f401084f70bfe02bc47380150776225439980a520720c34189804f01860a9ca2f8085005600da025c14d042e188408696812c3e111401640379e560302015c0dd022227e2010c0a900ee03f44a8401f89ee007200bcb5f0039003600d80d48007005c001800d0c2a192401b9517000a03143d280291ec2047c02c8e5f122e0e040728055003e05c200bc005002d007eb8c944b031a) (ReplayFast.packedGroup 3 0x180010d9a001400340038002000c366801500720a241439769028e006c006838928120082003c009001d001600d80018002018402480018082000402f97e70059000e001802b003e11b40248018800300040308049000301040028001000e1cdc0178036800f04040908029052e0174036800b000200b401e80f700261cbc34b80350c8e07f4056801d0c42005a000d7e700da00140088003005a03bc14b800b00664afc013802500020e9c2c080068007008c23584770006007c07f8018804301ec018400b80160082017c465005d000e00180668023000c00840378006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36455 : (runProg 6 (evenMask 217) (s36455,get4 s36455 0) p36455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h120 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R Z6371 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4428,Z7019,(R u15 Z760 15)⟩,⟨Z1624,(R Z5042 u76 76),Z1624,Z1624⟩,⟨Z2363,(R Z5792 u102 102),Z2363,Z2363⟩⟩,⟨⟨(R Z190 u100 100),Z3593,Z6558,(R Z190 u100 100)⟩,⟨Z985,Z4648,(R Z7185 u82 82),Z985⟩,⟨Z1885,(R Z5176 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2540 113),(R Z5868 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z392,Z3842,Z6737,Z392⟩,⟨Z1235,Z4801,Z7437,Z1235⟩,⟨(R u36 Z2049 36),(R Z5301 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2855 u120 120),Z6071,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4112 u76 76) u120 120),Z6847,(R u79 Z645 79)⟩,⟨Z1414,(R Z4924 u76 76),Z7633,Z1414⟩,⟨(R Z2186 u108 108),(R (R Z5622 u102 102) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6203 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,Z6412,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4482,Z7075,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5060,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2387,(R (R Z5808 u102 102) u120 120),Z2387,Z2387⟩⟩,⟨⟨(R u65 Z239 65),Z3651,Z6591,(R u65 Z239 65)⟩,⟨Z1023,Z4696,(R Z7226 u82 82),Z1023⟩,⟨Z1928,Z5214,Z1928,Z1928⟩,⟨(R u49 Z2598 49),Z5968,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R Z6756 u82 82),(R u65 Z437 65)⟩,⟨(R u90 Z1317 90),(R Z4850 u102 102),(R Z7497 u88 88),(R u90 Z1317 90)⟩,⟨Z2108,(R Z5445 u102 102),Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z6110,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z689,Z4164,Z6891,Z689⟩,⟨Z1469,(R Z4959 u76 76),Z7670,Z1469⟩,⟨(R u44 Z2248 44),(R Z5674 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u118 Z3217 118),Z6246,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,Z6462,(R u65 Z63 65)⟩,⟨Z936,Z4532,Z7109,Z936⟩,⟨Z1791,(R Z5099 u120 120),Z1791,Z1791⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5827,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3704,Z6638,(R u15 Z305 15)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z4734 u76 76),(R Z7269 u82 82),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2006,(R Z5255 u120 120),Z2006,Z2006⟩,⟨(R u36 Z2667 36),Z6003,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z483 u26 26),Z4022,Z6786,(R Z483 u26 26)⟩,⟨Z1343,Z4878,(R Z7528 u88 88),Z1343⟩,⟨(R u44 Z2137 44),(R (R Z5478 u102 102) u120 120),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2997,Z6138,Z2997,Z2997⟩⟩,⟨⟨Z716,Z4208,(R Z6949 u88 88),Z716⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z4993 u76 76) u102 102),Z7709,(R (R Z1521 u22 22) u26 26)⟩,⟨Z2295,(R Z5706 u120 120),Z2295,Z2295⟩,⟨(R u127 Z3248 127),Z6280,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,Z6531,(R u65 Z126 65)⟩,⟨Z969,(R Z4604 u102 102),Z7133,Z969⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5146 u124 124),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2518 49),Z5849,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3761,Z6692,(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),Z4756,Z7346,(R Z1179 u88 88)⟩,⟨Z2033,(R Z5281 u102 102),Z2033,Z2033⟩,⟨(R u113 Z2738 113),Z6038,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4070 u76 76),Z6818,(R u15 Z531 15)⟩,⟨Z1382,(R (R Z4901 u120 120) u124 124),Z7568,Z1382⟩,⟨Z2154,(R Z5507 u120 120),Z2154,Z2154⟩,⟨(R u127 Z3063 127),(R Z6170 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4336 u102 102),Z6989,(R u79 Z742 79)⟩,⟨Z1542,(R (R Z5023 u76 76) u102 102),Z7763,Z1542⟩,⟨Z2344,Z5737,Z2344,Z2344⟩,⟨(R u63 Z3265 63),Z6319,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R Z6378 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),Z4440,(R Z7041 u82 82),(R u15 Z764 15)⟩,⟨Z1631,(R Z5046 u76 76),Z1631,Z1631⟩,⟨Z2367,(R Z5796 u102 102),Z2367,Z2367⟩⟩,⟨⟨Z194,Z3613,Z6567,Z194⟩,⟨Z989,(R Z4662 u120 120),(R (R Z7202 u82 82) u88 88),Z989⟩,⟨Z1897,Z5183,Z1897,Z1897⟩,⟨(R u49 Z2545 49),(R (R Z5872 u120 120) u124 124),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z401,Z3854,Z6741,Z401⟩,⟨(R Z1259 u26 26),Z4807,Z7445,(R Z1259 u26 26)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5307 u120 120),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2882 u54 54),Z6086,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),Z4122,Z6855,(R u79 Z656 79)⟩,⟨(R u90 Z1421 90),(R Z4929 u76 76),Z7643,(R u90 Z1421 90)⟩,⟨Z2229,Z5637,Z2229,Z2229⟩,⟨Z3177,(R Z6211 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z6422,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4498,(R Z7085 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1723 36),Z5065,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2396 u102 102),(R (R Z5812 u102 102) u124 124),(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R Z268 u22 22),Z3668,Z6600,(R Z268 u22 22)⟩,⟨(R Z1046 u22 22),Z4708,(R Z7231 u82 82),(R Z1046 u22 22)⟩,⟨Z1935,(R Z5219 u120 120),Z1935,Z1935⟩,⟨(R u113 Z2623 113),Z5982,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R Z6763 u82 82),(R u65 Z447 65)⟩,⟨(R u90 Z1324 90),(R Z4856 u120 120),(R Z7504 u88 88),(R u90 Z1324 90)⟩,⟨Z2113,(R Z5455 u102 102),Z2113,Z2113⟩,⟨(R u113 Z2953 113),Z6119,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z693,Z4176,(R (R Z6903 u82 82) u88 88),Z693⟩,⟨Z1490,(R (R Z4963 u76 76) u120 120),Z7690,Z1490⟩,⟨(R u44 Z2252 44),(R Z5684 u120 120),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3222,Z6254,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z6482,(R u65 Z70 65)⟩,⟨Z941,(R Z4542 u120 120),Z7115,Z941⟩,⟨(R Z1813 u100 100),Z5120,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2495,Z5831,Z2495,Z2495⟩⟩,⟨⟨(R u15 Z315 15),Z3733,Z6650,(R u15 Z315 15)⟩,⟨Z1130,(R Z4740 u76 76),(R Z7291 u82 82),Z1130⟩,⟨Z2015,Z5260,Z2015,Z2015⟩,⟨(R (R Z2696 u100 100) u120 120),Z6015,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z492,Z4036,(R Z6794 u88 88),Z492⟩,⟨Z1355,Z4883,(R Z7536 u88 88),Z1355⟩,⟨Z2141,(R Z5486 u124 124),Z2141,Z2141⟩,⟨(R u90 Z3009 90),Z6143,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z720,Z4224,(R Z6955 u88 88),Z720⟩,⟨(R u90 Z1527 90),(R Z5001 u76 76),Z7727,(R u90 Z1527 90)⟩,⟨Z2317,(R Z5719 u102 102),Z2317,Z2317⟩,⟨(R u127 Z3252 127),Z6292,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,Z6538,(R u65 Z130 65)⟩,⟨Z973,(R (R Z4612 u102 102) u120 120),Z7144,Z973⟩,⟨(R u36 Z1831 36),(R Z5159 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2527 113),Z5853,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z365,Z3765,Z6707,Z365⟩,⟨Z1188,(R Z4765 u120 120),Z7374,Z1188⟩,⟨(R u36 Z2037 36),Z5285,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6046 u88 88),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4078 u76 76),Z6826,(R u79 Z556 79)⟩,⟨Z1392,(R Z4908 u76 76),Z7589,Z1392⟩,⟨Z2168,Z5591,Z2168,Z2168⟩,⟨(R u44 Z3087 44),(R (R Z6178 u82 82) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z746 79),Z4352,Z6994,(R u79 Z746 79)⟩,⟨(R u86 Z1546 86),(R (R (R Z5027 u76 76) u102 102) u124 124),Z7779,(R u86 Z1546 86)⟩,⟨Z2349,(R Z5741 u124 124),Z2349,Z2349⟩,⟨(R u63 Z3269 63),Z6336,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3366,(R Z6387 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R Z4460 u120 120),(R Z7050 u82 82),(R u15 Z768 15)⟩,⟨(R Z1656 u88 88),(R Z5050 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2372,(R (R Z5800 u102 102) u124 124),Z2372,Z2372⟩⟩,⟨⟨Z218,Z3617,Z6574,Z218⟩,⟨Z1006,Z4678,(R (R Z7206 u82 82) u88 88),Z1006⟩,⟨Z1917,(R Z5188 u124 124),Z1917,Z1917⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5943,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z405 u88 88),Z3868,(R Z6748 u82 82),(R Z405 u88 88)⟩,⟨(R u90 Z1265 90),(R Z4811 u124 124),Z7462,(R u90 Z1265 90)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5311 u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2912,Z6092,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z660 79),Z4140,Z6866,(R u79 Z660 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z4933 u76 76),Z7649,(R (R Z1445 u76 76) u124 124)⟩,⟨(R Z2238 u108 108),(R Z5652 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3200,(R Z6222 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,Z6436,(R u1 Z38 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4508 u124 124),(R Z7092 u88 88),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5070 u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2401,(R (R Z5816 u102 102) u124 124),Z2401,Z2401⟩⟩,⟨⟨(R u86 Z276 86),Z3677,Z6608,(R u86 Z276 86)⟩,⟨(R u86 Z1052 86),(R Z4716 u124 124),(R Z7245 u82 82),(R u86 Z1052 86)⟩,⟨(R Z1945 u54 54),Z5240,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2634 113),Z5990,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z455,Z3982,Z6772,Z455⟩,⟨(R u90 Z1333 90),(R Z4869 u102 102),(R Z7511 u88 88),(R u90 Z1333 90)⟩,⟨Z2122,(R Z5461 u120 120),Z2122,Z2122⟩,⟨Z2961,Z6127,Z2961,Z2961⟩⟩,⟨⟨Z702,(R Z4184 u124 124),Z6922,Z702⟩,⟨Z1496,(R Z4980 u76 76),Z7696,Z1496⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5696 u124 124),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3234 63),Z6259,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,Z6496,(R u1 Z100 1)⟩,⟨Z951,Z4550,Z7120,Z951⟩,⟨(R u36 Z1819 36),Z5134,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2504,(R Z5836 u120 120),Z2504,Z2504⟩⟩,⟨⟨(R u79 Z328 79),Z3742,Z6660,(R u79 Z328 79)⟩,⟨Z1141,(R Z4745 u76 76),(R Z7308 u88 88),Z1141⟩,⟨Z2024,Z5264,Z2024,Z2024⟩,⟨Z2700,Z6020,Z2700,Z2700⟩⟩,⟨⟨(R u90 Z504 90),(R Z4044 u124 124),(R Z6799 u88 88),(R u90 Z504 90)⟩,⟨Z1364,(R Z4891 u120 120),(R Z7546 u88 88),Z1364⟩,⟨Z2146,Z5495,Z2146,Z2146⟩,⟨Z3018,Z6148,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z726 15),(R Z4242 u120 120),Z6970,(R u15 Z726 15)⟩,⟨(R u90 Z1533 90),(R Z5006 u76 76),Z7741,(R u90 Z1533 90)⟩,⟨Z2327,(R Z5724 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3256 127),Z6300,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3572,Z6543,(R u36 Z159 36)⟩,⟨Z977,Z4628,Z7169,Z977⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z5163 u102 102) u124 124),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2531 113),(R Z5858 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z376,Z3794,Z6720,Z376⟩,⟨Z1192,(R Z4775 u102 102),(R Z7402 u88 88),Z1192⟩,⟨(R u36 Z2041 36),Z5291,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 Z2814 63),Z6058,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4092 u76 76),Z6835,(R u44 Z580 44)⟩,⟨Z1400,(R Z4913 u76 76),Z7597,Z1400⟩,⟨Z2172,Z5604,Z2172,Z2172⟩,⟨(R u63 Z3128 63),(R Z6190 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4360 u120 120),Z7000,(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5032 u76 76),Z7827,(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2353,(R Z5748 u124 124),Z2353,Z2353⟩,⟨(R u63 Z3273 63),(R Z6354 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R Z6399 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4470,Z7070,(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5054 u76 76) u120 120) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2380,(R (R Z5804 u102 102) u120 120),Z2380,Z2380⟩⟩,⟨⟨(R u65 Z227 65),Z3632,Z6580,(R u65 Z227 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4686 u124 124),(R (R Z7211 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1922 u102 102),(R Z5192 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5959,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3877,(R Z6752 u82 82),(R u1 Z414 1)⟩,⟨Z1273,(R Z4835 u120 120),Z7470,Z1273⟩,⟨Z2096,Z5436,Z2096,Z2096⟩,⟨(R u49 Z2927 49),(R Z6103 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z677,(R Z4154 u102 102),(R Z6884 u82 82),Z677⟩,⟨Z1456,(R Z4953 u76 76),Z7663,Z1456⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5659,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u118 Z3208 118),Z6234,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,Z6454,(R u1 Z43 1)⟩,⟨Z917,(R Z4520 u102 102),Z7101,Z917⟩,⟨Z1765,Z5091,Z1765,Z1765⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5820 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3688,Z6619,(R u86 Z290 86)⟩,⟨Z1063,(R Z4726 u120 120),(R Z7254 u82 82),Z1063⟩,⟨Z1989,Z5247,Z1989,Z1989⟩,⟨Z2647,Z5996,Z2647,Z2647⟩⟩,⟨⟨Z472,Z4006,Z6781,Z472⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z4874 u102 102) u124 124),(R Z7522 u88 88),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2133,(R Z5474 u102 102),Z2133,Z2133⟩,⟨(R Z2988 u26 26),Z6132,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z710,Z4196,Z6938,Z710⟩,⟨Z1503,(R (R Z4988 u76 76) u120 120),Z7702,Z1503⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5702 u120 120),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3239 63),Z6266,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,Z6507,(R u65 Z115 65)⟩,⟨Z964,(R Z4593 u102 102),Z7125,Z964⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5141,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2511 49),Z5843,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3749,Z6670,(R u79 Z340 79)⟩,⟨Z1167,(R (R Z4749 u76 76) u124 124),Z7321,Z1167⟩,⟨Z2029,(R Z5277 u102 102),Z2029,Z2029⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6030,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4052 u76 76),Z6808,(R u15 Z517 15)⟩,⟨Z1370,(R Z4895 u120 120),(R Z7561 u88 88),Z1370⟩,⟨(R u44 Z2150 44),(R Z5503 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3056 127),Z6159,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4322,Z6978,(R u15 Z734 15)⟩,⟨(R u90 Z1538 90),(R (R Z5010 u76 76) u124 124),Z7750,(R u90 Z1538 90)⟩,⟨Z2338,(R Z5730 u124 124),Z2338,Z2338⟩,⟨(R u127 Z3260 127),Z6312,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z173,Z3582,Z6548,Z173⟩,⟨Z981,(R Z4638 u120 120),(R Z7177 u82 82),Z981⟩,⟨Z1871,(R Z5169 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2535 113),(R Z5863 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z380,Z3829,Z6728,Z380⟩,⟨Z1202,(R Z4781 u120 120),Z7422,Z1202⟩,⟨Z2045,(R Z5295 u120 120),Z2045,Z2045⟩,⟨(R u127 Z2847 127),Z6066,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z618,(R Z4104 u76 76),Z6840,Z618⟩,⟨Z1404,(R Z4917 u76 76),Z7617,Z1404⟩,⟨Z2182,(R Z5618 u102 102),Z2182,Z2182⟩,⟨(R u127 Z3153 127),(R Z6198 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4368,Z7012,(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5038 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2359,(R Z5752 u124 124),Z2359,Z2359⟩,⟨(R u127 Z3300 127),(R Z6363 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R Z6373 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R Z4434 u102 102),Z7026,(R u15 Z761 15)⟩,⟨Z1628,(R Z5043 u76 76),Z1628,Z1628⟩,⟨Z2364,(R (R Z5793 u102 102) u120 120),Z2364,Z2364⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3595,Z6559,(R (R Z191 u76 76) u100 100)⟩,⟨Z986,Z4652,(R Z7187 u82 82),Z986⟩,⟨Z1893,Z5177,Z1893,Z1893⟩,⟨Z2541,(R (R Z5869 u120 120) u124 124),Z2541,Z2541⟩⟩,⟨⟨Z394,Z3847,Z6738,Z394⟩,⟨Z1247,Z4802,Z7440,Z1247⟩,⟨Z2050,Z5303,Z2050,Z2050⟩,⟨Z2878,Z6075,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4114 u76 76) u124 124),Z6848,(R u79 Z646 79)⟩,⟨(R Z1416 u26 26),(R Z4925 u76 76),Z7635,(R Z1416 u26 26)⟩,⟨(R Z2188 u108 108),(R (R Z5623 u102 102) u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6206 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,Z6414,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4484,Z7081,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5061,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2390,(R (R Z5809 u102 102) u124 124),Z2390,Z2390⟩⟩,⟨⟨Z244,Z3661,Z6592,Z244⟩,⟨Z1037,(R Z4698 u120 120),(R Z7227 u82 82),Z1037⟩,⟨Z1929,Z5215,Z1929,Z1929⟩,⟨(R u49 Z2610 49),(R Z5974 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R Z6757 u82 82),(R u65 Z440 65)⟩,⟨(R u90 Z1318 90),Z4852,(R Z7498 u88 88),(R u90 Z1318 90)⟩,⟨Z2109,Z5447,Z2109,Z2109⟩,⟨(R u113 Z2946 113),(R Z6114 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z690,Z4168,Z6893,Z690⟩,⟨Z1470,(R Z4960 u76 76),Z7672,Z1470⟩,⟨(R u44 Z2249 44),(R Z5676 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u118 Z3218 118),Z6248,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z6466,(R u65 Z65 65)⟩,⟨Z938,Z4536,Z7110,Z938⟩,⟨Z1808,(R Z5100 u124 124),Z1808,Z1808⟩,⟨Z2454,Z5828,Z2454,Z2454⟩⟩,⟨⟨(R u15 Z308 15),Z3706,Z6639,(R u15 Z308 15)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z4736 u76 76),(R Z7274 u82 82),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2007,(R Z5256 u124 124),Z2007,Z2007⟩,⟨Z2669,Z6006,Z2669,Z2669⟩⟩,⟨⟨(R Z484 u26 26),Z4024,Z6787,(R Z484 u26 26)⟩,⟨Z1344,Z4879,(R Z7530 u88 88),Z1344⟩,⟨(R u44 Z2138 44),(R (R Z5479 u102 102) u124 124),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u90 Z2998 90),Z6139,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z717,Z4210,(R Z6951 u88 88),Z717⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z4995 u76 76),Z7711,(R (R Z1522 u22 22) u26 26)⟩,⟨Z2300,(R Z5707 u124 124),Z2300,Z2300⟩,⟨(R u127 Z3249 127),Z6282,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,Z6534,(R u65 Z127 65)⟩,⟨Z970,(R Z4606 u102 102),Z7134,Z970⟩,⟨(R u36 Z1828 36),Z5147,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2524 49),(R (R Z5850 u120 120) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z353,Z3762,Z6698,Z353⟩,⟨(R Z1180 u88 88),Z4757,Z7349,(R Z1180 u88 88)⟩,⟨Z2034,(R (R Z5282 u102 102) u120 120),Z2034,Z2034⟩,⟨(R u113 Z2739 113),Z6040,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4072 u76 76),Z6819,(R u79 Z550 79)⟩,⟨Z1388,(R Z4902 u120 120),Z7569,Z1388⟩,⟨Z2155,(R Z5508 u124 124),Z2155,Z2155⟩,⟨(R Z3068 u124 124),(R Z6172 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4340,Z6991,(R u79 Z743 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5024 u76 76) u102 102),Z7765,(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2345,Z5738,Z2345,Z2345⟩,⟨(R u63 Z3266 63),Z6320,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3343,(R Z6379 u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z4454,(R Z7042 u82 82),(R u15 Z765 15)⟩,⟨(R Z1653 u88 88),(R Z5047 u76 76),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2368,(R Z5797 u102 102),Z2368,Z2368⟩⟩,⟨⟨(R u1 Z200 1),Z3614,Z6568,(R u1 Z200 1)⟩,⟨Z990,(R Z4668 u124 124),(R (R Z7203 u82 82) u88 88),Z990⟩,⟨Z1911,(R Z5185 u124 124),Z1911,Z1911⟩,⟨(R u49 Z2549 49),Z5879,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3861,Z6744,(R Z402 u88 88)⟩,⟨(R Z1260 u26 26),Z4808,Z7450,(R Z1260 u26 26)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5308 u124 124),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R Z2883 u54 54),Z6087,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),Z4124,Z6860,(R u79 Z657 79)⟩,⟨(R u90 Z1422 90),(R Z4930 u76 76),Z7644,(R u90 Z1422 90)⟩,⟨Z2230,(R Z5648 u124 124),Z2230,Z2230⟩,⟨Z3196,(R Z6212 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z6423,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4500,(R Z7087 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1724 36),Z5066,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2398 u102 102),(R Z5813 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R Z270 u22 22),Z3670,Z6602,(R Z270 u22 22)⟩,⟨(R Z1048 u22 22),(R Z4710 u120 120),(R Z7235 u82 82),(R Z1048 u22 22)⟩,⟨Z1937,(R Z5220 u124 124),Z1937,Z1937⟩,⟨(R u113 Z2624 113),Z5983,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3974 u76 76),(R Z6765 u88 88),(R u65 Z449 65)⟩,⟨(R u90 Z1326 90),(R Z4857 u124 124),(R Z7505 u88 88),(R u90 Z1326 90)⟩,⟨Z2115,Z5457,Z2115,Z2115⟩,⟨(R u113 Z2955 113),Z6120,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z694,(R Z4178 u120 120),(R Z6905 u82 82),Z694⟩,⟨Z1491,(R (R Z4964 u76 76) u124 124),Z7691,Z1491⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5689,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u118 Z3223 118),Z6255,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3491,Z6483,(R Z87 u82 82)⟩,⟨Z948,(R Z4544 u120 120),Z7117,Z948⟩,⟨(R Z1814 u100 100),(R Z5125 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2501 u108 108),(R Z5832 u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u15 Z317 15),Z3735,Z6651,(R u15 Z317 15)⟩,⟨Z1132,(R (R Z4742 u76 76) u102 102),(R Z7293 u88 88),Z1132⟩,⟨Z2016,Z5261,Z2016,Z2016⟩,⟨(R (R Z2697 u100 100) u124 124),Z6016,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4038 u120 120),(R Z6795 u88 88),(R u90 Z495 90)⟩,⟨Z1356,Z4884,(R Z7539 u88 88),Z1356⟩,⟨Z2143,(R Z5491 u120 120),Z2143,Z2143⟩,⟨(R u90 Z3010 90),Z6144,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z721,Z4232,(R Z6956 u88 88),Z721⟩,⟨(R u86 Z1528 86),(R (R Z5003 u76 76) u102 102),Z7734,(R u86 Z1528 86)⟩,⟨Z2318,(R Z5721 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R Z6294 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z139,Z3557,Z6539,Z139⟩,⟨Z974,(R (R Z4616 u102 102) u124 124),Z7154,Z974⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5160 u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2528 113),(R Z5854 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z366,Z3771,Z6713,Z366⟩,⟨Z1189,Z4769,Z7380,Z1189⟩,⟨Z2038,Z5287,Z2038,Z2038⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6047 u88 88),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4080 u76 76),Z6829,(R u79 Z557 79)⟩,⟨Z1393,(R Z4909 u76 76),Z7590,Z1393⟩,⟨Z2169,(R Z5596 u124 124),Z2169,Z2169⟩,⟨(R u44 Z3091 44),(R (R Z6179 u82 82) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z747 79),Z4354,Z6995,(R u79 Z747 79)⟩,⟨Z1553,(R (R Z5028 u76 76) u102 102),Z7795,Z1553⟩,⟨Z2350,Z5742,Z2350,Z2350⟩,⟨(R u63 Z3270 63),Z6338,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R Z6390 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R Z4462 u124 124),(R Z7052 u82 82),(R u79 Z786 79)⟩,⟨(R Z1657 u88 88),(R (R Z5051 u76 76) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2375,(R Z5801 u102 102),Z2375,Z2375⟩⟩,⟨⟨(R u65 Z221 65),Z3618,Z6575,(R u65 Z221 65)⟩,⟨Z1016,Z4680,(R (R Z7207 u82 82) u88 88),Z1016⟩,⟨(R Z1918 u102 102),Z5189,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2569 113),Z5954,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z406,Z3873,(R Z6749 u82 82),Z406⟩,⟨(R u90 Z1267 90),Z4812,Z7464,(R u90 Z1267 90)⟩,⟨Z2083,(R Z5312 u124 124),Z2083,Z2083⟩,⟨(R u49 Z2914 49),Z6098,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z669,Z4142,Z6868,Z669⟩,⟨Z1447,(R (R Z4934 u76 76) u120 120),Z7653,Z1447⟩,⟨(R Z2240 u108 108),(R Z5654 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3201 u54 54),(R Z6223 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,Z6438,(R u1 Z40 1)⟩,⟨(R Z887 u22 22),Z4512,(R Z7094 u88 88),(R Z887 u22 22)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5071 u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5817,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3682,Z6615,(R u86 Z281 86)⟩,⟨(R u86 Z1053 86),Z4720,(R Z7248 u82 82),(R u86 Z1053 86)⟩,⟨(R Z1950 u54 54),(R Z5244 u120 120),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2635 113),Z5991,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z459,Z3992,Z6776,Z459⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4871 u102 102),(R Z7512 u88 88),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2125,(R Z5462 u124 124),Z2125,Z2125⟩,⟨Z2965,Z6128,Z2965,Z2965⟩⟩,⟨⟨Z704,Z4186,Z6929,Z704⟩,⟨Z1497,(R (R Z4982 u76 76) u102 102),Z7697,Z1497⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5697,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3235 63),Z6260,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,Z6500,(R u1 Z102 1)⟩,⟨Z952,Z4551,Z7121,Z952⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5135 u120 120),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2505 u108 108),Z5839,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u79 Z331 79),Z3745,Z6662,(R u79 Z331 79)⟩,⟨Z1142,(R Z4746 u76 76),(R Z7309 u88 88),Z1142⟩,⟨Z2025,(R Z5265 u120 120),Z2025,Z2025⟩,⟨(R u49 Z2713 49),Z6025,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u90 Z505 90),Z4046,(R Z6802 u88 88),(R u90 Z505 90)⟩,⟨Z1366,(R Z4892 u124 124),(R Z7548 u88 88),Z1366⟩,⟨(R u44 Z2147 44),(R Z5496 u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3024 63),Z6155,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4244 u120 120),Z6972,(R u15 Z728 15)⟩,⟨(R u86 Z1534 86),(R Z5007 u76 76),Z7744,(R u86 Z1534 86)⟩,⟨Z2328,Z5726,Z2328,Z2328⟩,⟨(R u127 Z3257 127),Z6302,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3575,Z6544,(R u36 Z160 36)⟩,⟨Z978,Z4630,Z7171,Z978⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5164 u102 102),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2532 113),Z5859,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z377,Z3823,Z6722,Z377⟩,⟨Z1199,Z4777,(R Z7404 u88 88),Z1199⟩,⟨(R u36 Z2042 36),Z5292,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z2815 63),Z6059,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4096 u76 76),Z6836,(R u44 Z581 44)⟩,⟨Z1401,(R Z4914 u76 76),Z7599,Z1401⟩,⟨Z2179,(R Z5605 u120 120),Z2179,Z2179⟩,⟨(R u63 Z3140 63),(R Z6191 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4362 u124 124),Z7002,(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5033 u76 76) u120 120),Z7831,(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2356,Z5749,Z2356,Z2356⟩,⟨(R u63 Z3274 63),(R Z6358 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,Z6406,(R u65 Z26 65)⟩,⟨(R u79 Z793 79),Z4472,Z7071,(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5055 u76 76) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2381,(R (R Z5805 u102 102) u124 124),Z2381,Z2381⟩⟩,⟨⟨(R u65 Z232 65),Z3637,Z6587,(R u65 Z232 65)⟩,⟨(R Z1020 u82 82),(R Z4688 u124 124),(R (R Z7212 u82 82) u88 88),(R Z1020 u82 82)⟩,⟨Z1923,Z5210,Z1923,Z1923⟩,⟨(R u113 Z2575 113),Z5960,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R Z6753 u82 82),(R u1 Z415 1)⟩,⟨Z1274,(R Z4836 u124 124),(R Z7490 u88 88),Z1274⟩,⟨Z2104,(R Z5440 u120 120),Z2104,Z2104⟩,⟨(R u49 Z2929 49),(R Z6104 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z682,(R Z4156 u102 102),(R Z6887 u88 88),Z682⟩,⟨Z1464,(R Z4954 u76 76),Z7664,Z1464⟩,⟨(R u44 Z2245 44),(R Z5660 u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u118 Z3211 118),(R Z6238 u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,Z6455,(R u1 Z44 1)⟩,⟨Z922,Z4524,Z7106,Z922⟩,⟨(R u36 Z1770 36),(R Z5093 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5824,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3697,Z6620,(R Z295 u102 102)⟩,⟨Z1075,(R Z4728 u120 120),(R Z7256 u82 82),Z1075⟩,⟨Z2001,(R Z5249 u102 102),Z2001,Z2001⟩,⟨(R u36 Z2664 36),Z5999,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z480 u26 26),Z4008,Z6783,(R Z480 u26 26)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4875 u102 102),(R Z7523 u88 88),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2134,(R Z5475 u102 102),Z2134,Z2134⟩,⟨(R Z2989 u26 26),Z6134,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z712,Z4202,Z6943,Z712⟩,⟨Z1504,(R (R Z4989 u76 76) u124 124),Z7705,Z1504⟩,⟨(R u44 Z2261 44),(R Z5703 u124 124),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3242 63),Z6270,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,Z6519,(R u65 Z116 65)⟩,⟨Z965,(R Z4594 u102 102),Z7128,Z965⟩,⟨(R u36 Z1824 36),Z5142,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2512 49),(R Z5844 u120 120),(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,Z6671,(R u79 Z341 79)⟩,⟨Z1168,(R Z4750 u76 76),Z7331,Z1168⟩,⟨Z2030,(R Z5278 u102 102),Z2030,Z2030⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6031,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4056 u76 76),Z6809,(R u15 Z518 15)⟩,⟨Z1375,(R Z4896 u124 124),(R Z7563 u88 88),Z1375⟩,⟨(R u44 Z2151 44),(R Z5504 u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3057 127),Z6160,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4326,Z6983,(R u15 Z735 15)⟩,⟨(R u90 Z1539 90),(R Z5011 u76 76),Z7751,(R u90 Z1539 90)⟩,⟨Z2339,Z5734,Z2339,Z2339⟩,⟨(R u127 Z3261 127),Z6316,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z179,Z3585,Z6554,Z179⟩,⟨Z982,(R Z4640 u120 120),(R Z7178 u82 82),Z982⟩,⟨Z1873,Z5173,Z1873,Z1873⟩,⟨(R u113 Z2536 113),(R Z5864 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z383,Z3830,(R Z6731 u82 82),Z383⟩,⟨(R Z1203 u22 22),(R Z4782 u124 124),Z7426,(R Z1203 u22 22)⟩,⟨Z2046,(R Z5296 u124 124),Z2046,Z2046⟩,⟨(R u127 Z2849 127),Z6067,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4106 u76 76),Z6841,(R u15 Z621 15)⟩,⟨Z1411,(R (R Z4919 u76 76) u124 124),Z7622,Z1411⟩,⟨(R Z2183 u108 108),(R Z5619 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6199 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4422,Z7013,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5039 u76 76) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2360,(R Z5789 u102 102),Z2360,Z2360⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6367 u88 88),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R Z6374 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R Z4436 u102 102),(R Z7037 u82 82),(R u15 Z762 15)⟩,⟨Z1629,(R (R Z5044 u76 76) u120 120),Z1629,Z1629⟩,⟨Z2365,(R (R Z5794 u102 102) u124 124),Z2365,Z2365⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3596,Z6560,(R (R Z192 u76 76) u100 100)⟩,⟨Z987,Z4658,(R (R Z7188 u82 82) u88 88),Z987⟩,⟨Z1894,Z5178,Z1894,Z1894⟩,⟨(R u49 Z2543 49),(R Z5870 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z397,Z3848,Z6739,Z397⟩,⟨Z1248,(R Z4804 u102 102),Z7443,Z1248⟩,⟨Z2065,(R Z5305 u124 124),Z2065,Z2065⟩,⟨(R Z2880 u54 54),Z6078,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4116 u76 76) u124 124),Z6849,(R u79 Z647 79)⟩,⟨(R Z1418 u26 26),(R Z4926 u76 76),Z7637,(R Z1418 u26 26)⟩,⟨Z2189,(R Z5624 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R Z6207 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z6416,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4488,(R Z7083 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5062,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2393,(R Z5810 u102 102),Z2393,Z2393⟩⟩,⟨⟨Z247,Z3665,Z6598,Z247⟩,⟨(R Z1044 u22 22),(R Z4700 u120 120),(R Z7228 u82 82),(R Z1044 u22 22)⟩,⟨Z1931,Z5217,Z1931,Z1931⟩,⟨(R u113 Z2621 113),(R Z5975 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R Z6760 u82 82),(R u65 Z441 65)⟩,⟨(R u90 Z1320 90),Z4853,(R Z7500 u88 88),(R u90 Z1320 90)⟩,⟨Z2110,(R Z5451 u120 120),Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R Z6115 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z691,Z4172,Z6894,Z691⟩,⟨Z1471,(R Z4961 u76 76),Z7688,Z1471⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z5677 u102 102) u120 120),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u118 Z3220 118),Z6250,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z6467,(R u65 Z66 65)⟩,⟨Z939,Z4538,Z7111,Z939⟩,⟨Z1809,Z5116,Z1809,Z1809⟩,⟨Z2478,(R Z5829 u120 120),Z2478,Z2478⟩⟩,⟨⟨(R u15 Z309 15),Z3729,Z6642,(R u15 Z309 15)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4738 u76 76),(R Z7275 u82 82),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2009,Z5257,Z2009,Z2009⟩,⟨(R (R (R Z2694 u100 100) u120 120) u124 124),Z6007,(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R (R Z2694 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z485 u26 26),Z4030,Z6790,(R Z485 u26 26)⟩,⟨Z1345,(R Z4881 u124 124),(R Z7532 u88 88),Z1345⟩,⟨(R u44 Z2139 44),(R Z5480 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u90 Z3001 90),Z6140,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z718,Z4212,(R Z6952 u88 88),Z718⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z4997 u76 76),Z7714,(R (R Z1525 u22 22) u26 26)⟩,⟨Z2303,(R Z5717 u102 102),Z2303,Z2303⟩,⟨(R u127 Z3250 127),Z6290,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3551,Z6535,(R u65 Z128 65)⟩,⟨Z971,(R Z4608 u102 102),Z7136,Z971⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5157 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2525 113),(R Z5851 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z354,Z3763,Z6699,Z354⟩,⟨Z1181,(R Z4759 u102 102),Z7350,Z1181⟩,⟨(R u36 Z2035 36),(R (R Z5283 u102 102) u124 124),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2743 113),Z6042,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4074 u76 76),Z6820,(R u79 Z551 79)⟩,⟨Z1389,(R Z4904 u76 76),Z7581,Z1389⟩,⟨Z2156,Z5587,Z2156,Z2156⟩,⟨(R u44 Z3085 44),(R Z6174 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z744 79),Z4342,Z6992,(R u79 Z744 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5025 u76 76) u102 102),Z7767,(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2347,Z5739,Z2347,Z2347⟩,⟨(R u63 Z3267 63),Z6323,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R Z6380 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z4456,(R Z7043 u82 82),(R u15 Z766 15)⟩,⟨(R Z1654 u88 88),(R (R Z5048 u76 76) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2370,(R Z5798 u102 102),Z2370,Z2370⟩⟩,⟨⟨(R u1 Z201 1),Z3615,Z6571,(R u1 Z201 1)⟩,⟨Z1004,Z4672,(R (R Z7204 u82 82) u88 88),Z1004⟩,⟨Z1912,Z5186,Z1912,Z1912⟩,⟨(R u49 Z2550 49),Z5891,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3864,Z6745,(R Z403 u88 88)⟩,⟨(R u90 Z1262 90),Z4809,Z7453,(R u90 Z1262 90)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5309,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2884,Z6090,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z658 79),Z4130,Z6862,(R u79 Z658 79)⟩,⟨Z1425,(R Z4931 u76 76),Z7645,Z1425⟩,⟨(R Z2236 u108 108),Z5649,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3198 u54 54),(R Z6218 u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,Z6426,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4502 u120 120),(R Z7088 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1737,Z5068,Z1737,Z1737⟩,⟨(R Z2399 u102 102),(R (R (R Z5814 u102 102) u120 120) u124 124),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R Z272 u22 22),Z3674,Z6603,(R Z272 u22 22)⟩,⟨Z1049,(R Z4712 u120 120),(R Z7237 u82 82),Z1049⟩,⟨Z1939,Z5221,Z1939,Z1939⟩,⟨(R u113 Z2632 113),Z5986,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3976 u76 76),Z6767,(R u65 Z450 65)⟩,⟨(R u90 Z1327 90),Z4858,(R Z7508 u88 88),(R u90 Z1327 90)⟩,⟨Z2116,Z5458,Z2116,Z2116⟩,⟨(R u113 Z2956 113),Z6122,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z695,(R Z4180 u120 120),(R Z6909 u82 82),Z695⟩,⟨Z1494,(R Z4965 u76 76),Z7693,Z1494⟩,⟨(R u44 Z2254 44),(R Z5691 u124 124),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3226,Z6256,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z6494,Z88⟩,⟨Z949,(R Z4546 u124 124),Z7118,Z949⟩,⟨(R Z1815 u100 100),Z5127,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2502 u108 108),(R Z5833 u124 124),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u15 Z318 15),Z3738,Z6658,(R u15 Z318 15)⟩,⟨Z1133,(R Z4743 u76 76),Z7299,Z1133⟩,⟨Z2019,Z5262,Z2019,Z2019⟩,⟨(R (R (R Z2698 u100 100) u120 120) u124 124),Z6018,(R (R (R Z2698 u100 100) u120 120) u124 124),(R (R (R Z2698 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4040 u120 120),(R Z6796 u88 88),(R u90 Z502 90)⟩,⟨Z1362,(R Z4886 u120 120),(R Z7542 u88 88),Z1362⟩,⟨Z2144,(R Z5492 u124 124),Z2144,Z2144⟩,⟨(R u90 Z3011 90),Z6146,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z722,Z4238,Z6961,Z722⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5004 u76 76),Z7738,(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2319,(R (R Z5722 u102 102) u120 120),Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R Z6295 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z141,Z3560,Z6540,Z141⟩,⟨Z975,(R Z4618 u102 102),Z7159,Z975⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5161 u102 102),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2529 113),(R Z5855 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z369,Z3773,(R Z6714 u82 82),Z369⟩,⟨Z1190,Z4772,Z7396,Z1190⟩,⟨Z2039,(R Z5289 u120 120),Z2039,Z2039⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6050,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4086 u76 76) u102 102),Z6830,(R Z562 u76 76)⟩,⟨Z1394,(R Z4910 u76 76),Z7591,Z1394⟩,⟨Z2170,(R Z5599 u102 102),Z2170,Z2170⟩,⟨Z3093,(R Z6182 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z748 79),Z4356,Z6997,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5030 u76 76),Z7799,(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2351,(R Z5745 u124 124),Z2351,Z2351⟩,⟨(R u63 Z3271 63),Z6347,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R Z6391 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z4464 u124 124),Z7065,(R u79 Z787 79)⟩,⟨Z1659,(R (R Z5052 u76 76) u124 124),Z1659,Z1659⟩,⟨Z2377,(R Z5802 u102 102),Z2377,Z2377⟩⟩,⟨⟨(R u65 Z225 65),Z3619,Z6576,(R u65 Z225 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4682 u120 120),(R (R Z7208 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1919 u102 102),(R (R Z5190 u120 120) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2570 113),Z5955,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R (R Z6750 u82 82) u88 88),(R u1 Z408 1)⟩,⟨(R u90 Z1268 90),Z4827,Z7465,(R u90 Z1268 90)⟩,⟨Z2084,Z5431,Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z6099,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z671,Z4146,Z6880,Z671⟩,⟨Z1452,(R (R Z4935 u76 76) u124 124),Z7657,Z1452⟩,⟨Z2241,Z5656,Z2241,Z2241⟩,⟨(R Z3202 u54 54),(R Z6230 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,Z6446,(R u1 Z41 1)⟩,⟨(R Z888 u26 26),(R Z4518 u102 102),Z7097,(R Z888 u26 26)⟩,⟨(R Z1762 u100 100),Z5072,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5818,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3684,Z6616,(R u86 Z285 86)⟩,⟨(R u86 Z1057 86),(R (R Z4722 u120 120) u124 124),(R Z7249 u82 82),(R u86 Z1057 86)⟩,⟨Z1977,(R Z5245 u124 124),Z1977,Z1977⟩,⟨(R u113 Z2636 113),Z5994,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z460,Z3998,Z6778,Z460⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z4872 u102 102),(R Z7515 u88 88),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2130,Z5463,Z2130,Z2130⟩,⟨Z2977,Z6130,Z2977,Z2977⟩⟩,⟨⟨Z706,Z4188,Z6936,Z706⟩,⟨Z1499,(R Z4984 u76 76),Z7698,Z1499⟩,⟨(R u44 Z2258 44),(R Z5699 u120 120),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3237 63),Z6262,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,Z6503,(R u1 Z104 1)⟩,⟨Z960,Z4552,Z7122,Z960⟩,⟨(R u36 Z1821 36),(R Z5136 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2509 49),(R Z5840 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3746,Z6663,(R u79 Z334 79)⟩,⟨Z1153,(R Z4747 u76 76),(R Z7313 u88 88),Z1153⟩,⟨Z2027,(R Z5266 u124 124),Z2027,Z2027⟩,⟨(R u49 Z2718 49),Z6026,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4050 u76 76),(R Z6803 u88 88),(R Z507 u76 76)⟩,⟨Z1367,Z4893,(R Z7549 u88 88),Z1367⟩,⟨(R u44 Z2148 44),(R Z5497 u124 124),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3025 63),Z6156,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4246 u124 124),Z6974,(R u15 Z730 15)⟩,⟨(R u86 Z1535 86),(R Z5008 u76 76),Z7745,(R u86 Z1535 86)⟩,⟨Z2329,Z5727,Z2329,Z2329⟩,⟨(R u127 Z3258 127),Z6310,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3578,Z6546,(R u36 Z161 36)⟩,⟨Z979,Z4634,(R (R Z7174 u82 82) u88 88),Z979⟩,⟨(R u36 Z1837 36),Z5167,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2533 113),(R (R Z5860 u120 120) u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z378,Z3826,Z6723,Z378⟩,⟨Z1200,Z4778,(R Z7408 u88 88),Z1200⟩,⟨(R u36 Z2043 36),Z5293,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z2826 63),Z6062,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4098 u76 76),Z6838,(R u44 Z585 44)⟩,⟨Z1402,(R Z4915 u76 76),Z7604,Z1402⟩,⟨Z2180,(R Z5606 u124 124),Z2180,Z2180⟩,⟨(R u127 Z3151 127),(R Z6194 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4364 u124 124),Z7006,(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5034 u76 76) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2357,(R (R Z5750 u120 120) u124 124),Z2357,Z2357⟩,⟨(R u127 Z3293 127),(R Z6359 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,Z6410,(R u65 Z27 65)⟩,⟨(R u79 Z794 79),(R Z4478 u102 102),Z7073,(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5056 u76 76) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2384,(R Z5806 u102 102),Z2384,Z2384⟩⟩,⟨⟨(R u65 Z237 65),Z3639,Z6588,(R u65 Z237 65)⟩,⟨(R Z1021 u88 88),Z4692,(R Z7217 u82 82),(R Z1021 u88 88)⟩,⟨Z1925,Z5211,Z1925,Z1925⟩,⟨Z2594,(R Z5962 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R Z6754 u82 82),(R u1 Z426 1)⟩,⟨Z1287,Z4838,(R Z7491 u88 88),Z1287⟩,⟨Z2105,(R Z5441 u124 124),Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z6106,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z683,Z4158,Z6889,Z683⟩,⟨Z1465,(R Z4955 u76 76),Z7666,Z1465⟩,⟨(R u44 Z2246 44),(R Z5661 u124 124),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u118 Z3212 118),Z6242,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z6459,(R u1 Z45 1)⟩,⟨Z934,Z4527,Z7107,Z934⟩,⟨Z1783,Z5095,Z1783,Z1783⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5825 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z300,Z3701,Z6627,Z300⟩,⟨(R u86 Z1110 86),(R Z4732 u124 124),(R Z7258 u82 82),(R u86 Z1110 86)⟩,⟨Z2002,Z5250,Z2002,Z2002⟩,⟨Z2665,Z6000,Z2665,Z2665⟩⟩,⟨⟨Z481,(R Z4014 u102 102),Z6784,Z481⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4876,(R Z7524 u88 88),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2135,(R Z5476 u102 102),Z2135,Z2135⟩,⟨(R Z2990 u26 26),Z6135,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z714,Z4204,(R Z6947 u88 88),Z714⟩,⟨Z1510,(R Z4990 u76 76),Z7706,Z1510⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5704,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3244 63),Z6272,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,Z6522,(R u65 Z117 65)⟩,⟨Z966,(R Z4596 u102 102),Z7130,Z966⟩,⟨(R u36 Z1825 36),Z5144,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2514 49),(R Z5847 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3758,Z6672,(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),Z4751,Z7336,(R Z1176 u88 88)⟩,⟨(R u36 Z2031 36),(R Z5279 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6034 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4062 u76 76),Z6815,(R u15 Z519 15)⟩,⟨Z1376,(R Z4898 u120 120),(R Z7565 u88 88),Z1376⟩,⟨(R u44 Z2152 44),Z5505,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3061 127),Z6166,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4328,Z6985,(R u15 Z739 15)⟩,⟨(R u86 Z1540 86),(R (R Z5021 u76 76) u102 102),Z7753,(R u86 Z1540 86)⟩,⟨Z2342,(R Z5735 u120 120),Z2342,Z2342⟩,⟨(R u127 Z3263 127),Z6317,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3589,Z6555,(R Z188 u76 76)⟩,⟨Z983,(R Z4644 u124 124),(R Z7180 u82 82),Z983⟩,⟨Z1880,Z5174,Z1880,Z1880⟩,⟨(R u113 Z2537 113),Z5865,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z386,Z3831,(R Z6734 u88 88),Z386⟩,⟨(R Z1205 u22 22),Z4783,Z7427,(R Z1205 u22 22)⟩,⟨(R u36 Z2047 36),Z5297,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2850 127),Z6068,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4108 u76 76),Z6844,(R u15 Z622 15)⟩,⟨Z1412,(R Z4920 u76 76),Z7629,Z1412⟩,⟨(R Z2184 u108 108),(R Z5620 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6200 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4424,Z7015,(R u79 Z757 79)⟩,⟨Z1606,(R (R Z5040 u76 76) u124 124),Z1606,Z1606⟩,⟨Z2361,(R Z5790 u102 102),Z2361,Z2361⟩,⟨Z3317,(R Z6368 u88 88),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3326,(R Z6375 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4438,(R Z7040 u82 82),(R u15 Z763 15)⟩,⟨Z1630,(R (R Z5045 u76 76) u124 124),Z1630,Z1630⟩,⟨Z2366,(R Z5795 u102 102),Z2366,Z2366⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3602,Z6566,(R (R Z193 u76 76) u100 100)⟩,⟨Z988,Z4660,(R Z7194 u82 82),Z988⟩,⟨Z1896,Z5179,Z1896,Z1896⟩,⟨(R u49 Z2544 49),(R Z5871 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3849,Z6740,(R Z400 u88 88)⟩,⟨(R Z1256 u26 26),Z4806,Z7444,(R Z1256 u26 26)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z5306,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R Z2881 u54 54),Z6079,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4120 u76 76),Z6853,(R u79 Z648 79)⟩,⟨(R Z1420 u26 26),(R (R Z4928 u76 76) u102 102),Z7639,(R Z1420 u26 26)⟩,⟨(R u44 Z2191 44),(R Z5636 u124 124),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3175,(R Z6210 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z6420,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4496,(R Z7084 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z5064 u102 102),Z1712,Z1712⟩,⟨(R Z2395 u102 102),(R (R Z5811 u102 102) u120 120),(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z262,Z3666,Z6599,Z262⟩,⟨(R Z1045 u22 22),(R Z4704 u124 124),(R Z7229 u82 82),(R Z1045 u22 22)⟩,⟨Z1933,Z5218,Z1933,Z1933⟩,⟨(R u113 Z2622 113),Z5978,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R Z6761 u82 82),(R u65 Z446 65)⟩,⟨(R u90 Z1321 90),Z4855,(R Z7502 u88 88),(R u90 Z1321 90)⟩,⟨Z2112,(R Z5452 u124 124),Z2112,Z2112⟩,⟨(R u113 Z2952 113),Z6118,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z692,Z4174,(R Z6901 u82 82),Z692⟩,⟨Z1478,(R Z4962 u76 76),Z7689,Z1478⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z5678 u102 102) u124 124),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u118 Z3221 118),Z6252,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,Z6478,(R u65 Z68 65)⟩,⟨Z940,Z4540,Z7114,Z940⟩,⟨(R Z1812 u100 100),(R Z5118 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2494,(R Z5830 u124 124),Z2494,Z2494⟩⟩,⟨⟨(R u15 Z314 15),Z3730,Z6643,(R u15 Z314 15)⟩,⟨Z1129,(R Z4739 u76 76),(R Z7287 u82 82),Z1129⟩,⟨Z2010,(R Z5259 u102 102),Z2010,Z2010⟩,⟨(R (R Z2695 u120 120) u124 124),Z6014,(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z491 90),Z4034,Z6792,(R u90 Z491 90)⟩,⟨Z1350,Z4882,(R Z7535 u88 88),Z1350⟩,⟨(R u44 Z2140 44),(R Z5485 u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3008,Z6142,Z3008,Z3008⟩⟩,⟨⟨Z719,(R Z4220 u102 102),(R Z6953 u88 88),Z719⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5000 u76 76) u124 124),Z7715,(R (R Z1526 u22 22) u26 26)⟩,⟨Z2304,(R Z5718 u102 102),Z2304,Z2304⟩,⟨(R u127 Z3251 127),Z6291,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,Z6536,(R u65 Z129 65)⟩,⟨Z972,(R (R Z4610 u102 102) u120 120),Z7142,Z972⟩,⟨(R u36 Z1830 36),(R Z5158 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2526 113),(R Z5852 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z356,Z3764,Z6706,Z356⟩,⟨Z1187,Z4764,Z7359,Z1187⟩,⟨(R u36 Z2036 36),(R Z5284 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2745 113),Z6043,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4076 u76 76),Z6822,(R u79 Z555 79)⟩,⟨Z1390,(R Z4906 u76 76),Z7588,Z1390⟩,⟨Z2167,(R Z5589 u102 102),Z2167,Z2167⟩,⟨Z3086,(R Z6175 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z745 79),Z4350,Z6993,(R u79 Z745 79)⟩,⟨(R u90 Z1545 90),(R (R (R Z5026 u76 76) u102 102) u120 120),Z7778,(R u90 Z1545 90)⟩,⟨Z2348,(R Z5740 u120 120),Z2348,Z2348⟩,⟨(R u63 Z3268 63),Z6328,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z6386 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4458 u120 120),(R Z7046 u82 82),(R u15 Z767 15)⟩,⟨Z1655,(R (R Z5049 u76 76) u124 124),Z1655,Z1655⟩,⟨Z2371,(R (R Z5799 u102 102) u120 120),Z2371,Z2371⟩⟩,⟨⟨(R u1 Z213 1),Z3616,Z6572,(R u1 Z213 1)⟩,⟨Z1005,Z4676,(R (R Z7205 u82 82) u88 88),Z1005⟩,⟨Z1913,(R Z5187 u120 120),Z1913,Z1913⟩,⟨(R u49 Z2551 49),Z5895,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3866,Z6747,(R Z404 u88 88)⟩,⟨(R u90 Z1264 90),(R Z4810 u120 120),Z7458,(R u90 Z1264 90)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5310 u120 120) u124 124),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2885 u54 54),Z6091,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),Z4138,Z6865,(R u79 Z659 79)⟩,⟨(R u90 Z1431 90),(R Z4932 u76 76),Z7648,(R u90 Z1431 90)⟩,⟨(R Z2237 u108 108),(R (R Z5650 u120 120) u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3199 u54 54),(R Z6219 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,Z6434,(R u1 Z37 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4504 u120 120),(R Z7091 u88 88),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5069,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2400 u102 102),(R (R Z5815 u102 102) u120 120),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z275,Z3675,Z6607,Z275⟩,⟨(R u86 Z1051 86),(R Z4714 u124 124),(R Z7241 u82 82),(R u86 Z1051 86)⟩,⟨Z1942,Z5236,Z1942,Z1942⟩,⟨(R u113 Z2633 113),Z5987,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3978,Z6768,(R u65 Z452 65)⟩,⟨(R u90 Z1330 90),(R Z4868 u102 102),(R Z7509 u88 88),(R u90 Z1330 90)⟩,⟨Z2121,Z5460,Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6126,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z697,(R Z4182 u124 124),(R Z6914 u82 82),Z697⟩,⟨Z1495,(R Z4979 u76 76),Z7694,Z1495⟩,⟨(R u44 Z2255 44),Z5692,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3232 63),Z6258,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z6495,(R u1 Z91 1)⟩,⟨Z950,(R Z4548 u124 124),Z7119,Z950⟩,⟨Z1817,Z5131,Z1817,Z1817⟩,⟨(R Z2503 u108 108),(R (R Z5835 u120 120) u124 124),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,Z6659,(R u15 Z320 15)⟩,⟨Z1136,(R Z4744 u76 76),(R Z7307 u88 88),Z1136⟩,⟨Z2022,Z5263,Z2022,Z2022⟩,⟨(R (R (R Z2699 u100 100) u120 120) u124 124),Z6019,(R (R (R Z2699 u100 100) u120 120) u124 124),(R (R (R Z2699 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z503,(R Z4042 u124 124),(R Z6797 u88 88),Z503⟩,⟨Z1363,Z4890,(R Z7543 u88 88),Z1363⟩,⟨Z2145,Z5493,Z2145,Z2145⟩,⟨(R Z3012 u124 124),Z6147,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z723,Z4240,Z6962,Z723⟩,⟨(R u90 Z1532 90),(R Z5005 u76 76),Z7740,(R u90 Z1532 90)⟩,⟨Z2326,(R (R Z5723 u102 102) u124 124),Z2326,Z2326⟩,⟨(R u127 Z3255 127),Z6298,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z158,Z3561,Z6542,Z158⟩,⟨Z976,(R Z4620 u102 102),Z7162,Z976⟩,⟨(R u36 Z1834 36),(R (R Z5162 u102 102) u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2530 113),(R Z5857 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z375,Z3774,Z6716,Z375⟩,⟨Z1191,Z4773,(R Z7400 u88 88),Z1191⟩,⟨Z2040,(R Z5290 u124 124),Z2040,Z2040⟩,⟨Z2806,Z6054,Z2806,Z2806⟩⟩,⟨⟨Z579,(R (R Z4088 u76 76) u102 102),Z6832,Z579⟩,⟨Z1399,(R (R Z4912 u76 76) u102 102),Z7596,Z1399⟩,⟨Z2171,Z5601,Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R Z6186 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4358 u120 120),Z6998,(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5031 u76 76),Z7800,(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2352,(R Z5747 u120 120),Z2352,Z2352⟩,⟨(R u63 Z3272 63),(R Z6350 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R Z6398 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z4468,Z7067,(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5053 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2378,(R Z5803 u102 102),Z2378,Z2378⟩⟩,⟨⟨(R u65 Z226 65),Z3620,Z6578,(R u65 Z226 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4684 u120 120),(R (R Z7209 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1920 u102 102),(R Z5191 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5958,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3875,(R Z6751 u82 82),(R u1 Z411 1)⟩,⟨(R u90 Z1271 90),Z4831,Z7467,(R u90 Z1271 90)⟩,⟨Z2095,Z5432,Z2095,Z2095⟩,⟨(R u49 Z2921 49),(R Z6102 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z676,Z4148,Z6882,Z676⟩,⟨Z1454,(R Z4936 u76 76),Z7660,Z1454⟩,⟨(R u44 Z2243 44),Z5657,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3203 u54 54),(R Z6231 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,Z6450,(R u1 Z42 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4519 u102 102),Z7098,(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1763 u102 102),Z5090,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5819,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3686,Z6618,(R u86 Z287 86)⟩,⟨(R u86 Z1058 86),(R (R Z4724 u120 120) u124 124),(R Z7250 u82 82),(R u86 Z1058 86)⟩,⟨Z1978,Z5246,Z1978,Z1978⟩,⟨Z2645,Z5995,Z2645,Z2645⟩⟩,⟨⟨Z470,Z4002,(R Z6779 u88 88),Z470⟩,⟨(R u90 Z1337 90),(R (R Z4873 u102 102) u120 120),(R Z7518 u88 88),(R u90 Z1337 90)⟩,⟨Z2131,(R Z5473 u102 102),Z2131,Z2131⟩,⟨(R Z2987 u26 26),Z6131,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z708,Z4194,Z6937,Z708⟩,⟨Z1500,(R Z4987 u76 76),Z7701,Z1500⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z5700 u124 124),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u63 Z3238 63),Z6264,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z113,Z3517,Z6506,Z113⟩,⟨Z961,(R Z4592 u102 102),Z7124,Z961⟩,⟨(R u36 Z1822 36),(R Z5139 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2510 49),(R Z5841 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3747,Z6664,(R u79 Z335 79)⟩,⟨Z1154,(R (R Z4748 u76 76) u120 120),(R Z7317 u88 88),Z1154⟩,⟨Z2028,Z5267,Z2028,Z2028⟩,⟨(R u49 Z2719 49),Z6027,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z512,(R Z4051 u76 76),(R Z6805 u88 88),Z512⟩,⟨Z1369,Z4894,(R Z7551 u88 88),Z1369⟩,⟨(R u44 Z2149 44),(R Z5501 u124 124),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3037 63),Z6158,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4248 u124 124),Z6975,(R u15 Z732 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5009 u76 76) u120 120),Z7748,(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2330,(R Z5729 u120 120),Z2330,Z2330⟩,⟨(R u127 Z3259 127),Z6311,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z162,Z3579,Z6547,Z162⟩,⟨Z980,Z4636,(R Z7176 u82 82),Z980⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5168,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2534 113),(R Z5861 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z379,Z3827,Z6727,Z379⟩,⟨Z1201,Z4780,Z7412,Z1201⟩,⟨Z2044,Z5294,Z2044,Z2044⟩,⟨(R u127 Z2846 127),Z6063,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z586,(R Z4100 u76 76),Z6839,Z586⟩,⟨Z1403,(R Z4916 u76 76),Z7611,Z1403⟩,⟨Z2181,Z5607,Z2181,Z2181⟩,⟨(R u127 Z3152 127),(R Z6195 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4366,Z7009,(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5036 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2358,(R Z5751 u120 120),Z2358,Z2358⟩,⟨(R u127 Z3294 127),(R Z6362 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,Z6411,(R u65 Z28 65)⟩,⟨(R Z810 u76 76),(R Z4480 u102 102),Z7074,(R Z810 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5058,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2386,(R Z5807 u102 102),Z2386,Z2386⟩⟩,⟨⟨(R u65 Z238 65),Z3641,Z6590,(R u65 Z238 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4694,(R Z7218 u82 82),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1926,(R Z5213 u102 102),Z1926,Z1926⟩,⟨(R u49 Z2597 49),Z5966,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R Z6755 u82 82),(R u65 Z434 65)⟩,⟨(R u90 Z1315 90),(R Z4846 u120 120),(R Z7494 u88 88),(R u90 Z1315 90)⟩,⟨Z2107,Z5443,Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z6108,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z688,Z4160,Z6890,Z688⟩,⟨Z1468,(R (R Z4957 u76 76) u102 102),Z7669,Z1468⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5662,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u118 Z3214 118),Z6244,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,Z6460,(R u65 Z62 65)⟩,⟨Z935,Z4528,Z7108,Z935⟩,⟨Z1785,Z5098,Z1785,Z1785⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5826 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3703,Z6631,(R u15 Z302 15)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z4733 u76 76),(R Z7262 u82 82),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2004,Z5251,Z2004,Z2004⟩,⟨(R u36 Z2666 36),Z6002,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z482 u26 26),Z4018,Z6785,(R Z482 u26 26)⟩,⟨Z1341,Z4877,(R Z7527 u88 88),Z1341⟩,⟨Z2136,(R Z5477 u102 102),Z2136,Z2136⟩,⟨(R Z2991 u26 26),Z6136,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z715,Z4206,(R Z6948 u88 88),Z715⟩,⟨Z1516,(R Z4991 u76 76),Z7708,Z1516⟩,⟨(R u44 Z2265 44),(R (R Z5705 u120 120) u124 124),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u63 Z3247 63),Z6278,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z6523,(R u65 Z118 65)⟩,⟨Z967,(R Z4600 u102 102),Z7131,Z967⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5145 u120 120),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2515 49),(R Z5848 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3759,Z6691,(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),Z4753,Z7340,(R Z1177 u88 88)⟩,⟨Z2032,(R Z5280 u102 102),Z2032,Z2032⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6035 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4064 u76 76),Z6817,(R u15 Z530 15)⟩,⟨Z1381,(R Z4899 u124 124),Z7567,Z1381⟩,⟨Z2153,(R (R Z5506 u120 120) u124 124),Z2153,Z2153⟩,⟨(R u127 Z3062 127),Z6168,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4334 u102 102),Z6986,(R u15 Z741 15)⟩,⟨(R u86 Z1541 86),(R (R Z5022 u76 76) u102 102),Z7758,(R u86 Z1541 86)⟩,⟨Z2343,(R Z5736 u124 124),Z2343,Z2343⟩,⟨Z3264,Z6318,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3591,Z6556,(R (R Z189 u76 76) u100 100)⟩,⟨Z984,Z4646,(R Z7181 u82 82),Z984⟩,⟨Z1881,(R Z5175 u120 120),Z1881,Z1881⟩,⟨(R u113 Z2538 113),(R (R Z5866 u120 120) u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z390,Z3832,Z6736,Z390⟩,⟨(R Z1208 u22 22),Z4800,Z7434,(R Z1208 u22 22)⟩,⟨(R u36 Z2048 36),(R Z5300 u120 120),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2852 127),Z6070,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4110 u76 76) u120 120),Z6845,(R u15 Z634 15)⟩,⟨Z1413,(R Z4922 u76 76),Z7631,Z1413⟩,⟨(R Z2185 u108 108),(R Z5621 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6202 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4426,Z7018,(R u15 Z759 15)⟩,⟨Z1617,(R Z5041 u76 76),Z1617,Z1617⟩,⟨Z2362,(R Z5791 u102 102),Z2362,Z2362⟩,⟨Z3320,(R Z6370 u88 88),Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36455 ok36455)
