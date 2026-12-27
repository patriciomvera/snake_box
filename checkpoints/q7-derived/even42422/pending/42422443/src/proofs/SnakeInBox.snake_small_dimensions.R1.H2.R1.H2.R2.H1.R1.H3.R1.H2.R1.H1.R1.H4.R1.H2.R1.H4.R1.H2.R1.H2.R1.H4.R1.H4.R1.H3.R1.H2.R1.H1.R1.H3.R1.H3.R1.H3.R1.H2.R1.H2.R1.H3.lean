import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s23602 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 79169132363792) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 860285396368900132) (lf 1400875) (lf 1400875)) (node (lf 68725987057693) (lf 7748569336651822268428) (lf 68725987057693) (lf 68725987057693)) (lf 2105583)) (node (node (lf 7453250302387237781643) (lf 85767007764508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 945860937725395004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040927463) (lf 801730896981262372) (lf 16040927463) (lf 16040927463)) (lf 3162411)) (node (node (lf 10537312389) (lf 927837187193028654) (lf 10537312389) (lf 10537312389)) (node (lf 50033081294923) (lf 945832893064773640) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 1044938474622779440) (lf 1974385) (lf 1974385)) (lf 3162467)) (node (node (lf 221207) (lf 111057050353672) (lf 221207) (lf 221207)) (node (lf 101553901350691461298487312) (lf 990900775847247880) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1693423836756623476) (lf 9002947965552190685254) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 981891931620196380))) (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (node (lf 91277957943849737030778894) (lf 105014500917286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12987084341976450596896) (lf 7674584206371291693076) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8657969249)) (node (node (lf 3154255887) (lf 11677728814) (lf 3154255887) (lf 3154255887)) (node (lf 9224227823600260169882) (lf 1098987168514957382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449976939) (lf 7674737337554715590692) (lf 7449976939) (lf 7449976939)) (lf 3506487)) (node (node (lf 3959660571) (lf 8053850176) (lf 3959660571) (lf 3959660571)) (node (lf 5436448843) (lf 90163174998024) (lf 5436448843) (lf 5436448843)) (node (lf 132507057856721) (lf 1062977062656868400) (lf 132507057856721) (lf 132507057856721)) (lf 3228021)) (node (node (lf 1564815) (lf 860278797688422412) (lf 1564815) (lf 1564815)) (node (lf 1728659) (lf 1098993765584617480) (lf 1728659) (lf 1728659)) (node (lf 16846250203) (lf 8560280153176907939914) (lf 16846250203) (lf 16846250203)) (lf 13826023502))) (node (node (node (lf 1105927) (lf 85768349646872) (lf 1105927) (lf 1105927)) (node (lf 1369155863667154960) (lf 990896932791222314) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1892515) (lf 990873288056373268) (lf 1892515) (lf 1892515)) (lf 3293453)) (node (node (lf 44533509398537) (lf 12483035194) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564859) (lf 990906273606893648) (lf 1564859) (lf 1564859)) (node (lf 68726792478797) (lf 8707854084876131860516) (lf 68726792478797) (lf 68726792478797)) (lf 3260741)) (node (node (lf 1286173) (lf 113257751511118) (lf 1286173) (lf 1286173)) (node (lf 100949364644900102929432590) (lf 909820588183601160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 8560226096787239862322) (lf 16846332147) (lf 16846332147)) (lf 3416479)) (node (node (lf 319523) (lf 990868890211549196) (lf 319523) (lf 319523)) (node (lf 2023635) (lf 738667307924226060) (lf 2023635) (lf 2023635)) (node (lf 114852675792889672658419772) (lf 9003074078436385194076) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 119859854393398))) (node (node (node (lf 9739988966106397196292) (lf 6443073560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16443138213) (lf 127550328922160) (lf 16443138213) (lf 16443138213)) (node (lf 827429) (lf 8560199058696801173524) (lf 827429) (lf 827429)) (lf 3490077)) (node (node (lf 10134659219) (lf 16912449612) (lf 10134659219) (lf 10134659219)) (node (lf 1468229558850871302) (lf 1062970465587028060) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7584211051) (lf 1044928579018031146) (lf 7584211051) (lf 7584211051)) (lf 3277139)) (node (node (lf 103914654638221) (lf 76972189384712) (lf 103914654638221) (lf 103914654638221)) (node (lf 53331750412365) (lf 909824986230177800) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549875) (lf 8707773033276978577468) (lf 16980549875) (lf 16980549875)) (lf 89619862126608)) (node (node (lf 30239724199943) (lf 909808494965243924) (lf 30239724199943) (lf 30239724199943)) (node (lf 121510733373595) (lf 8560090967907697573900) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513900345131196) (lf 138551552344140)))) (node (node (node (node (lf 9518673074317735018500) (lf 702640713149677584) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 102816082649227) (lf 909832139095752740) (lf 102816082649227) (lf 102816082649227)) (node (lf 16980353243) (lf 9002947933666353479692) (lf 16980353243) (lf 16980353243)) (lf 2056383)) (node (node (lf 9887580933094851559428) (lf 981870487116922908) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32439015923739) (lf 1062954528037240892) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911015) (lf 945846087204601892) (lf 16040911015) (lf 16040911015)) (lf 3359023)) (node (node (lf 1677910035) (lf 138546787123254) (lf 1677910035) (lf 1677910035)) (node (lf 12175328519692063703115) (lf 1098955282677071880) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129722499121) (lf 936859778536783920) (lf 62129722499121) (lf 62129722499121)) (lf 3178861)) (node (node (lf 778263) (lf 115455096930312) (lf 778263) (lf 778263)) (node (lf 131955422773392) (lf 936859778536783880) (lf 131955422773392) (lf 131955422773392)) (node (lf 2056315) (lf 8707854103567829532742) (lf 2056315) (lf 2056315)) (lf 1135014318951071772))) (node (node (node (lf 1409359877) (lf 981863889644388368) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 909832139229970470) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 876647) (lf 9002749779680795328532) (lf 876647) (lf 876647)) (lf 17249042672)) (node (node (lf 5301985295) (lf 12482723894) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860061) (lf 945866978798223434) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040960235) (lf 8707755005684329529380) (lf 16040960235) (lf 16040960235)) (lf 3440955)) (node (node (lf 6107127819) (lf 138546787582016) (lf 6107127819) (lf 6107127819)) (node (lf 59928551710733) (lf 936838887815544840) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153054011731837160) (lf 8707709977384637136946) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3252619)) (node (node (lf 2214830097) (lf 76972189679628) (lf 2214830097) (lf 2214830097)) (node (lf 16309248211) (lf 1062977062656868360) (lf 16309248211) (lf 16309248211)) (node (lf 2072701) (lf 9003074068540780544074) (lf 2072701) (lf 2072701)) (lf 1335392))) (node (node (node (lf 2617368583) (lf 12482723864) (lf 2617368583) (lf 2617368583)) (node (lf 11289920815357025861650) (lf 1098983323848310826) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990851) (lf 8117369114535909539860) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 114909770817677) (lf 622656) (lf 114909770817677) (lf 114909770817677)) (node (lf 11806208975238779502624) (lf 1098992666073096272) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 13429788193594314408012) (lf 7305676356389798494246) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3211591)) (node (node (lf 51129237020685) (lf 1135026961187078234) (lf 51129237020685) (lf 51129237020685)) (node (lf 131405666967751) (lf 1098971775351734280) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 8707809056576439468082) (lf 16846315731) (lf 16846315731)) (lf 3383707)) (node (node (lf 1368227) (lf 1062926485121916940) (lf 1368227) (lf 1368227)) (node (lf 2023575) (lf 7674584201973245181964) (lf 2023575) (lf 2023575)) (lf 139105067245805) (lf 102265520914490))) (node (node (node (lf 5033271307) (lf 95667980976156) (lf 5033271307) (lf 5033271307)) (node (lf 2007229) (lf 860290894866645042) (lf 2007229) (lf 2007229)) (node (lf 16443613413) (lf 8560226080294565445652) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 12013756563) (lf 138552290541646) (lf 12013756563) (lf 12013756563)) (node (lf 1035941177349128326) (lf 1099005865245966440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960495) (lf 7674737340853250474026) (lf 7449960495) (lf 7449960495)) (lf 3391835)) (node (node (lf 121506572181645) (lf 90166329114632) (lf 121506572181645) (lf 121506572181645)) (node (lf 62128917192783) (lf 1044932977064558600) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 8707908141265799938108) (lf 16980549861) (lf 16980549861)) (lf 1335320)) (node (node (lf 10847144912193109418018) (lf 945837291984273428) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1126020867820241050) (lf 8707709956493916209164) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 9445872510601273245884) (lf 113262784872526)))) (node (node (node (node (lf 1335429) (lf 102264245534736) (lf 1335429) (lf 1335429)) (node (lf 1053937981793255562) (lf 945860936114782244) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138553297944732) (lf 8707908114877520871436) (lf 138553297944732) (lf 138553297944732)) (lf 1153058960071049406)) (node (node (lf 86321394720907) (lf 9298239962830412316700) (lf 86321394720907) (lf 86321394720907)) (node (lf 138001394393259) (lf 945864786217418822) (lf 138001394393259) (lf 138001394393259)) (node (lf 9076870068535266164902) (lf 1098968476816900132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419)) (node (node (lf 1237127) (lf 1135009369000771642) (lf 1237127) (lf 1237127)) (node (lf 12175328519692063694858) (lf 891794094777597960) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 111225344864161882050265136) (lf 945870276460675120) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3342701)) (node (node (lf 1319063) (lf 129755190755336) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 1062960569982205960) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 7748569370736682729546) (lf 8389615675) (lf 8389615675)) (lf 1597494))) (node (node (node (lf 2483134469) (lf 927820694518611984) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 1044940128051331110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1892581) (lf 7748398204264028389396) (lf 1892581) (lf 1892581)) (lf 3219847)) (node (node (lf 13892722831) (lf 14630469686) (lf 13892722831) (lf 13892722831)) (node (lf 139100906021021) (lf 1044946171204460618) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943819) (lf 8117477209723059650596) (lf 16040943819) (lf 16040943819)) (lf 3408193)) (node (node (lf 10537361547) (lf 131948912312396) (lf 10537361547) (lf 10537361547)) (node (lf 7315628109) (lf 1062939679260966920) (lf 7315628109) (lf 7315628109)) (node (lf 1153054011597586640) (lf 8707755013380910923826) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3449251)) (node (node (lf 4362346521) (lf 891789698409218060) (lf 4362346521) (lf 4362346521)) (node (lf 16443482323) (lf 666609713886167052) (lf 16443482323) (lf 16443482323)) (node (lf 70926889558125) (lf 9003002014245277368400) (lf 70926889558125) (lf 70926889558125)) (lf 983075))) (node (node (node (lf 11208417415) (lf 14630469656) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 111057050353712) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852597349) (lf 7453376399873705295892) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 114359947894926) (lf 16107044928) (lf 114359947894926) (lf 114359947894926)) (node (lf 11806492703664705503264) (lf 1044950569250971730) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 139104396091621) (lf 7453376409769309945894) (lf 139104396091621) (lf 139104396091621)) (lf 3359055)) (node (node (lf 85837127663781805736280076) (lf 105013293342740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 131405532717199) (lf 111055640854536) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 9003001997752602951730) (lf 2007157) (lf 2007157)) (lf 3539327)) (node (node (lf 160531180961796) (lf 860280997248581652) (lf 160531180961796) (lf 160531180961796)) (node (lf 51133398278219) (lf 7674593209172499939340) (lf 51133398278219) (lf 51133398278219)) (lf 141304224719085) (lf 131952334995520))) (node (node (node (lf 9597722763) (lf 10469605404) (lf 9597722763) (lf 9597722763)) (node (lf 12684927125) (lf 945860937054306354) (lf 12684927125) (lf 12684927125)) (node (lf 1892455) (lf 8707854076080038838292) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 1243008891927830546) (lf 16107044960) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 7047094343) (lf 666609712007053320) (lf 7047094343) (lf 7047094343)) (node (lf 16175194319) (lf 8560226092389193351210) (lf 16175194319) (lf 16175194319)) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 6375735304) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7583965261) (lf 909830483788398600) (lf 7583965261) (lf 7583965261)) (node (lf 8121147507) (lf 8117477228414757322822) (lf 8121147507) (lf 8121147507)) (lf 10939367448)) (node (node (lf 15503581351) (lf 1044940126843371540) (lf 15503581351) (lf 15503581351)) (node (lf 53332555817037) (lf 8707754992490189996044) (lf 53332555817037) (lf 53332555817037)) (lf 1007735) (lf 1135026965952036954)))) (node (node (node (node (lf 1597575) (lf 119856431841296) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 1062954526426628132) (lf 26941189349415) (lf 26941189349415)) (node (lf 12987084341976450695248) (lf 738671705970737172) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 8658067521)) (node (node (lf 85771571798154) (lf 11677466670) (lf 85771571798154) (lf 85771571798154)) (node (lf 7010609527555859234970) (lf 1044943972181205062) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175145191) (lf 7453331372673524531236) (lf 16175145191) (lf 16175145191)) (lf 3309875)) (node (node (lf 1261025489527685128) (lf 6443073600) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1053962173398212802) (lf 1044916484389896200) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192107241) (lf 1098992666072973360) (lf 132507192107241) (lf 132507192107241)) (lf 3482023)) (node (node (lf 1269903) (lf 860268902083624972) (lf 1269903) (lf 1269903)) (node (lf 1522279352254488594) (lf 1044949469739221000) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16980599003) (lf 9002947967751213940810) (lf 16980599003) (lf 16980599003)) (lf 1597504))) (node (node (node (lf 303109) (lf 1134986279256850448) (lf 303109) (lf 303109)) (node (lf 62126769446929) (lf 846770194809847850) (lf 62126769446929) (lf 62126769446929)) (node (lf 1876131) (lf 801722100888240148) (lf 1876131) (lf 1876131)) (lf 3293443)) (node (node (lf 13892706439) (lf 16912449590) (lf 13892706439) (lf 13892706439)) (node (lf 532543) (lf 1098989367538212938) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 8117504231320823922724) (lf 15772246187) (lf 15772246187)) (lf 3522881)) (node (node (lf 14698111123) (lf 1135039055815114828) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 1062940778772611080) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 8707773027779420438578) (lf 7852679219) (lf 7852679219)) (lf 3187075)) (node (node (lf 6510092321) (lf 936825694683004940) (lf 6510092321) (lf 6510092321)) (node (lf 2007189) (lf 7674512144379207122956) (lf 2007189) (lf 2007189)) (node (lf 68727329366077) (lf 8707854110164899299410) (lf 68727329366077) (lf 68727329366077)) (lf 16913031292))) (node (node (node (lf 1140924423) (lf 16912449560) (lf 1140924423) (lf 1140924423)) (node (lf 1466517) (lf 115455096930352) (lf 1466517) (lf 1466517)) (node (lf 893029) (lf 8707754996888236507156) (lf 893029) (lf 893029)) (lf 3244315)) (node (node (lf 1812111379) (lf 14630469708) (lf 1812111379) (lf 1812111379)) (node (lf 178127595208708) (lf 1044956072647655516) (lf 178127595208708) (lf 178127595208708)) (node (lf 138554573168874) (lf 8117504232420335550502) (lf 138554573168874) (lf 138554573168874)) (lf 3244369)) (node (node (lf 121506572230797) (lf 120959097626716) (lf 121506572230797) (lf 121506572230797)) (node (lf 1071971074416623758) (lf 129749620228104) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1675407239156768882) (lf 7674737350748855124028) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 10939924496)) (node (node (lf 1315106069256880132) (lf 860290892853379092) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 104576584825607806998102042) (lf 936825693676109836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 139104664527069) (lf 10939531340))) (node (node (node (lf 11476787339) (lf 10469965852) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 1098983324385181746) (lf 30239992635415) (lf 30239992635415)) (node (lf 7449927719) (lf 747687701318516772) (lf 7449927719) (lf 7449927719)) (lf 3326245)) (node (node (lf 10537312403) (lf 138554572243056) (lf 10537312403) (lf 10537312403)) (node (lf 663561) (lf 846753699786227720) (lf 663561) (lf 663561)) (node (lf 16040911055) (lf 1044932977064558640) (lf 16040911055) (lf 16040911055)) (lf 3473761)) (node (node (lf 8117414157133615890572) (lf 105015977410568) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7584096337) (lf 1044938474622779400) (lf 7584096337) (lf 7584096337)) (node (lf 2023667) (lf 7748569368537659473990) (lf 2023667) (lf 2023667)) (lf 10940022812)) (node (node (lf 15637733541) (lf 1098983322371915796) (lf 15637733541) (lf 15637733541)) (node (lf 51133398229021) (lf 8117477196528920117260) (lf 51133398229021) (lf 51133398229021)) (lf 974943) (lf 138551552344160))))) (node (node (node (node (node (lf 155653) (lf 79171279847440) (lf 155653) (lf 155653)) (node (lf 10994520702000933650442) (lf 860290893927120932) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 68725718491165) (lf 8117504218126684389388) (lf 68725718491165) (lf 68725718491165)) (lf 2105535)) (node (node (lf 1155085) (lf 85768349941788) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 990896933999181884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577798375) (lf 891802890870849572) (lf 16577798375) (lf 16577798375)) (lf 3195179)) (node (node (lf 1286293) (lf 102258876825654) (lf 1286293) (lf 1286293)) (node (lf 43435877294091) (lf 990868890009567240) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129722695761) (lf 1062952873400696880) (lf 62129722695761) (lf 62129722695761)) (lf 3260771)) (node (node (lf 221199) (lf 114362027737096) (lf 221199) (lf 221199)) (node (lf 132505178595473) (lf 1044943972181000200) (lf 132505178595473) (lf 132505178595473)) (node (lf 1693419988264583272) (lf 8707809067571555745862) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 89620667432988))) (node (node (node (lf 7158066364012550996100) (lf 79169937997840) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 860285396503117862) (lf 96218744414351) (lf 96218744414351)) (node (lf 843877) (lf 8117306064141126238228) (lf 843877) (lf 843877)) (lf 8657969217)) (node (node (lf 5301739535) (lf 131953073193006) (lf 5301739535) (lf 5301739535)) (node (lf 1548349) (lf 936859785985917002) (lf 1548349) (lf 1548349)) (node (lf 7315742795) (lf 7748524313849688014884) (lf 7315742795) (lf 7315742795)) (lf 3522871)) (node (node (lf 6107144219) (lf 138546787385408) (lf 6107144219) (lf 6107144219)) (node (lf 6241755211) (lf 801730896981164040) (lf 6241755211) (lf 6241755211)) (node (lf 141303419347153) (lf 1099005860212703280) (lf 141303419347153) (lf 141303419347153)) (lf 3277173)) (node (node (lf 855771900466610318) (lf 860280996711710732) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 16309248211) (lf 1044956066809085960) (lf 16309248211) (lf 16309248211)) (node (lf 16846250171) (lf 8707854105766852788298) (lf 16846250171) (lf 16846250171)) (lf 14631067738))) (node (node (node (lf 1006706695) (lf 1134992876326060056) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 1044940128319766570) (lf 1466419) (lf 1466419)) (node (lf 1990891) (lf 1044916484390125588) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 82209907356971112272592904) (lf 131953878499386) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1564847) (lf 1044949469739343952) (lf 1564847) (lf 1564847)) (node (lf 68727060930637) (lf 8707908128071660404772) (lf 68727060930637) (lf 68727060930637)) (lf 3293509)) (node (node (lf 15944730714125) (lf 1135020364117311566) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912858300615) (lf 936842186350477320) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662515) (lf 8707800049377184710706) (lf 16443662515) (lf 16443662515)) (lf 3506557)) (node (node (lf 352291) (lf 1044940126306500620) (lf 352291) (lf 352291)) (node (lf 1728663) (lf 6936714439023520940044) (lf 1728663) (lf 1728663)) (node (lf 114852675792889672658288700) (lf 9003074085033454960744) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 10939531318))) (node (node (node (lf 1138699) (lf 138546787221528) (lf 1138699) (lf 1138699)) (node (lf 16443138197) (lf 129755190755376) (lf 16443138197) (lf 16443138197)) (node (lf 15906709733) (lf 8707773011286746021908) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 10403094675) (lf 13825212494) (lf 10403094675) (lf 10403094675)) (node (lf 15503843527) (lf 1098999268176199772) (lf 15503843527) (lf 15503843527)) (node (lf 7584211047) (lf 8560090984400371990570) (lf 7584211047) (lf 7584211047)) (lf 3293523)) (node (node (lf 121506840682637) (lf 105013292728328) (lf 121506840682637) (lf 121506840682637)) (node (lf 6510223439) (lf 936846584397053960) (lf 6510223439) (lf 6510223439)) (node (lf 16980549875) (lf 8560226102284798001212) (lf 16980549875) (lf 16980549875)) (lf 1080953530431176720)) (node (node (lf 56628540203047) (lf 936853735786283028) (lf 56628540203047) (lf 56628540203047)) (node (lf 138003407855819) (lf 9002812825677532119052) (lf 138003407855819) (lf 138003407855819)) (lf 9445872513900345000124) (lf 113260637192270)))) (node (node (node (node (lf 1106053) (lf 9297861653864642740240) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 909817291058266148) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832853149) (lf 8707809035685718540300) (lf 14832853149) (lf 14832853149)) (lf 2023663)) (node (node (lf 9887797105876965343236) (lf 9298140883638609985564) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 67623924949035) (lf 909835982755938374) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577781959) (lf 990882084149395492) (lf 16577781959) (lf 16577781959)) (lf 3178801)) (node (node (lf 1677910023) (lf 138546787221558) (lf 1677910023) (lf 1677910023)) (node (lf 12175256455500821782538) (lf 738671705165299720) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 70926084153393) (lf 990902974870536240) (lf 70926084153393) (lf 70926084153393)) (lf 3244397)) (node (node (lf 778255) (lf 120952655151112) (lf 778255) (lf 778255)) (node (lf 131955422773392) (lf 945866977925742600) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389615731) (lf 8707908146763358076998) (lf 8389615731) (lf 8389615731)) (lf 11678277678))) (node (node (node (lf 2483101701) (lf 79171280273424) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 936853736994242598) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 942183) (lf 765693303735009300) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 9731956875) (lf 524342) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311901) (lf 990902981514461258) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846266603) (lf 9002902910864219226148) (lf 16846266603) (lf 16846266603)) (lf 3506491)) (node (node (lf 6107389979) (lf 113256140750924) (lf 6107389979) (lf 6107389979)) (node (lf 6241787981) (lf 945846087204503560) (lf 6241787981) (lf 6241787981)) (node (lf 1085498367919587536) (lf 9002857882564526833714) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3375481)) (node (node (lf 4362346525) (lf 860285394758287372) (lf 4362346525) (lf 4362346525)) (node (lf 1810643) (lf 1099005860212703240) (lf 1810643) (lf 1810643)) (node (lf 68727732084845) (lf 8117513262709334491216) (lf 68727732084845) (lf 68727732084845)) (lf 1597536))) (node (node (node (lf 4765048839) (lf 524312) (lf 4765048839) (lf 4765048839)) (node (lf 12550824083) (lf 105015306240048) (lf 12550824083) (lf 12550824083)) (node (lf 1990819) (lf 8560090972305744085012) (lf 1990819) (lf 1990819)) (lf 3178773)) (node (node (lf 87970662170764) (lf 13825065024) (lf 87970662170764) (lf 87970662170764)) (node (lf 11806492703664705601584) (lf 990907379560972370) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 13429788191944845590604) (lf 8707628905994274553894) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3162443)) (node (node (lf 51131384569877) (lf 131949449314400) (lf 51131384569877) (lf 51131384569877)) (node (lf 114912858267791) (lf 97859890708488) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 9002956961756329164850) (lf 16846315699) (lf 16846315699)) (lf 3408255)) (node (node (lf 1400995) (lf 1098983321835044876) (lf 1400995) (lf 1400995)) (node (lf 16577618119) (lf 8117306059743079727116) (lf 16577618119) (lf 16577618119)) (lf 139105067180253) (lf 1080966176089964602))) (node (node (node (lf 2885804043) (lf 10469425180) (lf 2885804043) (lf 2885804043)) (node (lf 1351829) (lf 891810589130145842) (lf 1351829) (lf 1351829)) (node (lf 15906676901) (lf 8707800032884510294036) (lf 15906676901) (lf 15906676901)) (lf 3490079)) (node (node (lf 14161436819) (lf 14630518874) (lf 14161436819) (lf 14161436819)) (node (lf 663623) (lf 1099005860212703327) (lf 663623) (lf 663623)) (node (lf 7449731119) (lf 8560181056392919564330) (lf 7449731119) (lf 7449731119)) (lf 3490139)) (node (node (lf 121508719730837) (lf 105014500835336) (lf 121508719730837) (lf 121508719730837)) (node (lf 53331750412305) (lf 1062947375842476040) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072821) (lf 9003056046445689634876) (lf 2072821) (lf 2072821)) (lf 1597464)) (node (node (lf 10847144907794593103878) (lf 990873288056496148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1126020867820175514) (lf 7748524300655548481548) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1056887) (lf 119857706958938)))) (node (node (node (node (lf 1597573) (lf 9664200720) (lf 1597573) (lf 1597573)) (node (lf 1053944578863022218) (lf 990896932388569124) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 794719) (lf 9003056020057410568204) (lf 794719) (lf 794719)) (lf 2105473)) (node (node (lf 86321394720901) (lf 1134992876326813724) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816351084699) (lf 945864779774967878) (lf 102816351084699) (lf 102816351084699)) (node (lf 1908841) (lf 8707664933691781955620) (lf 1908841) (lf 1908841)) (lf 3195187)) (node (node (lf 13745439023113) (lf 981886979791339578) (lf 13745439023113) (lf 13745439023113)) (node (lf 129207314800843) (lf 909808493555515400) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991998988336) (lf 990906273405468720) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3285391)) (node (node (lf 1319055) (lf 129749620613128) (lf 1319055) (lf 1319055)) (node (lf 185825116242003) (lf 1098989367538040840) (lf 185825116242003) (lf 185825116242003)) (node (lf 8255135803) (lf 8117504252211544850506) (lf 8255135803) (lf 8255135803)) (lf 12483584058))) (node (node (node (lf 106501) (lf 981863890047156240) (lf 106501) (lf 106501)) (node (lf 35737416622097) (lf 1062954526560845862) (lf 35737416622097) (lf 35737416622097)) (node (lf 1925349) (lf 8117333085738890510356) (lf 1925349) (lf 1925349)) (lf 3227907)) (node (node (lf 11745222795) (lf 786486) (lf 11745222795) (lf 11745222795)) (node (lf 16980091037) (lf 1062960575552520266) (lf 16980091037) (lf 16980091037)) (node (lf 16040943787) (lf 8560199067492894195748) (lf 16040943787) (lf 16040943787)) (lf 3440961)) (node (node (lf 12550643867) (lf 8053850188) (lf 12550643867) (lf 12550643867)) (node (lf 6241755149) (lf 1098968476816801800) (lf 6241755149) (lf 6241755149)) (node (lf 1990771) (lf 9002902918560800620594) (lf 1990771) (lf 1990771)) (lf 3473785)) (node (node (lf 6509830169) (lf 909832137485139980) (lf 6509830169) (lf 6509830169)) (node (lf 14832787605) (lf 6567707499954620760076) (lf 14832787605) (lf 14832787605)) (node (lf 70926889558077) (lf 8707908152260916215888) (lf 70926889558077) (lf 70926889558077)) (lf 1335416))) (node (node (node (lf 13355901063) (lf 786456) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376418857106) (lf 114362027737136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 860261) (lf 7748524305053594992660) (lf 860261) (lf 860261)) (lf 3326229)) (node (node (lf 114359947894924) (lf 983104) (lf 114359947894924) (lf 114359947894924)) (node (lf 1630403) (lf 1062964973599031378) (lf 1630403) (lf 1630403)) (node (lf 1135039063399416036) (lf 8707755006783841157158) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408207)) (node (node (lf 86322065875085) (lf 105014367084580) (lf 86322065875085) (lf 86322065875085)) (node (lf 1071971074416656582) (lf 114354578391048) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727597867123) (lf 8707908135768241799218) (lf 68727597867123) (lf 68727597867123)) (lf 107212852977692)) (node (node (lf 160535408844834) (lf 105013292957716) (lf 160535408844834) (lf 160535408844834)) (node (lf 104575551798932480008470554) (lf 8707610877302113878028) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 141304224653533) (lf 10939727936))) (node (node (node (lf 10403029131) (lf 113260167282716) (lf 10403029131) (lf 10403029131)) (node (lf 16443220133) (lf 990896933328093234) (lf 16443220133) (lf 16443220133)) (node (lf 7449944167) (lf 8707908119275567382548) (lf 7449944167) (lf 7449944167)) (lf 3227941)) (node (node (lf 1243006692703223812) (lf 983136) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 5436399625) (lf 738667307118723080) (lf 5436399625) (lf 5436399625)) (node (lf 16175194287) (lf 8707908131370195288106) (lf 16175194287) (lf 16175194287)) (lf 3375457)) (node (node (lf 8117414157133615939732) (lf 105015306240008) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436448785) (lf 936852081955274760) (lf 5436448785) (lf 5436448785)) (node (lf 8121147495) (lf 8560199086184591867974) (lf 8121147495) (lf 8121147495)) (lf 13086851096)) (node (node (lf 15503515783) (lf 1044916484390510612) (lf 15503515783) (lf 15503515783)) (node (lf 68725987057755) (lf 9002902897670079692812) (lf 68725987057755) (lf 68725987057755)) (lf 1007727) (lf 131952334995552)))) (node (node (node (node (lf 1204363) (lf 9664462864) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 1062939679261450276) (lf 26941189316623) (lf 26941189316623)) (node (lf 12986944728738600452128) (lf 6567779561946705330196) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 8658034801)) (node (node (lf 85771370446980) (lf 11677564974) (lf 85771370446980) (lf 85771370446980)) (node (lf 9224227824150620029098) (lf 1062958376529264710) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16175145189) (lf 7674692301558441803812) (lf 16175145189) (lf 16175145189)) (lf 3326259)) (node (node (lf 1269787) (lf 138546787221568) (lf 1269787) (lf 1269787)) (node (lf 981897982089117834) (lf 1062930883167813640) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192107217) (lf 990907372917112880) (lf 132507192107217) (lf 132507192107217)) (lf 3506545)) (node (node (lf 1564827) (lf 666609717040283660) (lf 1564827) (lf 1564827)) (node (lf 1522279352254488594) (lf 1062963868517138440) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16980598971) (lf 8560235117180634153034) (lf 16980598971) (lf 16980598971)) (lf 1335372))) (node (node (node (lf 10000375941) (lf 10469212184) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381430800) (lf 909832139498405930) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1925351) (lf 846758097833033748) (lf 1925351) (lf 1925351)) (lf 3326211)) (node (node (lf 13892968591) (lf 12482773050) (lf 13892968591) (lf 13892968591)) (node (lf 516155) (lf 945870283775557712) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 8560226089090658467876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3547567)) (node (node (lf 12550627467) (lf 138546787582028) (lf 12550627467) (lf 12550627467)) (node (lf 100949364644900102929465414) (lf 93461709930504) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896979) (lf 9002920932959310135346) (lf 7986896979) (lf 7986896979)) (lf 3219847)) (node (node (lf 10805813393) (lf 945860934504169484) (lf 10805813393) (lf 10805813393)) (node (lf 16443482261) (lf 8559955859918876213260) (lf 16443482261) (lf 16443482261)) (node (lf 68727329235005) (lf 8707908153360427843666) (lf 68727329235005) (lf 68727329235005)) (lf 10939269174))) (node (node (node (lf 1677795335) (lf 6442975256) (lf 1677795335) (lf 1677795335)) (node (lf 2007219) (lf 120959097602096) (lf 2007219) (lf 2007219)) (node (lf 7315693605) (lf 9002902902068126203924) (lf 7315693605) (lf 7315693605)) (lf 3375389)) (node (node (lf 3422724115) (lf 786508) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 1044956066809110620) (lf 1630279) (lf 1630279)) (node (lf 138554371817700) (lf 8707800042780114944038) (lf 138554371817700) (lf 138554371817700)) (lf 3162451)) (node (node (lf 121508719730843) (lf 129755190755423) (lf 121508719730843) (lf 121508719730843)) (node (lf 1071970524325265550) (lf 134148203610120) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1675405039932162148) (lf 7748524327043827548220) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 13087408144)) (node (node (lf 1351813) (lf 891817739512496148) (lf 1351813) (lf 1351813)) (node (lf 121510733439179) (lf 990868890009862156) (lf 121510733439179) (lf 121510733439179)) (lf 139104664527037) (lf 13087014988))) (node (node (node (lf 11476885643) (lf 138548935098396) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 891816086688284732) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986798663) (lf 8707610890496253411364) (lf 7986798663) (lf 7986798663)) (lf 3162407)) (node (node (lf 10537312403) (lf 16912449656) (lf 10537312403) (lf 10537312403)) (node (lf 860169) (lf 891789696731021320) (lf 860169) (lf 860169)) (node (lf 16040911023) (lf 1098976173398310960) (lf 16040911023) (lf 16040911023)) (lf 3490145)) (node (node (lf 270359) (lf 103360468844552) (lf 270359) (lf 270359)) (node (lf 6510223377) (lf 1062952873400696840) (lf 6510223377) (lf 6510223377)) (node (lf 2023655) (lf 8117504250012521594950) (lf 2023655) (lf 2023655)) (lf 13087506460)) (node (node (lf 1908903) (lf 860278799299035172) (lf 1908903) (lf 1908903)) (node (lf 68725718605853) (lf 8560199054298754662412) (lf 68725718605853) (lf 68725718605853)) (lf 115457138689183988937637950) (lf 131954482544752))))) (node (node (node (node (node (lf 90119) (lf 85771570872336) (lf 90119) (lf 90119)) (node (lf 10994736874783047434250) (lf 891817740586237988) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12839492374438441861196) (lf 8560226075896518934540) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 2056439)) (node (node (lf 42333143932939) (lf 1134992876326354972) (lf 42333143932939) (lf 42333143932939)) (node (lf 1531963) (lf 990895278490615868) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 909817289648767012) (lf 15638257863) (lf 15638257863)) (lf 3244331)) (node (node (lf 1220741) (lf 981886979388424246) (lf 1220741) (lf 1220741)) (node (lf 58829979623499) (lf 1044912086343319560) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129722695729) (lf 936857579513495600) (lf 62129722695729) (lf 62129722695729)) (lf 3309923)) (node (node (lf 188431) (lf 114355585286152) (lf 188431) (lf 188431)) (node (lf 16107839694) (lf 1062958370958917640) (lf 16107839694) (lf 16107839694)) (node (lf 1693423836756623464) (lf 9002956972751445442630) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 107212853477404))) (node (node (node (lf 1089541) (lf 79171280175120) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 860290894061338662) (lf 131403384971431) (lf 131403384971431)) (node (lf 876645) (lf 8560027921910960783380) (lf 876645) (lf 876645)) (lf 8657838145)) (node (node (lf 3154239499) (lf 11677925422) (lf 3154239499) (lf 3154239499)) (node (lf 35738222026781) (lf 936859779543466058) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742763) (lf 8117459195324550135844) (lf 7315742763) (lf 7315742763)) (lf 3359035)) (node (node (lf 6107127827) (lf 131949449314368) (lf 6107127827) (lf 6107127827)) (node (lf 7315497035) (lf 846766893925957640) (lf 7315497035) (lf 7315497035)) (node (lf 141303419314385) (lf 8117414167024857743410) (lf 141303419314385) (lf 141303419314385)) (lf 3309941)) (node (node (lf 1318945) (lf 765688908842614796) (lf 1318945) (lf 1318945)) (node (lf 14698569875) (lf 1062970465587003400) (lf 14698569875) (lf 14698569875)) (node (lf 16846119099) (lf 8707908148962381332554) (lf 16846119099) (lf 16846119099)) (lf 14631329882))) (node (node (node (lf 2617319431) (lf 11677319192) (lf 2617319431) (lf 2617319431)) (node (lf 63225878470707) (lf 1062954526829281322) (lf 63225878470707) (lf 63225878470707)) (node (lf 1925315) (lf 1098959680723877908) (lf 1925315) (lf 1925315)) (lf 3440913)) (node (node (lf 82209907429036952849072136) (lf 12483231802) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35738221944865) (lf 1062963868517261392) (lf 35738221944865) (lf 35738221944865)) (node (lf 13429788193594314408036) (lf 9003056033251550101540) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342661)) (node (node (lf 33537051025429) (lf 1080983764853325914) (lf 33537051025429) (lf 33537051025429)) (node (lf 131405666967755) (lf 1044928579017981960) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880275) (lf 9002947954557074407474) (lf 16577880275) (lf 16577880275)) (lf 3539325)) (node (node (lf 417827) (lf 1044912086343999500) (lf 417827) (lf 417827)) (node (lf 2023623) (lf 7305649320498383061004) (lf 2023623) (lf 2023623)) (lf 114852675792889672121417788) (lf 13087211574))) (node (node (node (lf 1006739467) (lf 113256140750872) (lf 1006739467) (lf 1006739467)) (node (lf 1548453) (lf 134153237332016) (lf 1548453) (lf 1548453)) (node (lf 16443580645) (lf 9002920916466635718676) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (node (lf 13893165191) (lf 1062977068226936936) (lf 13893165191) (lf 13893165191)) (node (lf 7584211023) (lf 9002812842170206535722) (lf 7584211023) (lf 7584211023)) (lf 3342675)) (node (node (lf 121508719763613) (lf 81370235961352) (lf 121508719763613) (lf 121508719763613)) (node (lf 7583965263) (lf 945853783786012680) (lf 7583965263) (lf 7583965263)) (node (lf 2007283) (lf 8707800054874742849596) (lf 2007283) (lf 2007283)) (lf 107212048367632)) (node (node (lf 56628540137479) (lf 936830092729516052) (lf 56628540137479) (lf 56628540137479)) (node (lf 1126020867820241098) (lf 7453331359479384997900) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 9445872513899808129212) (lf 113262784675918)))) (node (node (node (node (lf 1138821) (lf 95667175669776) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 936853736860024868) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 139103053766813) (lf 8560280119092047478796) (lf 139103053766813) (lf 139103053766813)) (lf 2023615)) (node (node (lf 9887797112474035109892) (lf 1134992876326617116) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 94905178124558541550665754) (lf 936857586962661446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 1044925280483147812) (lf 16577781927) (lf 16577781927)) (lf 3211569)) (node (node (lf 3691192343) (lf 119853210615862) (lf 3691192343) (lf 3691192343)) (node (lf 12175328513094859710474) (lf 801722100888010760) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 62129454063665) (lf 1044946171204288560) (lf 62129454063665) (lf 62129454063665)) (lf 3260781)) (node (node (lf 86441664369572614215221262) (lf 127556167467016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131955422773392) (lf 990902974870536200) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389615723) (lf 9003056051943247773766) (lf 8389615723) (lf 8389615723)) (lf 13087653934))) (node (node (node (lf 73733) (lf 1080943082922934288) (lf 73733) (lf 73733)) (node (lf 1071961176664260750) (lf 945860936248999974) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 942187) (lf 6567806583544469602324) (lf 942187) (lf 942187)) (lf 3187075)) (node (node (lf 9731956871) (lf 622646) (lf 9731956871) (lf 9731956871)) (node (lf 12685107357) (lf 990902975072010314) (lf 12685107357) (lf 12685107357)) (node (lf 15906726091) (lf 7674755351953225105444) (lf 15906726091) (lf 15906726091)) (lf 3350935)) (node (node (lf 85232590957988797898440714) (lf 119853210615884) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 7315529805) (lf 990882084149297160) (lf 7315529805) (lf 7315529805)) (node (lf 1153054011731837136) (lf 8117459203021131530290) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3408249)) (node (node (lf 6509830173) (lf 860290892316508172) (lf 6509830173) (lf 6509830173)) (node (lf 2007251) (lf 1099008059235991560) (lf 2007251) (lf 2007251)) (node (lf 68727732084797) (lf 8707809073069113884752) (lf 68727732084797) (lf 68727732084797)) (lf 16107462768))) (node (node (node (lf 11208351879) (lf 622616) (lf 11208351879) (lf 11208351879)) (node (lf 16308986035) (lf 105015977410608) (lf 16308986035) (lf 16308986035)) (node (lf 8929278100447367282850) (lf 8117414150532183326740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195157)) (node (node (lf 936836693155233932) (lf 14630469696) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11806492703664705601568) (lf 990907373118521426) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314358860) (lf 936839987327270950) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3244363)) (node (node (lf 51131384569869) (lf 12818571272) (lf 51131384569869) (lf 51131384569869)) (node (lf 131405532717255) (lf 103358119936008) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 8560280139982768406578) (lf 16309182643) (lf 16309182643)) (lf 3441023)) (node (node (lf 1466531) (lf 860277698713649172) (lf 1466531) (lf 1466531)) (node (lf 135254024700054) (lf 8560027917512914272268) (lf 135254024700054) (lf 135254024700054)) (lf 139105067180221) (lf 1135014320964337722))) (node (node (node (lf 2885902347) (lf 102265050841116) (lf 2885902347) (lf 2885902347)) (node (lf 2007205) (lf 909832140035276850) (lf 2007205) (lf 2007205)) (node (lf 16443547813) (lf 9002947938064399990804) (lf 16443547813) (lf 16443547813)) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 14630715482) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 860231) (lf 1099008064269221996) (lf 860231) (lf 860231)) (node (lf 16175194347) (lf 8707755008982864412714) (lf 16175194347) (lf 16175194347)) (lf 3244381)) (node (node (lf 121508719730829) (lf 91265840758792) (lf 121508719730829) (lf 121508719730829)) (node (lf 62127843434513) (lf 1098976173398310920) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007269) (lf 7674755370644922777670) (lf 2007269) (lf 2007269)) (lf 13086670872)) (node (node (lf 10847144912192639614982) (lf 990896931314827284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1126020317460381850) (lf 8117459182130410602508) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1056879) (lf 119859854442586)))) (node (node (node (node (lf 1138823) (lf 9664299024) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 1044940127917113380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778331) (lf 9003074034455920082956) (lf 778331) (lf 778331)) (lf 8658067577)) (node (node (lf 702640716170477700) (lf 11677384750) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 138001260109995) (lf 990900776048754758) (lf 138001260109995) (lf 138001260109995)) (node (lf 8121032807) (lf 9002812838871671652388) (lf 8121032807) (lf 8121032807)) (lf 3227955)) (node (node (lf 18143619751945) (lf 8855419042361449857082) (lf 18143619751945) (lf 18143619751945)) (node (lf 120410416439435) (lf 936830091722391560) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991730552880) (lf 1044949469739221040) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3441009)) (node (node (lf 1564833) (lf 134153237331976) (lf 1564833) (lf 1564833)) (node (lf 185823505571858) (lf 945870276460675080) (lf 185823505571858) (lf 185823505571858)) (node (lf 16980599027) (lf 8560226109981379395658) (lf 16980599027) (lf 16980599027)) (lf 13087752250))) (node (node (node (lf 2483200005) (lf 9298140877041540218896) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446959) (lf 1098983323579875366) (lf 62126769446959) (lf 62126769446959)) (node (lf 1990885) (lf 8560054943508725055508) (lf 1990885) (lf 1990885)) (lf 3260675)) (node (node (lf 13892706443) (lf 16107044918) (lf 13892706443) (lf 13892706443)) (node (lf 138551150198940) (lf 1062960569982378058) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250187) (lf 8707773020082839044132) (lf 16846250187) (lf 16846250187)) (lf 3473729)) (node (node (lf 14698127515) (lf 138546787385420) (lf 14698127515) (lf 14698127515)) (node (lf 7315496973) (lf 909818389160312840) (lf 7315496973) (lf 7315496973)) (node (lf 7986913395) (lf 8117477217419641045042) (lf 7986913395) (lf 7986913395)) (lf 3506553)) (node (node (lf 4362346513) (lf 909804096918732812) (lf 4362346513) (lf 4362346513)) (node (lf 2007261) (lf 7305577262904345001996) (lf 2007261) (lf 2007261)) (node (lf 70926889492541) (lf 9003056057440805912656) (lf 70926889492541) (lf 70926889492541)) (lf 1597560))) (node (node (node (lf 13356032135) (lf 16107044888) (lf 13356032135) (lf 13356032135)) (node (lf 1548467) (lf 114355585286192) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 8117459186528457113620) (lf 7047258149) (lf 7047258149)) (lf 3424537)) (node (node (lf 1204243) (lf 16912449600) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 1062964968028889170) (lf 1663171) (lf 1663171)) (node (lf 1135039063399416036) (lf 7674755353052736733222) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490127)) (node (node (lf 121506572230805) (lf 105014501302310) (lf 121506572230805) (lf 121506572230805)) (node (lf 936862535504150670) (lf 120952453464072) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867109) (lf 9003056040948131495986) (lf 68727597867109) (lf 68727597867109)) (lf 13086670883)) (node (node (lf 1315106069256880132) (lf 81370236190740) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 104576584825608357357961242) (lf 846753699786522636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224653501) (lf 113262784528460))) (node (node (node (lf 11476770955) (lf 10469769244) (lf 11476770955) (lf 11476770955)) (node (lf 16443023509) (lf 1044940128856637490) (lf 16443023509) (lf 16443023509)) (node (lf 7047274535) (lf 9003056024455457079316) (lf 7047274535) (lf 7047274535)) (lf 3260709)) (node (node (lf 1243008891726479364) (lf 16912449632) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7047012361) (lf 765688905285599240) (lf 7047012361) (lf 7047012361)) (node (lf 16040943823) (lf 9003056036550084984874) (lf 16040943823) (lf 16040943823)) (lf 3408225)) (node (node (lf 8117414157133615939724) (lf 97862910623752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 62128917192781) (lf 945859281344233480) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 8707773038774536716358) (lf 8121147447) (lf 8121147447)) (lf 119859854393368)) (node (node (lf 1035923583015338118) (lf 1062954525352886292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53332555816989) (lf 7674755338759085572108) (lf 53332555816989) (lf 53332555816989)) (lf 1007711) (lf 10939727968)))) (node (node (node (node (lf 1335435) (lf 131951059927056) (lf 1335435) (lf 1335435)) (node (lf 61026184060967) (lf 1098983323445657636) (lf 61026184060967) (lf 61026184060967)) (node (lf 12987084341976450695200) (lf 7305649324896429572116) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658034785)) (node (node (lf 85771571798148) (lf 113261375242286) (lf 85771571798148) (lf 85771571798148)) (node (lf 9224227824150620029082) (lf 1062958370959122502) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131957033582820) (lf 8560136017098110894116) (lf 131957033582820) (lf 131957033582820)) (lf 3359031)) (node (node (lf 1946378259) (lf 119853210615872) (lf 1946378259) (lf 1946378259)) (node (lf 1053955576127045770) (lf 1098959680723648520) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192074449) (lf 1044956066809086000) (lf 132507192074449) (lf 132507192074449)) (lf 3539313)) (node (node (lf 1237135) (lf 860277698176778252) (lf 1237135) (lf 1237135)) (node (lf 1794259) (lf 1098992666072973320) (lf 1794259) (lf 1794259)) (node (lf 16846315739) (lf 8707809069770579001418) (lf 16846315739) (lf 16846315739)) (lf 1597516))) (node (node (node (lf 11074117765) (lf 85766202163224) (lf 11074117765) (lf 11074117765)) (node (lf 1369155863667154990) (lf 936853737262678058) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1990887) (lf 909808493555744788) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 1187857) (lf 12482871354) (lf 1187857) (lf 1187857)) (node (lf 516151) (lf 945870277333106768) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 8707800041680603316260) (lf 1941613) (lf 1941613)) (lf 3178821)) (node (node (lf 14698111115) (lf 981897974907617358) (lf 14698111115) (lf 14698111115)) (node (lf 100948774286038799349235726) (lf 846770192460890120) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7718199347) (lf 7748569357542543196210) (lf 7718199347) (lf 7718199347)) (lf 3375485)) (node (node (lf 10805805200) (lf 945832893937762316) (lf 10805805200) (lf 10805805200)) (node (lf 134155184259220) (lf 8707529812508821061644) (lf 134155184259220) (lf 134155184259220)) (node (lf 68726792364093) (lf 9003074072938827055186) (lf 68726792364093) (lf 68726792364093)) (lf 13086851126))) (node (node (node (lf 1677795333) (lf 8053587992) (lf 1677795333) (lf 1677795333)) (node (lf 12685041813) (lf 120952655151152) (lf 12685041813) (lf 12685041813)) (node (lf 958565) (lf 7674755343157132083220) (lf 958565) (lf 958565)) (lf 3391773)) (node (node (lf 5570207763) (lf 16107044940) (lf 5570207763) (lf 5570207763)) (node (lf 6912860231) (lf 1062970465587003455) (lf 6912860231) (lf 6912860231)) (node (lf 138554573168868) (lf 8707854085975643488294) (lf 138554573168868) (lf 138554573168868)) (lf 3195219)) (node (node (lf 88521223348365) (lf 134153237332063) (lf 88521223348365) (lf 88521223348365)) (node (lf 1712209) (lf 846774590507466760) (lf 1712209) (lf 1712209)) (node (lf 1675407238955417700) (lf 8560181066288524214332) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 107212047826960)) (node (node (lf 1876133) (lf 891794096455729172) (lf 1876133) (lf 1876133)) (node (lf 138003542139091) (lf 1044912086343614476) (lf 138003542139091) (lf 138003542139091)) (lf 139104127525053) (lf 131952334995532))) (node (node (node (lf 13624369291) (lf 9297942725255005323292) (lf 13624369291) (lf 13624369291)) (node (lf 11437260579116744491030) (lf 909830485197799484) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7986798631) (lf 765702099828031524) (lf 7986798631) (lf 7986798631)) (lf 3211559)) (node (node (lf 1220755) (lf 9297996778346138517550) (lf 1220755) (lf 1220755)) (node (lf 7047094281) (lf 909804095508938760) (lf 7047094281) (lf 7047094281)) (node (lf 16040714415) (lf 936852081955274800) (lf 16040714415) (lf 16040714415)) (lf 3514795)) (node (node (lf 270351) (lf 108864469516296) (lf 270351) (lf 270351)) (node (lf 7583965201) (lf 1098981670956531720) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710259515496) (lf 8560226107782356140102) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107212853133340)) (node (node (lf 1908901) (lf 860280998322323492) (lf 1908901) (lf 1908901)) (node (lf 68725987057741) (lf 8707773006888699510796) (lf 68725987057741) (lf 68725987057741)) (lf 2105595) (lf 138551552344184))))) (node (node (node (node (node (lf 155659) (lf 702640711807500304) (lf 155659) (lf 155659)) (node (lf 10994736881380117200906) (lf 891802892548751396) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12839366271999406604316) (lf 8707800028486463782924) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 2056431)) (node (node (lf 42333143965709) (lf 85768350040092) (lf 42333143965709) (lf 42333143965709)) (node (lf 33539064487979) (lf 1044940129527726140) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 936838887815643172) (lf 16040911047) (lf 16040911047)) (lf 3309867)) (node (node (lf 1237015) (lf 6442975286) (lf 1237015) (lf 1237015)) (node (lf 50032947060747) (lf 1062926485121237000) (lf 50032947060747) (lf 50032947060747)) (node (lf 70926084186161) (lf 1044943972181000240) (lf 70926084186161) (lf 70926084186161)) (lf 3342691)) (node (node (lf 516119) (lf 115461539381256) (lf 516119) (lf 516119)) (node (lf 14027440272) (lf 1098987168514752520) (lf 14027440272) (lf 14027440272)) (node (lf 1693423836756607080) (lf 8560280150977884684358) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 107212853674012))) (node (node (node (lf 872488965) (lf 927820693310636048) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 891817740720455718) (lf 131403384971407) (lf 131403384971407)) (node (lf 942181) (lf 8707601874500905631764) (lf 942181) (lf 942181)) (lf 17249050865)) (node (node (lf 3154239495) (lf 138550143057966) (lf 3154239495) (lf 3154239495)) (node (lf 68723839311931) (lf 945866985240674378) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 8560181053094384680996) (lf 7181262891) (lf 7181262891)) (lf 3391803)) (node (node (lf 3959644171) (lf 1135039055815114816) (lf 3959644171) (lf 3959644171)) (node (lf 5167996941) (lf 891802890870751240) (lf 5167996941) (lf 5167996941)) (node (lf 9445818464107210014928) (lf 8560136024794692288562) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3342709)) (node (node (lf 2214830105) (lf 105012756086796) (lf 2214830105) (lf 2214830105)) (node (lf 16309182611) (lf 1098999263142838280) (lf 16309182611) (lf 16309182611)) (node (lf 9298289549712696230074) (lf 9003056054142271029322) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 786467))) (node (node (node (lf 4764803079) (lf 442392) (lf 4764803079) (lf 4764803079)) (node (lf 11289920813158002606098) (lf 1062942977796333610) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1925283) (lf 7453286327881157722132) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 114908697059469) (lf 138550948364346) (lf 114908697059469) (lf 114908697059469)) (node (lf 70922862567473) (lf 1098992671106433104) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429734148749317144652) (lf 9003074047650059616292) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3162439)) (node (node (lf 33537050976269) (lf 119854821277786) (lf 33537050976269) (lf 33537050976269)) (node (lf 114912858300559) (lf 1062942977795899400) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 8560235103986494619698) (lf 16577880243) (lf 16577880243)) (lf 3359103)) (node (node (lf 1351843) (lf 1062954524816015372) (lf 1351843) (lf 1351843)) (node (lf 1630359) (lf 7453223273088327909388) (lf 1630359) (lf 1630359)) (lf 114852675792886373586534460) (lf 138551552344118))) (node (node (node (lf 2885787659) (lf 119853210615832) (lf 2885787659) (lf 2885787659)) (node (lf 1548437) (lf 134148203995184) (lf 1548437) (lf 1548437)) (node (lf 15638241445) (lf 8117504222524730900500) (lf 15638241445) (lf 15638241445)) (lf 3408159)) (node (node (lf 12013723795) (lf 13825409102) (lf 12013723795) (lf 12013723795)) (node (lf 15503777927) (lf 1062977062656868447) (lf 15503777927) (lf 15503777927)) (node (lf 7584210991) (lf 7453376411968333201450) (lf 7584210991) (lf 7584210991)) (lf 3359067)) (node (node (lf 103914386137229) (lf 105014366601224) (lf 103914386137229) (lf 103914386137229)) (node (lf 5436465169) (lf 990889780730806280) (lf 5436465169) (lf 5436465169)) (node (lf 16980549861) (lf 8707854098070271393852) (lf 16980549861) (lf 16980549861)) (lf 107212852920344)) (node (node (lf 10846928735012479320070) (lf 945860935041040404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990912328639266970) (lf 8117414146134136815628) (lf 990912328639266970) (lf 990912328639266970)) (lf 9335178535360133824700) (lf 1080977171206242382)))) (node (node (node (node (lf 1204357) (lf 9664118800) (lf 1204357) (lf 1204357)) (node (lf 1053944579064422562) (lf 936838888822538276) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16980353181) (lf 8707854071681992327180) (lf 16980353181) (lf 16980353181)) (lf 1958079)) (node (node (lf 9887797112474236461060) (lf 1080949680529866780) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 94905178124558541550600218) (lf 936857580520210502) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 1062939679261065252) (lf 15503777959) (lf 15503777959)) (lf 3244337)) (node (node (lf 1237139) (lf 102261024358458) (lf 1237139) (lf 1237139)) (node (lf 12175328519691929477130) (lf 846758097832804360) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 111225898279995991999184976) (lf 1062960569982206000) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3309933)) (node (node (lf 1319067) (lf 127550328922120) (lf 1319067) (lf 1319067)) (node (lf 16107839632) (lf 1044946171204288520) (lf 16107839632) (lf 16107839632)) (node (lf 8389615707) (lf 9003074066341757288518) (lf 8389615707) (lf 8389615707)) (lf 1335350))) (node (node (node (lf 1409392645) (lf 1134986279256686608) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 990896932522786854) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13060808272824844976162) (lf 7453250299084138692628) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3195139)) (node (node (lf 11745239183) (lf 13825065014) (lf 11745239183) (lf 11745239183)) (node (lf 16980091067) (lf 1044946177043005514) (lf 16980091067) (lf 16980091067)) (node (lf 15906726059) (lf 7748542328248197529636) (lf 15906726059) (lf 15906726059)) (lf 3375425)) (node (node (lf 10537361555) (lf 1135026961187029068) (lf 10537361555) (lf 10537361555)) (node (lf 5436448781) (lf 1044925280483049480) (lf 5436448781) (lf 5436448781)) (node (lf 1153054011731804368) (lf 8560181060790966075442) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3424633)) (node (node (lf 2214797329) (lf 846753702135431180) (lf 2214797329) (lf 2214797329)) (node (lf 1728661) (lf 6051198665889813790732) (lf 1728661) (lf 1728661)) (node (lf 68727732019261) (lf 8707854109065387671632) (lf 68727732019261) (lf 68727732019261)) (lf 16107724912))) (node (node (node (lf 13355835527) (lf 13825064984) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 111063492804656) (lf 16308920467) (lf 16308920467)) (node (lf 1876069) (lf 8560136008302017871892) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 114358941237388) (lf 786496) (lf 114358941237388) (lf 114358941237388)) (node (lf 96718788228421268288176160) (lf 1044950575089516626) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 139104396091627) (lf 9002812839971183280166) (lf 139104396091627) (lf 139104396091627)) (lf 3260747)) (node (node (lf 85837127663781805736280084) (lf 105012756471820) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113813078204559) (lf 108856349163528) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 8707854092572713254962) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559)) (node (node (lf 1351717) (lf 860278798225293332) (lf 1351717) (lf 1351717)) (node (lf 1794139) (lf 8707601870102859120652) (lf 1794139) (lf 1794139)) (lf 139105067049149) (lf 10939531328))) (node (node (node (lf 5033517067) (lf 10469507100) (lf 5033517067) (lf 5033517067)) (node (lf 2007189) (lf 936853737799548978) (lf 2007189) (lf 2007189)) (node (lf 1099008067021611172) (lf 8117513229723985657876) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178789)) (node (node (lf 1220629) (lf 138553095848026) (lf 1220629) (lf 1220629)) (node (lf 581641) (lf 1099008059235991647) (lf 581641) (lf 581641)) (node (lf 16175194343) (lf 8117504234619358806058) (lf 16175194343) (lf 16175194343)) (lf 3277149)) (node (node (lf 6936696433977169445004) (lf 12818186248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6510223437) (lf 891816085010481160) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 7748542346939895201862) (lf 2023543) (lf 2023543)) (lf 10939269144)) (node (node (lf 11745419399) (lf 990873288258060308) (lf 11745419399) (lf 11745419399)) (node (lf 1810525) (lf 8560181039900245147660) (lf 1810525) (lf 1810525)) (lf 1056863) (lf 119859854639194)))) (node (node (node (node (lf 1204359) (lf 113259361976336) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1044925280483532836) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 6125057704176870785044) (lf 778319) (lf 778319)) (lf 8658067553)) (node (node (lf 79174300680324) (lf 102266258800686) (lf 79174300680324) (lf 79174300680324)) (node (lf 138001260109979) (lf 1044943978019749958) (lf 138001260109979) (lf 138001260109979)) (node (lf 8121098345) (lf 7305757420083579682852) (lf 8121098345) (lf 8121098345)) (lf 3277107)) (node (node (lf 1261025489527685140) (lf 1135009369001033786) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 129206509461643) (lf 990873288056143880) (lf 129206509461643) (lf 129206509461643)) (node (lf 111225898279994892218925104) (lf 1062963868517138480) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3457393)) (node (node (lf 1269911) (lf 134148203995144) (lf 1269911) (lf 1269911)) (node (lf 185825116184594) (lf 990906273405468680) (lf 185825116184594) (lf 185825116184594)) (node (lf 16980599019) (lf 8707800062571324244042) (lf 16980599019) (lf 16980599019)) (lf 1335360))) (node (node (node (lf 172037) (lf 1080943082923098128) (lf 172037) (lf 172037)) (node (lf 62125695688721) (lf 105014769352746) (lf 62125695688721) (lf 62125695688721)) (node (lf 1876163) (lf 9002776801278559600660) (lf 1876163) (lf 1876163)) (lf 3285391)) (node (node (lf 11745222791) (lf 983094) (lf 11745222791) (lf 11745222791)) (node (lf 1564735) (lf 1098989372571549770) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 9002920925262728740900) (lf 16846250155) (lf 16846250155)) (lf 3506497)) (node (node (lf 12550627475) (lf 131949449314380) (lf 12550627475) (lf 12550627475)) (node (lf 59929625468941) (lf 936839987327189000) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 8560199075189475590194) (lf 7852679251) (lf 7852679251)) (lf 3539321)) (node (node (lf 6509830161) (lf 936853735249412108) (lf 6509830161) (lf 6509830161)) (node (lf 1810581) (lf 7453151215494289850380) (lf 1810581) (lf 1810581)) (node (lf 68727329366109) (lf 9003074071839315427408) (lf 68727329366109) (lf 68727329366109)) (lf 16912769148))) (node (node (node (lf 891803995751956615) (lf 983064) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1466533) (lf 115461539381296) (lf 1466533) (lf 1466533)) (node (lf 7852630117) (lf 8560181044298291658772) (lf 7852630117) (lf 7852630117)) (lf 3490073)) (node (node (lf 1543675923) (lf 13825065036) (lf 1543675923) (lf 1543675923)) (node (lf 1728707) (lf 1098993770618060882) (lf 1728707) (lf 1728707)) (node (lf 131957302051044) (lf 7748569350945473429542) (lf 131957302051044) (lf 131957302051044)) (lf 3211601)) (node (node (lf 103914386186381) (lf 115461539487826) (lf 103914386186381) (lf 103914386186381)) (node (lf 1071971074416656526) (lf 127550328537096) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13724936103172250681444) (lf 9003074055346641010738) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 13087211555)) (node (node (lf 1315106069256880132) (lf 860285395295158292) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 104576584825608357357895706) (lf 909804095509233676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141304224522429) (lf 119859854393420))) (node (node (node (lf 13624254603) (lf 131951865233436) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675118133396) (lf 1062954527366152242) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 7449927751) (lf 9003074038853966594068) (lf 7449927751) (lf 7449927751)) (lf 3309861)) (node (node (lf 1243008891927830532) (lf 16107110512) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 860241) (lf 76969035268104) (lf 860241) (lf 860241)) (node (lf 16040943791) (lf 936846584397054000) (lf 16040943791) (lf 16040943791)) (lf 3440993)) (node (node (lf 8117414155484147122316) (lf 103358321360904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 53331750395921) (lf 990895278289027080) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986798647) (lf 9002920943954426413126) (lf 7986798647) (lf 7986798647)) (lf 138551552344088)) (node (node (lf 1368229) (lf 1062930883168428052) (lf 1368229) (lf 1368229)) (node (lf 68725718605901) (lf 7748542315054057996300) (lf 68725718605901) (lf 68725718605901)) (lf 974959) (lf 138549404860512)))) (node (node (node (node (lf 1597579) (lf 9664659472) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 860280998456541222) (lf 61026049777679) (lf 61026049777679)) (node (lf 106390194929471084095471648) (lf 7453223277486374420500) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8658034753)) (node (node (lf 1171471) (lf 119858445107246) (lf 1171471) (lf 1171471)) (node (lf 9224227824150619963546) (lf 1098987173548294214) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925227) (lf 8707709969688055742500) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 1946378251) (lf 131948912312384) (lf 1946378251) (lf 1946378251)) (node (lf 1053962173196812426) (lf 747687700647411720) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 141303419347177) (lf 1062970465587003440) (lf 141303419347177) (lf 141303419347177)) (lf 3178869)) (node (node (lf 1564823) (lf 738667311078342668) (lf 1564823) (lf 1564823)) (node (lf 1990867) (lf 1062964968028782600) (lf 1990867) (lf 1990867)) (node (lf 16846315707) (lf 9002956974950468698186) (lf 16846315707) (lf 16846315707)) (lf 13825761358))) (node (node (node (lf 90169886736517) (lf 85767007469592) (lf 90169886736517) (lf 90169886736517)) (node (lf 1369155862660497424) (lf 945860936517435434) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1892547) (lf 936830091722620948) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 26939175837705) (lf 113262180548666) (lf 26939175837705) (lf 26939175837705)) (node (lf 516143) (lf 990906280049344592) (lf 516143) (lf 516143)) (node (lf 62129722712141) (lf 9002947946860493013028) (lf 62129722712141) (lf 62129722712141)) (lf 3227973)) (node (node (lf 14698373275) (lf 1080977167783559246) (lf 14698373275) (lf 14698373275)) (node (lf 100949364644900102929465358) (lf 891806189405683720) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 8117504239017405317170) (lf 16577896691) (lf 16577896691)) (lf 3391869)) (node (node (lf 303139) (lf 990896930777956364) (lf 303139) (lf 303139)) (node (lf 1728711) (lf 9002677717688710758412) (lf 1728711) (lf 1728711)) (node (lf 114852675792889672658419804) (lf 8707908158857985982556) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 113262784528438))) (node (node (node (lf 1677860873) (lf 113254932774936) (lf 1677860873) (lf 1677860873)) (node (lf 16443220147) (lf 127556167467056) (lf 16443220147) (lf 16443220147)) (node (lf 7852564517) (lf 8117477200926966628372) (lf 7852564517) (lf 7852564517)) (lf 3440925)) (node (node (lf 5570453523) (lf 983116) (lf 5570453523) (lf 5570453523)) (node (lf 5302181895) (lf 1062970471157170268) (lf 5302181895) (lf 5302181895)) (node (lf 1957999) (lf 936842186350526506) (lf 1957999) (lf 1957999)) (lf 3227987)) (node (node (lf 121506840682645) (lf 105012755791880) (lf 121506840682645) (lf 121506840682645)) (node (lf 5436465229) (lf 891810587452260360) (lf 5436465229) (lf 5436465229)) (node (lf 1675407239156768868) (lf 8560199080687033729084) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 927831143100301328)) (node (node (lf 1368103) (lf 909832138022010900) (lf 1368103) (lf 1368103)) (node (lf 138003542139083) (lf 1062926485121531916) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513900345131228) (lf 13087211596))) (node (node (node (lf 13624500363) (lf 837755299040804892) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 936852082962071612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6912794663) (lf 8707628904894762926116) (lf 6912794663) (lf 6912794663)) (lf 3309863)) (node (node (lf 10537312389) (lf 1135002771931004974) (lf 10537312389) (lf 10537312389)) (node (lf 1663051) (lf 936825693675814920) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 990895278289027120) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539297)) (node (node (lf 778273) (lf 108858027065352) (lf 778273) (lf 778273)) (node (lf 62128917192721) (lf 936857579513495560) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259515496) (lf 8707800060372300988486) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 878304192388087836)) (node (node (lf 15570616484) (lf 105014366699556) (lf 15570616484) (lf 15570616484)) (node (lf 53332555702301) (lf 9002920912068589207564) (lf 53332555702301) (lf 53332555702301)) (lf 2105591) (lf 9663873040))))))
set_option maxRecDepth 524288 in
private def p23602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10541e943d7882a0f5a19fc417067d199635d86648d731aec35c46a38d761a8a0c6c6fd0319198637e86608dab1bf436a46ad8dfa1baa324c6fd0c91195e37e865680131ab400446798d5a19e2321c6ad0c851a6e356869a8c731bc431c46418de21902371c6f10dc51c5e38c87168e471d0439f46e98e821ba2353c7410d4d1c063a487008c771d2431d46e78e921b9a368c7490da11a963a486a48d3b1d2434e47138e261c8a377c7130ddd04b6394812c8ddb1ca437646d98e521b62366c7290d991a3e394868e8c7f1ca431f46d78e761b5a346c73b0d1919b639c866c8c571ce431546db8e721b6a2fdc7510bf51c1e3a585fa8e0b1d3c2fd47038e9a17ea380c7470bf510be381842e8cdb1c04217466b8e0e10ba334c705085d0636335818c8ccb19b40c646598cd2063231dc665031904b632c812c801318ec00446398c72002231ac635001118ce31980088c5f18bc004462b8c5600220ecc1bf08ae0762147c2bb051d0f6620a83d887ab10541ea433d882e0cf219dc41706750d0620b83409d37104c20e44198826106220dc413083533fe0dc8cfe9d030b047404e75839639d2736c2c11cd9387e3128e1e9cbb129c72e4e4785aa391a717c2d51c5d3a6622d8e04851b0aec1464e3d85aa38f26f1c2c31bc5038e16080e29baf10346eb422b858608aa118c2c3046108360e5820c8423072c108420f8396083a18dc2d506350c6616a831885430b04150429b85820a6a14cc2c1053107d60e481f48427072c1094253839a094a10ac1cb04290ba616982e8863b0b5418e431f85aa0c7a733c1cb1ccd3a5e06d82471c9603d274ac1170e631bdc32ac7310ca9199e333818c8d3f1cc434f4e93809a068a748c4f30a513a3e36187249d1b19443924e8b899e13442264e89839a166c2ca82529d0f02dc059802299ff104c312841c9883310467f814717b53a162cc840d0bc53a0e16180af1bc5053e0d582a50242053a331c6bb0cc539de0dc8e769d03166c14d44218826108273fc4ef09da11322bec57d1cfb1bdc397c7310e5d39ee5bc8b05028e2c6258bce7b162e052c0a68af0962f2c5c0a38b029cf72c3c57c814916ed2ffe192833517fd39e673988789cef104c312841d1c420b3a73ac2d509721132739c8d3054a231214ec2c1053939c61298023041204ec14f4e6f891a12243084247838a091a736c59b053938663138e189cd70b4c24282e8853f0b0414f4e698582166c14f4e67897201fc109422f858608ba101c1c300ce080a732c22b1cc713ec27b844c9cc3070c033820697fb2ff47308325181d39861918bfd97fa0cc45fc4e5f8066396a72ec1c300de081a72dc45905b11b0e37886c29cb3037401a8df30dc337b407946518de219420ebc1bf0dc21c4c33a81d69caf1b14329c6ad0ca539561988333160d394e30c82cc9ca3115c2dc84ca9c9f12940e180671c0a0814726c6c90cdd392e348864a9c9301bc10246918e721a42069c8db098623d2067c0d30326033a140c2bd0501387e15c8e1e9c8f01dc18d4e4589ba008c09781a28d131d243444e438dea19763a0865c9c83165c2ca844c9c7f21c404ec3f511b1026604c800d013938f603b831c9c77345c1928d089c7338e41938325180d38e66cb833517e938de25a831d063200742ce844c9c6b2e6c1928b889c67166420685e49c63048c1eb4ddd81763772717c077063d38b62ce83a307d138ae5cd833515fd38a61988333180d389e60183351b5d389623184ad09ad388e20981b91c3e107c710c6b70df71bf437d4e1f83720b4270ec03b01c2008a146c59302560a3270dc2c10b463866276861082f30b042d2861082ef05dc0c781789c1310bc70484ca9c2f036c07a4e158ce218f639d863c9c27166c3084e1182da026a707c6270bbd383638586729c17177426c4e098e121ce43804e078b6e1572702c1bf00620762701c4a3098d380625284c69bff1afc385c7290e1537f62dc855c8c6f18dc391855c8d971b2c39c86bc9bf71b2c39c866e9bf3117401b82d89bef147c28c86109beb037407a4df388be07626f8c1ad031a107433287490de537be06e83989bdb19d4327c7130c9d37ae08c8de98b0a379e32b86fd0e693796278852c9bc713cc1174de1857a04342ba82830b0a14c634e87490e55133616a8de08993133421284c88a5714ac30085309bc312e403f831c81c7168c14d40e181c603840d14ddf8d221ce438f4ddd89fa0d5a116c2c3045917a627e835a8bcf179c2fe85e88d03377434046c78e721b2a316c62d0d8d1b2639c86808d2f18dc37046938c6e1a5a318c6310d9119f633e873b0d25377639c87089bb71cec33e4229858608a2341c67d0e761a0a33dc7390cf5376634a86858e521a12323c6f90e32191a26ec10f0222008a26cc4dd086613621d2c0b1015a008c1d283e907ce12d418e4dd78b32375609a83e89ba7028411980c49ba314b4231852e8e7b1a943a4873c859f0ae41674dcf8322065c0ba4d67832606640ba4be797ce2fa41998d6697cf0cd41988be683ab06fc0ea4dcd8c0617f4099829c9a07340c28485031a01340e681850d1ad137266e48dcb86e20de41b2892a9b9320c4498837b105920c61b7837306be20c26e3c04d00a2068a5d7cdc71b92009c0158bae9b93371c585803115e1371e014802f006a2bca6e2c1b90599) (q (ReplayFast.packedGroup 6 0x19dc32880f5029628c2730c6a31e8e27ea518c2691449288633b81d4814b03d42ae85a90149023e0478a3105f625aa4aac1411cc124a615488ba8b671a8432b8116811f1a8c4fd8461011d02960a082c102960ad4512408f8d4627ec047803503aa19dc2d98a3514420292488c2b310dd029632886a313f600d439f80f501e6069c0df895505820adc161856b1252244448488ff1e56048408686a1031a029c0528638944316cc51a86a313f6023c01a81d50cee1b0c328873f01ea0ed404786a313f600d4517840305b1240e29c8a2114451cfe06e80db145a3d5c51145b38d4627ec047803503aa19d438986770ca219bc34885b31446036c29c82470aba1a8c4fd80350926156c07986151bc116ce35189fb011e00d40ea86750e2619dc3288493058209545108f57144a28b46fa873f0aba156c2d982a91bc2240a7abc2c101d703ac2a682529e9f12b42694e618b520ad2510c2c10a6614dc12980eb1459023e4e78267011e09645114a1f8e161312047c6a313f63d3c519845b144a074c33786c91eba28847a78a33144a1a8c4fd82c1058626840188e61113222ec50f808f1eae08dc7b04f4f944a0b0445d8f5b1e9d023e35189fb08b63a647ab86770ce619043858335011e0aa42654f618d4627ec74c86730e16116c19a84c69ebf0e0c0684f5d858222ec7a78f5985820b0c7aa46a39442095c5118265144a09b416081a1032a0b0c0fe8f591eb6287c14388a9112e212446288bb046606c479588110d46187c06886ff06ba10844604f5b85820b0c7674f59946228d451286090c1e180c2948a330bc214142dc88f89eaf0b04161849f0946085403f8a289cc30a1c2528e608c7f18fc3394f5580ea08326f6cded03a93d4e29e80df072d3d460ea855b0e2619d27a7c287143d3d3629c855a9c0f0e0c7034f4b857616443804f498d3a1aba2a5c1cb039208aa2a3c54b0a8d17162c885c49e8f00d40e84edf81523b7a7a2c697085d3d0e2ff860b0a513d0609f85a507d13c1630b8f04823f02ac0568022810b021408f81509e7f189479ec1b706f6108279dc40102a13ce620186629a0f0bbc6834f378486154413b46638552198a79ac6f70df21cbc38b85850bee143a799c4211e561a8c37f4f318016026a70ec07503963872797c0750135034e06988f09c8706b409183f51c863a6a796c8b51e5704342ba8282851f1cac09082a90b220a3a794c85311e222cc24b8de09e4f06cc08c4f25821a3c72791cbfd064e0cd46d14e3f898623ea445ce3f07fa0ffc1f8888a907f3c8c1fe8401107d3c8e43183ff10853c861e183bc9e3f0d6c1c24f1d8c3a3b160d98ec49e37002c00a809a9e330b0409981a29ba304cc14f45a38bfa167c2d18dd108993c5e02f8eea9e2b13f405d83589e2701d4788c4af04213ba61588ee8851f1a941474f0f87123bfe27e8efe9e1b12dc1094f0b83020a3a784c1191e0f195c3504f059d36389c2e145fb8d4617ea714c6171c513c0e743822e9e030b5c16a83e69dff02ec1174efd826605ca77dcddd1cce38da77cc19906ad198e09085910cc6054277bc19907d538de05d8e368d0f18e43434edd85823b7277ace271d353bce0cc80d09d4b06e47524ef18266080414f4eef8dd21bd2776c2cf02a23b4633086b69c8b024c722413182423b42097c12f0262008a768c2a91da13bae08681188da71ba43694ee9826639a2773c12f01f605ca388c5ff0c0a1792321c6430e213b965ed832317ad3b8e2bc86109dc30c0476fc4eb067d3b762cf829d0a8f151c3084edb8066023276cc333064e342a76bc5a3053d3b56303829e9da70484768c591051d3b3e257820e9d9b06e431284209d97186416785c50d631c8c35840c580be0312764c6fb08313b1e0db805f1d8b108439881189d8708a411784f70425197609081510cba1bd420d4ec18b260c041eb4e59859a396408c4ebf81520d0275ec5a507d93aee01d809484a3167c1284eb9815a0342128c13704a20a8275bc0a90c753abe27382351d5e3ad638e85128e8b197433346638b8a198c3a24eb381620342714ce29083d3ac609a83ea819b06640664e5f8b1e0f5a2f6c45b1d32383426545179cbe144a288c5170bda1442757c1ab1d553a9e7538ead8d6e1bec2104eab8c460b3a754c0af04593a9e31282ce9c87390c0a84e49815e3922752c625059e3a8e710841e9d431c5c28a4e9f865e2f6a74ec077013539c60a88e43083d39962cc83ea8e3b1ae438e4e5f9ca6108272cc6570d6d394e37d871a9c9313cc1164e3789fa08b2718c6970d810f562c783d49c531714713c7230de9388e35b86fb19fd386638086f29c2f06343824e0789e20d626f9c0a3018937c6279822a9ba7073473843a581560e926e2c4131be11d461618e64883b187420e474f88ae381a3a6c45f1bf91d2e15c8e228e9338a47134747866a397a2cbc5971c311d0615c8e528e7f06fc72c473b894e392239cc4151c611ca601a8df28e33117c0ea46fd85aa38da378c0371c2d115622a81d483a306fc0e842d185720b42103c1c3040d08160e182048dd706d46e9441f8826107a141c2bd050507b60e081ec83d307040f441eb838207aa0f3c1c103cd09fe15e827e84fb0af413e4221857e08820e9c1bf03a509260e282488d770ae46e242cd85720b32165c2b905950b2615c82c887a7) (ReplayFast.packedGroup 6 0x66c07782770e4e0ed40b9469b84921a6c335472794063d644fe8287058221b445d856b08ab0aac463400981aa002450040498662396a004c99d0582099c13489cd143a036c01b853900921c9432880f50282002415a404988ba00dc160855d0b520ad40a0816d01ea284c327874f0d82286416c832b064613645068a090a4201dc2568a15063a0bb40244009943a14e422e803701b60a8c4ce8953011e182430182b70b5215747ac871f0e4a1c9c4fe86910ca21b0c123824901ea03cc16c810d0512069c004863b0cb605441f7832b0646177c5068a0900ee12b44b3831d05de01261a18a048013070403580490011097617c896683db07a4215824681ab07b412b80d504b6287206ac1ed04ae267406a80e59eb227f206ac1ed1eae095c508853708aa267412e80e5139a0b04129800f01aa006c01b8021039a28fc5188a190e7e0f3c1cc86e50ca6276a518c1ed1eae095c508853708aa267412e80e5139a0b04129800f01aa006c519855d0b5237f43a78a30947f284429b8a330aba080404781c10c12183c0cd8a0907da129c52b86c1085e28fc6fc847108ea12ec1908a151eca283252bc5a9006e193c34b80f5073205041fd8411142528fe04781c10d8210bc6fc847108ea0c942268a1508c62862519c0370e4a19444edc0f50cd3050404d425d9eae284429b8443146627f412e8a1913b628fc2ae871f0db60e641e78e2f141201bc2538668947f110c21a85a909b5276e7b58259139919a63648a3313fa276c047425d888628cc4fe8f57142214dc04784a50cd2001c7b589cd04ba280c2dc855d0e3e1b244edc9db040919a62218a3313fa129421a843d1eae284429b8a57139a097450185b90aba19a439086e30e160e6451f8e5094af110c7ab8a110a6e295c392855d0b522a4252bc53714ad2a4616085b90b6e28c65018a31142519a604781c10e1e19a426284750a02127450a4a578dc61b0c1cc8df9147f0f3c1928e2f1411276e10c89fe8a8719ec0f5445588ba07b47ab82c113b6150c129826104c6035450884551399276e12b8a1c88ab00dc213825f04c2280c22a89639ef6192a22ac0f502960ed450941ed88c2115412c89db03da28fc12c845513b607b44cc8f57152226ea0f6cf5712c607b45678a57152300e47bf4a5784b62ba24f3c01b001e025a4c3c015012d14d616c8dff098d07b60f68ac70072075433b865101ea050404c41ed80723d5c121808f05820adc4f3842b0a6614dc29a825312ae035412a8a8103aa295c4c3866f0cee011433d865103da07ac07980f5021a0a0410d8115028a3d8a4f3c0391eae07547bf8675130e1c4c17c82ef15762a442428f6515a61d3412a8a8092c700e47ab808f03820b044f3825b13f214dc798825301aa09544ec81d512c619bc33b8675008a1b6c31586c30e260e6416c874d079e0c1c4fa873f13bd3cc67ab89e704b627e429b89d3088628cc4e88039011e070410c81d50cde1b2436d873b13be38bc56bc3cf07252b1e06a8f6c954f006c04d4a9f888610d42ee84da93b700e412c84551eae276c4dd89991efe28fe12d89ca93b700e47ab808f13b62a7c0ea866f0cee19d433d86c30e2637e47bf8acf130e011417782f915222aec2428f651f0209545698a810e9a0c942158aa703d628b410c8a3e953f096c01c8f57011e07045748ad7132a037402282ef05f22a7c56384851eca2bb40ea866f0cee18ac32886c300c60b641928ab7068603d417481411e61276e4f889631eae279c12d89f90a6e00e40d0819501a20bbc4ed84851eca27d40ea86750e261d3412a89d89ecb118c7b24f819efa295a7bfc1d51efb14dc06e866f1ef71b6c1cb4dfd8a6e37f2481c9030e4d28ce16082c31465115612c84551eeb0bec4b1445580723d5c22a866f1eea0bec4c38f798db63dde06e8537072d3dd617d825b13293dce16082c3095e28ca706ce0d098d3dbe7b7866e92bf00b4019895e9ee3268c51689b292fb25f43874f6f8d8e0c324bec641145d023e04781fb12f93db606e82c11eae094c2a18ad69ed7036c06e8a011eae28427b4c4ad1ecf118c29084d69ecb148424e49cf85820b0c10789cf04193d8e34f86589ec310ec269497d92fa023a730c431152f10ec26b40e5858203941294a359bce045a512c4ad1c79263621d84da92fb25f4512898c946701d410a4a25944a0bbc54b4a2f80ce022a4bec2fb144a0bb44be4a2d85820b0c515c4b900fe0852514c66f03a5289e20b80a9031918e631c8676944b0b0c511c48f13f701540fa49cf8876268600a81f48e7f12b471746a3802a0252047c08f145e1a8c1918a29066626841988a33095a0cac5158e3d06861cfa351c6a313f625ae01c846105b21b14481c67903a91cfe51382ef12d5023e04783b7139d023603486770c820232052c3430999023e047873f014a28bc730866f0d2219d438986a313f600d433b865101ea03cc7b08903146a096c511853d076228b2047c73f1cc219bc34886750e261a8c4fd80350cee194407a80f31ec2240c51a808f04d22894152824904b6288a481c08f0356240c2ae855b0556186451282cd0d66095434f8a231e56091a7b0c6a308c227ea7aec5dd146305b415a40a58d4627ec0df8a31146a1ca45188a3512061a8c4fd845f0e7e00d433b86750ca21c4c0524a318e7e1a8c4fd80351cc2))) (q (ReplayFast.packedGroup 6 0x3e5e14f8dd10276026a7cac13304b60a727c9c1bb02dd3e461a28e3c8bf716442fd4f8f8a72036c1244f8d8cf611f27c5c6071efa23e412d88d1053a0aac09988769f13095c14e4f87815e3e160dd80ca9f07036c7114f818e5616027bec8f911860a9c4684f7b8c0e0a6c14e822500f608427b8c225041d0e960cc83a49c2b00ac70a43d1838a0f422d1c6070b45274619289d09e7706b479d4f17835e3c5a757c6231d5d3b1e1bd8ec69c9b06b47264a138066284a4cac2c1132928060198a00842b116410a4a27857e289a770c0a91dc13b060958ec0883b104c20e4f6d8c3a378239dc1c30e751ca60df87288d77189435d4e078162381a7b5c79f06c61ea27b1c0671ebb12941024f579d860832798c4810906184276cc40b1db13bb62ba82809dcb01d4038822c9db30e746ea4ed38c16181c2a78e7e9263065c0c88170906f121c1744831809e068a413c831104e20ac1b3892a904f0dec1b18826905b20dc1bd837906de20b241bc931106e0dc4415493186fa0dcc4984d7d837602b40d14b8397060be46be4ea188ea07aa6bec2fb05de35f25c1cb8317320bb45bf4b8385ee0bac5c14e8d8162068a729c1b1022d39460e482d3091e3902726c3f51d35392e27a844c8e9718943a5407d80fa0f8418f4e1583aa38540304e4380ea084a712c6010c0e177a711c539048d254e01a89529c2718747214ded837e1ca4726873a9bb700d40ea4c3d829616ec5364ad3888610d426d4acb8386086439d4ac780ea084255dc10301312a4606f853d0d352a062ba870094e312bc1094a698372189471182d087a30f4406f8a6894df394c28943d187a21c12536c53713fa37d2534c6970c69295e0d9861d1d3628fe73e8584941305045044a338a721572518c32509461b7c34b86cd0d820c3c0008e5a944301143154a1d82da178231bc6370d812636218898c94270c9c16c41e183c21b12508c641144128262d48410940b0ed42f04a038e5e1612500c33305b127f6746855c93eb179413485de93db0acc2f149df93be0b424f1ce530a29277e75086b493b308640f548d991c2236c1f988d88b8f185c2e349d78b4a04fc14f49d1894614d622c853493773b64772499d87fa160473e8e9a93330abc73649958c4e384a4b9ce4b049103360c780cc92bb012c0f548ff8bba23fa4aac59907c923fe25784da8e9f12bc26b474589720c7a371c501071d1a160348329011518be2828c3c88fb11d402281ea876306fc37286790e51091617a8ca8810b02140ea41ed9bb618ba0f4c05b01e5078632980f2822710cc218834305d2005418e40859bb619c2035c00901aa00e4230806b04ee02144d58999135a036c0ea866f0cee19cc33c86910ca21c2c07a814b048a26fc12483b10a7a26ea042c11308c200e40f089d903aa036c33786770db6194436180f505b20eb41da8a81010a2a0a0f0c03908c2075433b86c305b2194433786c90cf2044c0f08f5913a20a1c72e89df0c12066c1d683b507d21cfc0f641e18ad61a4416180db01ea052c1da83ad159614f41248247050e0aa41528a4103c223fa089c4610072275c53481d50cee1944089814b03d10ade12486f1055215720f4c3b514e5044e07a80dd075a29c2042c3f90e0901ae00480d500d626ac4cc89fd140101ae0048461007203540358269010a044c0f48a730e9e29d40ea86770d860b64195832314de3da453641e984d23d6415184610072023c16180db056e2924532821903aa07a444c867704f6194442288a501ea069c30f82cd01ca160215bc0db12a9044e1608f5c810b118401c89d713f214e47ba89f103aa19dc33a86c30e260b642ae86e30b5213644ef85210642278a035cf5908c200e404781c1056e09a403589d712a227444fa89f9094a14e40ea8f750cde19d4336871308fa11e42ae855b0b5616c4036c7010e561612035c2691eb20a8c2308039011e070415b89ed01b61a14524895d15da075433786770ca21b0c07a80f305b2069c1988995008a044c315806b00da1d1404246859eb20a8c2308039011e267452281d50d0a25ca4cec2a308c200e404781d50a72036c0e0866f0cee19d434886510d861c4c37882d90aba1304336847512e626724f6c4610072023c0e08a7714f21ca47be867714e21b0c16c8331075629ca0f6c9ed066227d20f4c1ed0cde07542138423048e19f40f441ed8cf61a440f64a0184d2272a4fec0db08c200e44aa49db864a271a4e6c1ab1dd9255629c81d5058219dc33a86510e2603d44aa855c933b14e412382490aba156c13d8ed30b62161439786a892e714e406d866f0cee19d434886510d861c4c12382490de203cc16c855d0ab609ec14481a7080618540a8858512cf1cbc32f46e3895a118c71284db0a42177437189e292a737b407a470581be1c12484c46103a51c1629e83988cd7289c3824245850e3dc44d180db0586052c15482a5137e08544e385d9121223fc12281e0842b0c9425184ca83c3023c0e082c10586078c0f0866b0c56127c03182148e9f0bec4b94727800e0922371c32b13d91a1617d899081cb1ae439b400981aa26740048a010e4e273434280e48d2b1c4c386468584de287422e8a030d0a037c1d78a108d0b0a1c29c82490d321a5434886e30d0a1c7c2ae85b90b7628645098e5d14121cfc1e783db07322842393ca01032a) (q (ReplayFast.packedGroup 6 0x32cc30d8493046e13f47ea8fd909be143c38d86d50712301c5cd8bc3102a0c9c177833a9c9f08dc27e8fd5042e073c22781ff044a3f742828389180a393c6784fdd89fa073c0ff81ef106e0e247edcb9b1b660bd46bf4fd9919608e440b4b39968e089459c4fd789fa08940f7883719d13e9e24b8fa69b2b0bbc6c54a1f943e19ca5ccc505173233c401581d50cde1b2439d8e3d1b293f4e1778d7e818706dc21086470185257623f895c85030a04468881d0466228c40e80831ca713f447288d110aa0d9c05181b500be030c32286551e2e22d2140c0611fa6073c0ff8465050138960b68e24850332cc7d584970c363f442ba810d0b0a1cd439587370cae1a7435c8f170502204c12181b11ca60b3407782a304ed3f4e65981df1fa53f561be8365102d33a667482ef16853f4e24b861b1f5637847e8c8ab0472203a7e7cda5064e30427e6c1ab1f970aac3a04a2f870a033a508c031142228ba669ccd3167137ee67682f519e5334e1778cd2861f37ec1874fc985d202dc1144fc787560f3272cc1b11cb13f1603b8096979f2f3c1938cb49f870cb41978bce9f8315d47df4f499cd6002c7a44fb1827e0a827d4cfa9196a0c8c6604f9581ca0b326f4c5751bd23c5a5c3c0b31f61045630f81b1022918ce5c382ed175504b609686329e930e1404d80ce995702bc27e8fa2994315d40868e16992706c41b18cbe98f7187458fc1b308411a8e0fa800b00a22c7a162c00b0d45018603081dd058a0a8c63d88d0963f2c7c7464c7b91ee22d442a8c278c3e15d40d882cd0d661a7c3978f2b03be07fc2498584984b0d847de4c1b821a3b1260bc68303d52cce1a48b2380aa0ba258fc07302ae026a33ec1bd034518f642582351089141e6558b32848f2ca41778ca0848b042c46941e7919205f611a889a822b3cac7a482cc821708d44524061858a095413381dd0546137c1228c2503f6018428485070216215c7d5884b108e08d42ba88451f4a04542368852822b10cc0d281ab193620ec1568e428217137c151826904ce095412280610a0e142408a8c2918362c2c60b853902fa08d40d882cd0d6619547298109021505f661084df11a622ac1778575021a30742c283490e6a232c32b86d5068205f408b411589be0a8c134826704aa091403085070a1204545998b23163e036c29c863d046a06c416686b30caa0464085c10d0216091c33e81e68c7b234c4558f25119d045628385090546091408a863d059a32fc359872f11e61614326c575116518f608a88d301e722ac2ba846d119d01866138c93166231ec01b80db008a0be47ca8fab01e602f4326863d00c13e5608a8fc10c463e527e0c8d31f5a22aa612c2a304ce09146618c250a0e3f0442b884b108e15d40ff81df0b0a05ee39587370d3a1ae4141817b05993f0666185090a0e2cbc0ff811503be3f046f088ab197e22ca7e0c50911a632fc4794245892e14144698235114a13f424981ff166207bc41b82449f7f18742364a03859a280c3594fbd836232fa7dac1b908d93ec603a82289d2b3a542104fab909608e43ff4f9f837232fa7cac50f0e3a0b327bec40f0131326e64d8ec9833a032a70cccff1c421aea65fc6251d5a1aea659c8d3193b08e440f4bcd8b2638625e1cc07017e2e6a11bcbc3046e08d44094bc3913208e44064a3f82da02622dac23910410b165e182c51f5511b651f8420858b0b142da88d108da119464e8bcd0ad223e25e6c6070b520aac7be8f9510ed16d616285b519662f32342c6410d092f3623684650ad23ec45e64cb3858a16d4232846d0a1232ec2198f9119660c942b488e0993710cc218860f1f36032c74680af09fd31fe7da88148b6b11b42328c9d098607fc30388c9046a0aac153889b10e231fc45e42c58c0e18042f081dd19360b1447c85b50b7a16e459988f705f2161c39a8ec911e132ae1778caa858b141c28486070c0217840ee8c9b197e16e446a82c51f3e23ea7ddc5750b093ea6192833119613e7e47a84210dee1cbc2c28575117132fe283850909be2ccc65f88d511f608d417788a70b0e13f439a88e90daa0cec19288e0997f33140fd8509197e141c30385bd1f7608d411c8f9f1f6e3ea27ddc8d30b0e1cd437d8419119d3ee612c816e9937077430386010bc22c940168fb905f20bbc4e88c9b192e044c64c4fb98a12141c7dc88d511ea1aec0dc8eac9f73142464d84c3119208d444d8fb789fa0e127dac23911913ece1b588e49f630cd44704faf82660a727d6c61b1f4d3eae0ee8b3105f20bbc65e8ca906920e127d4c433086213fc108880d114e02c403a82ab019606ec4344fa78aea143c2c287158e5e1c527d1c1bb070a03427cfcfa31ba23e7c43482ab114d3e8e7d18fa5114e0a9c44b4fa5815e08a27d1c821054e20427cfc29f033208a27cec6f90e2e143a63fc2251ba12f0e5e18c7e97cb0c945f24f8b815e3e060dd80d09787141421988dd03ba3e745e185691f153dee19a8325178d2f0e19a8325065a2f0c64c8f9119352fa61938be898ff31fc7cf4c9f80ea025a63fc1dd0aa2327c24984330ad2096c7c58c930a1631fc7bd81fe87a301a41e84c7f886631fc0ff4f7191c222f415388c898ff077c7b88c7f050e231442488a91e5615d434e8f809f4321a411a886e9f3f07747cec49308dd3e6e0c7819901953e666d483271829) (ReplayFast.packedGroup 6 0x234c27e80bd042e33240d98dfb0dee1cbc3414cb3842e33247f081b9180e1bdc39786211966125c7dd8fd09fc3204c7d58cb3042e332402f8f251fa13f7e1d183e49f1309947c44fdd83be3e927ecc5e1117135ce73c8e431f091a0e310823b11561a0c3458d731f1a3eea7ebc243053915360e682d70a9a11327eac7690ed611327e9c7b30f6a11327d9c79f0f4211327d6c7a90f5611327d3c1590135329e1778ca68bd70d7c46e4587839607247d245838b0e17ac2c14f9d903e08cc4524e4f9c9e206a7b7c6171edd3e461fe88c89edf0ff420c4f4980f20842477c8a711c223a41af88ee8da73b043698ee091df181c26f860b11c223ec47a88e90c3a06cc21086f30da23b8475f8edf11de0b6c17f839d07da3cb60cb83cc90bf0dbc1b1885e9deb3bd42e248d98b5223641fb83fd11d51a3634688e306be236a346c36f0d190c36030849b061a14ac23584f108622c8a186c0610a36126c0ee830c9d8b2ccc0ff48d7855621d2346c36311ad171e1fe81b30b8d19c6346867096472e0c59181fe9d8722647de82a3054e0aac44b886902660a741218cbf112910362068eb09d472324119889a913b232c119889c9ca72114119884a9c9f233c11988a09c73205c40a8361103537ee30e84209bcf0bec6784d9587560fb22e3cef50b8d2e1e5c38ec29aff22d46bf8f2511ed35fe7d9881c9aeb2bfc17d8c048c5b0de43164d73821a186c7928f270a1a195c39a8fba99db06ec7464ce791f221dc669c40105563862668c40f0bc5332604288a109fa0d944714cbf821a3bb219cc49703720ce249bc3ff126d32ee3128ea30d75326e30e8c9a99571abc35d4c9b83663cca603c62108412f0e3108418971f186c7d34683919e212c0d9868296ff0aac45c49fb916622bc1b48f9e8d07212c46788ab1196234c31083691e65018603089fb0d052cd624b8c0693f7118c23581ff03de13f441b838517051a0e3418907846e31fc40e46a396520bec65d46838d06033c64d835d034a1a8c363c84b108a08d442a46a380c211ac23181ff03be1b1c46888f10c4a1a8a363c4bd09be1cec19c849704891a0e219806108d6118c0ff843109fe11a434146a388421bdc34f8f2d11ed1a0e4fd84d90692032430786070c021a0c35185e28d07182c7e3811103e918b624b83388a1f00e416c44bf9fa62e6a1a2c9211f5a241a19cc6211f3a1082042c37506d202140f3430d8ada11ba140c6251d89021627e88d680c3021403088f711e223740e7861d06de23440dc84210dee1a7c140849303fe077c45a8f2b10a90a0630e846d0aea22d2079c23f0d1a19c40e94085810a0d7414080f3010a10cc21884ff068a0a04287835d00c2113c1868c9b03ce091424b833908ca00e40ea84bf19550ce65d48b8f06522c12186c085086610c427f834506920a0419c850f06ba02f4030844f061a2b1c23281fb0c5a00e40ea86770ce61b0c347868314522cd410c8b408a1f02141ae82810a1e03ce27e80f3145d143e030844f010a0d7414080bd039e10cc218860b09fe0ce41a483450a1e07fc23286c7158e326c0c88bc28d8f1b1c316450f83f602141408433086213fc030835d061a326c0f38191068a0d243058b7e897f125c30d828103ce0694339868f0cde02f403081bf089e12fc28782350d05143e467850f08d932ae5c88327160d2f0e0f38b7f85de2dfc7e38bfc96ff0cd41938d74967308d4450408585020184067808506ca0de447184fd0e77228411a88ce8d8f00ac0ea86730d1e19dc36182ef0d061b1c10c8a2919cd1b1e66886c719911a0e30386011142226c11d84c31f3e229c15185e08c5b334c3168b4717222e1410c895d0d061cea316c02b008a075433786c90c5a2ce4170c47f05c12ce66768acb1ae903ce03080f3050128a61928e5a81e73edc042c30d03f6124c21984310c0e021427f8ac7016203440d2818f0376091430d8a29046a03ca59bc575115528a65e188a0810b113c305821709fa02bc5c38cab01a206445148f4916722dfc59b8039010a257259cc02b03aa19dc36182ef1f8e01246bd4a2997360bbc7a48d7e861b073c219844f086207fc514821709fe2b1c19c8b3916663e445cc8505061a2d145c786c7894a01bc01c83251ede0752186cd731bf6113c01581d50cde1b1c252806f064a0c325ccce3905f6365259cc1cf03fe10c44fdc9fb170528a60e781ff0866113c2188b9916663e4459c8ac7197e1414514844f1bcd32fe2278cbf1c732e141768ba8967310cc7c884311666077c2278225167214145148de78056075433786c91bce37ee1778cea9bcf1cec6b9c2ef1ae528a65a28a29171d2ce62198f91089e32fc59c8b9114531cec3648a28997f00ac0ea866f0d9232fc39d8dfa997f369417a8d74973310cc2188607173213fc56388a1016203440c781bb178721a444c81b9197e0a8c152829f112d2e660e781ff0866113c27e81ef044a20dc5cc8fda867704646f38580850301841408bc30676207427e8c7f914608cc4684bc387120184140833b11ca10cc21884ff00c20a0419d881d06ce113c5e1803903aa19dc3618e53017e38ac72d4c078c3637822a1c5430cdd0cee11b84fd042e10cc2278fd50072075433786c906760e2463f84bf1c72133418e8063016608147eb82288e3708e440a450f8ae215cc336433b9c9e)))) (q (q (ReplayFast.packedGroup 6 0x1cc7d346ad8966084234dce6f03e9199e0a9809a8cb3063c779464d9e3607d231ec199054117ee1ff8e188b1b1cf42e2458b88262f3472643d985ae3d043f843d387fe39c21d4c7150b050e7e2798cc8868328d42c2430d873e0f3217fc4f31f6d0a36156828c8563124c7dd428d849a3eba13ec48716650916751881483cf0ea42a740a38432226a042c08504fa0c34303860109be028c42a88450ed21dac42b8853109613c473f81b9109e079c41d828d0c3a104c15f885906c610843798ed910a2211c2c78a8083cf13c4427884b037218743b4876b1cfe181c0f38f9d10b1079e669884a8147021413e830d0c0e180405188f70f661ed44798e7f03ce21e4122828d881e15844f6424589e2239c46988fb048a23141538c9283cf229427888e711e6234c31281b30f661ed473f860703c623ec46f83ff06c23a6c37986d11dbe3b8417f8f3311d9078e4798cd311a504760c88ec88147021413e830d0c0e1804051811d11e2233c45087a90f5613c430f81b11cfe238c0f38875081e15842f188db05460ac416688c10d6e1abc35686a503c623ac1d18dd683c70c040958593051a078c1ec41e789e2238c05487a90f5639fc0d8861f0572181c3008563116604340f385e305460abc16688c10d6e048451341e791b613c447184170f561ea41f7840911d6048c18086670cb21ba434f83d31dda078e1c882431da5047605186070c02047415981458ad6334208ec1b30146021413e830d03c6079c2788145023a21ac4398871021a0d841a0411d8a6615ac278861d036616a413e86070c02047415182a50bc60fbc2048e9b0dee1bcc32a869f0e5e1b442c5810d0aea3eec08b8eed0b02114406d82491bbe15722c5c895115e22b445884ed86c23b820a2c4ef09e213b415c8fb31bf604342c58e7f0f161de47b580a90289162e15c878d0ef61e7405483610289079e15c81b30826021413e830d114621dc45a810d0ad63f7415182af0d76045446186af0436048431d41e38c3a06cc468886f0c7a1bdc46483ff1d35047671c8fbc8147021413e830d09be028c47888cf0f521eac47a84f10c3e06c473f88e3082e047412288c1054e0b34357864d1e95047620b8533119e06c430f82b911ea22843d384df10ea0aac16686b30d6e1abc34f872f116604342ba81151dda289c7a5870103c604742c6869b0aaa1602051c0a3010a09f42fd81bb0206079c7ef84f111de09f40dd810303ce0c340428c7f0c3a104c26f8cab0b161e4446c879499571874209878f0f2623662ba82a71955162e042827d0376040c0f38fdf09e20c3463f8e7f11b20a9c454868d0b15079e09981e698ff18740d988d111aa18f47c88c7e91b3181c73f8e1911b20fbc65945fb810a09f41868ce709e217ec45c88d510f6229c47482bd021a02a47e845fb8c3a104c26f8fe50572334c435877b0ef204342ba8e7f1ae6090c1268eed0bf621b26b9c7790ef635cc73f4fe58c3a06cc437863d080231fa7f0cf4b0d5d236646c8e189fbf234447c88c3054e38647ecc3fd11b93f46346814499cf339c4684cab9e9632aa122c133055a09127d0c13b04213e7642683ff06c2107c37986d11dc23b7c42882ff1e6710247ef4ec3833a034271cc4f10d1937ee3c8878f1cfd31fe37b8e9a913b0ffc46e40a384fa1cec051875b9ca61ffa39dcf9d11a5028e13e8e4f010a0c34051881d0eb61d642788e7f101e38e42c5c10d03660d066fd86f70d3e162a0a2c61d0366104c6fd8f9f1d2a1bcc0a2863a814709f4727861d0366021426f8c7f09e22274051836b1bf61bdc379872f0da20d0439d823311563c946b0c2f51f751cee0d98dfb0dee195478b88948c7b1a7c3cb8799115639fc086858b9dda090c6b9424589da181c14e829f039a0934108801f1cfd021613e80850c79079e30382ad1ba23f840b7408584fa09147f1873b0aea186c13e8501061a181c30081b30b163f640f38fa1010a37ec37b872f056616042a88d6083cf09f42c58fd90a020c342b58fdd05460abc7e8812103ce06cc08682bd0c360dd41ff8f331f7a371410d88988b1706cc2098575021a0af430d827d0c0e137c0428dfb1d2a3ccc37b86f303821a7c3978f4b0e023bb476185810b16163406d81e30aaa1a6a7f1c895046a22aa26ac4a909a93f862598ac69cfb39f42c14fdd8c0e18046b04fd991aa08d44534fd1917608d444b4e4b890212726bfc23510d135862f08cc98952135a23ec4f91c9509f610b827d199202f411f868b0cf613cc47884f310aa06cc27988f70c3a13f4472821706c622d47998f250aea11f42364cc989e609f442a84f311e213f4279881d00be35fa5f4cbe91ac132ce1d18dd4867304cc4cc427d842e0c34664827d0672233a341c8c1054e23d219cc85311e613cc27d849d09fa238c20b81b10c460ae4303860109be22cc79489fb0aea2e3c0ef872b0e6e1c0425e86b9059a0a8c2d781ff11ea09b42f0427d8c42085c66486830372301c37b872f04fa211c4fd885684fb085c66486830372301c37b872f0d3e32cc2c3862109ee13ec27e830d1fa20ce47cf810d13f609f46b9c6070c160e7c2b2854e84fb02bc121824d04fa35cc7ee49fb892e3eea19cc1b9180e1bdc39786070c02137c45b89fb092e0ce41518583097a15442dc8fd89fa33f4c22684971f761e42341c84b1966) (q (ReplayFast.packedGroup 6 0xf1c1a7867c8907120c2bc844c9b1b36347e34eb589e2104c79886110af20f142268e070ec13ace7568313082e104c471492b882e104c4954ead882a104c47544078dde101a755c4ab095a0f92253c4ad08990c4620b841500de129c1884e719ce238e26fec03b1bf939b620b84151cd93a9e0b48eba9d2710542098e929d47105429b83929ce339c473bc2f905ee263a738c46305f20bac7388e7708ce25a44bf80391c620efc4c44e31882a14dc7188e5a9d2716dc2024e7788c6264a718ce31072539c6196899280e301c403b83568613105c20a84a3061139b6034830a9c730be44cb4e298292101a70ac41501ba0e52709c103013537f60b38e9c9bf716e422b84c4997706e465d474580fe1d12247c055091d379e15985e69bbf371c0fa4ca79bbe0bec653448f891e0ba26efcb2f05da2c9a6e2cdc50455372e22f8f508a9331c41918c628a8b15242a2861085230a447864dc58166084a36cc6d90d7d14fe2a0853f0c2115a62b485f70b0936360ce83589b0308e41864d07810605ba682c38301623e020b8c171010601aa668c45d0de214e44fe4cc5855a3742245c48b0c2132d6798849c8463072411843a9892e0ea42b4c61b0ad130ee21e804e97eb10c47b04b5585f62d525f7c4b506312f0e30385fd0a51217630d837910b90d160dc83448597181c2fe852c81ef126424d8e4081e3188c75a82ca800703dc00180f08c7318e40e8487f8292053461d458b90fe162a493c6210c2e249a5b2c4571bf90bfe2cd82fe91df186c4774b4f89d63afa146c59f051910362cc840c933b18544ce4905920a301a461c8c9118621c249fcdcb06de0d7c49f4b4385b22cce2028b238dda1afa582c32317e929be3108a6f17852bee3108dde954f04840548dc489f713ec18649fb9b02233a4fac4fb1d55278e57d82ed16091c7617d82ef1b1913ee38e84fa911f223c46849cd88ba3312492c321065a32d2490c5370a722d92007c00f154d245e29b855c8bd717ac17c82eb169d17ae2f58b529223244448acb5305f63452488c2f705f22d5a472c60b1f8d1f763d5865901a23a3402747a7808a385239cc73916ae0bb45a7473985f6341a2efc5df06de0de43ee45df8fb20dc43f944ef89de2d1417b8b4289df0be46f3434986922de417b8b7286930bec0a2c2f91ac5048e5bd82fb1ad1018609184f109de018430386010ad605142f085df069220dc78d80cf0a3a0994762434989e6182c7e381910f5614741a445eb85de3412289cdcb0bd62392244c9170f4d0d26132848903fe1dec5998f1b1f35048e0a2891100c224541f7835d010a180430384df0c160e1439c856b08120d242f085131f8e0a8c3a5811d10ea23cc0418122922b181c30089f49223033c04180850c02018430384df0ad61ce42f085df05460fbc20485131cee23cc0918874920b18844f1465d917606b432e47398c0e1804157856b0bc10bfe157829e824706ac30f82cf139a1acc091812105fe1cbc4fd89148a270a8c15782b30f4e233c46988d10c363a6c37986f90dce1c5c48888c9117623341ba85931c26144c19487388f4f20f43d348c3854a22f2447c8c310ed0046008801d01352176603849713c515a624b8514861b188c168427f8aea09fa17fc12302422412030c30d05fe018202ec05d023113ee3118512861b12a403084f309ae13f427d81dd08c62c8a030c061028b0acc303860102890186030851909a2146c278885d0f56033c0e381db0136005441b830c89ff118c26b406180c20acc25486070c02135c2b48cd0868b3ab470f406189fe12a426b806106ba12f426f888f068913fe254892109ae06ec75984fe924312a426b81dd08c621760ff80cf1e361dea28bc2ef17dd0d1642e8345107a187428b88d090bb2174492892103660de431085169bbf29bc20d4dd78c4a3a9a447c91706ba12f426f888f0c3e0b4435b86b50df61c5c289842111e1223e26f888f1bad36066c0887491870a944614d81854a230249bce811f4239b2447c6b50e2e377c6c08625111e0de4289488f926e223a6ebc9171bad377e35b86b50df61c5c67f8d81929624cc3118d809baf0b4431188f69b0f0a944244d8186e2144a48bc83d036206ac420487f922e0a9c155887e922f245c152888c9ae710242ef43d3836e0f4a5fecbfd06663c8a1e9c08707a535960608f0899cf040c0bb458d8b1a04c2659cde11957077c0ff4c93880620aa63fc10705052f3639185be9667183c4578e9303e92a066c082ef17391f562ba87d4946b013c1e648ed8aea23b2170c04b05c111b60db846c8fab187c7da446d8c3a0dec236418585ca015a061c61d00be0dec763818501851e56008801d012914362868f6c86c71e541b1836f0fa908860548220944f0c8c1998bfa9407100477a492382663ee414e490f88d2134a441c61f0599162e441890f0552248a15dc2bb0b1527b66b285051ac5247e2618e2891df187430f891e91db187c50148d9815a015a458cfe10e8122be028877a907b06e40d681b310791ed62328e4a89ff10c427f47ab83223b0a186c60b079a0c3416b8e7e8f4f216c0d388828913120424481fe868b247c24b834489ff10cc27f47958fb60d7c3f2478d88060fec496477b8c1e181c300869a8e7b12c418e471585de361a374c0b107091aee03980710345013e02782e88d5f) (ReplayFast.packedGroup 6 0x1c9c103494d94e2083c03c822e862f0c5c1ab4947815e08ba4a2c0b109e20e0c1ab4941895e390a499c6271d2124ae0428528923b12d41ef831e922f0d0c247443d887a10d424e4913879e1d12486c34305d113ee11a84fa8d03132c3408e5c92070484154815083cb1a440e0853901b619b431581e51c4521fe2a3825290cb11a426b4803837605ca2b4c61b0d661ad439787170ad1199615e810d0cc91fde1f8830107af107c77783d687a70ddc1e947f59e160a0a3b9c7f5182a0cb460447718ee61dc401147f5865e0cd46db47eb865e0cd46d947db895a0c7a3ecc32f064e2a8a3c1c4470872136a36bc60507991ac622084390939149e196852688a71164229845d1b851a1622989cc8c7f0cbc19a8cbc8bf300c40ea863f011117d671f88f68bbf10ec219849c8463072c11841ed83da07aa2e0c0bf0115167622d8e0d1d31162e34286768a870b0c44d454184b2341c06a45278e920cbc1958c0e8a0706c40da880289071294265447d90fe2ec40a58bd48387070c033862a8853117c48189168733037429b8398884b019c211c429084a108c60b8204885307541a6866f08521b24102434d8a8607521a0c0bb091d0cee20081ad1e09062673f852e827304f409c40e58826039420b83410aa217e40bf81890bde21944a082f9067503961a0834d01ca11f430085fd0bfe104c1ae84830fb21f6c1d683e706a20c4c171894c89070d041a680e508fa18042fe85510bea05fc2f7841306ba0eb41da83e71e820fa46ea89e905aa0c4c0cc84690ba2162c4ac844d0fea1f3c3fb87830806120a072c527069a105420985410a062524313891d01ca2512281c5270b3a1cdc35c872b0d3a0d3420a817f0312104c48e850311051506293859d069a0d042a885f5082a06242f784130bbe189c4a48541123916761a085510bf217bc2c045418e561cb434e87230b82140e15182ab054e22244898dcd04863bb448640e5868215442fc817f0bde140c28480e48a4f105420989468907170c358888288fb15941a043e786a6253c1ab43518b3a0d621a6c34d076a0d021a6c341082a104c1ae834d0fd60d441f382e30aca129c4ab43e7868215941a6841508260f9c3f587ed06ba11f4495835887cf1b5c1a04351868215941a683e7082610543f587ed08fa0d421f3c41508262544496435188260d3420a835d12650d361ae834d07ce0efc241434d869a06641a885270c0a0f041f4434d86260d04209835d12b20d3430286070a8216646c684390fb2136c4ad4d8d85aa0d044a6c56d08990d361ae839d07d2065c0cd834d0c220f141ac46e19e8e00d406d86e08aff04fc2d2829c81cb0b44072857e8a4f02c40d0819d06ba18446c682d305c60d04209835d129a0e0423484650a4e20b26c6c3cd07c60d4a4f4c32b13d1256e195895b0c220f7c4f4c32d15c1256e196895a8daf119436b495989f20b8c1ac46d785ee1b5a4abc92d06e237944a244a785aa11a42534951868211a41968321156904e609c8022929f06641a783ec92873b44166493386ae24ae058883306e624b23f2c35306aa182c2cec19d079914c60cc83ec89070d4c1aa86071ded0f9e1f283e70c0e3be21c8c13f1d790d061a08417082614c4241839112860e74204895487230d747388341090614c4209839d0b3a0d5c1a9819905a60f9c1c884090fed1676241839d0a620d0417b8e7108261804303860f09e20f9465a84090b3a24d2241c34105ee39c420b841508260d7449e8867128e120c1ab86010c0e183c2788085196a2982298c34105ee39c420b841508260d743f2893d10ce251c2418355077e14c2241c413082a105c49e80b11066017c2414531882610543f58417127a1fb42f7835506ae0f14303847d0a9e24341218fbb0a6232fa3f2c9330826105c17b839d0fca1f8c1a08e7106ba24ac49f88270b3a12641c0865907d924ce1ae8e710682104c499835706a602c41698391129b1d841b987d8926739c41a085a905ee38e420a86010c0e183c278839d196a2ac45688ea309aa28c4573459d86422ac21c8c35306ae0efc171819907da0e062ce85a108990d0673b841307220e0417b8415125a0e7420983bd10c224cc077834087230cac1c8479588be16ec48b439187020cb41978ae1138201dc3ca8391077a00ec70947958e7e12b41c089591ce22b341e083e31bee135a1a0c5f902fe06242f783408db302c41ac46d785d62a622efc92d06e225121c0c4130702105417c82f710ce251c241c5f902fe06242f78dea869b182c1a683cc8703253c71c8e711d660f841ef82d5082e104c1ae83b70816102436c8ea30dba1a5c36b86c10bbe140473b894d12a21e543ec838109063ad23cac951065a0cbc4fb899b1bee0f142418e070f29253673b82d51d6638e44a783b708121b6475186970d82177c1ef8df9065a0bac17c897f129a0f146fb89928bbf0bdc7388e3906ba134c2ef895715ce27cc1968df892af1274725848312ad1b6620583b7129e38e422e83e107be0f6c75982f71ce20d7456889e9006e3afc36c849d1c96255e2428d8c8db30b5475f895706ba1b6475ac0bd1d693afe1e282eb15253ad62788ebf1b191b662808957082e104c75a851f15aa0cb416c86d90701253e73882f71d660f7c16a831d1c7a24ac00e832d065e27244e2894f090637dc20484d29d7f))) (q (ReplayFast.packedGroup 6 0x72c6f843698f16108c1b683690ec10db63c5842306fe0db43f1436986d21d7a23ac2a70f2511ce3bc82a50f2508c60e681cb05320a6c0cc86070461108e05d84fd0461012e025842288930acc3c1444587f6170a21fc37507fe3a9221bc1cd03960abc74042dd85ba3cfa20ec9e91f49033600980cd012604ba20cc575021a195434f872f022e32fc2c080ef1e6d0f9614e8299096e2b1a1ecc0b11ebd0f5e03b8eba87ab0f5419583211a150f5668483231a250e5e4908b6d0a7a2e821b1c47d188106a60d681ab035220921a2cbd7066a343a19fc62313bd0cf623184d286770bbc1768b78860b18941a243018c0e178a16fc2fb19d50b7632386ea85af108437986d109d90b5630b8e9a85a715d42c042cd9a3e0c9468542858c0a178a130c0610a59087e6078e2719fd060e5ff8f988253105c1eb41258c360492084c3611c7100865c082ed1745004e0098128803f018429440139c1a004c1ae876b003e1e4463d86f70e5e1874166401f9c1a004c3b5835d1e4a1e42009c10905a60b5416b87e51c1a18740c18363043e124c0098c7b0dee1cbc7dd87c10f7e1ef418080199ada0bbc5c440138c3a008400c801f00261dd43b6877107e2106437b872f1f75087e1698b8283d706cc74a41878e6210720c1c4090fd904a62248437088a10fc7e94127855a3bf2092c4971bd1042670687b90212334c3cc4109889210dc222843f1faa1ee430b826105a60b5416b81b302121e1c08183bd07de102c74d87df0fde1bdc379858f0caa1a7c36887c5024a1fa40938e1306b61fec26f808515f5049e3e280b11e2e1d92092c36f021a1d5c0d987f71dc20c040c1812502520cf419f82dd05be17dc141805d03d904260d987b90c2e098416982d505ae042432a86f71d360fbc1de8103050904263dc82610366185c20982d305ae07ac1de83ef1d361bdc379872f024e1b9c60281190efa1d540838181030e042420587bd0f820f342c78e5f07aa15bc3808305067616042c28473072e15547a241eb81de040c08b810d0ef9049e0d9861708260b5c34f8127067607ac0868575197e3eec79581170b02071406d845108ea011407780291bea0ef432583ef0cf61a443368e9b1d42087c37984e91e9507ae30b812706760b5c3be8103077a0fbc20587bd0f8207ac06e802912c603d219dc53b0aa616020f5c1b30c2e3a6c37986e705a60b5416b8117020e060472f83cd0602182c3df805f06b602c43ae41278d3e06cc16982d7024e045c086877d02060bbc62941278366185c20982d701de00a41de83ef1d361bcc37f81eb01b203d43258691024e0cec0958129043e1d5402d862a843f15d465f89590b01049e16a82d70722102c3bf87530efa049c5108f2a83d71b9c1f7802905aa0b5c1ea833b0722102c3bf847b0efa3d2c2c28cbf0cca3cac10f847301b6010c0f580f50ca219fa19dc7c1059b0bec7dd42618aa209843bb87fd0366187416683b51b1a1fc419d8e9b07e21f8219dc6f70e5e0cea166c2610ffa1ddc2a88789076a0b343cc433b8c3a0cea166c61d03660b3419dc5810aea1f1a166c7350e6e1bec35c8e4d059a0f6415287cc84c309841da86170aa20b5416b833b07ca1fe43cc883d19fe1bdc37a86ff0e5e1c8c35c84770f0e1fbc15585c288ef3f2c2df433b88ee3c043fc876b0aa2162419d861703663a6c37b872f1d661e1c2dfc58108f715d43be44778c0a0b4c16b8f2c87af13ac335426184c215441da8d8d08f636340778617089210dc00f8445087e004c1698fd50f4a06cc2c78e9b1e0a1bd4151872302ee16fc71180970f3a1ebc70381bb0f4205cc180836102360f5a130c3b504c2040c23b45af979a1bd223bcd8d0aa209b423b447b87e60ff43eb44778c2e112421b8445087e0b547ea87a50366163c1f98e9b18be308c37a896b0e460c942df4261877209a4130433b86763c140d9876684c30b4c16a82d704c23134142ce710f09098630b855108260b4c16a82d71cee1fe46378c5f18aa39fc14284770ece1e040d9858f1d361bcc37a872304c216fa23bc2d318aa0b5462f82d718de185c2a88413035a3a6c37986f50e4609842df858f0f4909864f585af09461164192896b1846098462481c5152211dc23d87009cff39fc3bf8eb385561e6273fc2a70f3139de16982d505ae39c678083e5032e1b5a6ecc53d1bb13976058835a9c97188c11a85148b87163c30c85c29bb3037c124c2870492376472e4e3f882a0e6a212c0310849131e2518325098d38e61f886d28ff31e143fc87889c47130c3ce4955864a364a3fcc7f907ea1fc23f6c2d505ae25523c2c78507f610043f647858f0a0fcc3c04191832e06440b94e1385a60b54278835a9c1b112421b8445087e3eb26f5c4f106a5363609a8f008bd302ec2f44afb86ea130c57d4d0791f6334c43c4bcf9ef62f3a41bceff106e08ba681c5d30b9618422c6c2a90b1932761df83bc982f17344c64ae595ca0cd44e14c0f854e1712604c335064e2aca1f1c3e3077912a625484ab0c2130160868f2697ab398c22684af04592ec625484af1d512a8e77f873d099a08aa18bc0b5062d27b64698c9d11ed27a677f84cc939b340c4f647eb8fd630443f5832d18092536257894c92b701a404540ab816202ac18e49598a7209224abc52b010a136c313852e92a33b9404d4727850e) (q (ReplayFast.packedGroup 6 0x169a490c6270a511aee35d809a890f121c2bc8750803f189c00f483d832a0684065483184ca07fa375c5fd0dd520a61e387fc900318a430845d79cde377a2e7c5cf0bad1fe64e781930ff11ff606480c703451fee4e78f9b1f0a06ec3fccf490876377a28bc9e305f6145a1c8c41107560e423fbc59f08991fce771857b08991fc61e083bc8fdf06cc400436187fa0d823f6cbf305de2c223f4c2fb1b85079e1c081e68fcf31cc17d8b1a8fcb00f464f45d78bae18423f1c32718c51f865de8325176d1f7e0b281bc8faf1f5c58c82ef18ad1f5e17d82ed1621084e109844304a512d625a86108fa70e8407647d1929a08aa3e7c4af08991f3607684748a1b143464d45d58b9a1754308478f8f1e0be41758b6e87a301141e844f789ee1d4c14682128f97018426a47c9832a068406847c78ad60e8407e83bc8f8b180c30785288f8725e417d8a868f8327f407a47bf881e200a3dec1330f3d0b7e3de82df167d1ef617682ef1689165626d859508991eee17d8c108f730e841e647918f722de43c88b728f731ee46ae82f31ac51ee63db879185e20bf45b7433b86761e423dbc2f51ab11ece1ab848f17051ebe07c811e8f4b12a468184da8f433e6c7c9479f80ea0f94106479d9d02038c3b6479988220e046ca4797821a06dc6b28f2a8f2706640c981728d471a8c17b82f9165d058e0b18159034501ce06480728eab14fc2a3827680e700ec3aa80731b8d1e466ae82fb16dd1e3e6ac82ef16e51e2e2e8853e8b4700742d1478983ea377c0998f1a8f0f10c421d89568eff146478884af129a01ec3bf4785931a07d22d1c5a3053d1e062318a9709391dfe00e849908c6147c76e844c8efb17fc305852c8ef30f342ff86050c1618342968cb48eef116c22f8c768097086402547758062256a2cec4a30b390c3e251830e8d031294340413b827604dc011477188c63d3a3b7cd7d1e351db60ee84da8ed738ec19683211a1d0e9620583a48ed331ec7108e1e8b433584602453186261684298835a8413082409d8ed50459143e230850e8ecf00d422f8f7e8ecb0c7418d84b507d11d5606487548ec7116c0e9414f83560a944a1814e85d3199c17445f9828e17e23b0c01b04251d7e0b684108eb3117c51941e19bf200dc0f046e7846a27d231bc82f07e620a21fac3f5080224ba21ac443086a135a1f1c00b130d0f7e1ef83e28897185c76343619d820d8437386f31edd111e1538e1888730ff465d44378a72115c2dc84a50aba1c7c36486910e4d0f4e22e83310b6e18dc72d436b84a609544eb409f8eb2007404f82b30ef2027c3cb84370f26048400e82a3089610e422384411f5a18941e9879a813f1edc04f875f06d61d623afc759003a0a8c2258439088e11043cd8fad0f2e0ddc1fe8ea482e3066c0ca81708ccf014c418421180fe12e410846398172008a2c5c0bf0056162c74c448b807601ca110c4eb044105ee30f80a10aea05ea039c0730ccd06fe0df8638890f121c245401380262f523aec0131e050e0600983808273004c09c4189802606223abc0131c8904be009812e81ef004c07b411f8026047a3aac0131c391d4e0098e628b47004c2d1475180263a2a3a0c0131ba51cd600987508e63004c72043a580260e9226ec01309b9008e0098022889b004c22646fb8b6e132237ac5391b951bae303852e8843066c308421f8c32087a0d6c1ad0841111615584448d0b139c725452786ba149a33fc5991ae519ae22e8a008c8f118434245038372140a31ec1b51b0117ee3128926852301d4148431789ea0c5a2fbc0e513c9171e0728a548b8703944c245bf81ca2b0a2c7c0e5158115560728a0e8a7703944dc44ed81ca2b12274c0e5154911f60728abc88f70394564447781ca2a3a23ac013042e027c7434473857a3282210c61714050db630b85c686d306cc4ce4279855a248a050c61f1f7500763cd836d003a1ea4050837506c21eb4682879e803b10e400e8501038e0724220849d03fd0076050836d039a072c13c8e81013e007422387930f5a34143d4879f063a1e6c2068e390f4504ae058835681430da43ac87970842105409581b5013e028415f87690f66187c23986b7031a04343c7442184f21084313836d0f4615ac742447384660b42210c6b1038e07240ff438b98f6106437b436d839a072c13c8e810ef21ea43cb84730bf61e6a1b5c2330f2d0da60e681cb04f23a043c94279839a072c3cb87b706d209e4155829902661de21b4c7b70f2e112c21c844708823f543c787b30c32071c0d8874108321aca158c0e514fd08762ba810d057e1054095818d19421a8410e828284f311d43cb42318c2e108204fc78b0392072c7d2809f0f16108c1b6838a813f1e2c04f82310b0e0da413c836b06da1d8a118c78b0462161c3ac423184621eec3c5809f0462072c0e48df10fa218840e381c90ede1f4c63d86f704f707fc39782b08463027c0db878b04f608e46eb878b046209ec11c81cd039633dc1438cde84f70db43d642318f16027c11881cd0392072c2a58df10452181c31e87ca84f3108c0e481cb1be21f9a118c1b70472375c15182310f25027e3c584230fc60db43f984e5082e07340e481cb0b0e152c114876106d2181c04f819905421f0c3e487cf057a07340e481cb0472188c0da8cf719be3334144828b04f209ec70b436d8392) (ReplayFast.packedGroup 6 0x3d412080d705f60a02012c01103f6033c0fb8501017a2e0c2478a23128a085c7c58e9d004a2444351823f0ce20742066cd0711a502a620688ea802304a474180a903fa00441ae83830a42033406c829d13f6214c15488b281b30abc2cd856b13f9033624d849900c2189c1598e33003a03dc4fe856304de096c22687a106723d5425d40118cb2098426780cf158e0bfc3e487ab0ede126c24c801110a622cc47988cf184e046c4fd40118cb2098426780cf158e0bfc3e487ab0ede126c24c806101b2046c00880cd0539046e3d58659019e0acc0488093003a008c22680f9049e1f4a06cc36f0d1a1e6c066ce0701ee121a054c12909263a0c0fe8499093603341ae83830a4a14741ec814100ba214c45088b311ea23cc46788e3057e15d430a8c271f7606c420b80a909d60a8c153872b0e6e1994460869d0e02046c65f85891fad01762c881b3074a06cc30c8be51f3e3b3415186f7003a1cbc02e8fbf0716160c2b788b90b761fdc5ff405d9d9a1bcc36886f70caa186415c81b308261ec445b88e711be23ec0868c1b01523b7c77083fd088e07ac31d805d00b60c0c06c812c8b23211c42587d510ad033609481fd092603341ecc48915822fcc5db836f05ae0e964558fc111a50b5e30c8f9f1d9a341c15186ff07161ae44358fcd11710aa64798c27119d097e36988ba835b23ec15388c4824f2bec42540cd819e126c3e4849903761f741ec86590f5635f42498e830d1a03343d48853114222cc47a88f3119e2f5c30a8de1184e17ac1d0821905461de43bf8ce8819b033c0dd83d90d1a126c3e484990fba19643d58d7d020603343be82cb0ef23f1c76c83a1024e0b5c5eb85a10f360fc43d140cd819e06ec1ec868d0126034432c87c90f5635f43c189851e26097c1d284ab1ba2033416b83ef0b4104a60948e83035a07fc4f1838306ba189c418801f00c2095c26789370f7a0a7614e82a91156226446488d310de232c45d82bd021a0ffc30e8aa6855318947668f9f0dee1bcc5b78e790caa1cbc36882a510d621cc4638868853b212c5618f9e835b04a40ff86271062007c135806103b6071c3df8197033604bc50188d882530aa4741835d070607fc3ce8ac10912076c4188257035a1f145e188b1053a21b445088b311ea21d447188cf11e6230415f810d024218642ba8591025122c60c781970d763e6a436c5a110da23241ff886e835b095c25e85230a361db425780e3035a1ef64fd833b0f86280a3cec2a90f3a22cc1c18e8303fe23cc2ba88f50c2a228447184eb082e214c0dd81c7119e076c418826b03621e84063809109ba3c6446082a711611e7674182a906ba0e0c0ff81bb038e076c418825704da09ac3d080c701221ef43ce8bc31f2e217c2d083ef1dce06441de8bd7077e23623cec35d0706148c28d8ad30f3a217c2d083ef10061fc42d345a18366106c37b86f30caa1cbc3688bff114e22e446a88fb11d22d3c30c85a097ff06cc20d86f30da21bdc39786550c2e2dbc22388ab1132234c46388ca96df1bcc36886f70e5e195446288a9112e22fc463c5a1169d0aa674180cf0cb214ac37580831e262dbc0d281bb0542007414f81ff08d600f474e89450a5612f4569885f0312184c0d688db11ea21d479c88c0835b21b446a886f11760aa40d6486d90da238443d88e9118e0a94612486d99a621c4439886d054e30925b7c3d901a214ac4c6804f17052b06425885315822dba42fc84b10a62bec42f42d785ae212a5f9c8cf11e622cc46b8c268bcb189c2f24be5914222943ea889491af235c4674bd78122024c0114b3f967e23525eacc8707aa25aa5e6cac110952ede46488e119a621c25d4c1bb003a2e8c0638d669747032c0d18093025d2e16056801500162b4c6e380cb0136169e09a85a697032384588c2ab1f3d217e588885f19752dbe588884d06de32ea5a2c1ab05a12cfe494886e965f21e415588fa88ab0a9422a4851860a23ca16bc84510a6213442788510c4a06e416b4b1190b20ff44264afb90b20a9c42448d791ae23d2564c2a711812b1607c80ff0045186630f861911f52b0e6c3883a819b06ec08180cc95832164155883a8b4f066c21081330b4d25f64be8e0085e704bc1794a1f943e075255ec8cd0212232214bc2970345033600e80cd02e52a96137806a952f0ccc1978abe8af715ec24842f382760ad2178cfdb05e2362c17e8b8485e30bc41798ba8952305b474e4a8f864a3352491c2b504aa248a53fc4b7041d295619a8be494670bec5ac4a219a020bec5a64a0f92de0bec52f4a0388d609b413583bf078a1e941de47bd8f7a3d5a4fec6270bc127ae67e82f91699279659082ef190517362e684ab09b51fee7c387fa84c3189c13049e38c4e018429749df83be023c0fa8c170d350c86197832117ad275e08f8f84937300dc60c499d9cd617aa4c3c4990a321484231809f089a12b41ab88268b6704342d98f2a930b118c26d49799dc611322bec61d0afa3cf2150c2a105690e8e1d1841092c72dac1778d3092b711742308459198d12ee72384ba92b312a426b49578bbe2b1a224cc5905de2c6a12fc16d02ae059c04880930f561dbc2248023074203b412f83bc8fef0b043088e1b0fed250e07e8022890f189c243861085430954150492f86422fe2493c0910ead03ae07583bc924716947d845a78952))))) (q (q (q (ReplayFast.packedGroup 6 0x842113c2271e9108b623a87530459182e2ff860a874f1e341d3479d8342183c1ab404d86a60d54026877a8f37364c65c8cef1b6237b463343598c720d623c4c96b190d1e0e03d80788eff0944511429b892e0a6a39ac96b183110c639a82f705f22eaa128ce37086108a6154825104511d8663482fb16291d265aa8d1c88631d2424784311f910e9e49a83f9129104061d381008ba317242e88cb4874f0aa41d3822988ea08a23aec61d0b010e2677f894707111d5e71b87450bd11d460168037161507ce7cd80fb1f25014602881f28e9338dc24782a9187608a239ec73d1d3e344a39ec33306562f62080c229033206743e640fb81f604044eb4737809a0d6a172c3af05ca0f3231cc0b50c711cd66da82fb17390c0630083008c7f039c43f42858bfe0a122bdc2e30af501f603e863e82bf34ec1938be282ab057c0aa81a28e6300543ed42f592120bd238ecc0d064e3682305c6050c16183402e4703864e0cd46d246fd91d2232c15388be8c671c7431944b7896e0a543b0887e8dab37447b842bb8aea0aea369c81b010e21d2368c32517f50ba61a582e88d470bbc5da46678cce068c17480b5004501e633381a300f2008a34aca5305f225ba344c36f06e6206a2afcedd0abd0bae17582f9164d0dee40a837b11b519c65cc83350a2d199607b8e0e8c7f0d1c0d1463b91aa0c1447a45af8c2e16bc16a40b9822202e227acbdd05f62bda1c5c1b30715061603f84f4817302e40c2461f90260c1440d420d894a14d209ec61f08220e4409e820c8c3f0e4453f80cc8acf066402b45618ac2159c22646199cea3b7473345ad8646343a0b4c1690131169e00883868b433cc4226455f9dae11322acc0e704a5109e2af84270ab10c36082894285a30c3416888ef1295149e18288d083a33a242f141658a4e1d22012c02502ca07422cfc8f51592233a2c9c5a702dd12d67e184b48b231d146ee416586662c120adc16502b6068a2c4c4ad00f904e609c83ec8b0f33f468c8cf719be10dc68b40e982c2055c0d140e781ce03a22b6c01109b10c0e18184d8888f004422384d88ac71f8419a87e2863312c418c429b853631ea25dc4bb06620ccc5ef44bb9a3e0cd45ed434589760d1225ac63f179112c625884b4889f1cf4227454f8bb6243a2a5c219084914c62f98eca89f7174c2e5805c89eb2a8c1c144eb8afe1d1225dc325064e2f7a227c6fd0c21111e0308d02881b0af408681211d6d0fd671b8e670bd10f665ee8c431a4633e40a385b919a10e96303806105410e0e3a2857f14550ce646f884d11921da446d43218ea608ba181c4690ba2256217ac2f506460c9c5e542f5978e0ccc658428183620a0216ec2230ff10b5e00887ca85a70ffc1fa42bf8c3e0b4a15cc54b0eb90aa614e87348237167c08d420989ea14c2059c0b304110a762c3809e843b13442678011013e11320f6c593043907060e081ec8537186c79a428189ce13ea13cc0111f4509860088a2e849f0c84684832717b1093659788d284830dec16e42218662344a0f9c91b080222020e8c0251b260c9c6014025865600920dcc695098906b60d68bdf065a2f620d6c32f066a345a074c0e9034504b65318335134d04a600e811e8237093414d41198702153a075c0eb04ed03ce0798afd064a2c1a079c335064e2e42066cd95082102b626e83bf00ad01461fe83ff11090096197892e803f134406640139d7239aa008c011004a077c04781c900a2189c00f851b09a203cc05781f1015a004a00fc051002207ec00f40f3804a00441c1835d03be03cc42988a111e6233c47188b30c3e37840d8810d1e561a8432b86d502320bd45a740f3804a0d7400881df025200941ae80110a3601441c181df011e07247cf82a301e612340f98d03132a0a740dd8ba91dce2f5c6e740f3804a00440e4805103be023c268851b019b189c3a880ad8e623b8a02ec7f30c21014600881fb03ee077c04781c900a2392405781ef00ba3a44056885311e6233c5f988b311ea06ec5d187fb17ae045415380e70546373446040ad804a0d7400881df025200440ef808f00a207bc012835d03ee02bc06680cb09e63b940e481b91d9a1bdc34f80ad0eae0b5a056c051002207bc05781df011e07245608857108e2e8c2ba8c7e80bb085c00881fb03ee00941c1848f0a0202f45d884db0e72329c22780f280a3009400881fb0706123c0ef805100ba184c0568853114223cc46788e3116623d415f841709d604542ba8f2b0d3a1a7c39587030b5a0b4a056c011004a0e0c24781fb06ba07dc028805d0c262f0c0ef80cd015a10ec08d8129909622ac64d88d2823706e408d82d71581046e76686f30d123e7c1518129023609e45638dd082373b3408d8b6e82532114427885f1de20882056c01103ea02b40128383091e07ec1ae805100ba184c0ef808f0196377c3c48f1b026a217c58f8b6f0236232c55e889882373e7c0d682a701b3326c45c405d92561ce2028c01103ee077c4c681f5015a014402e885311e6233c5f988b311ea06ec78c80d79592045202ec025002207dc1ae81df00ba03360d281bb15820b5c0668c9b11550176012801106ba07dc0fd8383091e26340fa800b194e1ce4056851b0a46077c0478501017a032c5c28ddf0f123c6c24583c10d5e217c0a087d7077a00d47a3856d0cee19cc02e86510d1e) (q (ReplayFast.packedGroup 6 0x7fc16b8061012209dc0f78ea900f600fc3e283a38036092c538407b85ae0184754800b00220e14058817b012209dc064807b0ffa3c841e4844685af15b40bd42978c7e1fc41de861107860a5a168c4d9055e01844a08ea885930044464884d11ba06c428182c8852300443de827d11de1efc1c582910362233a148c27d11de0e2c20c88cf0d660b4213ec85111a503c6151801106720c143de815509ce03c4261863b0566122421f849710ba0cfc46740f1971e03c4469424d914a234c46f88f710f217d4757417b801607fc0bd824d04fa09dc06480c70efe01ec414427d9446071c13e8011078a072c400424d8e7205ec00581ff012209dc126817d0016077c1ae8290857722d447b838b11e10a46323801101022e64653863303a616e433a86730e261c2c3a68427085a15c44778f29098a06cc2828fbe849b032406380851d5201ec3fe8ea900220f0c1e483bd0f5218a41c284090ead072e1e283bf0b9e0ef20e3c60705223aa20d2c8a711aa08d447c417b801602440ff8f9b1f26077c1ae808102d605ec48b87dd01e60bec368417b823a04ba0b5cac1049a235c64d886b16fe22aa097c5e70bfe3f1a048c00b03fe0a8c0ef835d010300440aa817b1f3e234c4558b351095002e0fb8081007a002c235826504ae0b5c0488659025e0044401840f09b104be4a3865907ca3a7409587ab0d760694488801102fa0e44289812f1cf2223c4fd816b082631ec44c88ab1176232c20686f2825f358c17d8b72812311ac16b803d038e0242065c3ff0dd1024600884d90192024435d83c91a06032c1de409181220aec0974091812213743fe400b810200f40fb81c704ca095c0058659039619643d589110746200c6be871117ad0e8e32c879f010a004404d829300ee01c42898e3505f6205a0eec9cd02a9072e0fb80af128e2e1c3038f8882370044289400b84ae07741328081007a07dc0e380c70396002c08d8a2080170e8c04880c707be200c1de800b025d0f7e04880c709ba058a1d1c0850192031c008809b0d7601dc1e38f1e839701d47ab809b0266072c4a383e48237211417d811a87231edc43742bb802202e41c240cb87861aea040c08100221364040826505760ef4235801109aa033c26b84ad01960e140c983bf06b50aee008808108d6172c2e984d7199212b43088011019e032c1c2819303e70f141ad4081838e09940f9808105760d8c25d88708577020413285e7038e07cc7cd81f700220aec20e8257023e084414c8be7111e05ac59f42e79252235215dcbfd052700440428947023d05f600886c6823f23240be88dc8103099404081f71442071c0f98f9b0022095c1f6811f083a084414c888f092e39e208fc345118626641c8408183ee02144a380cf0756071c13281f3023a3e6c00881dd03b6095c0768081023e104431483df0c220e1409ec3130c15047e067811d002217fc1c283431f8d020608f808500220a4c09e84110c521e6406680810c0a008c17383a285270fbc204899905261f344fd8e79111e23bc0b5886f1132233445d82bb115505ae11a8869054a225a0aac01110aa23c47de88d0825305ac09481548bc3180430385e08e3b289c38e484599c2348c67c84371a4121062528834907f2eb41778d8e82f305e41fa47b79afe21da149c8db1192230c70c41c98392015401142139ac61edc5b9417b9166233c479817b01cf23c424b88f280f701ec073829304251fe630583cc8e230eac07645ff8bfe1814502871082371fe45ac40e381c6046a41ac457099637fc6fc4831866225aa412c2f905ee2da2411c1ff1dfe255a40bcdb519e236cc6a084371ac520362718d128f9b29545f446d19f9e1c0c36840cb8022032c06746e991d61f3446d4503892e15a2065c6e90195046e08d844c887f234c43c88f711be10fc47941b78a0606da404c503101206bc4124567833a03b431c43ed9a420f64680413987da159c09c480b881605da1b0c80f103e15d41b087fe9013140c0db885a900f208c534882a86c3206c52b881e84bf09143fd825f114e22841b0889684bf08cc12f47fb919a08cc44f47f996762d345ad843716951fde5d68331174d1fce5b5833116cd1fbe198832518bd1f8e47888f710aa3c9445a47e1952e26fc19589b6836f06dc3f747dd8fba2132084c811101a205c40c881b021220523e7c80f103e1f3c3ff421f9042204c40d821f10211f7646f88ad1936236a3e7cc9b10351eb61e284a88edf248c20843e987d2138a31bc40107fe20ba2bdc809100e0ff440544f99f3e0142271c2d31116221c44683f7111112462718833092220aa271c4e30c6d12461fb8838874718442488380823310441d1811889c70ff41f88834874f20fc42041cb8396138a175c76f07c5091e175824685a70b4c1d3404d8bd20132190c29d064112ce27c857a85bb066416e42278966089a356c1cb0f9d02b604f80110f59002e00580ac80e7273c03944f78022261a271c4f70d59138627084e30cd916d646a85b511f10aee27382ba8fab139448044d586021352293c52711e10c1644c830511411c6e464871b11b91f361fc88748f9712bc49b8ece8f8b3a243a0457f8eae15fc1fa47bf90960c1442947bd91560c1445947b193ce026477482528f5312dc30847a3810a08ac483478d903623c411c88ce8ea70f14681447593d2) (ReplayFast.packedGroup 6 0xef41ce83a10eae18e44ef873106b501f62ee87df07562634078858900fa377c1e481790ead01e612a809f193a288c02a83bf078e09440e587df05e603b403c407b80c203441c785230a3607dc13b80e70a36148c0ef835d070e03e43f8817701d6265403d40f9813e0eac07884ad01f2134427d40f983be263403d880b0eae26843ed40f18bd20d6c0cc8193033a1b5c2eb40e7944609441e287a880fb12b43ef807c81c3204c407881f184e1ffa068c061071e07fc12b80c983b6146c291809f070e12cc00f876d095a12a43d6835b078206642b340c784ee1d54129855f1cd2263205cc83b10ea21ac43c805f1e49026e30e838a81033aac2714061871e0964133835d01020e1c0308e3701360edc142409b84d603bc0ff81df0efe040c1d783cd0912041c39c87cf0e76394c2d9805f1e3a22ca030c387099e134428d809f0f96018477f8e51090d02061ae808104d6099c0ff81df0efe040c03d4061870e01842bf8f4880e706f40394081820a03f4081851b04d60964133809f03fe06f416e807300c101ee0b5833a80c301841c3407383920f1c3c1406186b615fc1c1401396b60bec691400f96fa0bec6b5400b8016003c0098f9b023a099c01180e7019d013627383a88027003c067800b04ce007400780fb0026002c00783b704ce004426c828506ba09ac0268e6103fe07d408e82e504c1013600884d900c209ac12c80ef042e251c7548f9b03be26643ee8e67076e3e6c05e89bb1cca1c7417a807b0ce6032c347823f0476142c0a788a9118a230428688488027002c133800f1f3604740098023837605d407c80ff0251004e005826b03fe077c133835d010205ac1db85e6801f00440268781009a07ec2498013001609ac12c800f003a00ec00880230376026c03a817b0172161a026c0130016003c00e804d0376008a026c00b0076013400884d900c209ac0088e6103fe2544326404d8016122c009826b04b2003c00e803b004606ec04d807500ee0a640ff81df0efe01340e681dd038d008e01d87ab01a21ebc35d40138016003c009810301cd004e00580c701920384135800f003a00ec00881ff091601cc3fe8dc7004601dc1c2877f1c6e22bc1ad400f84ce002e005800f019e004c3d080e786ba07ec0fe8493052202e6042894700220a4c055839107fe03c400880ab02fa06cc20f86f701ce1be2007c00b0022177c05c83ef002607ec0fe8493023619643d582eb001e208c5638e6b11ca251a007c2eb03fa09dc1f78011087a04ac0588163001e094c1b582ff082104ae00885df09fe07f40fd8fa50926144c73581cd02fa02ac0d9841b025e1bdc37c85fb01cf1c5c073411b80220d741c28eff052205f405581b308361bdc37c871701ce03c6477862111ed039e15d80e7083222ac342889481cf234c34288a48173004c00580b90cb21eac17586591006003c00885df09fe179c21e81fb03fa09dc12980e710462b1c14a85131c7a251c1f580851019039e32c8803001e004421e827704a6177c27f836b053e38bc303812b0a2639ac0e6811b052502e6009800b0022177c27f85e703fa0d7406380c90c5209dc1488085052d02ae4678b3911e1004e00581fd015607ec009803f019e0d7408e8f9b00c2251c15782b304aa0a8c00886b104260e14244815501e202040e587d31cba05f41c880b901ce008c1ff8e190c420c5444c88ab1176234c466821b03d9084e008811f0592237a055c213001607ec009808300c2251c15782b3054602ac0e585ea81570044149817d0722069c0bd80aa84270d7400581fb002601844a382af01060acc15180f106ba251c008829302fa0e440d380ab81ce0ffc65d865c8027002c0fd8013019e0d7405582611dfe03c2055c0cf06ba0a8c0fd8493002202144a3826101623e14244824d01ce13e465d8b371f7d024660583271b39004e008800b0bbe07ec04886590f560bac055801304262b1c05788370bd5004e3d5865903763a3400985ea8427196449183a51c5e04ac4ce40ab801602443d5865905d600442ef833d03f607f40428293128e2b1c10981bb01d205b47468013015624fc08d421383fa07ec04289470022177c5638293067a248c717812b1cd624fc3b7811b897e33a4547821906621e6a048c01106ba031c06483850022002c0fe81fb10463bfc2ef86b10172249c491876f1c5e327472e808501e101ee008887710f221ac41d850d10e9002e005807b0122046c109811b00c201ec10587531705084e12a81dd8bce10240ff87ab025e123c51185910efd073600885130521071e008879105e2223c284816a8237024403d800b023607320bdc1c702f507360088255039a07fc06786590f56077c51182eb0ef607d436c848d0a26084c0b587b917ad046e12a801103fe19647c581df03e218a426c82250236144c0b5411b8022136408d81dc844b377471b84fd08de18620eec1dd19f9039e07388b311e623b4467420b993a2e0a0e3c36f06e223c20bdc8db06f22372048c091001601ec0ff8a2317050246005827700f6033c00882d1001607fc0f8807b015e09dc2378091055e018477d8ea9099a1eca048c0cf038e3e2c32c829d00220ad41508629041608944bc407b82f600447308435001607fc16b8061012209dc1c2807b144607d472e8015002e1f6c108836a80f705ec00884350016))) (q (ReplayFast.packedGroup 6 0x14cc2ae4167974a0bbc6c44105866216b203acd290b6e3492004c3b701060354137826b001200e403a8a651496296c38c896b0cea0c8c3898a4f0eb237f42dd8a4c80eb099c137810500ea2a0c04180d514e62b8c30186090bc63d6426c8a4115be16e40b3410580ea0b0c055810506620cac1618075010609ac004860304de18242f1817307fe040c1d3887d110a0a044484105810609ac082417387fa25aa0b3c08f05820b0c10c828711f901d6008860f0c0601d404bc52901da14ba03ac1fd002209bc01d808302e600244ad89090cde19cc04b86c90e1601dc0b3807482e71264008819f0c1e0684306803b1eca3f141ab83af079a0f8c7354075802214040478173098e2b7c5318ea700ea2b2c5224173811e2acc5558a4f1d4e018c03a8a3b04323d720b3c08300122424339870b0cea1c4c137895b01aa0044280817315da29dc3ac81050b760c8c5448ab302ce0f5a0b9c4c706621bec7008ab7145a29220b0c14b02bf00dc07a8e5705b1053e23481730ba104762318bf50939008e3d08f9b023a008a089c353044e0d52045c45d0ab90226134802480ff00c42f184da806312ac2ca400788ca1272002cb6d000a0be46a2400599f6058464a80050cde2422002c0891a7601fc0b08c950062355c22d81eb199e1b2433d86db12ba34cc052834319ca00e42528f63040a2f8c00280071c8e0d341e7842b07360efc6a540898062355c1928161192a24240188d5702c23254339870b14f2116c701850100160e3a03fcb6d00fe0bbc699407f82c232540f58ccf121219cc385821919ca00c46ab845b014a34ec2638325046a2322018c1eb199e00c403f821704323c4c672407f83d6333c5b6804503da14842318161192a00e4230834d08e21272018c08b02be00c405e80fb071e0d0c2908d3305da3552018c08b02c232545f1803103d6333c230890902be0ccc33786770ce612b46a886c90c821a3c03f8d2b030a3d9c6728d5500ce086404485f9047e08ec101850b029d01fe0b08c9503d6333c48486730d1e19bc33d84ad0bba01fc672821912ba08fc69985010226134a03fc4cd00fe3bfc788408b82c232545f1803103d6076c2308909142219dc67286410116081c0318aa31e2107ae5b681fb03d5081e5f18161192a34ec0af877483db2db40f5c2fb1aa9076e05f8b6c82c305840ed41dd87b61d120edc1fd1aa9058617d8b6c81d3058417480e883a701a410a86431db5074619a8a88839b178449041cb9cfa31ea0e4c45b143d071e3f7854883830c94623419396460b62046c031011a38120c3c363014105e630186090bc505ce31384650b92133c28c878b0b4104de2358137073e1f4209bc1db08d608a4257813709e6135a09bc46b045212bc15c8137074626643b6416b83be3bfa0aac2390a0618f2050c0a1107502e60ef8946814321d4050887b0c2e02e443b8379163e1bfc35c815510f102e643a8011100a05ac05c40a190de05cc43c88750c4a16a476686f70d3e1cbc435810d01423c9415f8cbf03d600a422881758a72036c3e0415590de21dc43a84971c3e21dc30d815510de0e4411c8805128e077c6f0886a82ab02140aa817510ee0044278880510e620ec02f81af1be6191432a8f1710d505d643c849702aa021426f883b10de06c419f415582aa21cc278887706e221c20aac36706ca05520b9c87502d721c41ba837702ab21dc0088804827f0434225412f8c3a185c47d412b895a2192094c1b3030e045a08dc4a5040d042660489db1365041e22f81d30cea1c4c2ad8f4d0a6e34f2082c96b001104063da85e081ff0cc44aa40fd890a2432012c4990a3e1484008801d08d2113425380fd013203fc2b784a905860094122869481fb147c24c821d08d200742268521094e1ab428c8011020607f407e84a9032a01ac041859281fb15bc249855103f607f415480fd0d120404727873b036e3efa080c3b517a903fe24980110132154407e8025876a009207ec81511be15f446d40fb8b4e0e12078c08517061ecc1a08a2280e703b407884d9122203b404f8907010a2e0c2b5875304a232743e38103020a01cc15c40f181da244407686eb0f0e0214297862715a603b425e809f17060f1c07d81ff04d609b4132846b04ae076c10583490d5a038c08083ef024e087c02f80f081f7123c511877f04463bec6ee8745027e3b6433e40f9904e1e22078c0c90d120912076c0d100c303b404c8061010603547b9808f03be067c0ca819b0c1a0b0c1ae81ff04d6099401e8173141e3f143e18fc701920efc17d8acf148629d46ec8aae81db01847ad819503360d74076826b04ca095c0b7895f0912283c04782c30e76393c06482fb008a290c4f889c314ea3efc033821901b615cc0e040ed80c232ac04740e791862932030c06101a314843c040c98e76393c0648f250eb5032644a88ab0482203a03ec1d104ed01ee78b8f07197d0186030826d0ad615940ff838f0a46146c234809f131a136c1c386ad094e12ac71b877f0e6e1a6a03cc1090ff6091437e825f07e20fdc47a406180f20f8c04c838f070e148c0308265055a250471b89df03fd018603c809900c20e3c28d8523070e01ec12b81f7019101ee13b875503fe01ec0738f13096e3b643ab407b87c638dc3d8878480f30184068838f0a46146c0fb803f00f601e404f838700fa) (q (ReplayFast.packedGroup 6 0x14e47c18f8f00fe3d340f0808b1ad218540d385b71f76259c4814137830a10b441a40e7828e00bc06d8539050e25cc07a407f88ba036c29c82b680e70b04073402580e60094136826b03fa03b4105840f00361362039c011004a099413684d90016103c0bc4025804a09b40fb81fd00fe04dc039801b120e283a0c4c14714990096132826d0132004400584d90f9200940bc407f907a002a013c26b004e07f43f381fd04d60624076807e831307f4136826b00163dd44f8402783fa09ac013807f01121f5a0c2c4570aba3a3c3a3407f8ec20be403f402784d6009c0fe8c6105f62c4a034cb1305de3142013c26d04d6015c22b81890b7212f40c285630946132c387864104ca095c0cf806903a607f40d081d707b2009c73d41a18342312a0cfc26d04d6015c0c4818504ae2ecc0eb81fd1775009e01385c0830b07f40c2826d04d6015c0c48257037204ec0e0819f064a30bc25281b70e1218bc6fd41b9830a09b41358057031216e422b825703b606e40f381d50341079e61681d7185d076e136819e83af14e40e285b908ae128c10a8e090e1a1c4c24a855683ab16e422b84a509061c240dbc6c90d2206da0dccc4b18c230d41438680836f14e4393419f8fca3d640054185831209b4135805704ca095c0c78185033e10dc0fe8c34833f09ac12b818503fa312a0c2c25704ca063c0c4826d04d6015c0cf81851871067e12b8265031e09b41358057031214140cf81a185f62c320cfc5b908ae14e421b855d033e1c7c390849f0db61c2c71784c9079e1c1461883db066230ca0cfc457037215720c7c4b909d6390a0c4c26504d62c3c17d81fd189d01c60388c2100522ca20c3ce5502ce0cd45814185886e30aa0b9c7130e9905c622d81d682770c9409d415981b614e4124413b897a04ec3818bfa827704ec0ac809882d309b412b8da7086e34da0acc33102b2369c1da8da082b30cc46d0816d1abe05041db8c61006e11642dc8a6d0756366a09dc3311b420ed4557800a82730ec41cc407988b601e208cc459098d03fe19680fe81f306dc404409d80220272070c1bb124d032e297800d0a59031e77f80fa813b3d6c04e800a816b02bc190409d88d21d3a03fc2f7163101c601580351629015e038805718d901c603f8c7700e20c946328b1d01120bbc62d407192d630a458e82fb18ea119c03882ef18b6121424e407f93f2002c02b80ed18d901e619480691d320c3c2518329011a0fec2f64071963a01c458e8c4500f22efc05f802700fe31dc2808081186e07f4614858b05f20bbc6328c6d014a316a040c33508b225f203cc08100f102261a180fa810302040fe8c2881032c7403f877700560754339870b18ee004428082f9098e31b463282fb05de31d462d83e301f901fe006807998ea0bec58e407185f631d202bc2f91639012e11a88d280630d0c5124025802213642ec840f076e00441ae84bd00160b0c160883d010601ac0fe8a0f0f860e440be80ab111e0a6c739401b80360034008802503be023c039402580220034030809f03fe2b4c23581890c0601ca00dc627001a004403980610c1e14ba00cc177030d0036008800d00323df400683b50032020c0fe801102d201ac51f84630a32147c04f809913ce136c0ac84af018d006600683b703fa146428f801900e21d54038804b0022027c28f85210a32118c24c800d03fa006400d844d0d5a087401280310f4a12b413b81fb0f5a00fc115835307820f2409c878f00f2063c0cc855900ae04ea03cc0110b461bf41af807880e3012c008809f0a4214642318499001a07f400d82a311fe01fc22684ad01c207ec11580711ca501fe54f800c80e3017c1b98aff064e2e22025c01b0032003424c84630a32148428f8011013e093c256844d009617742a3853f0a8a15e477181e717de24741a880b5078e056c08c404b8a3e006428c8011013e1264231801b0a42093c256844d03fa1d5200dc00d03fa004400d85dd0926205446f88e10c2a21346f488ac80370ed440a88df04ee090c456807b109900660fe852100d600644b5825d1419006604782c105860cbc3ec8a0d14a6260c51580450a9628f2006c07f001a118c0fe801b002a12642908011013e02040b9804b089a1ab411683171cd6006412280f8803312b4191801880970204008809f08c61264018807f03fa005403185190a422b4c0388e6b0112023c7ad8a0d14a62a3451e8039009502265698011013e007a038c01b001a004404f807106b2121c1618a530fc20912040c011013e118c24c803100fe003400d85190a42209c0b8807106b22b4c24387e106f501fe24c84630a3e004404f80890102110c569807f030a0274413860b033d0276290817301421ba4065809c830b147c23184990102110c28c8011013e0612040c0110112027c23184990062148410e817102e6138c1ce808082e313dc0d081ea8113040c008809f08c6126401881db03fa05c46fb80890fe107ae6fb8011013e1264231844d095a148441383c51bd5076e23184990a3e110c56982b300fd06163058184833f146429085d5063e1e7203fc011013e158403f41858702108471640818932118c008809f089a087404041739a26118c0fd8cd9093207f465c890908c219bc33a86c90e2605cc56984db0d5a12b46778acb1b2505ce55f8011013e16a40a7821d1b62) (ReplayFast.packedGroup 6 0x24037405980820b04161812d15ca042451581fd00b203544d589c713462a9421b89ca80b30b0c04782c1021228ac19a8a4514320864212804513210106020808f03be0a4c02c404180820014160819503360b0c5268a371456293c7678f59041e298c4d3849f08b2018c0b7805b0141018e160826b13fe02342f682ab125101060078041000a023c0ca819b058601ac041816f0142028c02d4041800a0024007804113fe269c48480670cee190476d814100e5016e0c489d28083023c10c8542800b00141338063008207f4035808300b501060318267000a023c160860f0c060b0c032806b01060cd441e8907019600340848a1914562424522866f043219ec212895d008203f454d406583fa0012031c267000a018c032806f801e01aa032c083065e04b4529852100c9018e007806280cb0ccc1938a5b149e17743b8406392d627fa02dc83d00b30b0c122400580b2020c0028a15121219dc361826915d225ac3358ae515b2006c705405993860024002806a805f002403540278c462d12012cc5902922fc2009c1491749003e0fe8005805e0bec007801300b616e422b805901060014012802704ca33440bc8437028204ec03a82df011213ba02dc059007a004c002802700b6018c0328f8f0d32194433486f080cb0164002800f005e009414381db05f633ca02dc013004e003c0178029000a036c012805b008a01943488f8f050e076c0fb8cca80cb00a432581e880b7036c0e2862b0c6a192c38f869300fd01660128059004e0014017800f002609b422987bb028e036c0af80e717320bec3f58703014a33ca02cc00f002616e4012826d08a600bc002802704ca019402c85b919a20be428b807b1ae901660a38cd0802707f4009802504da1fa4017401380b209b40fe801280b307f402c826d0862016c371802504ca09b440a881d0ffe207c40781cd0aea206c1b4882080b700bc17d826d15d2002a02cc02f04da02fc02c81fd05f6304a02cc1fd005e030413680651b6a09b405e87e519ea003c013802f0052001406d81c500b218cc044805b02d1019617d802e80b7046c0378686801f016c132826d03fa003a02dc027000a00bc032845d011614e401480db066a1d1c0c281e102be1af436085b10d221c4c7c18f8f1e9a0bec02d8fbb03860a3a045c02504ca022a032c265004a0194045c1fd024501960fe806508ae0014013802f004a099419d834905f601ee0bc808902750196032820108ae0014013802f01b60094132825704da057c17d82f905de07f409d8d5d0112205a036c2b1011229f2032c457000a14e4013802f0052036c1328e9702be0bbc15e832500ca0ac451c8a7d014a29ea032c4570a7200a406d81c519a21bc474b815f0b6216ac325864f0ca20bec2608691085e1c947c785771e9a01b42c284790e561a7435287f4805f009c00280db04ca095c1368095005e2df44bd897708ba01ec100806515f2063c03a8b7102820c940af4065806e14e406d8335030a1d1c0f0815f0b6216ac35e86c1034e050c34887131f063e3c7a6810d026215d435486ab0d4e1a7c0c687070506019425081e480f70994017809504da2df40138037000a14e41e9845d12ee25ec06d81c5167a129403d8df903c2057c35e86c10d7e069c36486910cda1c4c3858f831f1e15747a6810d05160a242d8808b02a2070c7008f63014e1384239408b8aee197c32d869f0e0211e4141407b812a09940178027000a0cd41928af916e200f403d8b751d3a0504378864b0db63d4a03dc02f04ca02541368b7d004e00dc002853907a60eac5bb402f812a009c00280db004a099412b826d01e600bc0908b49006e129403d80f50c961b24348872707560e5a03dc02f028e2c245a4828701b604840a0803d00f500be29c84570b7200dc6688437005e022c0a08af50e4a00f43618a291d3a2d02079c095004e001406d802504ca09b413580f3024216e4668814100ea2c5a090cba70fee11640b040f3812a009c00280db04da03cc22c81db1612051c19a815e81e70254002853908ae16e4079871f0ab903ce04a8005004e1b6c0ed85b90a72022c0c287210e16085457e874503ba0f3c1cc8b00812b0014012802704ca09b45d68b7b02422d1c04a8cd10de216ec325864f174a1b6c3608df903b603cc3a281dd079e0e645cf412184da00945d68027000a09945bd828701ce3e3c5838699007a1944378814102b23a745c840958282051c03a8b0680f71abc74e829917260c9445e4075807a3cba017c02f028e05d2023c04708fe2762002c1fd04ae00940028d5305f62daa002c25704da001403d85b900ea009c0908b6914ea00a4005809517c20cd409b4095800a16e422b803d0fca338c420813b00ee02540a083ab14da351a090c2570242009c17d80371696141417689d116be02245b0407b84ae099469382fb16b901d612b826d000a009413285e7033e34a469380751a4a0cc403d419f84ae009c012826d000a067c0d082fb0fe50686132802504da179c12b80050342353c2dc807a8343095c136800504ca00942f385bb00f724ec24b8939002220bc485807b10c5067e6a68d5316d2115c0148c3d1a8e0bbc1df8d2e8243095c4128d4105f620945b1404382421714331858d0e86070c021818c82370a1c037811a82f337e436087130d8a194c35e869101b6)))) (q (q (ReplayFast.packedGroup 6 0x2724000803d136a12b4234853b015a26a201ec001007a0ed44e0403d864600f2054c415082600dc22c8331168501d61da8000807b01644d4402980763f12000c03d01a200a401e8001005a02a4098812d00ea2ab404482ef152901d622e8074800300044fb800102720ebc56a4139826200b422e8ea30d2e0bbc360814305b100a609c803d005202a40a782ef028604b41988aad01122a520a1c0a900022b8454e83230285053e014813108ba000420a82d90d7a1b6c177839902a2053c54e41518262117416c86c10dde3a4c56683bf152904e601e80d1800225c4030805880eb0cc40c98e9280c3262c1988992807b0edc03080a900ea022401e896505de277201ec131082a0eac01e82ed05de263c4c4839902721b744b4863102b207e44b6403d815202240008131082a2a740a8839902721b6c503871f007a2d945488a7a80eb0184098841500ea03444c089e105f62ac41d58aa9027207f450540d181a204b203ac0a901f60004098841513ee2ad44c982ef153a0d2c1e380e707562b541cc86e50dbe19e436687290622286c03a8a4682a30eac54940d1805a00dc4b2406180c203444cd80610002272401b812d136a02a404489b105de2582096c12d0d9628a2068c06101a2267c0a883b31379054601c8061000227240b8813081a301841d989bd00c2034413889ae81a304c475186db0e3e01840008b65139102a60548131000213b40a8855501a200e40b841518152018429d800109da04c41d5847d007a105475186db14621c7c2748b6500ee384415840a98262000427684570b1e0cc474986ef0d820b6401685c280c30184098800109da02a42c785b702a102a60308131000213b405480d1875611f2054c03302dd018609880d100660cd47188169026203440198457066a0b6436086ef0152058c1df806102eb2a54177898a82c700cc22b833505b21b0437780a902c60eac556417182e23a8a0b7c3351c6105a602c8a5882b3105c170414f877e2b52068c00101a22a74098845d02c6050e0448ab481a30004177899281530cdc7494061882a104c1ed892c80030184098845d02c60002036c0590b8d0006030806d015204c44cd8001076e2702000c0010d7a1b6c75183af13790006191845d082e105428782d9133e0004138830b135e1b3c2dd86ef029d018603084e901a22ac417d898080db01840548131082a104c0ac814302de05d41768a8b00da2ab4335833302d101b6077817900da051c20a841311d6202c050417981f60d2c2098e0b002229441e3805901aa1b4a0bac131015201840b7814308a2058a0b7c14302b226d40b786750d9e0c444d284af135202b4394846b133d05be17689b1082a1a5c1cc89bd02de146c29189a900b23ab419189c107ba0f2c04a416f882a1a5c1cc89bd0dde13642d4814f075627020a1c159028603444e241438286034455841698d82052420341598a7613a40a1c45d02c501860308159095a003427f406180c2050a0a8c415082619ac1998b32828725c42568f6702a101860a184ad1ece004403040ad810a135c26d85010a4602b4756859900b9058e1938e6d0d96284a0b0c2fb1315056e29d83330b1d05662df82fb0b8502a600480a8829f10542098323080902a60ac814f02b613640548a251c6e241a054c099082a104c054415b82b20e3c2e3415982c2056c0ac41618b8e056e0a78011082e104c4718e371c9d0566290897102a30bec530414f9282027404c8415082623ac2d28ed8826f0bec2df413188f604c45778997029e148409b414f88f604c45778a670287050c209838f010a3aa40554143813a0e3a09bc2fb15d504c6098847b14ce04dc55c832500b104de20b84130686238a098caa105de265a096c32506110496209891882470cc437d4121810a032a08fc0c51f09046e5fe805881e7176c00e80f2822b31e46448bc1190a32041e88b20804b00946c440139636004c583411391a6212c4688125115504260d480a081ff288c0ff40f581ea0cbc19a8cda81eb2f4c1968bd0800b001467640f3800a053a011c005004503a600280e881cf00140b140e1800a199a06ac00502b5031600280e08183001422740bf800a12c205ec005063102e60028302803f001400f405d800a0172053c0050a89028e002853e812b0014308408f800a068a046c0050022027c70785970ac1022e0ce8a3480f706bc06240739b8a0c82037c1b11dd501ae050806388aa0b9a02cc8df00d622b40428059109a018c464871b01720452035c06f00d6077c3ee406f80220dea035c05b00cf003c0ff405b80222054456849300b6237a032ccbf057e090c017c551005d018e38d88c9058e237442688df0526125c0ef8de11159016e2ba846d11b50166464889b04662054008811e8097244c6f7404181fe365c1918dae805f003c13b400b9e2a084408940098016001600480050926283a004c00505f6002401782f70fc6125c025402f800a0b0c00488a30586125c4524009800a124c30786030022025a002c041000a00245268a8700b620f44d6806503a10026020805900c6019c0048065001e00bc41e40098012269a033c083064e0cbc41e8065149e3da452940658586003448340638582183c04781df00b22534002819503360b0c52f8a430432226444b8287054a29d42a080a080b3016402dc0830013) (q (ReplayFast.packedGroup 6 0x2bcc51f8b24809f016400681fd179e0ed41d583b7009e0c946578cb7183e00447bb86db0e3e2d9451f8c98809f001402c80fb001a07f45e78011010e0f1c1a5804781ce0262002c005078e013c0908627010a003416583b507560edc008850100e225ac01c89090cde1b6c04780a913a20cd404580bd0ee6366402b804701ba0f3c1ca40bd8a6e3ddc5dc8c5d15ae011a045c3ab1b22022c60040a99b5a31ac7bb8db6811f25ac19682f916362e7c3b38bac80e300141e3804f0242189c042800d059607f400880710152023c49240a980b2013a038c005078e013c0908627010a003416581fd076e00442808071197a27446568059011f0eac25a808b808e102c162808f1cd5011e03b841106360d3c0734005809e0214006877d07560d441d58005001a1df424c808b015100160fd81fd048e00140278011104e016400681fd076a256c1d5804701ea38ac72987a6800b07f4123804f00b20214006877d07560fbc24c801109263f1c1a8819d0222209c05481f5000a38ac02f8360815307ec6f1404f8bd600343be83b50022013c313867f1bca209c05e876b0151013e00681fd009e13c41e382cb0756004404780d10282037c3a2834f01ce03540d686d513d5037e1da895b07560edc3b580df0e6a03740af40df92d63222068c01107560b2c1e384f10822023e20583e7129e06f41f0808e809f126400683c7002239ac02780d1104e0b140d680a881a300440738827035a0ce2066c5b9039100d601a87290cee194433786db08520e641fd8df4819712446ea857b0c6e324c41c40ad841a321423a8c7c815301640fe8788808f004441381fb001a1df40fe849b0932124c04580a91cd61de41238005859617ac08781970022027c28081210c4e12fc3b1866f0cf61b6c0028077099a0c74723830d0eca33a424f8443079e0dac03883b503922a04083855307262e5466b80471af1001625f81970022010406683b502da2a043c785b9000902a6165801102220b140738ed91c8e0102051cb9f05de360a043cca905de2cc203ec73b1c9e072c3ad407b801a126423284bb02ca2ff40428525014639d2021c45d05b1002e2b5800a800300040214075807226e2036c06d1a2e0cac68f406d865a088202ec62709e6032a005c2b30016040c20781768017003c08180650566002c02e806c8017103c159800f020601946f38793060203b407583bd0b36331464e839d1e26002c39f822f1b9207ec078891480bb01d4032800d099e1344313809f0b960174042851b122101d63138065013e01d433280f7143901d631381cd1c4a14a2037c00d0f0101b631389e700f901962b5800880c3016419c40538ffe043430e81b310260184410806d00a61954397806500de045c7dd80a102960bf47de40539026018441080751032166403683ef0366027c35986f71c3e220c76680850546014c2f28627099e134402e4075902601b41f8881480cb043432a869f0e5e045c07782b300c901b60868e1919fe04a415186f701de01b2030ccd30142040c030881907e6386467f82a30dee01b634f872f00c9018666980a11db2043430e81b30b4a20441538fbd1cb20bf44764053903a241c6e4816b0a1900f623280a3089900c60ab80e8800b22e447a882111f621640978de8800301d4018803d00021194242849d0022027c002808700a60e046ea809880a700c401e800108ca121424e800d00221054209892d10ce20cc02f8060807b0004018807b08ee01b454e803d140e09cc0568a7b13ba02a4029403d80f6000401e8053876a2a5201ec07b007a021c549403d80f600c423b806d153a0cc4000850f0d7a1b6c70a803d13ba098c535403180f600c406f8a988063034409b800100ea09bc06f8adb13e600c41d68ad08063014c50b80d1005a001470a86970d82143c024832315ce00c455840df85f603460298969121219dc361850f0b8601ec4bf807513160014030832300622602054c5bd0151014e1368000802f005404f8ebb00a6005c01d815302ba038203dc07b010f0eb4000407b80f60bbc4c4407b800201ec70a803d05de2594131897480f71b9433c807b05de259404382ed131d021e00085c300da09d44c9876312d101ee17786e50cf20bb42e1898f00da264c0fe84591bb625a2036c0010a4200de079811c800b10542098005006e24b4199807b00da10542098417000a24f41a18001076a05d203dc4150826001449680750261001603a800500da00dc209807b01be021c068888681bf01b401b8011082620ac068c33301be05842908ada810f00dc0438059024a00dc04380e480f70014050812d01a200dc03d813500b229740a489d4826b00dc00083330262037c54283130a9d04960a48a5c81cb016406889d480f7034401b8147029a27ba002c12d01a2039420a817f031617bc209807502ee24c4151813901be24b402c8135000a21844158125059e1adc324807a8273034403a81770002105420984690bb6136c2e684ad1d6224b4098c037064e0ccc556412d81f601b206fc037066a0ccc57040d187720002036c0d100da00041dd85f680db056c03640d1800203441d6847c81a300041da8e150dbe1bb401b84150826056c714858e815b09d4000403d8a7a037c71f4037800200dc1dc899a806f000401b86bd0db638541d689bc806f00dc03a89c10092) (ReplayFast.packedGroup 6 0x118c016402b922a00ac0228d18805700f40158909190d00ae015803d8aa200f41358c3e805719d438986770d8615446888b53190e00ac22f803d05b230fc1db8d130e7a0f543ca8dfd19f9011600b85ea8087124c488403d9a22003c68c8767190d00b6242802c807723c44688cd311f100e601c8750806b10ec219802c806300241c7402d80021272012c0010a560d74016802500b100b601681b505460004748852b10ae24cc5e68127108e214c6e6824306ba08c437b869f04fe077c063402d80221ffa012c43910a5005e24280078002001a00ac3c70061004e000852a801b00040ff4005815e09e2001c81f101e014c40d40018002096c0fd81fd00060054002800d0a020eb4009896b175e01646458c8f183232046448049022a083429e86bd18fa1b6c02540138002096c00a8003000a07f424d800d0932004404f84bb02ca01ec5fe80850a4a00f405f83c5002609a45f38ce701c601aa009cbaf0016028400b802505de004a00bc331066a01a45e54015802a25ac00b80150002096c0fd800301060014006849900220eb4016877d0596023401d832b019600d45cd8d4300be1b8201dcdaf05f22e92016c001075a242433786db0072000c002800d06ba00d401d80fb068600b466e8d4f1b462e946dc804501b61c1418381be805b11841918d39005a367201dc46102ce258c051802d81b61c141fc8952802f005448486730e1619bc36d800104b607ec2a88005001a004428084930232016c198832d075a00b407d8eff00763d4c00b83431a6900ee03e8d1a805b36ac7a98d3e802b00b40fe80030ea207ec0028501002a274401d8059015900ee198832d1971005601681fd00061d440008005001a1264008809f0a02149428e803d093e14d41988fa9165a02fc1e28014805b000400281fd001a1264008809f1982323c042802d06563ea465e8525007a02fc1e28086805b00340fe8059191d000e1378001800a07f40068001000600ec016833106563ea46548089197900b6280800d03fa00040018059005900ee280800d03fa0004001802d00b20b6c00681fd0002000c1988086805b2c846478c91005a0cc40918dff0085000e0fe8001000a2cb4001801585de3292001c1fd00020014645800d00b233041968fa9011232e2000c003000a0ef4000896b065a20c40028015172e0bbc1df8d7a802b242400088310a0219cc3858119000a126c24c8011013e149428e80a7002a113200bc7f305de34b200ac3bf078202fc00b4003800220c44b58501121219cc385800102320cb419a8005001a0044001801500763f1400bcb8d05de35c200acbed05de061a001c005093612640238c0317f2149400a4001801a001424d84990002000c68f8c71174a0be46d781670a4a011c08d801581fa0d0c00a80708007000448486750e2619dc361866f0db600e400180430cd60cac01a8259002d00d6002849b001a12645de81c7089231ac03b83430a4a01c200bc323001a00d41d7800d0022005a01ac795006a1c141fb8758806b099c6944017981600a46ce4003800200340fe895b0932004402b8bad121219dc361896b14020be441f8323182a36dc00b80fd1b51000648486750e2619dc3288005001a25ac001800106560c8c01a80751b6d00d601a807f1a920efc4b1407f8de2100c3ac4001921219d438986770ca219bc3488039174a2b746e08d4f00fe1bc437a87591f063e3c06d86e1034e1854086800080eb20fc0448da880e30f14060400381de001424d8499077a25ac2a68003000a00341df816706560c8c0068011013e0014332839d0fe20efc24884bf00be149405f8b908007001407783bd121219dc328800d0022027c3328003077e0e74169816680d3004404f85010b52158424f81c8809f00440058098808f004455d4005809e00341db800500e2242433b86c3008e022422480690e8e1a8c57840698022001402380fb068e14742928077123a02540458098808f013c00683b700e225ac03480470ac501a64b58069064a1122038c04f00720ed4006896b121219dc361807100ea060c023883f145235dc1778b9280eb00341d583b5000a013c01c801101f6242433b86c300e201d433786db0a3a149424d8499013e14040448347107e1d1c3f68077123a025404783cf062637bc299844c811f01dc18f849f039216a4208808b8792039a03acba11b7a0bbc5148d850686367a038c04f001a0eac00289090cee1b0c328866f0db625ac07d80390a3a149424d807100ea0d0c023809114521d1c5fb4047800a03ec1a583c70022011a03ac039121219bc36d86770ca225ac03886c300ea022c1778b8b064a2e7a045cd83145235ba03ac039121219bc36d86770ca201c4339870b0d86004404f850100ea0bbc6c1874717d601dc48e8095027a38bc24f81c91bf616a43af8d5a80eb00e4484866f0db619dc32880710ce61c2c3618011013e14045cf8747160201dc48e80950c16127c10481c91bf616a43af8b7480e314dc6f784291bea0f3c504404f800a00340fe83b507560edc0278075191e30646488c8900e232145148f790d7901c604489e4809f00140fe83b7009e02240388c1d05de2c2a038c00d03fa00140278089076a0eac283807119460bbc595407180b23ddc04480110db61c7c283808716ca0cd40388c97147e2f12038c01105de))) (q (q (ReplayFast.packedGroup 6 0x5145bc40218276022419d401d81f6002a00cc1d9019a19d421681728027006c295400b8036004a004c02105f61c52003c04b000e00245118066801300145c14007800e0022002c06500160164025835d004a00dc00280a10022011424484c3003217cc273805d0556226200cc0250022001402284890c5a00ba005c035000a007446b800b0912233c00884d906ba188c16780190d690076002800b006a0074244835d004600ec47083ff0e9500ee1ae80050912002c01a801d0046210c3b488928047028420082ab00c5007600885fb09120d7426c8051083e1be400cc71714661442005c01101a600141ae8045014201245c088c8800b002c002826900110016002800f06ba004401a80d300c2130c00c4005801606ec00282ad003a00ec0578f190166008c04984dc80770ab4099802307ca096c0044005801e006c0028009000e03fc5cc4005800a108c0588f851dfe0fd402a80c4800b001400880450082009401d4041801e0d7400880090aa209a400c806110be3dbc1b683fd03661bdc02085af0e5e00bc2f8875c80770d7446786830075012626183310e962352020c6fd09ca29bc2cf403b919e00ec0d88852807701243ea89f4806f004402581a4806b0044022401991f6216404d88b8802f000401f802a800f005c003803509020ed401d8011006e006436c8040803300ec0088269003101060678e3d00a6010201dc269007600041c7403b80b60ed40008037105a00ac04c803a80b7001c2208035076a005c23283b903220eb43fc401b8036016c01f8031071e016e004846900b603ec058812b017233240f9405b8012016c00781ff013a1dfc5c1405b800200da026c10505990106015804100b1011e41680468093139c373404591e223440228049113a0282024c00b1fb223e2022ca6919fe1bdc3978045120e22d40048551057e23da018c82d0055009e013800104d200c2013c001003300640378048803300c40fd87b5006e0e241da826f006a009c56380188093012421e81fb006a0d74249805b0aa2119413783b5075a015c01781cb0b061cb43918025005e23bc04289070b6a00f411780731bd21e4c7a088131032111405040498092013402dc009007d01360248027006a0114107825b126d0126013843d03f600d4018846504de0ed400c8ac71dfe02d41c6402783f601240268027020208aa026c04d009207ec042822b00ca08da026c049001602840fd849311ee01b447788d10f4606ac004825b0aa23a042c1888f1f290126026806d11ee07ec042822b0f46002402488b4809b07ec0268085045600bc3d1800900923f8a026c35d04fa07ec0268fa51e1d01361ae8305009a1544004861f00b6044a013c49306ba002c050806d004e234c44c806909ce15440048109120a233a013c027035615a419f84e7114901b61ae852680d3002c050835d0b06186c2b48733004e1c5c28a84e71131015e034805680d701a43ad403380660202034c04b02f9018e29889f480bb0ff448f405b86fa0552029c35d0d1a1b644164047871e00aa021cb2105f6323201fc045120d00ee0b28058805f23dc4f688d30076042a012c011007602aa00fc04500020a74042803f004a007c0f884b300a500960128857005e23ca01fc02510ae23cc0228001010a2484017c8fb0096207c09f88b6804b011400085010096085c042800f012e184c01282a3007e00bc4298f9f109500fe4598f9f115500be6138cb3119e08f402d8c9b1f1a1a2a012c045009601a46f181df0f9e0094459804710a50096025804500d2378c0ef87cf010a000404b86270bfa00940178083007e03b46ee873f1db2026201fc0430186211a017c04500d2378c0f781df010a000402580970c4e17f4007829d005e211c45588b900c62c4405980a1158a0a346e6824b007e1d02012c04b008a01a46f181df0f9e07bc0428001012e189c2fe800f053a009402e8063193622ac58880a1051a3734125874100d602cc562803e80d7020c061402583be011404280010096025c313884b108e2164012802f01da28940784069808a0214000804b012e189c2fe80bb001a06640ef82dd053e217c031c05d00c622cc06b88ce80c7326c45588a9054e3ef202ec0d911e9016e7928fbd1155014e022804b070e0172022c04b13da23bc025878d001e03e402b803d00a601141518c2711a20dfc603850d0dee077c13d40458096011404d81df1dfe372201ec03d101d015e7d588548097019401dc057010a012c4a381ef03be02bc14e8011023e028401d8b3503c623ea02bc85900ae020c02588570aea02144a381ef03be02bc14e80c5109621640508bcd1f9a1acc35b869f0cc20a0c0c08f3b10a5015e0578f85019e212c050835d1622214a025c8b7108e004445a88b306f2125c0e58551001101262ba890702fa15ac249800f04de096c13480ab0136295c1ae83ef019e196440183e50142018c2008c2711a90036007800c805f004401788531036011e79586a10cae3c5a017c0850022000404b8627001e014c0178ac1008b1e5c04d404380020044295835d1936216442580250eb500be0088053010a000404b80f90c4e184c673810300b20fbc1bb8c9b10b215d416a86f70d3e1cbc13f8243005e160201ec8ab047222d2016c0591a0100ae01583ab005a010c0fe8d14805b24543c4806d0bd6) (ReplayFast.packedGroup 4 0x600280030012009400580050002007439c834b078e039a004c00300160d7400d801d0012013419c4005801e000c00280010036140400e84f51466010c00483450b3a0bec5a84009801600041a18738800700040018012800b0004009800d0a02002402c884d16ae1ce402f80110e92001427a8033001e338464680a5004500160278005005600ba008c05907de0102004c00f0002003409d8011003e004c28081ff122e329c016804f000a00a40108039003218cc1d683b5079a00240cb819107d100b60008013001a04ec0ff8917003619c2006c0010036003402c8d20801b000400d800d1732002c1a1801c801b006c0008b99003600046d283231b7e0ed41db8dc318e600340fb83bf19861d9c6dd402b8b7a008200fc01b1785001e01b8046800b0014003800386ba007c001806b00be00ea003c00b007e00160028015004a001c39c82e300390016013802b005a1a32001c005000500a60028028808f00141bd4017800a005a01fc005007d00f6002803c80830014403403b800a032201bc0050d1100d60028906806300144f6402f800a20ba016c025055a3bec002800b120e00c2012c0050131008e03c8d0c802b0014023401180363d0a003c739002a2442002c011000e00140bd802a804300b401280210045009600d8d688047)) (q (ReplayFast.packedGroup 2 0x1400380271cd60002002ceff000900060008246800f02dc00240018002009c0034001839e07fc0ef80010005002e0428010800f001c00b40098006003c6558000800b002400140018002002c0028b3500190046117800880030004022400d8002015a005c001007900260008034800b00040184003802a) (ReplayFast.packedGroup 0 0x1e000c00481fb0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23602 : (runProg 6 (evenMask 217) (s23602,get4 s23602 0) p23602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h68 h84 h86 h88 h90 h92 h100 h102 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u107 := (R (R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112) u124 124)
  have u106 := (R (R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112) u124 124)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have good : Claims4 f s23602 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4740 u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z6182,Z1023,Z1023⟩,⟨Z2364,Z7016,Z2364,Z2364⟩,(R u127 Z3250 127)⟩,⟨⟨Z244,(R (R Z5139 u96 96) u102 102),Z244,Z244⟩,⟨(R Z1364 u28 28),Z6510,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2621 113),(R Z7202 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3517⟩,⟨⟨(R u106 Z503 106),(R Z5484 u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1873,(R Z6725 u68 68),Z1873,Z1873⟩,⟨Z2859,(R Z7519 u88 88),Z2859,Z2859⟩,Z3765⟩,⟨⟨(R u15 Z731 15),(R Z5999 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2054,(R Z6852 u68 68),Z2054,Z2054⟩,⟨(R (R Z3094 u28 28) u44 44),Z7781,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4798 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,(R Z6238 u88 88),Z1155,Z1155⟩,⟨(R Z2479 u44 44),Z7046,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1499,Z6599,Z1499,Z1499⟩,⟨(R u49 Z2701 49),Z7258,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3578⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u34 Z1925 34),(R (R Z6750 u68 68) u88 88),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2897,(R Z7564 u88 88),Z2897,Z2897⟩,Z3845⟩,⟨⟨(R u79 Z754 79),Z6038,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u107 (R u106 Z2113 106) 107),(R Z6873 u68 68),(R u107 (R u106 Z2113 106) 107),(R u107 (R u106 Z2113 106) 107)⟩,⟨(R u127 Z3164 127),Z7812,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z4917 u76 76) u112 112),Z88,Z88⟩,⟨(R (R Z1208 u20 20) u22 22),Z6334,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u113 Z2533 113),(R Z7091 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3378⟩,⟨⟨Z372,(R (R (R Z5359 u22 22) u86 86) u112 112),Z372,Z372⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6639,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2761,Z7288,Z2761,Z2761⟩,Z3637⟩,⟨⟨Z671,(R (R Z5833 u112 112) u124 124),Z671,Z671⟩,⟨Z2002,(R Z6785 u68 68),Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z7615,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6087,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u107 Z2218 107) 108),(R Z6903 u88 88),(R u108 (R u107 Z2218 107) 108),(R u108 (R u107 Z2218 107) 108)⟩,⟨Z3199,Z7851,Z3199,Z3199⟩,(R Z4452 u91 91)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5025 u76 76) u102 102) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 Z1323 90),(R Z6391 u88 88),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z7149,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3456⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1791 u33 33) u43 43),Z6695,(R (R Z1791 u33 33) u43 43),(R (R Z1791 u33 33) u43 43)⟩,⟨(R u63 Z2808 63),(R Z7408 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3703⟩,⟨⟨Z711,(R Z5955 u68 68),Z711,Z711⟩,⟨Z2032,(R Z6810 u68 68),Z2032,Z2032⟩,⟨(R u106 Z2997 106),Z7710,(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4034 u112 112)⟩,⟨⟨Z934,Z6139,Z934,Z934⟩,⟨Z2330,Z6968,Z2330,Z2330⟩,Z3225,(R Z4620 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4764 u112 112),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1063,Z6202,Z1063,Z1063⟩,⟨(R u106 Z2380 106),Z7021,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z268 u22 22),(R Z5183 u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1464,Z6526,Z1464,Z1464⟩,⟨(R u113 Z2633 113),(R Z7209 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3536⟩,⟨⟨(R u15 Z513 15),(R (R Z5607 u91 91) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1892 u33 33),(R Z6730 u68 68),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2875,(R Z7539 u88 88),Z2875,Z2875⟩,Z3810⟩,⟨⟨(R u15 Z737 15),(R Z6007 u68 68),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6856 u68 68),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3124,Z7792,Z3124,Z3124⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4871 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1176 u88 88),Z6262,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2514 49),Z7052,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5340 u22 22) u86 86) u91 91),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1510,Z6607,Z1510,Z1510⟩,⟨(R u113 Z2727 113),Z7263,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3593⟩,⟨⟨(R u15 Z633 15),(R (R Z5752 u96 96) u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1934,(R Z6757 u68 68),Z1934,Z1934⟩,⟨(R Z2907 u88 88),Z7586,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3854⟩,⟨⟨(R u15 Z760 15),(R Z6047 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u107 Z2121 107),(R Z6881 u68 68),(R u107 Z2121 107),(R u107 Z2121 107)⟩,⟨Z3177,Z7817,Z3177,Z3177⟩,(R (R (R Z4298 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1260 u26 26),Z6346,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2537 113),Z7103,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3397⟩,⟨⟨Z394,(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),Z394,Z394⟩,⟨(R Z1627 u28 28),Z6651,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R Z2777 u22 22),Z7298,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3644⟩,⟨⟨Z689,(R Z5865 u112 112),Z689,Z689⟩,⟨Z2009,(R Z6792 u68 68),Z2009,Z2009⟩,⟨(R u113 Z2955 113),Z7621,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6095,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6910,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3208,(R Z4498 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5073 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z6406,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u113 Z2572 113),Z7155,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3463⟩,⟨⟨(R u65 Z449 65),(R (R Z5396 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1814 u100 100),Z6706,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2821 63),Z7454,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3735⟩,⟨⟨Z715,(R Z5963 u68 68),Z715,Z715⟩,⟨Z2038,(R Z6815 u68 68),Z2038,Z2038⟩,⟨(R u90 Z3009 90),Z7730,(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨(R Z939 u20 20),Z6147,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2344 u111 111),Z6990,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3229,(R Z4644 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4787 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u86 86),Z6210,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2398 u102 102) u112 112),Z7034,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z275,Z5191,Z275,Z275⟩,⟨Z1482,Z6578,Z1482,Z1482⟩,⟨Z2645,(R Z7214 u88 88),Z2645,Z2645⟩,Z3553⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z5662 u96 96),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1897 u33 33),(R Z6739 u68 68),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2882,(R Z7546 u88 88),Z2882,Z2882⟩,Z3817⟩,⟨⟨(R u79 Z743 79),(R Z6022 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,(R Z6861 u68 68),Z2083,Z2083⟩,⟨(R u63 Z3128 63),Z7797,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R (R Z4264 u22 22) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4879 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,Z6282,Z1181,Z1181⟩,⟨(R u113 Z2525 113),Z7076,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3320⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5347 u22 22) u86 86) u91 91),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1536,Z6619,Z1536,Z1536⟩,⟨(R u113 Z2738 113),Z7268,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3615⟩,⟨⟨(R u79 Z646 79),(R (R Z5811 u102 102) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u34 Z1941 34),(R Z6762 u68 68),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R Z2911 u88 88),Z7603,(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3861⟩,⟨⟨(R u15 Z764 15),Z6067,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2168 106),(R Z6887 u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3188,Z7829,Z3188,Z3188⟩,(R (R (R Z4305 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1280,(R Z6371 u88 88),Z1280,Z1280⟩,⟨(R u49 Z2543 49),Z7137,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3418⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R Z5370 u22 22) u86 86) u96 96),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R Z1631 u28 28),Z6663,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨Z2790,Z7362,Z2790,Z2790⟩,Z3680⟩,⟨⟨Z695,Z5883,Z695,Z695⟩,⟨Z2019,(R (R Z6798 u68 68) u88 88),Z2019,Z2019⟩,⟨Z2965,Z7629,Z2965,Z2965⟩,Z3886⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z6110,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2300,Z6925,Z2300,Z2300⟩,Z3214,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1331 90),Z6426,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2594,Z7168,Z2594,Z2594⟩,Z3489⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R (R Z5412 u22 22) u86 86) u112 112),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u36 Z1824 36),(R Z6713 u68 68),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2840 127),Z7471,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3756⟩,⟨⟨Z719,(R (R Z5975 u68 68) u88 88),Z719,Z719⟩,⟨(R u36 Z2042 36),(R Z6831 u68 68),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3019 63),Z7772,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨(R u84 Z950 84),Z6158,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2350,Z7007,Z2350,Z2350⟩,(R u63 Z3237 63),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4794 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1130,Z6226,Z1130,Z1130⟩,⟨(R Z2475 u44 44),(R Z7039 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z5316 u22 22) u86 86) u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1494,Z6591,Z1494,Z1494⟩,⟨(R u84 Z2680 84),Z7240,(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3560⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R (R Z5721 u96 96) u102 102) u112 112),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1918 u102 102),(R Z6745 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2886,(R Z7551 u88 88),Z2886,Z2886⟩,Z3830⟩,⟨⟨(R u79 Z748 79),Z6030,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6866 u68 68),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u127 Z3153 127),Z7802,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R Z4272 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4900 u112 112),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1202,Z6307,Z1202,Z1202⟩,⟨(R u113 Z2529 113),(R Z7082 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3325⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5351 u22 22) u86 86) u91 91),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6627,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z7274,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3619⟩,⟨⟨(R u79 Z657 79),(R Z5815 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1977,(R Z6777 u68 68),Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z7610,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩,⟨⟨(R u15 Z768 15),Z6075,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6894,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3195,Z7838,Z3195,Z3195⟩,(R (R Z4312 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z6379 u88 88),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z7143,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3445⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z6690,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7379,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3691⟩,⟨⟨Z706,Z5939,Z706,Z706⟩,⟨(R Z2028 u111 111),(R (R Z6804 u68 68) u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7698,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6126,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2321,(R Z6952 u88 88),Z2321,Z2321⟩,Z3220,(R (R Z4606 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,Z6446,Z1355,Z1355⟩,⟨(R u49 Z2607 49),(R Z7174 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3496⟩,⟨⟨(R u90 Z491 90),(R (R Z5416 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z6720 u68 68),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u127 Z2849 127),(R Z7498 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩,⟨⟨Z723,(R Z5986 u68 68),Z723,Z723⟩,⟨(R u36 Z2047 36),(R Z6836 u68 68),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 (R u107 Z3056 107) 127),Z7776,(R u127 (R u107 Z3056 107) 127),(R u127 (R u107 Z3056 107) 127)⟩,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R u84 Z1000 84),Z6166,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2357,Z7012,Z2357,Z2357⟩,(R u63 Z3242 63),(R Z4720 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4747 u76 76) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u22 22),Z6190,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2368,Z7018,Z2368,Z2368⟩,(R u127 Z3252 127)⟩,⟨⟨Z247,(R (R Z5144 u96 96) u112 112),Z247,Z247⟩,⟨(R Z1366 u28 28),Z6518,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2622 113),(R Z7206 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3519⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z5587 u91 91) u96 96),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1875,(R Z6727 u68 68),Z1875,Z1875⟩,⟨Z2871,(R Z7520 u88 88),Z2871,Z2871⟩,Z3771⟩,⟨⟨(R u15 Z732 15),(R Z6002 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2066,(R Z6853 u68 68),Z2066,Z2066⟩,⟨(R (R Z3095 u28 28) u44 44),Z7785,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4850 u96 96) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z6242,Z1167,Z1167⟩,⟨(R u49 Z2509 49),Z7049,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z5324 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1500,Z6602,Z1500,Z1500⟩,⟨(R u49 Z2706 49),Z7259,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3579⟩,⟨⟨(R u15 Z622 15),(R (R Z5749 u96 96) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u34 Z1929 34),(R Z6751 u68 68),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2899,(R Z7565 u88 88),Z2899,Z2899⟩,Z3847⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z6042,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u106 Z2115 106),(R Z6878 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3165 127),Z7813,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4920 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1235,Z6338,Z1235,Z1235⟩,⟨(R u113 Z2534 113),(R Z7092 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨Z375,(R (R Z5360 u22 22) u86 86),Z375,Z375⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6643,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2767,Z7290,Z2767,Z2767⟩,Z3639⟩,⟨⟨Z676,(R Z5834 u112 112),Z676,Z676⟩,⟨Z2004,(R Z6786 u68 68),Z2004,Z2004⟩,⟨(R u113 Z2947 113),Z7616,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6090,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6906,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3200,Z7852,Z3200,Z3200⟩,(R (R Z4454 u91 91) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5028 u76 76) u102 102),Z194,Z194⟩,⟨(R u90 Z1324 90),(R Z6394 u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2568 113),Z7150,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3458⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u107 Z1808 107),Z6698,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u63 Z2811 63),Z7420,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3704⟩,⟨⟨Z712,(R Z5958 u68 68),Z712,Z712⟩,⟨(R u36 Z2035 36),(R Z6811 u68 68),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u90 Z2998 90),Z7715,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4038⟩,⟨⟨Z935,Z6142,Z935,Z935⟩,⟨Z2338,Z6970,Z2338,Z2338⟩,Z3226,(R Z4634 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,Z6203,Z1064,Z1064⟩,⟨(R u106 Z2381 106),Z7025,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z270 u22 22),Z5186,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1465,Z6571,Z1465,Z1465⟩,⟨(R u113 Z2634 113),(R Z7211 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3545⟩,⟨⟨(R u15 Z517 15),(R (R Z5624 u91 91) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1893 u33 33),(R Z6731 u68 68),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2877,(R Z7542 u88 88),Z2877,Z2877⟩,Z3813⟩,⟨⟨(R u15 Z739 15),(R Z6015 u68 68),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6857 u68 68),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3125 63),Z7794,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4872 u102 102) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1177 u88 88),Z6266,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2515 49),(R Z7068 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3317⟩,⟨⟨(R u79 Z328 79),(R (R (R (R Z5341 u22 22) u86 86) u91 91) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1516,Z6614,Z1516,Z1516⟩,⟨(R u113 Z2731 113),Z7264,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3595⟩,⟨⟨(R u15 Z634 15),(R (R Z5792 u102 102) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u34 Z1935 34),(R Z6758 u68 68),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R Z2908 u88 88),Z7587,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3858⟩,⟨⟨(R u15 Z761 15),Z6050,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6882 u68 68),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3182,Z7819,Z3182,Z3182⟩,(R (R (R Z4300 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1267 90),(R Z6350 u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2538 113),Z7104,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3412⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R (R Z5365 u22 22) u86 86) u96 96),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1628 u28 28),Z6658,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R Z2778 u22 22),Z7305,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3661⟩,⟨⟨Z690,(R (R Z5869 u112 112) u124 124),Z690,Z690⟩,⟨Z2010,(R (R Z6793 u68 68) u88 88),Z2010,Z2010⟩,⟨(R u113 Z2956 113),Z7622,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6098,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u107 Z2229 107),Z6913,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3211,Z4502⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5075 u22 22) u86 86) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z6415,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u113 Z2574 113),Z7156,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3465⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u36 (R u34 Z1819 34) 36),Z6707,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u63 Z2826 63),Z7458,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩,⟨⟨Z716,(R Z5966 u68 68),Z716,Z716⟩,⟨Z2039,(R Z6816 u68 68),Z2039,Z2039⟩,⟨(R u106 (R u90 Z3010 90) 106),Z7731,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨(R Z940 u20 20),Z6153,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2345 u111 111),Z7003,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3233 63),(R Z4694 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u86 86),Z6218,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7035,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3264⟩,⟨⟨Z284,(R Z5192 u124 124),Z284,Z284⟩,⟨Z1490,Z6579,Z1490,Z1490⟩,⟨Z2647,Z7225,Z2647,Z2647⟩,Z3555⟩,⟨⟨Z567,(R Z5698 u112 112),Z567,Z567⟩,⟨Z1911,(R Z6740 u68 68),Z1911,Z1911⟩,⟨Z2883,(R Z7548 u88 88),Z2883,Z2883⟩,Z3823⟩,⟨⟨(R u79 Z744 79),(R Z6023 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z2104 u33 33) u42 42) u43 43),(R Z6862 u68 68),(R (R (R Z2104 u33 33) u42 42) u43 43),(R (R (R Z2104 u33 33) u42 42) u43 43)⟩,⟨(R u63 Z3140 63),Z7799,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4894 u112 112),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1190,Z6286,Z1190,Z1190⟩,⟨(R u113 Z2526 113),Z7078,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3321⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5348 u22 22) u86 86) u91 91) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1545 90),Z6622,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2739 113),Z7269,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3616⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5812 u102 102) u112 112) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u34 Z1942 34),(R Z6763 u68 68),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2912,Z7604,Z2912,Z2912⟩,Z3862⟩,⟨⟨(R u15 Z765 15),Z6070,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2169 106),Z6888,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3190,Z7830,Z3190,Z3190⟩,(R (R (R Z4306 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1287 u91 91),(R Z6374 u88 88),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z7139,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3420⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6666,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2800 u102 102),Z7368,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3682⟩,⟨⟨Z702,Z5887,Z702,Z702⟩,⟨(R Z2024 u111 111),(R (R Z6799 u68 68) u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2966,Z7630,Z2966,Z2966⟩,Z3902⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z6114 u88 88),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2317,Z6930,Z2317,Z2317⟩,Z3217,(R (R Z4546 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5080 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1332 90),Z6434,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u49 Z2595 49),Z7170,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3491⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u36 Z1825 36),(R Z6714 u68 68),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2841 127),Z7486,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3758⟩,⟨⟨Z720,(R Z5978 u68 68),Z720,Z720⟩,⟨(R u36 Z2043 36),(R Z6832 u68 68),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3023 63),Z7773,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R u84 Z953 84),Z6159,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2351,Z7008,Z2351,Z2351⟩,(R u63 Z3238 63),(R Z4710 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,Z6227,Z1135,Z1135⟩,⟨(R Z2476 u44 44),Z7040,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5318 u22 22) u86 86) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1495,Z6594,Z1495,Z1495⟩,⟨(R u84 Z2686 84),Z7241,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3561⟩,⟨⟨Z618,(R (R Z5724 u96 96) u102 102),Z618,Z618⟩,⟨(R Z1919 u102 102),(R Z6746 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2888,(R Z7553 u88 88),Z2888,Z2888⟩,Z3831⟩,⟨⟨(R u79 Z749 79),Z6031,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2109 u33 33) u43 43),(R Z6867 u68 68),(R (R Z2109 u33 33) u43 43),(R (R Z2109 u33 33) u43 43)⟩,⟨(R u127 Z3154 127),Z7805,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R (R Z4278 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6318,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u113 Z2530 113),(R Z7084 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3327⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6630,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,Z7275,Z2750,Z2750⟩,Z3620⟩,⟨⟨(R u79 Z658 79),(R (R Z5816 u102 102) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1998,(R (R Z6779 u68 68) u88 88),Z1998,Z1998⟩,⟨(R u49 Z2926 49),Z7611,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3868⟩,⟨⟨(R u79 Z786 79),Z6078,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2181 106),Z6898,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3196,Z7840,Z3196,Z3196⟩,(R (R Z4426 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z6386 u88 88),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u49 Z2548 49),Z7144,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3451⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1765,Z6691,Z1765,Z1765⟩,⟨(R (R Z2804 u86 86) u102 102),Z7381,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3697⟩,⟨⟨Z707,Z5947,Z707,Z707⟩,⟨(R Z2029 u111 111),(R (R Z6805 u68 68) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7699,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R (R Z3988 u22 22) u86 86)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z6134,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2326,(R Z6955 u88 88),Z2326,Z2326⟩,Z3221,(R (R Z4608 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5087 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,Z6499,Z1356,Z1356⟩,⟨(R u49 Z2608 49),Z7186,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3498⟩,⟨⟨(R u106 Z492 106),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u36 (R u34 Z1834 34) 36),(R Z6722 u68 68),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u127 Z2850 127),(R Z7500 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩,⟨⟨(R u15 Z727 15),(R Z5987 u68 68),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z2048 36),(R Z6837 u68 68),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 (R u107 Z3061 107) 127),Z7778,(R u127 (R u107 Z3061 107) 127),(R u127 (R u107 Z3061 107) 127)⟩,(R (R Z4128 u22 22) u86 86)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z6170,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2358,Z7013,Z2358,Z2358⟩,(R u63 Z3247 63),(R Z4724 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4752 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),Z6198,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2369 u42 42),Z7019,(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u127 Z3253 127)⟩,⟨⟨Z256,(R Z5147 u96 96),Z256,Z256⟩,⟨Z1447,Z6519,Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R Z7207 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3521⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z5593 u91 91),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1879,(R Z6728 u68 68),Z1879,Z1879⟩,⟨Z2872,(R Z7532 u88 88),Z2872,Z2872⟩,Z3773⟩,⟨⟨(R u15 Z735 15),(R Z6003 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6854 u68 68),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7786,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z4855 u96 96) u112 112),Z35,Z35⟩,⟨Z1168,Z6250,Z1168,Z1168⟩,⟨(R u49 Z2510 49),Z7050,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z314 15),(R (R (R Z5325 u22 22) u86 86) u124 124),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1503,Z6603,Z1503,Z1503⟩,⟨(R u49 Z2707 49),Z7261,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3589⟩,⟨⟨(R u15 Z631 15),(R (R Z5750 u96 96) u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u34 Z1930 34),(R Z6753 u68 68),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2902,Z7584,Z2902,Z2902⟩,Z3848⟩,⟨⟨Z758,Z6043,Z758,Z758⟩,⟨(R u106 Z2116 106),(R Z6879 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3166 127),Z7815,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1248,Z6342,Z1248,Z1248⟩,⟨(R u113 Z2535 113),(R Z7094 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3394⟩,⟨⟨Z378,(R (R (R Z5361 u22 22) u86 86) u124 124),Z378,Z378⟩,⟨Z1620,Z6647,Z1620,Z1620⟩,⟨(R Z2775 u22 22),Z7291,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3641⟩,⟨⟨Z677,(R Z5863 u112 112),Z677,Z677⟩,⟨Z2006,(R Z6790 u68 68),Z2006,Z2006⟩,⟨(R u113 Z2952 113),Z7617,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6091,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6908,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3201,(R (R Z4464 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5032 u76 76) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z6398 u88 88),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u113 Z2569 113),Z7151,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3460⟩,⟨⟨(R u65 Z440 65),(R (R Z5394 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u107 Z1809 107),Z6702,(R u107 Z1809 107),(R u107 Z1809 107)⟩,⟨(R u63 Z2814 63),Z7422,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩,⟨⟨Z713,(R Z5959 u68 68),Z713,Z713⟩,⟨(R u36 Z2036 36),(R Z6812 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7716,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,(R Z4044 u124 124)⟩,⟨⟨Z937,Z6143,Z937,Z937⟩,⟨(R Z2342 u111 111),Z6984,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3227,(R Z4636 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4784 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u86 86),Z6206,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2384,Z7031,Z2384,Z2384⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z272 u22 22),(R Z5189 u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1470,Z6574,Z1470,Z1470⟩,⟨(R u113 Z2635 113),(R Z7212 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3546⟩,⟨⟨(R u15 Z518 15),(R (R Z5643 u91 91) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1894 u33 33),(R Z6735 u68 68),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2878,(R Z7543 u88 88),Z2878,Z2878⟩,Z3814⟩,⟨⟨(R u15 Z741 15),(R Z6018 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6859 u68 68),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u63 Z3126 63),Z7795,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4256 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4873 u102 102),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1179 u88 88),Z6270,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2518 49),Z7069,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3318⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5343 u22 22) u86 86) u91 91) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1532 90),Z6615,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2732 113),Z7265,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3613⟩,⟨⟨Z643,(R (R Z5807 u102 102) u112 112),Z643,Z643⟩,⟨(R u34 Z1936 34),(R Z6760 u68 68),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R Z2909 u88 88),Z7601,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3859⟩,⟨⟨(R u15 Z762 15),Z6058,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6883 u68 68),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3184,Z7821,Z3184,Z3184⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1268 90),(R Z6358 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2540 113),Z7124,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3413⟩,⟨⟨(R Z401 u68 68),(R (R (R Z5368 u22 22) u86 86) u96 96),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R Z1629 u28 28),Z6659,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2779 u22 22),(R Z7313 u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3665⟩,⟨⟨Z691,(R Z5875 u68 68),Z691,Z691⟩,⟨Z2015,(R (R Z6795 u68 68) u88 88),Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z7627,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6102,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6914,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3212,Z4512⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5076 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z6418,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u113 Z2576 113),Z7157,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3467⟩,⟨⟨Z455,(R (R (R Z5410 u22 22) u86 86) u124 124),Z455,Z455⟩,⟨(R u36 (R u34 Z1821 34) 36),Z6710,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u127 Z2834 127),Z7459,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3745⟩,⟨⟨Z717,(R Z5967 u68 68),Z717,Z717⟩,⟨Z2040,(R Z6817 u68 68),Z2040,Z2040⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7769,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,(R (R Z4072 u76 76) u91 91)⟩,⟨⟨(R Z941 u20 20),Z6154,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2347 u111 111),Z7005,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3234 63),(R Z4696 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,Z6222,Z1075,Z1075⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7036,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5314 u22 22) u86 86) u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1491,Z6587,Z1491,Z1491⟩,⟨(R u36 Z2655 36),Z7226,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3557⟩,⟨⟨Z576,Z5699,Z576,Z576⟩,⟨Z1912,(R Z6741 u68 68),Z1912,Z1912⟩,⟨Z2884,(R Z7549 u88 88),Z2884,Z2884⟩,Z3828⟩,⟨⟨(R u79 Z745 79),(R Z6026 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z2105 u33 33) u42 42) u43 43),(R Z6863 u68 68),(R (R (R Z2105 u33 33) u42 42) u43 43),(R (R (R Z2105 u33 33) u42 42) u43 43)⟩,⟨(R u127 Z3151 127),Z7800,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4268 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4897,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,Z6290,Z1191,Z1191⟩,⟨(R u113 Z2527 113),Z7079,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3323⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5349 u22 22) u86 86) u91 91),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6623,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2743 113),Z7270,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3617⟩,⟨⟨(R u79 Z648 79),(R (R Z5813 u102 102) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u34 Z1943 34),(R Z6771 u68 68),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u49 Z2914 49),Z7608,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3863⟩,⟨⟨(R u15 Z766 15),Z6071,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6892,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3192,Z7831,Z3192,Z3192⟩,(R (R (R Z4308 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z6375 u88 88),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u49 Z2545 49),Z7141,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3434⟩,⟨⟨Z406,(R (R (R Z5372 u22 22) u86 86) u96 96),Z406,Z406⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6667,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2801 u86 86),Z7370,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3686⟩,⟨⟨Z704,Z5891,Z704,Z704⟩,⟨(R Z2025 u111 111),(R (R Z6802 u68 68) u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2976,Z7631,Z2976,Z2976⟩,(R Z3922 u91 91)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z6115 u88 88),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2318,(R Z6948 u88 88),Z2318,Z2318⟩,Z3218,(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1334 90),Z6438,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2598 49),Z7171,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3493⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z5414 u22 22) u86 86) u112 112),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u36 Z1828 36),(R Z6716 u68 68),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2846 127),Z7487,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3759⟩,⟨⟨Z721,(R Z5979 u68 68),Z721,Z721⟩,⟨Z2044,(R Z6833 u68 68),Z2044,Z2044⟩,⟨(R u63 Z3025 63),Z7774,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4104 u76 76)⟩,⟨⟨(R Z969 u91 91),Z6162,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2352,Z7009,Z2352,Z2352⟩,(R u63 Z3239 63),(R (R Z4714 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4796 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1136,Z6230,Z1136,Z1136⟩,⟨(R Z2477 u44 44),Z7044,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5319 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1496,Z6595,Z1496,Z1496⟩,⟨(R (R Z2694 u100 100) u124 124),Z7245,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3572⟩,⟨⟨(R u15 Z619 15),(R (R Z5743 u96 96) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1920 u102 102),(R Z6747 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2891,(R Z7561 u88 88),Z2891,Z2891⟩,Z3832⟩,⟨⟨(R u79 Z751 79),Z6034,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u107 (R u106 Z2110 106) 107),(R Z6868 u68 68),(R u107 (R u106 Z2110 106) 107),(R u107 (R u106 Z2110 106) 107)⟩,⟨(R u127 Z3162 127),Z7806,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R Z4280 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4910 u76 76) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1204 u20 20) u22 22),Z6322,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u113 Z2531 113),(R Z7087 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3352⟩,⟨⟨Z353,(R (R (R Z5354 u22 22) u86 86) u102 102),Z353,Z353⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6631,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,Z7276,Z2753,Z2753⟩,Z3632⟩,⟨⟨(R u79 Z659 79),(R Z5828 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1999,(R Z6782 u68 68),Z1999,Z1999⟩,⟨(R u49 Z2932 49),Z7612,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3873⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6079,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6899,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3197,Z7842,Z3197,Z3197⟩,(R (R Z4436 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u90 Z1320 90),(R Z6387 u88 88),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z7145,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3452⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u36 Z1771 36),Z6693,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7393,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3699⟩,⟨⟨Z708,Z5951,Z708,Z708⟩,⟨Z2030,(R Z6807 u68 68),Z2030,Z2030⟩,⟨(R (R Z2990 u26 26) u42 42),Z7702,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4000 u91 91)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z6135,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2327,(R Z6956 u88 88),Z2327,Z2327⟩,Z3223,(R Z4610 u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5101,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1362 u28 28),Z6503,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2609 49),(R Z7188 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3500⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z5453,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u36 Z1837 36),(R Z6723 u68 68),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2852 127),(R Z7515 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩,⟨⟨(R u15 Z728 15),(R Z5994 u68 68),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z2049 36),(R Z6838 u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3092 u44 44),Z7779,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4140 u91 91)⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z6174,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2362,Z7014,Z2362,Z2362⟩,(R u127 Z3248 127),(R Z4732 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4759 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),Z6199,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2370 u42 42),Z7020,(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u127 Z3254 127)⟩,⟨⟨Z262,(R (R Z5161 u102 102) u112 112),Z262,Z262⟩,⟨Z1452,Z6522,Z1452,Z1452⟩,⟨(R u113 Z2632 113),(R Z7208 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3524⟩,⟨⟨Z512,(R (R (R Z5604 u91 91) u96 96) u112 112),Z512,Z512⟩,⟨Z1880,(R Z6729 u68 68),Z1880,Z1880⟩,⟨Z2874,(R Z7536 u88 88),Z2874,Z2874⟩,Z3774⟩,⟨⟨(R u15 Z736 15),(R Z6006 u68 68),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6855 u68 68),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R (R Z3097 u28 28) u44 44),Z7791,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4868 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1171,Z6258,Z1171,Z1171⟩,⟨(R u49 Z2511 49),Z7051,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z317 15),(R (R Z5326 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1504,Z6606,Z1504,Z1504⟩,⟨(R u49 Z2719 49),Z7262,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3591⟩,⟨⟨(R u15 Z632 15),(R Z5751 u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u34 Z1931 34),(R Z6755 u68 68),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2906,Z7585,Z2906,Z2906⟩,Z3849⟩,⟨⟨(R u15 Z759 15),(R Z6046 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2119 106),(R Z6880 u68 68),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3175,Z7816,Z3175,Z3175⟩,(R (R (R Z4297 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z4939 u22 22) u76 76) u86 86) u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1259 u26 26),Z6343,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2536 113),Z7099,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3395⟩,⟨⟨Z383,(R (R Z5362 u22 22) u86 86),Z383,Z383⟩,⟨Z1621,Z6650,Z1621,Z1621⟩,⟨(R Z2776 u22 22),Z7292,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3642⟩,⟨⟨Z688,(R (R Z5864 u112 112) u124 124),Z688,Z688⟩,⟨Z2007,(R Z6791 u68 68),Z2007,Z2007⟩,⟨(R u113 Z2953 113),Z7620,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6094,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6909,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3203,(R Z4468 u91 91)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5047 u76 76) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z6399 u88 88),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u113 Z2571 113),Z7154,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3462⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5395 u22 22) u86 86) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u107 Z1811 107),Z6703,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u63 Z2815 63),Z7453,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3733⟩,⟨⟨Z714,(R Z5962 u68 68),Z714,Z714⟩,⟨(R u36 Z2037 36),(R Z6814 u68 68),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u106 Z3008 106),Z7728,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4052 u76 76)⟩,⟨⟨(R Z938 u20 20),Z6146,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2343 u111 111),Z6988,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3228,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4786 u22 22) u86 86) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1071 u86 86),Z6207,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2393 106),Z7032,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z273 u22 22),(R Z5190 u124 124),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1471,Z6575,Z1471,Z1471⟩,⟨(R u113 Z2636 113),(R Z7213 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3547⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R Z5659 u96 96) u112 112),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R Z1896 u33 33),(R Z6737 u68 68),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2880,(R Z7544 u88 88),Z2880,Z2880⟩,Z3816⟩,⟨⟨(R u79 Z742 79),(R Z6019 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6860 u68 68),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3127 63),Z7796,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R (R Z4262 u22 22) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4875 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1180 u88 88),Z6278,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z7074,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3319⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5344 u22 22) u86 86) u91 91),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1533 90),Z6618,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2733 113),Z7266,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3614⟩,⟨⟨(R u79 Z645 79),(R Z5810 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u34 Z1937 34),(R Z6761 u68 68),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2910 u88 88),Z7602,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3860⟩,⟨⟨(R u15 Z763 15),Z6059,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6884,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3186,Z7828,Z3186,Z3186⟩,(R (R Z4304 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1271 90),(R Z6370 u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2541,Z7125,Z2541,Z2541⟩,Z3417⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R (R (R Z5369 u22 22) u86 86) u96 96) u112 112),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1630,Z6662,Z1630,Z1630⟩,⟨Z2781,Z7331,Z2781,Z2781⟩,Z3666⟩,⟨⟨Z694,Z5879,Z694,Z694⟩,⟨Z2016,(R (R Z6797 u68 68) u88 88),Z2016,Z2016⟩,⟨Z2961,Z7628,Z2961,Z2961⟩,Z3885⟩,⟨⟨Z864,Z6106,Z864,Z864⟩,⟨Z2295,Z6915,Z2295,Z2295⟩,Z3213,(R (R Z4538 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z6422,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2593 u98 98),Z7159,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3488⟩,⟨⟨Z459,(R (R Z5411 u22 22) u86 86),Z459,Z459⟩,⟨(R u36 (R u34 Z1822 34) 36),Z6711,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R u127 Z2837 127),Z7470,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3746⟩,⟨⟨Z718,(R (R Z5974 u68 68) u88 88),Z718,Z718⟩,⟨(R u36 Z2041 36),(R Z6830 u68 68),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3018,Z7770,Z3018,Z3018⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u84 Z949 84),Z6155,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2348,Z7006,Z2348,Z2348⟩,(R u63 Z3235 63),(R Z4704 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4791 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z6223,Z1129,Z1129⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7037,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5315 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1492,Z6590,Z1492,Z1492⟩,⟨(R u36 Z2664 36),Z7239,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3559⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5704 u112 112),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1913,(R Z6744 u68 68),Z1913,Z1913⟩,⟨Z2885,(R Z7550 u88 88),Z2885,Z2885⟩,Z3829⟩,⟨⟨(R u79 Z747 79),(R Z6027 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z2107 u33 33) u42 42) u43 43),(R Z6865 u68 68),(R (R (R Z2107 u33 33) u42 42) u43 43),(R (R (R Z2107 u33 33) u42 42) u43 43)⟩,⟨(R u127 Z3152 127),Z7801,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R Z4270 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4898 u112 112),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1192,(R Z6294 u88 88),Z1192,Z1192⟩,⟨(R u113 Z2528 113),Z7081,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3324⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5350 u22 22) u86 86) u91 91) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1553,Z6626,Z1553,Z1553⟩,⟨(R u113 Z2744 113),Z7271,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3618⟩,⟨⟨(R u79 Z656 79),(R (R Z5814 u102 102) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1944,(R Z6772 u68 68),Z1944,Z1944⟩,⟨(R u49 Z2920 49),Z7609,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3864⟩,⟨⟨(R u15 Z767 15),Z6074,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6893,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3194,Z7832,Z3194,Z3194⟩,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z6378 u88 88),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u49 Z2546 49),Z7142,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3437⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6670,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7377,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3690⟩,⟨⟨Z705,Z5931,Z705,Z705⟩,⟨(R Z2027 u111 111),(R (R Z6803 u68 68) u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2987 u26 26),Z7632,(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z3966 u124 124)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6118,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2319,(R Z6951 u88 88),Z2319,Z2319⟩,Z3219,(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5085 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1339 90),Z6442,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2606 49),Z7172,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3495⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R (R Z5415 u22 22) u86 86) u124 124),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u36 (R u34 Z1830 34) 36),(R (R Z6717 u68 68) u88 88),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u127 Z2847 127),(R Z7494 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3760⟩,⟨⟨Z722,(R Z5985 u68 68),Z722,Z722⟩,⟨Z2045,(R Z6835 u68 68),Z2045,Z2045⟩,⟨(R u63 Z3036 63),Z7775,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z6163,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2356,Z7010,Z2356,Z2356⟩,(R u63 Z3241 63),(R Z4718 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z6234,Z1148,Z1148⟩,⟨Z2478,Z7045,Z2478,Z2478⟩,(R u63 Z3271 63)⟩,⟨⟨Z300,(R (R Z5322 u22 22) u86 86),Z300,Z300⟩,⟨Z1497,Z6598,Z1497,Z1497⟩,⟨Z2700,Z7246,Z2700,Z2700⟩,Z3575⟩,⟨⟨(R u15 Z620 15),(R (R Z5747 u96 96) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1922 u102 102),(R Z6748 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2896,(R Z7562 u88 88),Z2896,Z2896⟩,Z3842⟩,⟨⟨(R u79 Z752 79),Z6035,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u107 (R u106 Z2112 106) 107),(R Z6872 u68 68),(R u107 (R u106 Z2112 106) 107),(R u107 (R u106 Z2112 106) 107)⟩,⟨(R u127 Z3163 127),Z7807,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4912 u76 76) u102 102),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z1205 u20 20) u22 22),Z6326,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u113 Z2532 113),(R Z7088 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3375⟩,⟨⟨Z365,(R (R Z5355 u22 22) u86 86),Z365,Z365⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6638,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2756,Z7277,Z2756,Z2756⟩,Z3635⟩,⟨⟨(R u79 Z660 79),(R Z5832 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2001,(R Z6784 u68 68),Z2001,Z2001⟩,⟨(R u113 Z2940 113),Z7614,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6086,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6900,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3198,Z7849,Z3198,Z3198⟩,(R Z4440 u91 91)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5021 u76 76) u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u90 Z1321 90),(R Z6390 u88 88),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2550 49),Z7148,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3454⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5388 u22 22) u86 86) u102 102) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u36 Z1772 36),Z6694,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2806,(R Z7404 u88 88),Z2806,Z2806⟩,Z3701⟩,⟨⟨Z710,(R Z5954 u68 68),Z710,Z710⟩,⟨(R u36 Z2031 36),(R Z6809 u68 68),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7709,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z4018⟩,⟨⟨Z917,Z6138,Z917,Z917⟩,⟨Z2329,(R Z6957 u88 88),Z2329,Z2329⟩,Z3224,(R (R Z4616 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5134 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1363 u28 28),Z6507,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2610 49),Z7200,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3505⟩,⟨⟨(R u90 Z502 90),(R Z5463 u96 96),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1871,(R Z6724 u68 68),Z1871,Z1871⟩,⟨Z2855,(R Z7518 u88 88),Z2855,Z2855⟩,Z3764⟩,⟨⟨(R u15 Z730 15),(R Z5995 u68 68),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2050,(R Z6849 u68 68),Z2050,Z2050⟩,⟨(R Z3093 u28 28),Z7780,(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z4144⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),(R Z6178 u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,⟨Z2363,Z7015,Z2363,Z2363⟩,(R u127 Z3249 127),(R (R (R Z4735 u22 22) u76 76) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23602 ok23602)
