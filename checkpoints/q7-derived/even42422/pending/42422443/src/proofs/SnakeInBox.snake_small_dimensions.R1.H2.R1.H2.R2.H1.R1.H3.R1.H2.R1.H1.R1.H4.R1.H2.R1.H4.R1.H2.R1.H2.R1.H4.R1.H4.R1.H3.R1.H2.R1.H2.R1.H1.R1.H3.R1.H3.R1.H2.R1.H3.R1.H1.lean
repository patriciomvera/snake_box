import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s27709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 8117459206319666413624) (lf 57349)) (node (lf 15101075617) (lf 131952335093872) (lf 15101075617) (lf 15101075617)) (node (lf 1728707) (lf 882780300131205128) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 945832893064970252) (lf 16846266603) (lf 16846266603))) (node (node (lf 756683911430455428) (lf 3539313) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204361715851) (lf 102265050841116) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 122607894986788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 909834881834975252) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 1080953531236483100) (lf 88520417976457) (lf 88520417976457)) (node (lf 3422855189) (lf 7895990184446622285868) (lf 3422855189) (lf 3422855189)) (node (lf 67626206978123) (lf 15570821224) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 990900775847247908) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 1080966176089964602) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 12483231802) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 990907373118521426) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 111062620389426) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597575) (lf 3359055) (lf 9003074085033454960744) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 92368640737296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 801717705861644300) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590572) (lf 111060070252556) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403915789) (lf 94569274638376) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 129749620613156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443654372) (lf 990883183660941348) (lf 16443654372) (lf 16443654372))) (node (node (lf 14161436819) (lf 981877088682983464) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 8265069181109560524844) (lf 1499191) (lf 1499191)) (node (lf 1567305453124927516) (lf 1004421476105519154) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105535) (lf 1099008059235991588) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638221) (lf 105564055994432) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362575917) (lf 105561438748736) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 74769206771720) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 107764756545596) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 123154966773776) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698504331) (lf 91265840758804) (lf 14698504331) (lf 14698504331)) (node (lf 16175194347) (lf 101158828146708) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 10939760707) (lf 10537246853) (lf 10537246853)) (node (lf 11142112669538808283150) (lf 819747499211669544) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443449541) (lf 1062972118746890278) (lf 16443449541) (lf 16443449541)) (node (lf 66528305946681) (lf 15570108452) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159239) (lf 963864889196724268) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 117659421818926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 1099000916973879352) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 7453313359374526644262) (lf 8658067521) (lf 8658067521))) (node (node (lf 778263) (lf 16107724912) (lf 778263) (lf 778263)) (node (lf 105565801365660) (lf 131956428636256) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040927463) (lf 6789149491433807593480) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 120959567364166) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 8264898035527627112476) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1810573) (lf 111057050353684) (lf 1810573) (lf 1810573)) (node (lf 1657395039200723048) (lf 14496235540) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222795) (lf 756694358065217564) (lf 11745222795) (lf 11745222795)) (node (lf 3959840787) (lf 123156577386536) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571270) (lf 13153894463) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 972878680487821348) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 981891933365026870) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 864791192066850870) (lf 12953526441) (lf 12953526441)) (node (lf 9445746397716005191840) (lf 1004413780866187334) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3252619) (lf 107763548586026) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627507527822) (lf 1080981569252753494) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705601568) (lf 131949717815408) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 7231970428395444469768) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522871) (lf 6936804531906789441586) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 8560262128882793775160) (lf 155655)) (node (lf 352291) (lf 6198808649475800924176) (lf 352291) (lf 352291)) (node (lf 1459221259480481796) (lf 945830694914506760) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 1062926485121433612) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033385995) (lf 3252619) (lf 5033385995) (lf 5033385995)) (node (lf 8633859947400709554314) (lf 864776898684125212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079631) (lf 108858027065380) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 990910671452045332) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 89620667662364) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094107669) (lf 819749698234925100) (lf 4094107669) (lf 4094107669)) (node (lf 120410684874907) (lf 15838576735) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 990902974870536228) (lf 1056879) (lf 1056879))) (node (node (lf 51129237069837) (lf 107214866972730) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227823600260169882) (lf 119859653066816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1004423677678944344) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 127555295051826) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3162451) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 756683910557270032) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 882782499154460684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 127552744914956) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 8264916056523206393896) (lf 103915460059277) (lf 103915460059277)) (node (lf 16309248211) (lf 12819152934) (lf 16309248211) (lf 16309248211)) (node (lf 7986896983) (lf 11408850980) (lf 7986896983) (lf 7986896983))) (node (node (lf 1243008891726479364) (lf 1080971124227833896) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 65424633159703) (lf 7084369475098456277038) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810651) (lf 1062954527366152242) (lf 1810651) (lf 1810651)) (node (lf 2056383) (lf 101166210285606) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084556) (lf 13825761358) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311917) (lf 131955220676686) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443580645) (lf 1098953083653881864) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 120958896275516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3342685) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 8265069165716397735952) (lf 57728185999397) (lf 57728185999397)) (node (lf 1810635) (lf 1826836) (lf 1810635) (lf 1810635)) (node (lf 16040943823) (lf 127550328438804) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 819744752043212816) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 7896044225443127574568) (lf 96218744414351) (lf 96218744414351)) (node (lf 134155184308434) (lf 1004400584847409194) (lf 134155184308434) (lf 134155184308434)) (node (lf 113643749955258445950943288) (lf 846774590507466788) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14563860617) (lf 94568939716652) (lf 14563860617) (lf 14563860617)) (node (lf 3825655849) (lf 11677925422) (lf 3825655849) (lf 3825655849)) (node (lf 1843297) (lf 1099000917242314812) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 8707691956389057855526) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 1015875) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 16107143280) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 101164197019656) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 134153975529546) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 32438747488267) (lf 94568469331996) (lf 32438747488267) (lf 32438747488267)) (node (lf 1062970471896088716) (lf 129755190755348) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194345) (lf 16375513108) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892968591) (lf 819744752848519196) (lf 13892968591) (lf 13892968591)) (node (lf 837769598262853778) (lf 963862687556223016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 13288333382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 1098979471933243428) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644179) (lf 1080971125167358006) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550665770) (lf 123157516910646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 1044943972181205062) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 127554758180906) (lf 3326211) (lf 3326211))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 869299194305118368) (lf 860264503768612872) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1080992019110461608) (lf 76968230027276) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473723) (lf 9002857882564526833714) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 9003056044246666379320) (lf 1106053)) (node (lf 3020234789) (lf 7084252365015470014480) (lf 3020234789) (lf 3020234789)) (node (lf 1613957) (lf 76972189581324) (lf 1613957) (lf 1613957)) (node (lf 68727060930667) (lf 8560036924712169029644) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898341) (lf 123155772080156) (lf 33538124898341) (lf 33538124898341)) (node (lf 131956429406352) (lf 115455096930340) (lf 131956429406352) (lf 131956429406352)) (node (lf 16309182643) (lf 765703198936973348) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 819747502097350696) (lf 3422724115) (lf 3422724115)) (node (lf 7852204053) (lf 864785694508711980) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029609626) (lf 860288695843356722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 1098993765584617508) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569877) (lf 13087801408) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026781) (lf 12885917760) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 630578715964833800) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 107764488110136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 819734305072136208) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519692063694914) (lf 1004418175020449804) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 8560117989505461846028) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3539327) (lf 86321394720907) (lf 86321394720907)) (node (lf 103365704237196) (lf 95668786282536) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832836819) (lf 1004410480183771174) (lf 14832836819) (lf 14832836819)) (node (lf 16577880247) (lf 12348489764) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175943) (lf 107213659013160) (lf 3691175943) (lf 3691175943)) (node (lf 101717107957927) (lf 819750797746552878) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 1004410481391730744) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 118758396592166) (lf 1958111) (lf 1958111))) (node (node (lf 990895282853224588) (lf 14631067738) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8389107741) (lf 123159664394326) (lf 8389107741) (lf 8389107741)) (node (lf 16443547845) (lf 828737101985251336) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 108864805060676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 1008885489422041104) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906463941) (lf 105015708942356) (lf 15906463941) (lf 15906463941)) (node (lf 16040714415) (lf 11408850964) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239499) (lf 13087408144) (lf 3154239499) (lf 3154239499)) (node (lf 855780147877691534) (lf 837761897989619752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 1062972119015325738) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 945853783786012708) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14564139169) (lf 11678277678) (lf 14564139169) (lf 14564139169)) (node (lf 66524279136297) (lf 1008901982096457774) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095537184) (lf 909834883244310596) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952513) (lf 8707755006783841157158) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 1008919577168183374) (lf 1269903) (lf 1269903)) (node (lf 1581247) (lf 8265123242996786741326) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 120955406614536) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 127557845188696) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740061023700435124228) (lf 3309933) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 95667980976156) (lf 102816082665643) (lf 102816082665643)) (node (lf 12322848423038629232654) (lf 122606955348004) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1153054011731837160) (lf 1044932977064558612) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035172900632860393480) (lf 878307490923020316) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 8855446054063609479208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 189124053770326) (lf 14966931530) (lf 189124053770326) (lf 189124053770326)) (node (lf 70926889492573) (lf 1044938474622779428) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 1008906380142968886) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 1004418179181199434) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 6936804527508742930474) (lf 3227913) (lf 3227913))) (node (node (lf 1319069) (lf 119857707188314) (lf 1319069) (lf 1319069)) (node (lf 1153027620231119008) (lf 122604673597448) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131957033566376) (lf 747674506507878412) (lf 131957033566376) (lf 131957033566376)) (node (lf 3375425) (lf 8560262125584258891826) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 9002920942854914785348) (lf 1597573)) (node (lf 56628003282983) (lf 702640715028725776) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027664488512300269574) (lf 765688908842614796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68726792429613) (lf 101164465455116) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624369291) (lf 3219847) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723179) (lf 8265069172313467502620) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668972421186) (lf 120952655151140) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389566579) (lf 846767993437601828) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013723795) (lf 11274616867) (lf 12013723795) (lf 12013723795)) (node (lf 7852040213) (lf 123156845821996) (lf 7852040213) (lf 7852040213)) (node (lf 53332555816989) (lf 1004411580500721714) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 1044956066809085988) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 1008911880586788928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 8855446067257749012544) (lf 8389107771) (lf 8389107771)) (node (lf 7047258149) (lf 7231754255613330292744) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 120958627840056) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 864770301345923088) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 1062926485121916940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 9003074034455920082956) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 105564055560256) (lf 9731940485) (lf 9731940485)) (node (lf 129754989961356) (lf 100066832859176) (lf 129754989961356) (lf 129754989961356)) (node (lf 16443482323) (lf 1004418176765280294) (lf 16443482323) (lf 16443482323)) (node (lf 1112522164304265398) (lf 13556596772) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1499287) (lf 864785697394393132) (lf 1499287) (lf 1499287)) (node (lf 135802102669479) (lf 837765196256067630) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 1004421476508172344) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 134151559610406) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 15033983072) (lf 221207) (lf 221207)) (node (lf 103916399599773) (lf 123159932829786) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047274535) (lf 990866690986508296) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 120959433146436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 101166412513416) (lf 6715371533333206204444) (lf 101166412513416) (lf 101166412513416)) (node (lf 1810629) (lf 107758515421204) (lf 1810629) (lf 1810629)) (node (lf 70926084186217) (lf 13153894420) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956875) (lf 1008895936393117712) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 864783495753891880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 12348809272) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 1098976173398310948) (lf 8389615707) (lf 8389615707))) (node (node (lf 118759605141654) (lf 12215148598) (lf 118759605141654) (lf 118759605141654)) (node (lf 66524816023593) (lf 95665834098734) (lf 66524816023593) (lf 66524816023593)) (node (lf 141302345474265) (lf 990899676537126980) (lf 141302345474265) (lf 141302345474265)) (node (lf 3187075) (lf 9003056034351061729318) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 113262784872526) (lf 1564823) (lf 1564823)) (node (lf 1581121) (lf 8855446081551400173658) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 9002812823478508863496) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408183) (lf 134155183489116) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11342520455) (lf 3408241) (lf 11342520455) (lf 11342520455)) (node (lf 129205167038635) (lf 7084369465202851627036) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197967) (lf 1826852) (lf 13893197967) (lf 13893197967)) (node (lf 7986896979) (lf 972880879511109652) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224996691971768328) (lf 963877533110681628) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 7852204083) (lf 92367299215400) (lf 7852204083) (lf 7852204083)) (node (lf 15101272279) (lf 14967046232) (lf 15101272279) (lf 15101272279)) (node (lf 68726792364093) (lf 1062957271447273508) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 927848738104918074) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393243) (lf 864793391358541882) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876131) (lf 1062960569982378058) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 101167015591986) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 123158389522528) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 14966390792) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 846753699786424332) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 8560136028093227171896) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 8560199078488010473528) (lf 90117)) (node (lf 1335331) (lf 131954482577520) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1004410478170505224) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 972854491231846412) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 129205167022219) (lf 837755300919853084) (lf 129205167022219) (lf 129205167022219)) (node (lf 1843407) (lf 107764957872164) (lf 1843407) (lf 1843407)) (node (lf 16846332147) (lf 1062957271447273492) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940489) (lf 1080971123422527516) (lf 9731940489) (lf 9731940489)) (node (lf 7852154917) (lf 783720901215895596) (lf 7852154917) (lf 7852154917)) (node (lf 51133398212635) (lf 15570108511) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792886373586534460) (lf 1062958370958917668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 1080971125435793466) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 12483264570) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 1044950569250971730) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 115460666966066) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 7895963147455695224848) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865442498) (lf 1004400582834143244) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314358828) (lf 115458116829196) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559941) (lf 3473789) (lf 15944059559941) (lf 15944059559941)) (node (lf 59927477723149) (lf 7600833269868454576168) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698602707) (lf 129757338239012) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 1044926379994693668) (lf 2023543) (lf 2023543))) (node (node (lf 945853788618670227) (lf 1008898686447255592) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339772796967) (lf 8265123224305089069100) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 990889780932476978) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 93469628776486) (lf 2056439) (lf 2056439))) (node (node (lf 121508719763613) (lf 107215269593152) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362575901) (lf 117661569302606) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 9126969352) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 108864268189756) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3178845) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 131951059927056) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772246155) (lf 105014769303572) (lf 15772246155) (lf 15772246155)) (node (lf 16175194343) (lf 107756703219732) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988677) (lf 734172510832263184) (lf 11610988677) (lf 11610988677)) (node (lf 11142328850567594852390) (lf 819747499480105000) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443482309) (lf 1099000915765919782) (lf 16443482309) (lf 16443482309)) (node (lf 70926621024345) (lf 15838576676) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429642887) (lf 981879287706239020) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 119858445107246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 1004410481660166204) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 7969822193439333613606) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 1597560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 864795044787617948) (lf 15033368672) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16577798375) (lf 8560036922513145774088) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 134153707094086) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 127555698237576) (lf 756690507358601244) (lf 127555698237576) (lf 127555698237576)) (node (lf 1941645) (lf 115455096930324) (lf 1941645) (lf 1941645)) (node (lf 1657395039200706664) (lf 14764703764) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892706443) (lf 878294296783290396) (lf 13892706443) (lf 13892706443)) (node (lf 63225878437907) (lf 131952670539816) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191327264458147414166) (lf 13154902084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 990893079265738788) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 1008906383028650038) (lf 1946378259) (lf 1946378259)) (node (lf 105565532897448) (lf 864791192335286326) (lf 105565532897448) (lf 105565532897448)) (node (lf 843877) (lf 1004418178912763974) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 111062083518506) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 117660831383638) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568800) (lf 122604673818632) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789404841) (lf 8560136001704948105224) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 8117396152626348228658) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 8560280143281303289912) (lf 155659)) (node (lf 1368227) (lf 6420169578360718196752) (lf 1368227) (lf 1368227)) (node (lf 1459221259480481796) (lf 1004418174752014344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 1098955282677268492) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3375481) (lf 5033517067) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 113260167282716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1974497) (lf 122608834625572) (lf 1974497) (lf 1974497)) (node (lf 16577880243) (lf 1044953867785797652) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 107212853706780) (lf 1204243) (lf 1204243)) (node (lf 7852236857) (lf 7084387488397454164012) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675210) (lf 16376127604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 1098989367538040868) (lf 1056863) (lf 1056863))) (node (node (lf 51129505521685) (lf 12885426211) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548349) (lf 123158187999296) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1044953867785855064) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 129754318340146) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3195219) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 94567664025616) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 1004411577950584844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177901) (lf 129751768203276) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652997286160605194) (lf 3383707) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130304812884139) (lf 774711502937882664) (lf 130304812884139) (lf 130304812884139)) (node (lf 14698569875) (lf 14966636582) (lf 14698569875) (lf 14698569875)) (node (lf 7986896951) (lf 828755793682972708) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 92369916461096) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 100067235512366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853149) (lf 1062972119552196658) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 103365233573926) (lf 2023663) (lf 2023663))) (node (node (lf 990895282853224602) (lf 13826023502) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311901) (lf 13825409102) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 747672307484622856) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 127555966140476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 57727112224777) (lf 927820696129224720) (lf 57727112224777) (lf 57727112224777)) (node (lf 1941707) (lf 105015306240020) (lf 1941707) (lf 1941707)) (node (lf 16040943791) (lf 134148203511828) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 837759150552727568) (lf 1140973575) (lf 1140973575)) (node (lf 131403384971431) (lf 8043618178033072422952) (lf 131403384971431) (lf 131403384971431)) (node (lf 134154915823812) (lf 882798991828877354) (lf 134154915823812) (lf 134154915823812)) (node (lf 113643749955258445950812216) (lf 882803388063301668) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14564139159) (lf 107213927415852) (lf 14564139159) (lf 14564139159)) (node (lf 8120639543) (lf 11677958190) (lf 8120639543) (lf 8120639543)) (node (lf 70925010313305) (lf 891820491177246788) (lf 70925010313305) (lf 70925010313305)) (node (lf 8657969217) (lf 9002839861568947552294) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 1597564) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 1015928) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 103363220307976) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 127557442535506) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532267570048622626) (lf 8043555121041219354652) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 129749620613140) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 882803388063301652) (lf 16175177961) (lf 16175177961))) (node (node (lf 7600842263877932630150) (lf 878301993364799516) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322978) (lf 8265123222106065813544) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777753) (lf 14966898758) (lf 1777753) (lf 1777753)) (node (lf 1130536563082215610) (lf 882808885621522468) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 6107127827) (lf 107214598504502) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550665754) (lf 131953610063926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1062958370959122502) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 129753781469226) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 1080983768276009050) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231151800) (lf 74773166194696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1080992019110461608) (lf 9395404812) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506491) (lf 9002893911361545863218) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 8560172059089269456956) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 85771570872336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 122604942032908) (lf 1630279) (lf 1630279)) (node (lf 68726792478765) (lf 93467883945996) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 131951865233436) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 122609640030244) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 11140382756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 878301994170105896) (lf 5570207763) (lf 5570207763)) (node (lf 4093943829) (lf 864785694777147436) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956382669815962) (lf 860290894866645042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 990910671452045348) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 927847087293972544) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 927847084408291392) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 630578717038575624) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 111063023042616) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 105562780467216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175256455500754599946) (lf 1004421473555382284) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 7231970430594467725324) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940491) (lf 89619861889040) (lf 9731940491) (lf 9731940491)) (node (lf 129754989961386) (lf 783718702192640040) (lf 129754989961386) (lf 129754989961386)) (node (lf 14564352197) (lf 1004411579695415334) (lf 14564352197) (lf 14564352197)) (node (lf 16577781975) (lf 12616957988) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 819749701120606252) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 102266258800686) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 909828286174543928) (lf 15101304989) (lf 15101304989)) (node (lf 1958079) (lf 120957419880486) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 15033172003) (lf 270363) (lf 270363)) (node (lf 68723570745373) (lf 131955757547606) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 846751500763168776) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 111063828348996) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160359) (lf 1080943083728535568) (lf 128105521160359) (lf 128105521160359)) (node (lf 13624713357) (lf 101161445556244) (lf 13624713357) (lf 13624713357)) (node (lf 8855513644349823500462) (lf 11945787412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723147) (lf 927831143100301328) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176664260774) (lf 105564391079976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 12819251250) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 972875381952888868) (lf 2056315) (lf 2056315))) (node (node (lf 14564139145) (lf 11677491246) (lf 14564139145) (lf 14564139145)) (node (lf 4362543145) (lf 1008901982364893230) (lf 4362543145) (lf 4362543145)) (node (lf 12987084341976450695200) (lf 945863680263340100) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248821441) (lf 8560262118987189125158) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 1008919579315667022) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 8265123247394833252438) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 127552476479496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375413) (lf 129756868477016) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188972292462395396) (lf 3342701) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 96218878664843) (lf 8264925057125391384604) (lf 96218878664843) (lf 96218878664843)) (node (lf 12322920488879339945998) (lf 516132) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986913395) (lf 1098976173398310932) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224988445433233416) (lf 10940022812) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4094107699) (lf 1008898683561574440) (lf 4094107699) (lf 4094107699)) (node (lf 189124053827673) (lf 14093639762) (lf 189124053827673) (lf 189124053827673)) (node (lf 68727329366109) (lf 1062952873400696868) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 878307492936286266) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393267) (lf 1080963974181027894) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 1004421477716131914) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 8707691958588081111082) (lf 3260681) (lf 3260681))) (node (node (lf 10805813393) (lf 1080987066810892384) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 1004393985495842824) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 9395535884) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 8560280139982768406578) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 8707908145663846449220) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 6346436645261274316816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736546106338197510) (lf 1004396184787566604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 103363488743436) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 6715389554328785485864) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470404365078690807826) (lf 122610311200804) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389599349) (lf 909818389160312868) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 11275624488) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950966112292) (lf 131952938975276) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725718605853) (lf 1004413779524010034) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 1098999263142838308) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186381) (lf 1008911876090257472) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 1008911877701107776) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 7453115184498247565320) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 127555697705016) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 113259361976336) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698537163) (lf 1062972117002059788) (lf 14698537163) (lf 14698537163)) (node (lf 7449960527) (lf 91262015537172) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293082253) (lf 113260637044803) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 7896026211044618059816) (lf 1433647) (lf 1433647)) (node (lf 16443400389) (lf 972868785353195558) (lf 16443400389) (lf 16443400389)) (node (lf 66528440393833) (lf 14093533220) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1761431) (lf 11544059948) (lf 1761431) (lf 1761431)) (node (lf 135801968418983) (lf 105564793733166) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1044940129259290680) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 6936777503711955402790) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 16107044899) (lf 221199) (lf 221199)) (node (lf 106115557073053) (lf 131956025983066) (lf 106115557073053) (lf 106115557073053)) (node (lf 7986798663) (lf 1044909887320260616) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 127556503011396) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 127555698237606) (lf 7084306414808068325404) (lf 127555698237606) (lf 127555698237606)) (node (lf 1941701) (lf 122608700391444) (lf 1941701) (lf 1941701)) (node (lf 13577380161132323242088) (lf 13288128532) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 113260972589096) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 14966784056) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 846777889042399268) (lf 8389615675) (lf 8389615675))) (node (node (lf 118759605059720) (lf 13087719478) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115288719529) (lf 105565330604086) (lf 106115288719529) (lf 106115288719529)) (node (lf 17248821465) (lf 1044942872669577284) (lf 17248821465) (lf 17248821465)) (node (lf 3195139) (lf 97867943788586) (lf 3195139) (lf 3195139))) (node (node (lf 1826967) (lf 113260637421646) (lf 1826967) (lf 1826967)) (node (lf 11806208975238779568160) (lf 1008926171620704346) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642341) (lf 6936804508817045258248) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424567) (lf 129757942218856) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9731907717) (lf 3457393) (lf 9731907717) (lf 9731907717)) (node (lf 129204227498123) (lf 100066027552796) (lf 129204227498123) (lf 129204227498123)) (node (lf 16040714439) (lf 122607492284452) (lf 16040714439) (lf 16040714439)) (node (lf 8255332435) (lf 990895278289027092) (lf 8255332435) (lf 8255332435))) (node (node (lf 79724190736521) (lf 981874339434151964) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094058533) (lf 6715398563727063498796) (lf 4094058533) (lf 4094058533)) (node (lf 1843417) (lf 14765514844) (lf 1843417) (lf 1843417)) (node (lf 114852675792889672658419804) (lf 1098986069003108388) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 963877535123947578) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 119859250413626) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 1062972121162809418) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 103366038880306) (lf 3244301) (lf 3244301))) (node (node (lf 1581217) (lf 123156242071648) (lf 1581217) (lf 1581217)) (node (lf 1614019) (lf 860285394489851912) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 882782497342259212) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 8707709980683172020280) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 8117513249515194957880) (lf 155653)) (node (lf 303139) (lf 10939760760) (lf 303139) (lf 303139)) (node (lf 178127595151426) (lf 1004411577682149384) (lf 178127595151426) (lf 178127595151426)) (node (lf 15906726059) (lf 990868890009763852) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3539315) (lf 2885787659) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 105563585773596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1974479) (lf 107758515421220) (lf 1974479) (lf 1974479)) (node (lf 16443662547) (lf 1098986069003108372) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715085) (lf 89620667629596) (lf 10805715085) (lf 10805715085)) (node (lf 7852154901) (lf 7084369473998944649260) (lf 7852154901) (lf 7852154901)) (node (lf 104576584825608357357961242) (lf 15571083368) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 1098987168514752548) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 107214866939962) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 113262583201856) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 1062964968028889170) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 118759201898546) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 96218610196615) (lf 8264898028930557345808) (lf 96218610196615) (lf 96218610196615)) (node (lf 963883583311200390) (lf 860288693293219852) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177963) (lf 118756651761676) (lf 16175177963) (lf 16175177963))) (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068316684945203691532) (lf 7895981175048344272936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16309215443) (lf 134155384815652) (lf 16309215443) (lf 16309215443)) (node (lf 8121147479) (lf 1062940778772611108) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946329107) (lf 1008913530189774888) (lf 1946329107) (lf 1946329107)) (node (lf 30239992635415) (lf 981879285088993324) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 1004423675128807474) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 6936741474914936373286) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730829) (lf 105564056027200) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389140541) (lf 119860592590926) (lf 8389140541) (lf 8389140541)) (node (lf 6778560549) (lf 801715503818244104) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 111063291478076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 9664659472) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 1564692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 108856349065236) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611119757) (lf 756694357259911184) (lf 11611119757) (lf 11611119757)) (node (lf 11142328850567594852366) (lf 7084387486198430908456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1098999269854691524) (lf 12819185706) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 66527500640313) (lf 16375513124) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 1008900885470511148) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 123156980039726) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 1004421476776607804) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 8117396146029278461990) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 1015843) (lf 1319067) (lf 1319067)) (node (lf 103916332482716) (lf 15033401440) (lf 103916332482716) (lf 103916332482716)) (node (lf 15638257863) (lf 93467615510536) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 118760812511306) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 756690507627036700) (lf 1400875) (lf 1400875)) (node (lf 14832672909) (lf 118753631862804) (lf 14832672909) (lf 14832672909)) (node (lf 132507192107241) (lf 15570108436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 11275272232) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571222) (lf 13154115652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 1044936275599491108) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 1008913531129298998) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 113261912113206) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 972886377539240006) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 118758665027626) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 117660831416406) (lf 2214830097) (lf 2214830097)) (node (lf 106115557171361) (lf 122606687084582) (lf 106115557171361) (lf 106115557171361)) (node (lf 132506789388457) (lf 8117477194329896861704) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 9002839868166017318962) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 8707854095871248138296) (lf 286739)) (node (lf 1400995) (lf 6715317483540607893520) (lf 1400995) (lf 1400995)) (node (lf 1459221259480481796) (lf 972852292678778888) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 91268860657676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 117658213859356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843345) (lf 111057050353700) (lf 1843345) (lf 1843345)) (node (lf 16846315731) (lf 1044956066809085972) (lf 16846315731) (lf 16846315731))) (node (node (lf 1543675923) (lf 774711505823563816) (lf 1543675923) (lf 1543675923)) (node (lf 3825508373) (lf 837764097012875308) (lf 3825508373) (lf 3825508373)) (node (lf 8191345281055680184474) (lf 16375513183) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 990907372917112868) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 12886237248) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575931) (lf 131954281152576) (lf 4362575931) (lf 4362575931)) (node (lf 1597603) (lf 1062970465587028060) (lf 1597603) (lf 1597603)) (node (lf 3195157) (lf 134152364916786) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 95667175669776) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 909804096918732812) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 134149814779916) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997285959254020) (lf 3473791) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739125901) (lf 774711503206318120) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309182611) (lf 1004400584578973734) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 846770192460890148) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 107213658980392) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 8264961095818015064110) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 1099000916571226162) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 107763280150566) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939724) (lf 14362001443) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 13825441870) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 9127100424) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 129754989428796) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999369) (lf 8265123208911926280208) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663117) (lf 97862910623764) (lf 1663117) (lf 1663117)) (node (lf 16040911055) (lf 11140382740) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 864780748316999696) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 8264979106917989695528) (lf 131403384971407) (lf 131403384971407)) (node (lf 134155184259268) (lf 891817740988891178) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643491687329514818043960) (lf 891810587452260388) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416458889) (lf 94568939749420) (lf 12416458889) (lf 12416458889)) (node (lf 35737953558569) (lf 927837188803641390) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555800609) (lf 891820484734795844) (lf 53332555800609) (lf 53332555800609)) (node (lf 8657838145) (lf 7231970444888118886438) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 963883583041880142) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 8265105228598277226574) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 107761266884616) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 129756465823826) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8264916049926136627228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197556295) (lf 134155384815636) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952557) (lf 891810587452260372) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187857) (lf 837759151358033948) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 981877085797302312) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769431) (lf 13557555274) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 972880879511109668) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 100066497888310) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 12214796342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1062972120894373958) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 134151828045866) (lf 3178761) (lf 3178761))) (node (node (lf 6509830161) (lf 1080983770423492698) (lf 6509830161) (lf 6509830161)) (node (lf 9445602264933595545760) (lf 122604673466376) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108541542568) (lf 882782497342128140) (lf 128108541542568) (lf 128108541542568)) (node (lf 3522875) (lf 9002902918560800620594) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 9003002003250161090620) (lf 1204357)) (node (lf 1368103) (lf 8855139796094808195088) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 1004393985764278284) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930661) (lf 6936741460621285212172) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3539321) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 10469965852) (lf 59926403964965) (lf 59926403964965)) (node (lf 63228026216531) (lf 118753631862820) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 801731996492808228) (lf 2007157) (lf 2007157))) (node (node (lf 5570224147) (lf 837761900606865448) (lf 5570224147) (lf 5570224147)) (node (lf 7852236837) (lf 113261241024556) (lf 7852236837) (lf 7852236837)) (node (lf 1810525) (lf 882810542271004722) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 1044953867785797668) (lf 909407) (lf 909407))) (node (node (lf 85835946946058649289785356) (lf 981890282822516800) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124077) (lf 8265105220901695832128) (lf 4094124077) (lf 4094124077)) (node (lf 7852597349) (lf 76974940848136) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 115461069619256) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 8265006115321614434320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328513094792527882) (lf 990868890211549196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 8707709956493916209164) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537246859) (lf 94568939282476) (lf 10537246859) (lf 10537246859)) (node (lf 129753983303820) (lf 6863008542915004121128) (lf 129753983303820) (lf 129753983303820)) (node (lf 16443449555) (lf 909818390569893926) (lf 16443449555) (lf 16443449555)) (node (lf 16577781943) (lf 13153894436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237139) (lf 878301994438541356) (lf 1237139) (lf 1237139)) (node (lf 135802102669491) (lf 8264979110216524578862) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810589) (lf 945857083193573432) (lf 1810589) (lf 1810589)) (node (lf 1827007) (lf 127554489745446) (lf 1827007) (lf 1827007))) (node (node (lf 270359) (lf 15033720928) (lf 270359) (lf 270359)) (node (lf 106115557187757) (lf 14362280022) (lf 106115557187757) (lf 106115557187757)) (node (lf 7449944167) (lf 882780298319003656) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 115461874925636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402121) (lf 79173159682064) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611403) (lf 105015977410580) (lf 15906611403) (lf 15906611403)) (node (lf 1974385) (lf 12348489748) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 963859940119330832) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664260750) (lf 8265006128515753967656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 14966734898) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615731) (lf 990889780730806308) (lf 8389615731) (lf 8389615731))) (node (node (lf 101165808402568) (lf 878304194132918326) (lf 101165808402568) (lf 101165808402568)) (node (lf 8120705081) (lf 1080959576134516782) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450662432) (lf 1004418178778546244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141303352131776) (lf 8560280133385698639910) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1826971) (lf 1080977171206242382) (lf 1826971) (lf 1826971)) (node (lf 1564855) (lf 981902374833176662) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 127558113624156) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188972292932182020) (lf 3285391) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 129204361732267) (lf 783712105122873372) (lf 129204361732267) (lf 129204361732267)) (node (lf 12322920488879339913230) (lf 1564708) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255348851) (lf 846777889042399252) (lf 8255348851) (lf 8255348851))) (node (node (lf 1224996691971784716) (lf 13087506460) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825623077) (lf 1008898683830009896) (lf 3825623077) (lf 3825623077)) (node (lf 15101272279) (lf 14966997074) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366077) (lf 1098981670956531748) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 12483584058) (lf 14698127515) (lf 14698127515)) (node (lf 103916399583387) (lf 100063880609846) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 990902975072010314) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 8707709972986590625834) (lf 3293449) (lf 3293449))) (node (node (lf 12953329821) (lf 1080987068958376032) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 860280996443275272) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 801717702841630732) (lf 7449976939) (lf 7449976939)) (node (lf 3440961) (lf 9003056040948131495986) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 9003056050843736145988) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 6715371526736136437776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 12818939916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429734148749317144620) (lf 107761535320076) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 6862963506918730334248) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470512451469747699730) (lf 127556167467044) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389566565) (lf 945847186716147748) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950966112276) (lf 11543707692) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725987057693) (lf 1004418177570586674) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 1062977062656868388) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230797) (lf 1008913531800387648) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 1008911877969543232) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 8117197971152999383048) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 129754720993336) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 117657408552976) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 6375637012) (lf 15772278987) (lf 15772278987)) (node (lf 7449960495) (lf 294932) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537279629) (lf 123156241842243) (lf 10537279629) (lf 10537279629)) (node (lf 25841409253391) (lf 8043600163634562908200) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832836805) (lf 1004421475300212774) (lf 14832836805) (lf 14832836805)) (node (lf 66528440295513) (lf 14496235556) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282159251) (lf 13087637548) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 864786794020339758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 1044936275599810616) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 9002812839971183280166) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 16107462768) (lf 778267) (lf 778267)) (node (lf 864795044787617948) (lf 14630715482) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7986798631) (lf 1098953083654012936) (lf 7986798631) (lf 7986798631)) (node (lf 3424553) (lf 129755526299716) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 127554691580040) (lf 92369446043676) (lf 127554691580040) (lf 127554691580040)) (node (lf 1613965) (lf 108858027065364) (lf 1613965) (lf 1613965)) (node (lf 1657386792662171752) (lf 13556596756) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745239183) (lf 89619862323216) (lf 11745239183) (lf 11745239183)) (node (lf 3959873587) (lf 117659019165736) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 12617244732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332411) (lf 909828284765110308) (lf 8255332411) (lf 8255332411))) (node (node (lf 972878685320429704) (lf 963877534855512118) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (node (lf 15101272225) (lf 1062957271447494724) (lf 15101272225) (lf 15101272225)) (node (lf 3219847) (lf 101166478721066) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 113262784905294) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601592) (lf 1080987063925211232) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642281) (lf 7969822176946659196936) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473719) (lf 134155988795496) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11342520453) (lf 3482023) (lf 11342520453) (lf 11342520453)) (node (lf 102816082649227) (lf 819740902141902876) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893165199) (lf 105015708942372) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 1062952873400696852) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956877) (lf 1008895937198424092) (lf 9731956877) (lf 9731956877)) (node (lf 4094058517) (lf 6862972516317008347180) (lf 4094058517) (lf 4094058517)) (node (lf 1794139) (lf 14764728412) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 909835981346619428) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109995) (lf 123157785346106) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 972892974609006674) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 107764085456946) (lf 3293453) (lf 3293453))) (node (node (lf 1843361) (lf 123158389555296) (lf 1843361) (lf 1843361)) (node (lf 1630403) (lf 860290892048072712) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 891789696731217932) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 9002857885863061717048) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 8707809059874974351416) (lf 90119)) (node (lf 319523) (lf 13087244408) (lf 319523) (lf 319523)) (node (lf 178125514752004) (lf 909801897895477256) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943787) (lf 1044912086343516172) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3277173) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695816810658) (lf 864776898415689756) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1695889) (lf 122608700391460) (lf 1695889) (lf 1695889)) (node (lf 16443662515) (lf 1098987168514752532) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715081) (lf 107212853674012) (lf 10805715081) (lf 10805715081)) (node (lf 4094107685) (lf 100067101294636) (lf 4094107685) (lf 4094107685)) (node (lf 104576584825608357357895706) (lf 15839256684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 945866977925742628) (lf 1056887) (lf 1056887))) (node (node (lf 51129237069845) (lf 102265521143866) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150619963546) (lf 117660629778496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 1062972121699680338) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 120958225186866) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3490127) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 756683910288834576) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177349128326) (lf 846753702135431180) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726061) (lf 120955675049996) (lf 15906726061) (lf 15906726061))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532865973856059404) (lf 8043555127638289121320) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134419) (lf 1004396186532397094) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 1098969576328445988) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946329093) (lf 1080956280485314600) (lf 1946329093) (lf 1946329093)) (node (lf 65424633258007) (lf 1008900882853265452) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709890977949) (lf 1044940128856637490) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 97867675353126) (lf 2056415) (lf 2056415))) (node (node (lf 846764701413228684) (lf 107215269625920) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221912093) (lf 123159127523406) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 882780298318872584) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 118759872987196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 107761535877253) (lf 3277149) (lf 107761535877253) (lf 107761535877253)) (node (lf 31338833158153) (lf 9664692240) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663173) (lf 778260) (lf 1663173) (lf 1663173)) (node (lf 16175194287) (lf 118753161674772) (lf 16175194287) (lf 16175194287))) (node (node (lf 6346382602072256233604) (lf 774708755769425936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328850567594819598) (lf 102265856147496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960776290500) (lf 860285396771553322) (lf 120960776290500) (lf 120960776290500)) (node (lf 113643749955258445950943320) (lf 828760191729549348) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12416376969) (lf 1080958479508570156) (lf 12416376969) (lf 12416376969)) (node (lf 4362543159) (lf 131953073193006) (lf 4362543159) (lf 4362543159)) (node (lf 1827023) (lf 990895278490615868) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 8560118003799113007142) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 1335420) (lf 1319063) (lf 1319063)) (node (lf 105565801250972) (lf 16107110512) (lf 105565801250972) (lf 105565801250972)) (node (lf 15638257831) (lf 97865662087176) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 120959835799626) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 32438747504683) (lf 7084324429206577840156) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906414733) (lf 127550328922132) (lf 15906414733) (lf 15906414733)) (node (lf 16175194349) (lf 15838576660) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706439) (lf 878296495806578716) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 11275305000) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 14966882372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 1062950674377408548) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 1080963977066709046) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 117659958689846) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 1004421477447696454) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 120957688315946) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 1008926174237950042) (lf 4362346525) (lf 4362346525)) (node (lf 141300197728441) (lf 122609640030271) (lf 141300197728441) (lf 141300197728441)) (node (lf 131957033582820) (lf 8560262102494514708488) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440955) (lf 7969840214434912895026) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 8707908139066776682552) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 6862891436130552741904) (lf 1466531) (lf 1466531)) (node (lf 1876165) (lf 1062954524547579912) (lf 1876165) (lf 1876165)) (node (lf 1941613) (lf 6789149493632830849036) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 119857237147676) (lf 1417261) (lf 1417261)) (node (lf 1974417) (lf 122609103093796) (lf 1974417) (lf 1974417)) (node (lf 16846315699) (lf 1099005860212703252) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 878296496611885096) (lf 1812111379) (lf 1812111379)) (node (lf 7852204069) (lf 105564659515436) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956933029675162) (lf 16376389748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 1062964968028782628) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 12885450816) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026797) (lf 12885884992) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 1062977062656868447) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227925) (lf 103366441533496) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3277139) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 783705508053106704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033081278475) (lf 1004413776973873164) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080994218402152620) (lf 7231952416195958210572) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887652997286160605188) (lf 3506559) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130304812884109) (lf 6715398561528040243240) (lf 130304812884109) (lf 130304812884109)) (node (lf 8929206034056095482002) (lf 882796792805621798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 11945787428) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659603) (lf 92369916493864) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407757334) (lf 8855256906177794457646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843421) (lf 882806688410271800) (lf 1843421) (lf 1843421)) (node (lf 2023615) (lf 108862791794726) (lf 2023615) (lf 2023615))) (node (node (lf 990895282651873420) (lf 14362894422) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107757) (lf 119861129461846) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 801715503818375176) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 134153036005436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 10920940896786378440712) (lf 981863891657768976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14832722117) (lf 122607492284436) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 1044926379994693652) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 10939924496) (lf 5301739535) (lf 5301739535)) (node (lf 131403384938639) (lf 837761897721184296) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184308420) (lf 990885382885965866) (lf 134155184308420) (lf 134155184308420)) (node (lf 113643749955258445145505848) (lf 909824986230177828) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563942537) (lf 11677319203) (lf 14563942537) (lf 14563942537)) (node (lf 66524816023607) (lf 8855446057362144362542) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695256) (lf 1004411581708681284) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17248952545) (lf 9002857875967457067046) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 981897979403911246) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 963883578277150798) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 115457848393736) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 120960775323736) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740061023700435124228) (lf 3260781) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884532266470469812234) (lf 774704906136551452) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 43435743043599) (lf 122606686879780) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952553) (lf 972875381952888852) (lf 17248952553) (lf 17248952553))) (node (node (lf 9346855575561) (lf 864780749122306076) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376418857106) (lf 981877086065737768) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 189122443157590) (lf 13556768842) (lf 189122443157590) (lf 189122443157590)) (node (lf 68727732019293) (lf 990895278289027108) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537361555) (lf 107214598537270) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 12214829110) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 945866978798223434) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 6936777505910978658346) (lf 3211529) (lf 3211529))) (node (node (lf 6510092321) (lf 119859854639194) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151776) (lf 74773166325768) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131957033582760) (lf 1062926485121302540) (lf 131957033582760) (lf 131957033582760)) (node (lf 3350935) (lf 8117540267814424346674) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 9003074060844199149628) (lf 1335429)) (node (lf 30239724216359) (lf 702640714760290320) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504854511682) (lf 860280996711710732) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930605) (lf 97865930522636) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898317) (lf 10469998620) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026183699) (lf 122610042732580) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121131123) (lf 828753594659684388) (lf 8121131123) (lf 8121131123))) (node (node (lf 5570453523) (lf 864783498371137576) (lf 5570453523) (lf 5570453523)) (node (lf 7852236821) (lf 117659287601196) (lf 7852236821) (lf 7852236821)) (node (lf 68725987057755) (lf 1004410480989077554) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 1062968266563715108) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 981891934036115520) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 8265123235300205346880) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 6789032397843495747592) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 118759604551736) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8855301925681393827856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 1044912086343999500) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 9002920912068589207564) (lf 7584211023) (lf 7584211023))) (node (node (lf 11610988683) (lf 102265520676922) (lf 11610988683) (lf 11610988683)) (node (lf 1062952877763674252) (lf 7084369471799921393704) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832787653) (lf 1004413778718703654) (lf 14832787653) (lf 14832787653)) (node (lf 16577650871) (lf 13288128548) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237127) (lf 837764099630121004) (lf 1237127) (lf 1237127)) (node (lf 101717107859607) (lf 8855274920576303972398) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 972878680957845560) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 129753513033766) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 15033172035) (lf 270351) (lf 270351)) (node (lf 106115557187741) (lf 14362312790) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274567) (lf 972852292208590856) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 118760409858116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 6346436651858344083484) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832722061) (lf 107764957872148) (lf 14832722061) (lf 14832722061)) (node (lf 62129856946281) (lf 12616957972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 981874338628845584) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664227982) (lf 864783495485456424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 12819300408) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615723) (lf 1044932977064558628) (lf 8389615723) (lf 8389615723))) (node (node (lf 118757994446984) (lf 864791194952532022) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120639529) (lf 1080959576402952238) (lf 8120639529) (lf 8120639529)) (node (lf 15101305049) (lf 972885278027612228) (lf 15101305049) (lf 15101305049)) (node (lf 3162371) (lf 8707908129171172032550) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 1080977173353726030) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 1008923972597448790) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 134149546344456) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 129757136912476) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9731907719) (lf 3375473) (lf 9731907719) (lf 9731907719)) (node (lf 102815948431499) (lf 783712105391308828) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893198023) (lf 778276) (lf 13893198023) (lf 13893198023)) (node (lf 7852679251) (lf 1044936275599491092) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784712) (lf 927831143905607708) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825623061) (lf 1080956277599633448) (lf 3825623061) (lf 3825623061)) (node (lf 1777879) (lf 14496292952) (lf 1777879) (lf 1777879)) (node (lf 68727329235005) (lf 1044942872669356068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 927843788759089210) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 105565599039546) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 1044946171204460618) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 9002857878166480322602) (lf 3326217) (lf 3326217))) (node (node (lf 15100813469) (lf 123156242038880) (lf 15100813469) (lf 15100813469)) (node (lf 614467) (lf 12818907144) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 828739301008506892) (lf 8255283307) (lf 8255283307)) (node (lf 3473729) (lf 7231970454783723536440) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 9003074065242245660740) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 7084306408210998558736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 9396019212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314407980) (lf 108861046964236) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 59927477723173) (lf 7084324435803647606824) (lf 59927477723173) (lf 59927477723173)) (node (lf 12470512453668770955282) (lf 127550328922148) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 972868784883023908) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950965997588) (lf 11543740460) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1567320846489067610) (lf 972875382422962226) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105567) (lf 1099005860212703268) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730843) (lf 1080969474624847936) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 1080969471739166784) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 8707493781512778776584) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 134152767569976) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 119856431841296) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772377291) (lf 14965571604) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 97859890610196) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611021453) (lf 131952334995523) (lf 11611021453) (lf 11611021453)) (node (lf 61026049810471) (lf 8264961092519480180776) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482329) (lf 1004423674323501094) (lf 16443482329) (lf 16443482329)) (node (lf 66528306077785) (lf 14764703780) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 927836092177694764) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 113261375242286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 1062950674377728056) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 6936804525309719674918) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 16107044931) (lf 188431) (lf 188431)) (node (lf 105565801365676) (lf 14630748250) (lf 105565801365676) (lf 105565801365676)) (node (lf 6912794663) (lf 91268592222216) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 134153572876356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3260771) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 8043537106642709839900) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1941725) (lf 122608834625556) (lf 1941725) (lf 1941725)) (node (lf 1657395039200723052) (lf 14093533204) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892722831) (lf 89619862355984) (lf 13892722831) (lf 13892722831)) (node (lf 3691405331) (lf 119858042454056) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 14966816828) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 945857082320945188) (lf 8255135803) (lf 8255135803))) (node (node (lf 118759605141640) (lf 981884785264377910) (lf 118759605141640) (lf 118759605141640)) (node (lf 12416639145) (lf 8855301946572114755638) (lf 12416639145) (lf 12416639145)) (node (lf 141302345441441) (lf 909835982755938374) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227907) (lf 103365502009386) (lf 3227907) (lf 3227907))) (node (node (lf 1826959) (lf 1008923977362178134) (lf 1826959) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 1080987064193646688) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 8560117987306438590472) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506487) (lf 134156257230956) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11342585993) (lf 3506545) (lf 11342585993) (lf 11342585993)) (node (lf 129205167055019) (lf 7084387479601361141788) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714383) (lf 101161445556260) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395719213236274) (lf 1098981670956531732) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731956873) (lf 1008913529384468508) (lf 9731956873) (lf 9731956873)) (node (lf 7852236851) (lf 95669054717996) (lf 7852236851) (lf 7852236851)) (node (lf 51133398278219) (lf 14967079004) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 945864778902454308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1008908582051905594) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109979) (lf 131953878499386) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 1004421478253002834) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 108863597101106) (lf 3326221) (lf 3326221))) (node (node (lf 12953329809) (lf 131952335061104) (lf 12953329809) (lf 12953329809)) (node (lf 1663171) (lf 882810539452432392) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 909804095509135372) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 8560172056890246201400) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p27709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1a285c5430a1511161ff844486830f541a0434387aa0d0a1c4c3d307110e0e1e9838287030f4c1c04235841608d2118c20b046108de10582368517083414542e9841e0ba2176c20f05d912be20084ae845f082c117442987fa10a2274c54509d1139e2a284e689cb1514272433d87aa0cf219fc3d5067d2d861e98b6085e3083c17842eb841e0baa177c20f05dd0a36106828c88570ff4215442787fa109a211c3fd084510961fe842489c3151427044e38a8a138a1f5c3d107d50fb61e883ec87d30f441f445618a821582289c5430a25143e2a1850e8a1b150c28645118a861442876c3fd2219433e10690ce8b1b163487650538a8a414a83cc20f20f1416e1ea905aa24716a4350512180c208ca16ac22f046a172c16a511f88c20ad288ecec50de63afa88dc03f081544662d485e9222f15f435047bd91221ef23edc8910fb544563238670a22705cc0d3511183ea0fba887c1fb07dd0b3e39b82cf03c1443603485d10855442e07280e10059102e1f9840aa21315fc0108232a20f398c7d4818d1c4d44160be80d903c1440e0f48859032e1e7e3fe879ea1e307bc878510183f205522aac5390aa943fe2e385eca1fb190c320858ea1f70f5409c833ca1f32144447c891111d43de2e385e8a1eb10041fd84caa1e715143c290e50d66139a878c5390e9a154484083e0a1df0ffc305858ea1db15fc0108234a1d707140e781548f8b1fbc3e250e9a1c2439e0f881cf0355439602e8234a1c7173c2e58736a1c307c40aa50df854637ca86ec5b700a2178486dc07321b3219c3bac84b0ee9435e09c8340a1ab0ff42e28426a083082c2e382308f9341043e450d3819a0b1a1c3c3d3070d43460b981aca19f182c04d828aa19b1cec34d86fe85af0f5c16b50bf87a207d41f440a7810a17ec05390bf2181432e7098e1b053238aa864c5970bc1431e16990c58c9e192c2c750c389a613c2860c209010a09ba3dfc29b0f7d0fc63a983f0a17f410c3bc50bd8e7a1bfa85dc13b09c942e61e986830d0e0e2281cc3f70bfa40e485950b78076103285ac1c5039e055a859c209011609ba7f2c685098d10362ce840c8f7f16742fd83f30412021401d826f0f7e1032403c84b100d1f060e281cf02b91e4e42587928f7316b435047958fde1e523c2c5d11fc91aae0f687490a7218e41e780cd06ca213442988ab10fa1e843e488a90f0a21ec85782c701ea03dc32f866104ca16e40278085005e17ec2c9826f0f861f0442588890eca21743dc800f0ade087c09686ab03861c5c0b086d3070d42c63a9820107dd42be31c83cf019a0b1243cc89d113e21e2856c6390c2e197a1efc74107bd42ae29c87490aa542a60ff83eea03f0ff42a385450855057e0af85a30b3e407a0afcef90b363bea0adc15b038e057a853c121095d0cb61e6832ca14b1dbc400507f879241fa204c0350811428e1fe806301d210aa850c3311fc9427e2a28143005a05bc0f0509d8fe2426e45587c8a13338f411e8e4ca12f213c84ac89f0f31424e09d815ca1231d2429c863708ea423e3309041104108ce10582329fcb082c7f2508d87a20fc2845c1bb01e942260b38506a10f18e433050858c72085c16350838a7207bc83f855321031fe442ac85710a941fe0f783e2a0fb1b7c0b6836a8dcf0f4c37386410e6d14c62a085310ac141ee2a183d30dd21cda83cc69102420bb283bc0dd036307fc08441af835e07140d8486b8ade21ac31050758b7e015c20e50738f5a1dbe44c876ea0e3040c040506f80a201ca3aec80100a21d743b78072a0db41743d7506b8496084a436c6f30c411d863b0886d0c3941a63ac87fe90d721ac44b885aa0cf17e430e506583f605623c8c1f102b11d8e40287630f2204a2831c37503c14186204862120bf200c82ec88910d941660d08101018d1efe82c87bea0b71adc0a2833e902b205482cc8970ffd415e40a88970f5541562d0803f0819414e35b814509c941460f481c30aa21e84455884ca09f21d43c8504d902a225c3bc504b8392071c16b872b0681412632382d68c470244063461f8c46159430f50478bf21882822c3d705a91eee2a3865109011dae3b587baa08322ac43b480b912e20523acc759101540ee81d845d2081410e44b87bea08300bc0198df2a07f04ec0f0482f8ec620ba432c5b708351a7e3ae88648ad717842b5869e901b1d74406503d90322224416503b806a00cc75a5039886a1d9c3e15037902a225c435481d8e7a19823dbc8990f6d0b461eb82d08ecf1d9c40e47b5912e1ed281ac8890f8140ce429903190fa1e120a1c13f028600b20a0c141027a00b2817c137026a00b21f7c3d107dd40b606680f69fcb01a411a4b61876e07d41f743e187920f82560cb6106aa0d1c1a98ac096c33f945b0834915ad3f961a58357156d3b2670982a11ed53b1e6f98ec305363aa2185c2a11c59084e102821285e70bcc7f28ec91dea0bd47f442f39d8e0c2c17983071db140ae815830b060e3b121c2c7210e3205cc1c24ec985f20c3c7644ffd9d660c0c7bd4fe59ffa3b1e7f282ff062a3b1a7f2cee905f63f92815ceb1062a3e7a7fecedb1fc20c0c7fe502980c201940f04de986be04e40ad440787e6101a6c8d0291b2200bc0198de89b2340a46d080391b2140a60188037007a364a813c2a30532384a812c299053e3aa2811c1ef07bd) (q (ReplayFast.packedGroup 6 0x1d4485451c382ca470a8fbc639210a1f2432f51f582de05c401651c3873e470a8f9c077005947c60ba81ac8f4b40c43d24823907e208a8f7c8770cbd477e31c80cd109a214c84d903110f642bc8ef80f490e71dfc43951ed8e820e4c8cb51eb8d5e1cda8f4c63f08e5479e3458736a3cb1d441f751e38c7e0b128f0c1f521a1477e14d865ea3bb17848edc69f0f5947663fc88550aa9475e3b387a6a3ab128c287872309c9474e1d5874107c1474606680f4a39f14748e6c73f0aa5472e88782710e321c741c381d123254726429887b2062213484d80cd0c72421c444824501ed471e1d5918aa38b1c941c351c38db60db28e0c605050d40fe2a2903ea37f1d048dec3e10e0246ee44287f2a373175488a51b784ce0db2849c4f92125198e06481bb0cc545de0ba9176a36b05d48b95151a2a2197a8d9c7190e3a144428790cf0956442c82251b1818206a2898c74922624432325c2d105ae192c14551af8f6620228d6d0330aa946ae84d8780a353075c0aa51a781ae11d28d2c51d22bd462e0f3918aa3471d440cb48a78dd2144a0cbc1fb114d058e0b18196a2bf07a4052910d22be214c0dd903101e91376356813309b9468603f919f83f204228cec139067d466e3a98201114d4666066919787c2459c07a51958dc605dc1738388a32709c482251919102197a8c7c17f0a21229e1b0908c8f3f1e7c453518d82da1b7c1b6518b8a3a45728acc15b22b2055a8c4c1c903ae055a8c3c05d0465461621d850ca3070a547915181a262154a845d08b033145fe2e38232a2fb05d4288517b8c6e11ca8bcc1670a361b642835177887614428bad06d0c41457e0f4915ea2e707c40d4514f8db6227c31c826710ee426c3f1914f058945c60a9908ca2df10ec8b6c17f0dd21442331c36d04ca411232ec6630e1219728b5c74b07c145a607b91678f0e1fe28b2c0dd2089458e3a683e0a2c3063c732515fa21a425c0cc515d8e9a455c1f0515b82b6456609c8362a2af42042a951558b5217b28a9c87b0cc122063fd8880a2a3451c2aa514f83760db28a6d1050101452e31b8660a293154c8a3c85510fd45163289044a28707f48a0513b89f607f489d514189f6158289fc63f058d44f62d585c50bd944ee29785608f1303dc3c486608f3740c43cd5139905e201289bc3b505dd44d636c8504a26721e4380415d83ae0572898c701225f2214427512da21a44ae81980f6a253091476043f187a20fc23e2c7c50f51449e7ce8f5d1f221efc70c512583ea4232882c05900b60782879c7650f4d437e2d385e8a1af07ec84650d38386218a863c0f50cbe1e263c48880a15b02d40165089819e03da841ceb50b423b126cacd951baa0a6c6e250619c523f6c14d8f68a0b321ec32f50518c8e0b4a825c7ed10b140e6090869105dd408e37f859b0e011aae1e986aa859f0f5c16748b18a724142457c3f320c115ae2ca856a85ab082c16a48ad87aa435a455c3d7218d029e14d80a69153082c879489f8e7a42b2436c59b10d922761e490829133150c8824897811640e2448c29f21bd22261e790d287bf0f241ef440d87e61032204c3f30811221e29d908890fb072c825486587ea219242bc04320b1212e021907087c70f241f142c5879e0b12135c20904d509be104826e84db0824136443987ee10e2420c1eb2059154e29c8552882f0fd420b441d87ea1072197c3cd065d087e103821e843b081c10e421b840e086a110c20704410b1e1e782c685830f3c160443587ee10d2195c3cd06550da61e5836885870f3c16147fd8792408a1eec3c907b90f6e1e483da880b0fcc202449d87f2127220cc3f50831106e1fa841a883f0fd420f449987f21262250c3f90941126e1fc849a8a0f14ec28344738a7e11ca3d1c7fd0f451fee3fe87fa8fdb1ff43f647e18ffa1f823e8c7fd0fa11e263fe87888387215c0e1479d90ae1e72413c857104d1fbe42b88408f0f215c3c3400f8fde003a3d9c7ef0f651dfe3f7877e8eef1fbc3bb476590961d923bec84b0ef921ee43e887a904b21f441247cd90fa1f3242fc89110bd1f5644887d4906722444194885913e227241fc89f107d1f9644f87e48f8f227c3e34861915621823b4c8ab0ed120f6455883c904322ac41047e391561f8a3ebc8ab0fad21d643a8886908f21d4423483990ea20e2422c8891089206644488188ef722243bd4837913220da42dc89710b51d5e44b87569053225c4144717915a1c5a441c8b10e2d218e457871690c322a438b467f910a19fa42fc8830cfd15be42f856e90bb21742b7485b90b615ba3d4c8630add1e9e430856e83871e9c0e147a58f4a070a3d1c7a903851e863d181c28ed31e840e1400f8ed2003a3b2c765001d1d7e3af800e8eb71d6c00747578eae003a3ccc1e90a72154c427889f0f3205940cb889d0db61bfc42688ab0fc60c141b5c3cb06d50db61e5836c8a0b14ec28244dd8a7a1372238c53f08e111d629f847488670fdc219443787ee10da218c3f70861127e1fc849e8aa314e42a8454f8a72153a1f8c20107e1439610590e4a177151485d50ef841a43ba850c5d1214144360f690aaa0ff1d3483f50b38bfa42ca853c691214d41561f990548a6307dc298507d879641f283ac3f520e941261eb904885a70f5c16942d987ae0b62240c54709010a161068284851308341444287841a) (ReplayFast.packedGroup 6 0xf4c1ea831905d61a1c6854bfd8542084a436c5fb10d92fd604384ff086d119e2338cd325da32a23aed06d0c39119e3ae845d08ce340463a8ca90472092c60744679a02119c6128c750b32084c3d587b10f5e202c3be905d17ea119c3ae8c2518ea34042cc8c1d088e11646768cfb208e17e49314bf59a0e116c3ae446788ce1d725f4d0d90bbd119e2018c7519522fd42338c168ebb1d745f48c1d17eb32a414792cf18ea0a4c6624be9984a31d4680859919524b4c5f4824b04261ec43ba880725f241bc6a54be98eba309463a8d010b3232a41e983d507ae3334109823904920bec117823125662fa45fe801b0af62ffc146840b17ea2024042877f256933366128c751a0216643d888070816338a3aec75d19c52fee96f87b08ebb1d746128c751a0216645fd824b235e4be25fdc75d184a31d4680859919522fec1098239181f4acc5fb4bfb98ea34042cc91fc8ebb31d465483d507ae1d7402e82370af64b9463a8d010b324bcc6548bfb1a0d1d766128ce319520a3c9678c751a021664205875d17ea0a542318c0e8ebb32a414792cf18ea34042cc92f325a6092c3ae8ccd17f60a549714c1799520a3c9678c75182e0a5497a446788ce114c97392f4984b31d401c8041183a11746714be997d2470461252fb810e10d297ccc750066102a680d2f31a014bde3e1877d25794bd6654828f259e338c6838cc508ce0a4c60e52f387aa32a41eb904104aa07640e5825302a901c601a840b214a01c2978c66b0bcd1f162fe87c521654bbe3bb906ea59f0f4c1ea83d7050e4b3c14252df8eea41ba68ad2af0f922222641c23700ba098a62bc5830d412fee9768bfb190634541808c5697f731d45fd83011889470612892b29a4f4b7c2054bfba5da349c8e0823904964acc5fd51c1a54a0f4c1e8828f2382331c14883bf1a254bb61e983d507ae0bac174857d25d7007411b52e98d3e177a973c72907a61ccc1ea83d7051e4b942bd860d046e006c14252e587a60f5c1478295050e33123aec0330eb94b8e1808c68a5c3182c04d828ca5bf202496ec77700e54b6e2fd885aa5b317f421a52d7905e2042839d07304254b5629f80d703854b4e1ea83d725a317440348236a59f15ec00d8236a4c7021c93180aca58f021c96352cd8b6e105a214c05f08514b2e04585fd086d4b2604380aca58f1ec43be80ac85e3048434882f0a58b1f4444152b987a60f5c95c51c187a60f5c8e052c383b2072c0aa52c18d0e0baa95fc87301594af604280aca5771dec3d752b981220a1295bc67d022e127295ac3d307a202b40c183c0a5670f541eb92b180ba08ba957c6390cbd4ab61d283dea5570f2c36d8860a5530e641d28b76a54f1d2c8cbc1eb232d4a960208405235f46bc10952a3841a082c16951e78d1e479a950c6db0e01486e016910b24354a7e0fe813b0ac21c6c27351e981ae47a294ec13b02ad4a6e38d872b0ce148ce28b86d90e7e07a48e783b124654a6605e81f303594a5e0fd83e8a52b013c01a8073214a101a949c17f0dd2143a91ac73f24694a4606c80db00594a3e0b8816f23e701ec8f9528da2ce0f8a945c1650db60daa944c6b506854a1e39f85170aa54a161dd83eea3ff07b48ff528383da1552940c6ad02660cba93fc2d70c961c745b047a98f661ea293ec87b0e2d49ee1238ec0a4f344bc38152779d8609247ed52759b923e6c1258eb08cb72144429888f10f61b3c389865aa4e71a9c19752719c520a847604b259c320a847584a6b94d62c9428c8a6e94d7145c28e8a6aa29717748a5526f9d7a3f4c1508e24a4db185c381526b828a13a28c0c6d923010c2e762830b1fbd49a635286caa4cf047c08d81e0a4cb128c27052638a3610da930c3d302e6078292fc173070d49767598e1b05263d7a913c133244d496e2f3825ea4b318141445257a13a0b128b1c1ef22c528c61a38a30a3df07ac857874b21361fc41f145f190c247ba2f7c5ef0ae217c2845c1e50f0e1e748455255888a11a2929c0cf03ca49468e79033a06603d2927c1330d5a070c3ef832c8f4b1e9407a524d8086031a925c4a309c948f691e817905d14926027821ea48f12ac26352458ca224b291ed079247a0baa921c609051549063288662a47f1b64380523d8d1e143a412c82510a5434606283b921a148ee19e86b105dd48e60a284e6a46f04ec27352358aa248ce89786fe8a6313ec2985231819e03345a651818e7e4602917d10b05ad48b620083ff0a1948ae29a83bb245303140d7492d81d20b5a495cab3125624b40ba91b1236542b629a81cf026e04d48b991b12159489e356832ca44b05f4288522382b601f48178158a18f1cf40f28617014a431a910c17903c1487e03680f6a4330d6c84691418e361c7490c479f8f3e0662292c525228148762979140a0b3185c39f910d2262214c38790588f3314743cc521b84e64112909c5290e3a1c64074843b05ae12042858227044a484a8ebc47508e616dc8eb8436a433088c16b81d70681485e2519052a42b17440348428a427128c214521182d20daa8e5c3b52395483e138914581d24512906c77f1011482e3b287c282c704940b150dd8c2a4372904c69f1001481e84a8198a40b07bc8ae518f85120a14305918e907f20fc4275203a2ce41fa900c3e103321e743fc51ff819e03d28fed1af081547ee3a8910ea3f3))) (q (q (ReplayFast.packedGroup 6 0x115465392db19810226876800d196234942cb840b10064174404877f0f2a1ffc414880b096e32e46a28be50a6e1b0c4d68cb709fe126c24f856d0cf610dc218808908c63304094818b09b21964378861a935b12dc65c800d196234942cb840b0ffe202c41488090efe1134361cd45182a063c2a58cb72656329c95e829318dd152e27f92f117e9003625b8cb908da32f49a984c1097a330c65f85950cee117460a844708b632dc66085f9001912de2368cbd0a8a150c20090a7195a12d425b446d8a9632c42368c488a973124692859721da2f941fa93530a82151429b854708161ffc40488050eb220a43ca88391a6232fc6a2854b1972134c24d89ad17462ec420e80d500aa04a486186c302ce07a43b4884d0aa5152e2a285430802429c25c854a9a8b15142a18113022232e49828cac9a6334948768597081620243ca87ff0eb24d4c2a085450a8634c45d78bb1083a14646a1c009025134c687685450a86134c65c8401214e32b41808c6e9a4b01046374bd38002102a2a5ccad096f0c14661446d8a8215140e681d50a8612dc65f846d196e114c60a81a9031e2a345488a8f09da153225bd0ed09d61514261854b176a12dc2698cb888db43b45f28545039a075465f846d19862f4c25d8c15035232e40c784d3151911b635f846c97a7114c65b85450a86119465f84bb26ca32e22a5ccc30d7e32f20efc71f039a017412883311a260d8c2be82eb07de0cc439a81df26ad029e39a81df06320c4c1868301014e330c6a48d411a5a017412883311a2615f49ac40a7861a029c2609342814f0c0418683131a8a029c6588d431a62345c128868717a5029e0ed81cd02b243b418083130976130c2a580a719bd2f4e39881df00ba4d7a053c0a704a232aa2a5c545039a07546928d1d09a6152c68d845303524d84611454b8a8a150c9b140a7898612ec87685410a8a150c0538331197232fc269936708a632dc27f93450a962f4a9b3ccbf0a8a07340ea81a9182a4d860c78a8c814f1a1c2618045007a150c2a382ed05d6008c00e836506de4d842298451088a15ec0408d1301da32fc6538c151982063c0535361898612ec87685450a864d8465c8cbf196e4d96269936389fe2eba9b0c68705d60dbc176801d0e6a077c16a4d4586020c34189873103be34e465e8d451a42094402e868726bf0cc411782eb06de41129aec03120dd43b62a2854719d643b4655535b83b607340ab535985d64d5e1b782d4a6ab007417653538b6e16cc9a9478d8ede1e329a9cceb0a8a151c211535184a243925f9c23f04962fca9a7c09105114d361258bf8985f0cc41754c1b98364cac61752db8412164c96d534b85da0e226bdcd7b09fe361a3dfc3650f7d3346150829319a1483690680aca693134c5da5347a666322a835c59920d546b62cc8212a1a7181414544978eae125c42d4c4f8caa124261fcc4f060630fa2a6ca950a322f0a2a5c5450a8613b45d7446f819e07b48d680f6801b13fc1fb8bf510361d9c41787a7001a127a236c5410a8a14dc2a1854717562f0c5de8bb508de11b42a6854b0a06140426b84d521a54d162a28bb4a687054c69853418c0a18ba931c4ff24c54ad634392b48837015c2df841aa67f19f424e533d89fe2a3a99dd0f90d9d4ce640a840ca66f17e4416882f1032201421b80030819407e02f901ea66b17e427f8430a66715142a39302a663044c094486d853621b2997c583095d4cb61b283c0a657150c2a393298136182c22253278d0e0bba992c03702260fe43b190b689b3136c26c846f08da434a991c01b018d035606980d50ead4c861b783bea63f15142a19304a63b0dbc1de531b847a4a528f1c0d723c52f5628c8bd4a63307a49878552a62f13bc98ac8371001495e06b863f24ad4c4e3a5863703d6454e8a983e2a6231d24886930fa28e1982986c77b0ebd4c2e3a583dca2a7454c3fb530983de1d3436c8517074a4ab4983d1bb0dfd4c1620090a6a607017c21253018e7e1c0a97fc6e902fe0e1a8dec7410db246f297ec5f9198b167466252f98416096a97ad0f90d954bce1af8340a41348242ef421d80ae087210dc321043536be3f2836a9b4b369418183051b4136966d283191b5d4bc62b6849ea5db0dbc86752e78f2a04a2972c57d04694b8e144857b04654b7e8ed8212a5a711ac93552b982a2052c0f052b586de0bba935c0871b3149262db8051083536662fc84349a5317ec14d90c09a270cc411a4d118b724922663c5b70bc131a619882ec98ab1adc9354c4b807200cc6cc4c1d808216942054bff98ea2ffc60e8c4b05f60c0462a4c4b98960c4c6894c5182ae095c0ac4c438e9a154a60ecc1d18ea338c5ff8c43055e4ae2621d2b5188631a41808d2898871694020840b10121ecc6638c4b18860a546284cc78602331c14a8d10a5730f4c1e883bea403079c90052b585524ae2931c11724c531462d2804107aa0f4410982f504720d8c6284d118b4a01041ea83d1081620243d98213061a08e41b18d10a4c719f424f51eda5aa218a8e0c5fb0c4146be1f1906d8ff62252433c867100e10126a5c74707c5341e1d58b0c9a0307ac8f64ca98ed620225ffcbff18e921c665488710c4133ee3da821c99db17ec30e4ccd830604a2662c40b20be1872654c80720a930962d392f0982f0f4c1ea92c0981f008c1744bff988a) (ReplayFast.packedGroup 6 0x22c628c816711614f462949292a79f181c14353cd8a2a1332940c21725014f2e41387f8a793007c21353c78afa160c32945518e7607a42a844a9895210ec28553c58a6a06ba9e1c607269d15461d8851d0d364ecc2a853c18b8217a29dfc5c10bcd19263268648894b13dc2525381a776163a533c3b114cd424e9c0935921254c3601b930ca77b1de405653bb88020ff42705219841e1004348858e92970d6c90c887d844621f2383c9491296163a368c20d04164d9a0a1c14309cd129625290ba8d9b1b4438386cca77303ac0f053b58d361d149da4a1183d228429dbc13b09ee492a9dac54f27672144427888f110a1b2c38690cca763024c14453af8db60da29d6c69b27594c3698680aca4f31d142aa526d828a0d0a881c7450d363b5a722c3ad1c893b5e28e91cf076249e2722c69b24d936f68818552998333047228ed71e3d36966d28dbca75b1bf438686caa60322149804ed7860a0c6476b53ab838a143a9d4c1cf06851dbe3b7875aa2af1d348ab87fc911b221444653a78e921552722ccc11c91330e6618e44a6fb4df40f046ed8dda21829d2c5bf083d01be027806ea74705141a04cfb99f61eaa7f8c183078d08762df821c9d173a2c1808ff0a71f04749c753a183ce4aee1d583de9bb314d48b940ab807202ac95d82129b53059c3cf923e9b4b36946d483011bb1415e82b8436a73f128c949537789f64dda936c51d239e44bc93647998e7e1e62864c42701ca0b42433c86721914e760d283c69d9b019411a4e459e0a39141828ecca70f023c9c3539ba0720d0a9ccc4a700594e5e0bf8388a72b01a411953938d362f1a9c8c71d032d36f66d28dbca5eb1a6c97a8554a6fb07449be82d0a71f0dc4177538d85ba3b4a9c5c73b0d361b2a9c4c2db06354c8e02e805b068500460089322a6f34de4584834716213a561828e94a70f066c063538584ae17ba9c1c3610bdd4dce0f79372a70313e491b407180a201c29bfc0311b694df61ba80970c954dee1ba828aa6f30d2c1aa8b04a6ef14bc640537583ae04229b9c74d23b21ff29b8c1ff21194dbe2ab8490a6db008c063533ba6761552057c223253d02ae057800301554dae02f90d4a6d343e42aa536781ba0b42586d367074a0e34586536796160e645895363953e2ab41c98a9ca6c307140e88108a6bf04641764075806a20243bb8074a6b3017c2135357a412102a9aac47b1b114d3600580aca68b0cc49aa8d12a68705bc091406f806601ba3e2c3f70f89486e951921aa49f14f492748af8b3a22ba692c1eb1a49460628b9180a54b16949524d158c723452936c73d24d942b60e390aca29f0e748a7519983d646623ccc3990f314cfe2ce8404997b047465e4cad83da32b2378c5190de12ff601c8bfca67b165c88d52ff8076102a96ac3cf25a946c629a91b0a5e707ac8e851a5876646928aec1ed22b942161e79084a1870a6c861509d84aa4272978c751211941ae019906a9a230914688529f82724bca625c04118954a2e27c929ea50b0e7c94551d383ce474a8e7c1e9239d424e0fe9092a2ef14b48bb50b787e642da3fec74d0ff949ee93d9285130e0e44484528587260eac476527b92e226941cf88eea473083c10683bf078e48860b98388a263165c20450c3810a17ec13650a78d6e48e284ec5a921fd41c62e085c30e6d3fd628e91309fdb07d49424e8f8a563a3a769c6a70659209613892fe88eb154c41284749d1f128c743c1750a1d39c60f881568d271cac392869321f939be2bf85770bcd39b603384249c8f073c0e381a89b1317242134d4980c607826a2d2751a77093493d4d39819e11c2698cd311cde0bec7234d3186260bf47694d2587b642744444cc399860c0c1808e86998739b418c8fec998333047fa83191ce1330618183011d1d32fe233823f047634ea037c23d20e601ba5fbc467047a2fda65ec1d503a632e68f382ee996f151c06f81e089b313b426c482d908a20b218ec2dd06391926324858e995b0334819910c913b1d3444e4ca78c2e1cf432f4c9b819e18dc23a4c8184021d4c2b04c6fa4d617e42358c4f0c3930ce048828a982b07e444c91f30a864882378c1670de12fd60f692868de307a40cc44d98e8a49a2053c5410a862ee4547851d177d022618c830518f500360e681d50112003425d84d9014e30cc6bf84c3035231246c4818f0a86111c99e8d72814f00342618c4901120034378840326b6029c64d46f1a1da136437884d30a2a15140e681d517ea06a45464bf589a615042a28543175e14645d846f1801a12ec67a44d988ba00360068c4888db134c95b400d88da022400681df9a420c0464b400d801a13640448c97061a077c69c446d89b2339c04490ed0b2e00fc20588090f2a1ffc414800d03b607342368cd503be0562236c05d02220bdc180812917ea320425c86f104a211b400a907097eb0c0464984d3267d2f9608981111a3926b61ae81588de315142a186c38d0a12ba33dc68718d11366044935a896f1a1c350408981121304673446d9826063c64d408988da3124876803f0b2e102c404877718f2054c9a6808888db312463c830d19b502268378bf8801b31240068cc10112117c65f400d896e32e4876800d196234942cb840b0ffe11b465e8089197e12fc661867709b232dc1fa93530bf2216c1028c6e89b343b41fa93532656)) (q (ReplayFast.packedGroup 6 0x49529edc20b05b14f260f5916aa4ab09d492a46c3899e1b0c263539983d60f821c6cb91071a2e0a962c53f079e18fc96282c6a4fb4a3407a525b82720552586c20b0b0215e492d452789f6149a325c2590b8e179a293cb0d016a0304299848b03ee150464085610e361c64241846308ba1134293864b07fa2704a33930300be4e6485d49c18b024f22325c71b246e192c4e0523994622c3c1d28b1e94630e841d78b909383270451885790052162c25786a1098928c605a80c1205e39c24e0c5770b121a849ed464b8e3648dc39087190e72031405e80b5018201e404f864b0192074407580af247227041c581aa9383465c51889c0a4732e3c5c28b0f170e2e345c88b8916b614fc31b86a50db20f3493e8ca69383465c5218a3b148e28ac30b86372321192e04f864b0716066c91c81e1205e23444d589911382456606792a68c9706ac03c81cf02e605bc0ac82510c960a147ba893b927624f40164b0d818a02f405a80c10a66122c0fb854109f632042b0872108c617bc8ac8081229a016402e819b02e6192c1428f7515422c34a2754698afa4f9aa33d29d1cda055aa32c5710af618ba7a9cf9b1ea63ac2a31c05f01011f661dd90a8836b06d40d987d883731fd43f887db0fc606e419654618e4a1c64338539b828a429c82991f72735517e09c8342a4af495c8b1545d801a34128c8c74b23220f722f5c5c50bd5516e12985eea6331d2498c4193831e064c72b5161a2c238a2a2cca5b15b20e7c5624a6195ea146c5305457978a2e2c1d58a90a87f00c420554378b4a50fa9ffc60f286d2e763a28b9ca7471d0c9ff51a78c7e469a5fec59f17f9129635784a4a72b1adc9d151f78ba24e528d9d22d2365125e1fc8496a04f0f3c8fb4f359e6a08ec7604f43a0123b8411f8f42a0172f045dd851915253d4e11f8f289d3f3d4c12482431d3d3d4e78a823b1ea53d2e82f84049dd3090c1248ea09d933d2c11f8ee89c6b3d14805823f1dc50a8e1518e349d8f3b1c3298ec9052638aa70ac23f1e6d0a8e81382a31bf20a5470a42a385420a8aa2ac14703c13cc675e8fd1047e3cc2119c05d0465514e0e7850e908b211440154519c5208fc706544f9f563acc11f8f2aa85f50bc1a6835916e1513606e81088b97172c11851498e92452432f4881910250ca74bce971b91512e587889d16315126569889d15c1511e54f8aab069e2a6a329cec7052a3b222e4c5c91fb50a8e14d82a31d5917266ea824b1d8511ee2e4847b0ca551160fc9443a6ea055aa20cad315420e9c52e516b910245aaa17cb9b06a22d7296ccad5157e0d3c5794881910250ba879c08b25b140866f98e3d031e3afa751c05721e5377e81791009b87168478f4b0586b20d445824dbb8b463f7a6d8c599204136ae7518dc11b7636ac1218db09b833704124823b1b8537066e08dde9d473a5c1268241048e3a8a74bcf471d2e09147724f47849608f47a3543f8b3a165c78e501b8b32167c2d2901a8467172c1194dc1847e3702841d0830b4616947df4f659eca0a547e94dbfa252374c6df8daca25350fc8948e92a87f092c11e8f34a87b374c1248dac9b7f092c11f8dbe9b8b37546d682951b8950ee5728ae109da2b727b1c5f91ec501d603a84089ea301440278f50a87301440278f2ea2eb0a848ba4da7807a369aa1bc59d02bd3dd67b58f74a04b3d8414a8eb49ed740947b582911d8550d614b90271ed53dd67af8fad052a3aca3f4c7e90f9a478a71ace351eea0a4c77954338e960f8aa18cfb7254a3af2a17c74b0cbd50b61d383daa28f451c32e51d9a3b241faa15c32f0fba0b0a8a8c74922a150a60f7874d0aaa42048b15427910245aaa12c27102e60ee41c345058db2059c28d8504a097473c82591c2a84716b425b5381894a13dc9c052f58e8a4bd2a10c74509da4da426c541f839e075c04e902e8fb31f6476953fd8e661cc4303828d27fa024c0f047e187961a9c1a582dd11061f843f6941d9da606e60dc836aa25f44bc866541ba0da4e2aa0cc62b27e5505e10682b0a2fb015c10f4daf8c560ae23eccdaf0fb1149e293917c90d31e544344b9d8e8e2e723eec7cd0fb949a634d873b03d60d54956906d24d1505627c815896c70d2c5b14e759cea3f841808edaa82707bc2aa541186ca42caa07c26304b601e411b533b8e8a1a94276933aa81b0f041594b31868e2cc2518c3551461502e9f384e8a74b015c9d244758e7e11d29f6c4611901199633293eca0e741cc03954098a5212bc2654ff387322a025cec73b17393a367468f1906023fcaa03c27701394ff604b93fca80b16042c38652a8071ed468854018d0e0bb29ffc7450e8e2e62745ce8b1e294ff6303828ca7f716ac9df53f983e602ec08453f780460bba9ddc5c908454dd60e3937482874eec0a149a393461a6c4d353f5871a0e8c1d28a82a7b31a1c9ec53f3841a0ad24d7c9c3137213b44d753f186aa2db25a0c4ed16814fbe2768b86a7db169c9df4a7787460e9453b53e38e661c94398871d27c54fae047808d03c14df6399873105960b349be50638e661cc49e793b120c54fa608e837105d14f9e0318426a7cb025c0f053e3a1c608da9f0cbc709da2eca458c4ed026622c29efc2ef06854f7626384cf0d0a1a829edc40107f613129ecd21909954f5e106820f132a4e5c4b853d582560d0a9e9c1670385) (ReplayFast.packedGroup 6 0x2aaa80bc1f124c13bce23b84689cfb07ec3a8835d211939ce29a83c09c9714d40d44e3f9cfa3bcc18c901685ff0bfc18a8e7285ff52c472582ff1c7d52c617e83171db136269228d8905ad444e1dc9112a95f173435b8428a95b0d7487d54ab9d8e2432a03c17b280d4c0652e8799158d4aee5638ad515cd36f60f485191b7939ae27b90ba8fcf39ac3f346018a3a4aec1d593010fe517fe2ff86010e6d4ee69f593b8a95318b4313858ea86f1c6c846501ba18a163c302904498af15cc62b4ef9a4860f9c39b4ef7a03650dc77c85931ded529e1dd90bea5d31eb42b492e8a9431c748b2548d841a017c1fe804329194966155925884eb160c13a548789a21272a1ac03b2813165c2dc9356a7cb50242674a1d943e0d3c50e53db8572024415953d381ba0b5a9e8c1e90a32154a987c605055a30ca93cc1ed24f1432e1c59435219522464488ec3053a38aa936c6b724d93bee7c683011cd11f9e3f38efaa5ef4bdc694522783f6496a13ac275115547ae23b90289023521c40851df8afa15d42f351db846a410403090449fd311dc2134bfba0d6092c5fd4e7f8eb24922739ce7306020c4c7f44e739cfe0bec739517184460b5a81bc0cf03ce0f2429f943326261fe49e987f710f61fe441387870e9607ac32f8637019e164c23980f50bf202940508621206e10da8b3d16701e5451e1b092968e070ec434d8702a1bf05941cf81989b53146c6d44fe59fca1a82848c1fb22e141962a291ea9fd715f42ba85ec9da7128c9e84ea383ea52820bcc1790956143207cc3c507dd03ce07981b701f120fe3a081670a364802283c553107e141a742c0cf212122c63a288b08483090412286ce9b870c147624cfba8ca437a65ec75126e1193e06e9367208a07843278ecc97330ebc82c4b95a28e4432578c45f05712b561cc81b4946f0a1404993e491171d249878f3490d31d248ef8f3484671cac119834090bf16042bc85e68fcf39ac7f583011d091f862cb8dc28bd315fc2bb85e88faf16042bc85e88fa715ec2b985e68f1f08349ed4761a3ea069a2fad0fd0ce1127e01b818d01590f7e2cf875d17f90da62dc85de865704e41ea873706860dfc65e4193832637ac0c88e1a863b081c751431b8a8a151ca5141c18cee127a0dec599049641ac8ed8cc6837333ec10941b586960b7435386db0e761a6c3eb87d31116226c18e831b0d921bf401e8593036a1f9c942836b06d206f40b485fb052a1f8432b81290ec21e3a0dac69b0db61cec16e834b0fae226c37e860f0dfe1454353888b0d92164c2ea87d3063a4e2c275831b007a06e40da83df0f020c843ed832b1da6489c11f85b9037e04ac0e0812d0fc218c432b85f510d22b5451b885f13370d84832485f840a00f45cc899b172a2bc438d90bb2496124c5cb885f0a36216c3c5812895e3183c3384a37990207f42b081570e9e01b403f80f7146d2b5656a8c8106c607f40ac48698a3a04a443485de95ab2bc456a941d8ea219c20dac34b05ba06d23ebc7d70fc65072a52cf35210250caa51c5c5084552560be9494a9430eec8f2549f827639c2a4ec759082d1e7e3cf86fea93707fc1f454998b52179aa4bd1bb07c117f61ff85ad0bf952560bc802c914f05fc45346e18dc21b942c754938b861abc2c740038a7e14ec0015491831e206c301c8470a4117f6301858e887314fc29d808b0bfa10e2a3cd48928f2147a001c80f0eb220643ff84330006102aa42c53f0a765212a47c51f19f920b629d853d0cee147c41684988a3f14ec29c851ea91b0244016548b8a7614f433b948b0819147e379851ea91744e424c54898a7e14ec2fc8430a59b14fc29e92cca90f20e42775485810e10caa41d13928f952060c7947d105a1482a3fc18f0a4151f629d853d0226126aa3dc43328f3202c421547580a2106221bc5f9086d455e0f79156a05301a4a3a4ecba05208da735cecb06320c0c73554778a4613ec64054758ba2109a273c6b309cd490e1bb92429d97390c1828ecaa8e3191c8249323a6460b4aa36c57b0ae617b2346d1e705d51a2634686890e6d4c8e070828aa1ab43542e293e700d24122946c6830d021cda92ac25321fd47660f283b3014a0662254c6e1095146be0f5913f87520f8284fc0d7227d421e31f8217111142162d385e69ea707bc8ec465f8c6e197a196c1eb251a03da16fc2df06593cd63a4928289b31d141aa91af09b11f262ee8743019a421c3e49084938306a404f8bfe82df14cc0fb947102de04ec27c928b28da074c0b8848313823cd473883fd00be01f484f4f3583ee14cc0b784f90ac21c6c640854128e204ec930925527360d8c0ac45279ea63cd412482431d2505be293853302de05cc8b9464b8c9617ba7f6c5c704b105be9bb816f0a4e14cc1df81ae82df05bc298c7531fd905be299852702de13ec0fb947282df14cc293947502de05c40ba81cf03ee434492a853109f61c6c0ac86c30822116ca3b82b500f20a341b1858305de4c8aa3bc3fb08b64fcc8fa547583ee06a21c6d2a9071951ce85a81a8a8e314cc293946f83a245caa36c5270a6645caa35d21505ae19449dd525583ee14cc29381a924aa13ec85a52558a4e14cc0fb853109f64ddc8b9871d035e391c0e8817302ea05c4241848d02b20b5c822825100ba02042089255077d519e951802d2216017416b52558556)))) (q (q (q (ReplayFast.packedGroup 6 0x2644013858501f20a2400c802100fe468c063862f1d8e24ea47ac1ed225515464b783fd132216242bb86a112d2243c48f88f1068a270c4dc855111e9247e4c880f9004215fc913823704be36ac48f496f8b1215dc35083fb08022552487c5770afe17b48d185e6911b3b1c48743fd8b1215dc350896907fa14a4a5e43fd8b1215dc35083fb08024f3447890f113f227a41fe83550d3623ac446938a92d30fec20084fb0a5e13124b2c73f235e4204941496180fe4402471c4f711c50ff61fe84010d4a1a9ca6349558a6a133249ec63f23d924d61a4928091e3100427588f107f613142c485770d4124c631b916a91e314bc47889ae92534a94758492583e2069c489c1cf02b1242e2798903a62a101a47fc2b9056a0ed414648f98e961982478c4eb11c523ae36c87410dfd238e1fe8401296d23460529200912b3d9475e488783aa1cda3f5c7b50b191f7e40a926a8fb305cc1c044a18a7a14ec25047898b1215dc1fd84010d42132a355d1c90d551d76019859f0eba084a329c5a5042517a6834840a8b1b16fc8be44f98c1e194a1c2c1ed2066154a0ffc5150e01066605f82b081f303e40cc81ff11e210041ff84f9114e265c4d383851346267227cc0f9091a03e40cc81ff12e6269c4788799133907fe2c4802b03fe472c17780dd004215dc1fd857f080206d435084f9046a4d9c16b871d21524dc415490770a63054c26544f981ba065c8a391a10e3a0aa48b241ff83fe468c1b0807f1cde098a0ffc53122ca037416b84f903fe00842bf823506ba06d41b783e88a6307fc38e937107de16349be8531028e41da2c6c71d26e203741eb80210afe0b449c882d51a2606d2298c5890aee1a841fd840108c2133227cc1ff004e16141e2828b29420fba1c2c48d01f1066607c8991298606641dd80bb15e106660cc894b03e6037401080270b0a15fc93f84f922ca0a2c1db83851a260fa227cc1f30e561c74398872526e2444419b819f059d066606e85890056009c2c2857f05da066493f83850516459438e937122224d440d29076833303743ec93f9294e1c749a882d681f32644a6180f9033214d427c4385876e0e12289c5f9063913e627c85131216238c48185890aee241c2f486a10bba1a6c7ee451386c2145448583f111fe10040fd908d07d21c6c483838b06964ed427584ed217623e227cc32109f2144c8d188e28a271d442c281f51d462d8497894710b1a117ca6044f98ea200842c2857f047208d4a6280210afe08e411a9049091623fc0e491e507164bc41a281d70a2a241c27c93b5121513e61fe840109d613b427188f8867f1d0c19f419981f226440cc94c2867f033c31b85dd0f1106664688515004e16140cc833f0a2606941db83bb051613e422f8ec68a27144c27c835d0b1215dc4b783af06c21a844b589130d36084477a4513a39614c475187df0a260d744b447df86ba2592289d10d109e22141ae896f12aa25ac36d8399219913e61ae8934867f07d42bb858525e2529c31785890056009c2c290bf034a0edc14582ef1d8e06d449a41998b1200ac1fe840111d607ec62a894b06ba4bc447c88e30332472c17781b48333240c48585150aee16141fe840111ce18bc1d782110c2e41647818f0f11fe134c2ab8f1681f32644a6180f923962344a598199019e27744bc833f15aa27620ccc0f92396234428a8199067f14542c4802b05de06d44b5896f12aa1cec34d86db073e1bfc45288550a5214bc4b08bf512c906d60fd835d027250dc19f4199a96606d48e580210afe0ffc2008321079a06640b0816702ca25f44c489790a261b4c38c8725130a065c88783b10e761a9c866834b0d3608d4450889b05a6223c43082ab0d9218dc2ea9115130506d61fe84010a7214f429f89d3139a13e4a5b41998642472c0f280210afe066442c88950fbe04ac09987eb036a249411a8928836b221c1cf81b5239e27e23f5c3fd080226244c2897b06961a9c9c584eb09c51f7e2c485770d4222541e681c30fbe1fac4988989130a0d2c353938b09d643d2498d4bf140e0d2c9c64199879a0c848e581e5004215fc3d1812b0266066411a8929126225ec56a89e292630ff420084f709c524a601085770afe006449880810bda36fa443c133025642c41c5888712f606d44f1488787fa100427c84e28333249444383fd0802466c0cb819913bd24961fe840113ca06640cb488787fa10040cb871b09d21e644bd41998e3613a207cc93d0306009c00c80c711a252cc07c848b033224a44438924925302944d59253139506668d180f991a202940c180270032031c0f28515296615dc2c2862f125203e4715861713ba033c07a903110a644348cd89fc81f302940c183ff0802275c50183b3033227b445380f924a627d20ccc1e502ce066484a884f17ea466c4fa492991a2060c0138019018e15dc2c2862f014a24a46f98e2b0c2e08444984929910e24a2a64c79b0de1531e4b28c5513bd03e63a9820101f153167518b6128e1530e2c4857707f6100435084cca98344541299470a97f0b7494254bd87f6100426654bb9c5a385c1818df2a97318dc8a84887814a08446f94823a2f6208c44354b78276138a4d1c9a3246552d6429903123fd48b6296922ca96719441fe83ff01d21202916c175245946ae8d591e28f7703a43dd4385870a4442a58ca9f06aa) (ReplayFast.packedGroup 6 0xd9e2ce861a857f121422242bd9c260a446f941c38a721e3c1e7820f04161d348b187f90fe2070c490886083330af428e8198857b23ec28b88fc8333146c4f3416182c2118c4e5819882c305844b7819882c305840cc828f07da083c10683a9076625ec3ec88ee82c306641f6820f041a26940b0838f074e261c3ec890882c306643c7858b041e15e41068161130e099c7b78ead06061a847bb4161841a3d7c0b0834507da26943c7820f041a0e040b9890903ce0f6c3f886ad13e214ec4e6896d07061b4c1e7820b140a1d1c3538861057e3caa0b0c1990f1e0fb44d2820f041a0d9c13389870d5a0e044e6817313e205844b689090a76079c1a382bd0ff20f6a1b3c20f041608347928f6f1ee20c8c87d896c864b1b4c36c86db27ad0af63c783cf041e082c10683471fc23cfc7b88325057a070a193c7f121361fe41e780cd03d6222419481c2856f1d049cc91d3118506661f6820f041a0adc0cc894d064e25ac1d5838102e62392193c58b0af20d9a0ccc2b703320c9c97c820d056615e42c0862b0bcd0c9e2c58579064e257448483a306cf0d9c3508fae864f505c062832686cf083c7fe4327868a0e941b3820d0566505c1078ffd27421fcc44281e70e82183c30083270df90d9e1d2858b0af21a844dc8904864f027c107820d0da61b6c1c1897f017e18ac24188cb130245644bb42b7856e0fb44d2858b0af2268435089b8856f0fb449c883f07da24e44d2893b076223ba0ccc3ed056e06644d2893912e20e64a0b83ed122e02fc1b34199918a06643c78327056e0fb42c5820f0af2161c1058581041a253449b896b0e823cac66e8eb31ebe085c15f823b12660f7493687f112824aac383c6a50e0d231619382b707da23144a68937118e25ac3a081eb273233744af48c587da505c1b380c524f50d9e00f820b002e3cac759823d0102372a193c2b70f1e0f3c107820b041a24bc486891511d21d040cc88c51e5633747af8f7b019a07ac4bc82bf06ce1fe43f881c3255604ac19386a3068624424b5c97d127125a60ba852b22e5257e3fc87f10f1e0f3c107820b041a3cac7af8f7b042e0afc15e836712664aac0e189218d464f52474c92f0726245241fc95d24f50ade15b892f139a25b4107820d070205cc484878f042e0fb44d2820b07463caa15bc20f041a0e040b983ed056e20fc1d288ee907f0ec415bc3ed0f1e0adc4908217107e243215bc20f041a0e040b983830da6273435689571266257c47481e70a360ada490c20b1d32083c79d820d070205cc1c186d3139a1ab41f68969107e0d241b18f3e907f083c106838102e61ab448b892111c21d040f3896a856f20fc15b91be92d324e4486894311ca0d3428d83030ff90fb6107820d12d206648a389d3121a265c1c1871907d9265e4b4819913a61e3c4e19147121a085c107820b126e265c16e8f3a938715e42c3896923f2066431789a71385274e2bc858712d247e40cc862f13952736107820b041a0e0c1c08723275125264a48ad5126d272e1068f74938708347ba893292d3451c4b449b98d363eba4d7c9a711d126ae0fa91f0856f183c04f82b6934f083c10594ac87db1e3c2c5820f0af2082c4a681fb07da2524350835d0d3624cc10b8f3d1e9e0bec7534969802e007c04085790b02246c2f6899092a3027c4b4478f92a2082c10693670f1d268e74f8f42933b17743304997932e0e641d78936932f25341ca89869323082c6df48d589aa23524b9c0c527e51e3e4a8878f12e61244105820d20a12626067832c930b3d24807823f1dcd260e107820d244125f61c9893692f724e44d2839d12e124c60f5893092f30e4c9cc478f81d219443c7497392a24a8c106820b05a2072438e921c92df083492e496b841a0acc158860f013e36a24b4c60f27e52576062941692b7162c2bc86a092ab146c475493b841e08341dc87d8923f1cf430b86fc833308340cc46ad82fe1ab2487c7470659241e5138a2309da2892478c4df2429239e333866d2519238e5e28a910a362ee2119c647046517862dc8599047e1782453c5a50b2e3b023b1c03f0ec5224e7338ec306023e2a446c03f02261d8e3b1840a90d3011404047fd8e824c1c1ee47899ffa3eba0c9c193220d1dbe0f481e703ca28d2356c20f041a1ba41c4458983ce0794466458583ae05622bfc74b22a515de3a68f528aa30dec177454f88c2069a298c55708d113662408490880318e410a82c687ff00d469343fd8a7e24f21fdc76f00e508de0f881a681f307bc26c402b9eba3ac414a8f9c803300644e5402783da21a200cc5890aee1a8447880190f12238c27d89b9005603e44f186ad12d608dc4f78517004e26441d290f081f3238c35286a712ba03e442c87fb07f62644013c35d004d0fee1d283550ff900ae00c878909f626e42c485770d42270c015889310aa03e211bc3ff0802229c91689850f32241a07cc73f11e20fec20080f8805723c49c5834506aa0d2c4c8895b004f1624015802681f34f342a74027836a44dc94b40219eba3ac41498e18803315dc2c486a107f6100400c83b1075e255447340198b1215dc35083fb0802154429883fd1322243c1fd85890aee1a8420080270b0a0ff407c8289099a00842bf8019046e118422f940f0a4e223200cc3fd132207ec07c8019221250dc456401992de15dc015855107fa)) (q (ReplayFast.packedGroup 6 0xf3c46188d31166236446581e90a7e035c31f86ad11ae059c28c8055118e237c8e7873f23021b6423a9233109a141c6de86190c262184092c69912de10bc09381250b760c7202ac6ad11ae14640b3816107160ed446688df0e9a455c91983111b7900a6045801f0052230c0b588d8805305a4045802902c20e2c3c783cf040603340e1853903da080431593f3013e03d43c087832062426c410909510a606cc0b291cf0de21da40ca89db1182049c09291e9234e478c02a82690b7906ce1ec878f11ee06cc84389ae8403022c99681608387007c014816913a2022c47e88bd13f638ac02941b391de468c470416b8f32237a0b4c08b02c20d941e2408b938e05840b583b7077600a400f878f071606cc04589d1128a25fc13391e30f961f949d782dd134e258a045c161076e0eec0c1897513521b6c39f85390f1e0f3c107820b0c7e022c3e7886323c6099c0b4894124da08020b4c58b0af2161c2c0870681171e3c31f86db0e7e07b429c80cd079e21543c3882717ea4a0c8ff908923d2469c017805102d2070c26a88830fa2022a0e1d075083a16ec962416987ee021c0b0838b0f1e080c409880f0efe003c40c80ad02d24b2c3f491b6836705841c5878f079e083c10588d311b2231c465853f0c7e1cfc36d826723c61f3c3e587cd10aa209c3f28717234e4ebc8db82dd036623242aa926d11a905ae014801f02c20e2c3c7816b11a62364466853f0c7e1d34a149163240a1fe43f88515104e47a48d3842d11be145c46b81750d5a143446584a311aa4aaa0b5c2b7134a27ec4ed878f02c20e2c3a6919922c61fe43c38841005e1fc484d8827240a50a40c1863f23d2469c8f1909f010e05ac280808b85c2022a0b5c05107ee05841c591630ff61d340f685390f1e03341e782031106135483a8813101e003c40c92cb02d6070c1938958856f0adc4da898d0e7e060c0b0838b0f1e458c90291990ff21fc428b809f0f0e209c84d884107fa022e017809f0f1e082c10691e9234e478c84f808b2596207c3b5877f0b1a02b4894866b1d8d0ade0b0838b0f1e0f3c15b899913a21d0429f863f23324e643fc87f10fe6209c84d888523d2478c289897f0772260c35689450da6279c14d8861247e140c1934513a5561a9c4fb42b78f1e05841c5873f056e458c90291990ff21fc428b809f0f0e209c84d8841005e0b841fec969139d0b868f491a723c6421c96592ef103d0ade0f6816107161e3c4c982b712e20ee43568939132a4a1c8c0884d10a6426c81891e3053647fa15bc36502c20efc3158972840325344a489328053007c46d802912021e3c4ea863f0a7e27cc0b083cf14021cfc100899f07760edc4a389810db6099c8f187cf0f9a2154413871725062fd48d386a309aa13ac4f5841324ca2782100c9f314021cfc0b0838b0f1e48148cc8517013e25a44f5402991b6007c4f989d5140205841c592530a3a02949028947133e0ed43cc8980803f00943c782bb003e03ac0b78e13280a275450088db120207943c78541079e162c01480250b0e0adc1e882010ea6144c4c086db02ca51dc0c086eb03c21cdc09586a307fa1cec4ff405382ca079429f878f019a05841c583cf040603d43d287810f06426c3f18821212a478c84f928523d2437c0ca826900a60b8428d81270b7b1d7c40c92ca8a2707940b0878f0d5a0ed44f5894702ce146c05291d90f36474215bca0111b624040f2878f0c7e14fc45f816107160f3c1e0899f0d5a1d0415b89eb23321fe43f887f30db2146c05080a30f3a1fbc413909b110a218437f870102c6408c8bc91a7213e16f433985129c57027ca0c4e138e9e44ea6efc16f11b1370e8a7897e9383074c0e589c09b8326e40ab4d4980ce35226d4c73d0d360d5437e91bb261535161aa81eb0afd33760529196998307cc05e85350c1727b40d4409b8136182c1444c9d83e243ac0d34c7d842a438c2e3945c98ab039c0164c15874e48125fbc38903c20b24890450782ce07a42834b6183da44b2357c4e1214e1abc176437986f20f02578c52309ea15840e3924a946b00c40394a23875e4332256c4ad0d0e048a503c35528364ab200cc0192035280e00c94a893fb00649174275803209d2370c0190dc127e600c94928beb00642fa49f5803252523b0c0190ec127be00c946693db00648fa49e98032377a4f2c019283d192600c864893c7006460a469380321a4a4efc01923e5277600c928e93b3006490d49d780324a424e9c0192189273600c90ac9397006491149c3803243f2455c0191155050600c814093730064817402d803200b22c7c0190b1d25ee29a90d092f325e44bd820b1c9925e64ad820f12f2330411f89a19b863aba4cbcf27060239324bec3011f1125ee71e823f1cc925e6107820b12de3a9c1808f3c92df083c10583191d2925b66f88ea505363a424b5c467193a090c63e495f9c1e08fc718488783a6221a30dc5750c3525760f583e292ab0eac4aa48f98c7223e217fc38b05fd0b7e0f794a4825b04b416f43818702370249dc06d1a8918069be86008ca7010432949218e9a504a48acbf718e9241632391708fc316943f048e986ba489a462c1eb286512a629484a8907f006415d878f22151f6639d93ac8f8b1cec9d9461b8afa4f62300c60720c50fb639f8ed6841308243e24383879a493a1c0c2471e8d) (ReplayFast.packedGroup 6 0x12d465585a5080a20243ca87ff0eb201041f982050a8214dc2a1907508364c6c5f18bed181606e408984db0306061c0c580d50f42223c366854c81af0034682831b1966035c6b381530439035e20184eb01ad087698d8c0481af1454263931f01ad06e65f693311815035e62f83011a3102ae2238cf0801b15ac06b84c1001a08fc34a81db039a06e410e80aa837315042a2854317722ebc56f8361177a03e45c440ab8ad6312406b83290d0e103c10787310baa1cb42e9858f0be60b6c25d84c1007a1664006823f26a614542a081cd03aa14dc2a383250b7611445f38d6300ae135426b84470b121404281845b08ba160461883270352063c05583df03722a4454581ed0cb224f2228c4ff07f215ac62480d706521a1c207820f0e62175439685d30b1e17cc25d803d0b32003411f9353040a16ec26984951ac2216c22884530f560c9c10945bb8a8215145d885170b750ca625d84c1007a00342a085450a862f941808d210c320ca468c8baf176241d428c92e7102518660ed81cd043b4ccc0ab40d7989215ac00683450a2a15142a185470c32131c361931f02160074212863f007a166411f84050ffe202418087590f6a1e5468c812900ae163410e886520ea061c0c580d7070518662b5800d047e054c30c8ce68a9b15345de46738a2e297a32fcd870c2635b231fcc870602345a30cd29517f1184e26990748be31814155862e814f15042a188e3014e146428b8a96838310dc00581c0864b111c19245bb979615142dd85bd89da2eda2ddc5411789022698f80888b1315142a18d1b260a35c22c0c5450a8634ac9828d868ad7343c63c85138632312227cc0bf036111d610a8bf3048a2fc2217c80b2595107602683fa87fb07bc27686a5140d0ca668e84d31a310c9e194832726563344651829b18e10c9e6bd82a1064d0ca661d8c1318620a5427f8c1a864f323c27f8c92864b35cc27f8d7e8647013c876431d80360202170c089187e31b2044c0891a5a0c0465242b795ea1a6c5794269997e25aa133c9d313f9082604b814d28a9080e089849c84031abc09f84e2838716a425b41b38d7e1014402880110ea1a7c2b54029814a494200bc029090a005a0ccc7a917f900a6467820f041600a487d835f0fae01564bc891a805300a402a89a712b101560e1895b036606641b0878f00aa085c48d41b380aa083c0d941c3864200a64ad8055005216042bc85e70f1e03340b0838b0576082c12e940f00da0d144c681eb22d20f6a0d9c3231f1a0c3c75740298f1e03340b0838b0386085c4ab896703d606cc31c802923de2204953829b1265070e3c780cd02c20e2c48b892703d606cc31c802923de2204953829b12190156107820b00a906ce1a983471221066610781959f3e3ac41818f7882d703146ec416983e2244c8b9416383da03d2092c0cd16c1022e6df825d123501567938e9306063ce200fcf6d1d520c0c7ad4017803e005c2a48c4e80a7128c271401f8f1e005c31c81610716014c066801f00aa26644fd93c9254e183c30b809f27e6251200fc01f002e01540b0878f13f623f41dd83b71b86251202ac01f02de23ca029c01f1bbe230a00fc78f002e18e400f805311a6232c46f873d00aa269c4648ad511b901560b2878f01ae14fc0b0838b041e082c2c488cd07c21fe43f892d521364aac09582c70d460ca41a188c880a7007c0298183078a0582014c78f019a18e40b0838b0051014e00b801f00aa014c9bb89d080a7079402989fb233624bc32a820b0fae2814894833e80a714fc0f2878f0c720f3c107820b0e7a022c09281650db6466c45e8053013e4fcc3078d150cbe17c443f86a325aa04ac194834312c5049e7348e53060638f2092d19b12fd022e32a808b26ee248a045c7d712f1015600f818307820582014d3c912a24a9a00fc9c7002e1ab40c1878f0c72058400f83c7005203348639377128900a639e816107161e3c46b88c70db2146c30b9133113d007e00b873d0d5a0d943c7863902c20e2c1e7828f076a162400f88d311ae233429f80d702ce1b6428d91bd07c2208c30a87f90fe21fbc413909b10c244d48d391e30b7600a200fc6ad003e146c4d8401f86ca007c4c640298cf2082200fc78f019a1cf431c81610716080c9e492a72732184405080a30ff21fc43ce8787104e426c0b18841215e0b1c02790c10f861d941fa8c9b1175005e00f808b0052015400b89b5051e1e3c0668161071607b40938169024a0ed44bb89870c7e14748e78475109a213c84d8821212a47a40b19253213e028405188b70f1e080c02b87650f8642cc8f1412583da14e43c780cd02c20e2c1e788b9132625c431f86ad132a26940b38519239e1cfc1928125230105a60b0838b240a147428c816a824f05841c588ed0d5a0ed448488ef0332481200bc0550052022c00f878f002e25144bf88fd014a1ab40f291d113ce27ec3c181670332009684a91d8802f00940458017018e01540148161071608340f6812711ca23b435688fb121213e48c0412783da1e3c0938169014a47448188853239e05ae4c386ad13e105a649b86ad1285049e0f685390f1e03340b0838b079e059c28c8127127e22d431f894d239e1cfc8c086d9024b11d4919884d0a0e36f42fc88610d3a0492093c1ed02c20e2c3c780a52992474202ac0290116007c0b0838b0f1e))) (q (q (ReplayFast.packedGroup 6 0x52dc9f7875786962d7239ac4c109660c3439a411b8b56179c2be805b040a0d149b5804500fe11642488765251644ec0fe87190235143e4fa850e8dc348dc34e458d997a17ba21bc6e10a150fd622e83f487ef04d409143f5888e116c15c82b5051e08142f8872d26d6016c11c83f50976174c186831105ee3b621fac45907ea130418683111e163c6c7888f051d4e382c1fb8087031e044c02b820726190fd6264830d05ee10dc7868e011dfe3a747838ed1031e00dc1fa8057040e021c1b78687015a0bbc3bc810b0ead10de08984371c0637fc7028df11bfa37d426984ff06de1a1c24d82eb10620c843b5858c886f044c01b84371e123a6c77e8ecf031e0dbc343812905d61e2c19087ea886f00dc08983f9010e10dc7808ea11daa015c103836f0d0e1d6c17587b7064216323b2c4fb09211d7e15a837505710816102825700b51d4e18c8efa8e6f3afc7b382951fad0816102823900b50816102872d06323ac2102c5f1088e08122f8c5c704aa17c2102c72d26d611647cf84bb08ba116c7c98eb11c32081424bcb251f390816043803d040a401c8068113086f063c06b93bc840b021c01e82050b3e17e45fe87ab0f62202c3be8437015a063c8008f45200a015c2df84968e5b016c03f872c8e6b3adc74985bf0e011cb639a848b0e591cd602d8239088e116c22e84910caa38f46f58e671cba1cc615085f907bd1cb602d82570a5e4dac2d5804509f64a2c89d81fd0e32179c2be811b8d42046a393c5f920ad046e2be801702351c5e3a890908da728f452084ed148919e619482ec8c3f22b42e185ec8c331be430f45c18dc214420e0c48b0bdd016e22d845908ba1b4c02e805b00b2007400d936b0b56070433c8717097617b47f5946d0bde17042e184af0cde412483d91b527be0ba414682ff056a0f1430c471fa2da0f0238bc1c108b216ac7f586a109911c1e75e8e6106023e120e0c707088e116c22c86d300ba16ac26084fb0966053c0a984910bda19bc2d985c3211a1c044568ac1040a3e647cf8f9d1f2607047ca470780ee1b4a380cec51d723b0c7498ebf1d76081c0e046d38da621a22b7d03922da4c120e0c59b0bf20fdc27f867710ba15bc40c882f03811b9e18983151cd11b4e24785ee823713240ac811b095e073c4dc84410a211b366fb8ee3031e3902357c6af1d660c2675883091c791abe3578f8f06263952357c30705ea3dea356c12313ad1a7658e8b1709da2c62346c51d0a2e2a3a344c17b02ee00b2073c5ab0d12011422384870902039c04046898c8a4f0233cc4e70be1197e0f889dd03b603ec0d4464f839246a231fc3d50272076a193c1f3064d186626490790f1117fe13e817b238a41122f8c5ab0bd9174e1b790388b7707f409d94148b1313dc90b42d9907e0b62032c06500c2076a19cc1210d2231a2101c677040508461088ec0866f0f4419c83370a06160604b81da834f07d40b983b7034d15ae7628fdd0496375a2a5c66f03c100360068bf68a8f00346a44209801a08222a2c00d11cd150e006868c8a8300349dc4537801a17fa289c00d202d140e0068ef88a03003495c44db801a28da26bc00d0c9d0cae006832a89ab003465c4495801a4faa23ac00d0d111146006928c883700347654405801a45321c1c00d20e10ca600691e6864f00349304325801a499a191c00d22090b3e00682ce85b70034871421d801a1b9a0f0c00d0e6d076e00681e083ab34eca1e41c3801a352421341b98756455a053c4ed1682085c5b3400d98f2144c687800d19fe12e425f8c4903aa0b6c05381c31a0a51746498c97190e00fc2cb840b0ffe20243ac87770c26322c0dc901f0ae212da0dcc47503722fc2053c0a718f6075616d81d518923414a2e821d047e076a18dc2a12549087610e8ce705b700342618cfe843b003467f84bf19f20754a2e8d05047e16649a982db189200f40068cff0972102c95287ff101220043ac87b30d3e177c32a821d284612dc2b8901f0cbe0a846188613185508760ea945d1a0a08fc16d821d014e308c5fe82931a563324170c5ad0be107560e181d485b700342308cfe843b31e466f83131891077e019804f047a01ca0eac0a719a90736011828a814f31240ea81cd060a35040068cff097e029a0eacc4906020b6c0068cff03aa341417084bf097251740ef8c9301aa4d1c5f88475009e28d43bb88092262130c64341db9a0a2fe4673804f0b2e50fc8528a3483ab0b6c17085a90d4207540068cff097e4d6a0eac2571fd5003663c800d061a31220e6cc49061a31e20dcc03100e64d7419140d7901620a42a540d589a6184c96b92b6801b003466d40d385720ad413c83c0814f076c0e6815881134cbc222400d801a117428a81cd03aa06a4053400d801a034c624851501121332069c2150e6a1c9c38f8c7d28ba094c8aa40ab80e61e34094400d98f215ac1a28205001a341418d80d50156035c26084b518b632c46a78c031aaa00f40898057047a0fd4837876d0ee61d643da8757209e41d420d858d01a604a40c3818b06020e0a06bd35b0157035c0068d05063615ac275821d037212ec6758cf50a8a150c2698baf09fe02aa10ec4eb26b503560068d0503b6073420180d509d6055c0dcc5150a8a150c12b85ef0d86005400e848f0101035606a80d782a633e206ac0d70ad600341a28cf90d2a) (ReplayFast.packedGroup 6 0xe9c4684ab785364bda458c3cd11611c0e39d870287bf0a841ef4a898d6e4e6a543c1f128e52a0e72a8eb106323e7a540ce3d1ca20a4c6f542bd857a3e9a53fceb51f7a0a8470e4a799c7a399c1508dea94df396475a83011ef9183624780170c19299e00a840494bf3efc75a83191cb10c76009831c94b74fd49548b9094b30ad4525828c94a3231c5c48a8524662e42525c2b506de0ae23cdc79b068e4fc251bc47509c909ee13d82b4940f04740ed4a0592ee2b848ab8ad29403119c11d8c7493ff297457383ab15a527ee011817b26950d46543835114f127de56089f326e62b5c55b8ac515aa2b621a7cac5156a0d3c56749f3957e2bd45798ad5159927864f08a9493e341e426649ef9a6239e477683011fcd27ae5a98b2d16a22b5459a49e98e761a6c36447e98fd22f124f3c5830c1224bc0f049c389461432306c9c30c1927865408a9715aa29ea4edcbcb152a1e645c042179692085c5b649d5898e0c9436149d1a7ea51624e7d3fd0569271e58783551639041e08380ff03b52666587899912fd200640081e0936b26645338b1293632c642bb8b0e935f191c2e549a986ae0d4c58849a786e60baa4d2ce3d047e393246bc17511ad0c9e1e38327077d26861e38f8e933f0e7c58543918722341a120c6a50482427a46bc1d3110e05cc46b4999874a0e8c5374995932a266477882471bc52666124824d1b6526567fc8edb0496376a4c9c74707b91b8e39186e282ef05dc4ef498d8c7e4e3c87d46e189d61b824c3cb0516220d34584497587a625d230ec59d1e9618724c1cee12012092c6ee4981961e50a458c42db88ce0b6a4bfcb0f26e62c6210ec57b0b061ae410e48e391c61a3454b8519177d25de5738ae10a3a29724bac6890d8105060e7809d02810ea657383a915a525c60ea92748e5b1d6c39688e7808237da09fc13f11cd25be11d8f5892bf257c6fb496ba8a237ca4b3c3d303b5258e70e8eb505263d824acca6314b20d3c52d406780ce04ec21549579ee23b6c14a8ffa92a30c94265494da3063a4a4a4c0410b7208fc3ad42919ee60a447fd4947928e016a1cdc9b902b10a1e3048286871f0e6c1c78a7f073a2a224a3d13d01cd2516569942915c1250e569857715c125067c78eb1053e3e7249fcf15049a36da49ecac315b20d3c57c493989ee4a72151d0cb054524de8128fbc92673acc7d5824b1b9524be2e186b88767025c145828902ee191c4f7438f871e0ea4541439b874e0ecc1cd8b78924f395c18c8fae857b3f4c14f8ebc852f497415e829d052e3aa2448c8911d66386c1508fac9247165c2c98fbc8b6f16cc2dc85b7084e3cba48bcf5d1f3a0a6c70c4911807e38f2484c59f1b7524060fd92f091fb1f2c8ce48fb990250ea47bc09726f523ce1b782eb0b0630ca13fc27f06de1f2c1a148ef89ee1ae43f2c4510fc923b60b983be8c1b18342c748e7894e138a472c64f233d238656686db15e9237e3a186ce91bb1d1439d8bde91b702e405989e88b4b16842d293ff1e4123662d484510d41204e66187e700e236923e1d4652109139e2e284e68f3f0f4c0f0821d10251b8e30689f887131b8c1c441018e462362058c0fb0202010c4ee80b10f85136e3cf84da9197182446548d98c1a1f2a374c6e9272d235e29b86ea91ab16b462b862e91a711443dc45878b0e15e431748cf82e62322466c7e10fcd232e1bb8286919305440d448c797221a6c5c747e996fa1fa45b441cb8396077408448c396d62b545e348c180ca08ba45fc1f3035122f63918373068522ee16d841a91734bac17648b7a59e072445b4105820a03f40ed48b7a76215ec20d48b587ae0b4c8228061104522ce5718ae715ca29747228ae0913f151c212433787ca0cda441c043080921d6569937315c1218e0fc80dd07ae0dd43c781db017201ec9ba485d88be3202411c2db0469080683c82009043048c01648138dc6163a400d0650d66163a3abc75717351fbe353834b25e91fae2c1828a8fd32b545e147e588ea13323ebd1650e3a4dc23e8d0cf08d11f360d286228f971ad4358858e8f1f0aec3c783d704fa0dd43e1c9b903b51ede1b082628f530dd41de47a186ea025c869479f86ea076a3cdcb5b06962e3a3c6c0a515090cee10a846706520cec29b858e8f0707440e481aa8ecb1e0c3b28a848f070ea41d38a968ee707c481f476ba07a498a3b2c3b317211d6e2cb93568ea705340a384948413024c1044735829a051c0ed472d8b2e482497f46c1829e05240ed468b93da076a2f8c6f30df23eba2a5c1670db21e7a1fac75313410b9e0b981a8850b0c341888ec480b7117402d420593721e4208dc58305d5016e02d811b23461cb42f8820507ea016c22d811b00fe005c2f1834526d616ac022828507ae4144323904913fa07440e481d70126272c25981230d16152c2c182e70515152e2c786090a951a2e34590ef097a1cd2142c11b0cd219bc22385f1040a0fd402d845b00fe005c2f183450b56011403c86c107aa43ec94f83290e46163c306870927ee0a12384c2e5050600b2360c11b0916111c22c820507ea016c22d807f00da4de4763889104ca1b043848a3917362cf45c981ed235640b2384c75b03d648c407b87812062426c3fb939922c61c241628b508eb728bc525925714a11b0622d82050be21cb49b583550e6a49bc360830b0976)) (q (ReplayFast.packedGroup 6 0x42d4690835f1a4e05ac1c4c3890781349ea1190790995348615890b5068a0d8c09c8e71078218941b1833107130e243dc81268117082c04546259b7e189268ecebf254a3ee268dd4070781343e75f8fd50496374267fc9d7233d221e7958dcb252a3e821bfc333066a0dfc44381da872f0e5c7f98a96872f0ec41cb8b8299532e345e483ab152528165e583b115291f8667f87e11de23a647758db31a2232a450247e198961f846874061a3ee08bc2e58061090134661c690d1192d345e83c84c69a2b011c6454c558a6a48a25f0ca7b14e22a545098a5d0f922a4a2ffc9a9099914de2ff873f0e922f82071c0e318a911ee29b847b03c1343e10992a50f56404c7a694031bc133fe6fc92a51c65322e4f281569743517c1b147fd87261ff21bfc1db06fe32923f0c7e10b46166480e4b7199162b6a23fc2e90a860bac503847f278d2d8e829836289b3112c26c4a7d88ea280a32dc5dd0cb52876176813502ad28163f092fe93f316b422f8fe4935341e40d148018e461cac3978800823b04741764987935252c24acc13921c125265708ac715ce412c52e426199fe09823c6c035009e349a339cb6317410d361a689588c532f0c1aa8b8a86a3013c2dc89f884c32dc4130890106a218ac94d848b115a2b0474b862593fe28121a8c48b16e2123c00b83510c5218946828b710f1a19cc5b8826112021e3424786551b56261c7068e1d1c5225246f9435184c2056c2758901091e4a6c456896515823a5a1a6c35106b20d3453e4987930e28740528958805307b40144cbf8dd6481465f4cdd99ba2a823c6c46316e20984480929b115a2b045b8826102b6122c48084eb0f1925965698ae715c228844b28aa08d8f1d149b487450d8d341e522835514652dc696186690cde236414249f7a1f627da3abc757068e0d545b84cff83e2123c00b8cfe9a0b1f2c456458181261602651c01526d90d261a48ca28183030405a89b899ff27340aa43a987522a823c6ce971285153e2a781aa8dd71e34519437d86fa1baa54fcaa90aee2a7a67ccfaf1f5a1bcc7d4436786ce1032339ce970caa33e43394a1f943e4dcc5124cf99f223ca4a1a8f9a8ce719cc7184957807633123adc5fb198905060eb81408ce7365c71780351c1e16e4718875b1c5d0d9e82f8366853f1474339429185220a7c4ab4a3783a201aa4fcd0db0bbd139e273858f13f228da67ac0c3008d2c265848ad306aa2b92678c5f90eb933ae7fb92a51db5261e4c3944699cf11646404adb94422b4c56d893115c5337e33585ee99bb28840528a5c8dd718243754cdb95c6185c573493fa05224fa66aca0705d93346059919e957f2afc1a58af28f1f1e3c1e24cc9a8822512661d4b524f132ae2e2848099472aac1a58a9a944f2b941a58ab882bb07240ae4a1d943a289a584c35306ae2e3a4c1d02b194632ac7d7434986ae0d24584493fa72a108c73685cd0681091e4c1893f0492091a65fca41014a2a4265ec5c723b532e626584cf0a524c12481c4d1120613c2659c5ab21ed0a7e14c829f1d550a461488ee683030dec0c04247848e379a43cc06522fd173e343938e89c3414c3c284e109c6173c76643af875e185c48f88790cb932c631c915085f30be47574cab861e3aca652ca0705dd328e8158f8e97bb50cc1f193a317b9325e6438b9107622a12649cfef1d120c047894b058b062c12647cb8f0bba2e32645cae715a60e4c5634c87874a0e8c54b4c7d97222e2c28b8b888883501c01642ff888227520d1c2ff0f11067e0d1819f03b525364a68f3698f7083c4f64c7997fe31c60d0819b03b50406395810098db15c488b4317862e38f2503c119140d317e3918e8e98b72ae495d8ae4989f0dc40cf83c098930eec0d74c3f95422c742ee8b1a987716648ee821298630ad45cd82b897cb1a1c52582ea9507396c5f28fc292cf5004343811d823a04644b382ea850b0a145414c2ba2c23f52609c3131825308e7498eb700ae0882236ceb71d7611b475742218b72088260dcec706de2242609c3011ef5302e7598c05a54a3e82601c30d05ee3aba5fcd2a514dd2fde7588e5506023de25fac09b076a4b825f9d3c708a12fc61dd89aa97db14a49234b11851e2c4257acb6b15e90a161428e3d17cf0c3c7344be586323ada5f1ceb90632397218bc3171d8907ce0f991128bc317842cc92de87eb0fd47604bdf847e3ce25cdc2710781249e4938eb297273ae47c083031f912e0652582ee96f3292c9934997847e265a1face6506323f72093c3f5024d2d9e0208b6696d7010456c46b58d6a461a5b3c039007a37b25aec05f26a92cd670a8ec2965b4ca42344b258a5e133a588c09b1d8d2c2e7998fd5047e3afa582c5750c5d2b5e56b8fba93a7274c16b4af59c3a00dc72c429d9c523b0414e8faa95b300ec6f94ad79e5a08fc75a4a01a566017495880dd05a925f6732897d1d81235e46b83788e13083438443a7874e3372283c5190a0d27f60e4858480331b4400c476182c21d824dac76513691f3615487cc91e70aa447948b7859222da4d3d2a313f909d62b982748c37160c30d48ab8da222aa46eca0119ad1a3e34789a68bff1d0c46e40e781ce016a070c0e10bfd1e8615587a0959b123c00b46d18da2005a16dc21505b5196e3a1865a8a070f4428144d787ae135a3e2c69b0f892b163a1914a91a3) (ReplayFast.packedGroup 6 0x14645d746ed8cae1bb22fecdbf11224d8c3f0409d8bfa0272453c8a71d6a16647dd4201a14e080217dc2fb1ca528a61119244913f368c44f8dd6904323241de46799cae304c75945d18ba219e21d9c3b31041286654e8aad15362b545554a178a7214f429f8bcc86770cec6824a1188b6283e315801e86770cec47e490b92164bfa506c45f089614324cac99519d5274e0048072900320049c046d18da2274a29bc5490a6d22de3a0913e83e702ec0f9460783a222da13ac6d104e90b3630382cc937b005c24789bc91df1c6c47746ab8e921aaa505c6d1236500361e9800c8dc71cac37149e78c0e279a13fc20d04fd152e28d854a8677083c19d4a09874a36a20d6d42f25b105c68f081ad02e2434a502cb271646146c5364019a8ca2c1400c4a0390ba3ce2167c6b9059d0b3616693b093e30d7c92d49c184464e5248ace7f0ffd200638d8800921700ec90648d783da284245fca0705d115be2b784c891771c3c8c848ab9cf63bbc18c9014913f0c646d6486980ba21a2030c7850f760182433c68f27d222ea432d38f0351217672683191d25089611289d88fcf4fa453382e88f971f2c1b1478987aa0d8a37dcc690afa344a342c5dd09e519962ad87548cb7165c43344c5866a0dcc0f0401f803e054c26245d187a60ba227cc3b505d50de61e083d306f11316316845f27b911ee65b889e88ab0f9c3aa4451836e4b42220c45f06be0e264f8812686f3076c1bc81e0836f45140db40e5a8d603940748424836f219481485712191007e00f84fb036d007e0db801f0b4e179c2be87b916490ab67628f39047a375a113c1c90ac106de231801f2706007c15687550b4e0a3c2f785e70cca15f42e181b70706089c15588d7071214d4464438987820dcc1c442ad855a17bc00f42ad803e0ab4a228017044e0aac2208a8703e2115468a444186be0a3c11c822705560f0422f84c51a3a41e437488e2855b169c63685e6844f315411c828f08a106de6718915254a31d20d9c2271b7d007e00f81b309f621720d9c01f07a2183c0d982af07ca0eec1ae8361055a41dc9b088c1036d0ab600f836106ba06cc1dd860f01160ab46df43ed95ce4c0457042ad8f0a12442e8844b00c106ce00f860f036613e40e880db01ba117c94c835d228e08bc0dbcdbf011506ce231801f06ba183c0d981b718aa443c38d9147088207941568bc3178e2f2c502851d1fea1c3c8a442ad81160fb41568bc087db022c88183ec888327848e58be087db13ac5e485bd0bba04ec92588e3172906de5238a41148a1a6c62a86848367443c39c914706ba183c1a281b3036e31541f68bc3178e2f2c5028a9503da3fd4387915087db0fb45e08a91055b0ab45e243eda4f20fb434d844087db49e4220865b07da2a4a0dbcae715ca2b8488181ed08f629720d9d10f0e72451c5208c5503661bec0db81e9142e28245068a1515aa409c50791cb14151bee2aa87890df628523c4d1030a3a0ec48c08fa90a52293a37dca170cb628220d9ca2914aa2864529865b03651a1650983ed148d11ee2aa884f110a214444784410d364bd43ec870d07321bec28a8517135647845bd44419792196c57342ad876217747d541b383d215520b5caf915e61474531408b95ce2b94570910314b9007e0b5801f0f721a1429784fb098d007e0b5848d02d605bc15682ab055e0e2c147808b07820d8c1b290830c1e120c2258adb1b7e2fcc1988b6b08162e4c3ff90432166007a045c2ad02d6022c157828f047222fc27d94312106152422f844b251613142b787e716d64a94455890b1d821a6c0d9408b855a0aac1c5860f228a022c56d8dbf06c6089e198812681170ab40b5808b04ba08941138a0305560abc0fe844b008e110464542ad82d6123415643d783fa13ec0ab42ad88c605ac5fd82ad051e0d145b883d713810ab65fd816b02de183c14782b1055a09c452d847b21421e225fdc16b051e08e41eb8c0a96e30ac46df826517f5189685182d68a67368c1808dc6888314cc15582af0896157430584408a670aac157853308aa11061e09195107e11021ebcc97071a07dc29990d0855b49141588dbf04e22dc211bc035007e36820b5c16b05560ab41eb9361233e07e406f8237051e0d14312902908f6117c68c4451992e302a1ebc16b055609941eb8451068a2fec6df828f18aa325c4e04bfb95a62b8c51091ef15611146147816b055608e46058c55192d0f5e0b5820d0eaa114453e82cb05921744a3584f707ad29f692284908ba31244270c44b0f750f5e1eb946b0ba229f427044518eaa05ac1eb82ab041a097411382cb1406114419481a297e73ad47dd824b1b99189612e862485fb0bf46098eae82d7118c0b549c1a3ee11ea466d21520a64b4223dceb31b9600cc23d48bf84ba0d7c968447b9d663eac6e58bfb1f4505ae23d936102d60ac469584bf0f7242e445f83c08e3f1c7c47147cb8f962e82409c8cd102522ae9528ec490cb451481488ab28d20b42340cdf3254a387223dc16b1a5616b43508755008e1a0c25f82b11a5a27046c88681096e005c0a8860b009234845f9846b08f629bc4be84070ffe1d644328eb71efe0c0472d4d2d8b5a1a843aa84bf051e0f041e98d211a5a2fca698c22304b934ae0b584f71a5534b68b788e31a1e3472695c45f089613342b781269a434514248416b8562))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112417f40a782ee01540a480a707aa041a053c05502ee05244d4817701fe011c0bb807f091e17bc02a86c107a613ac053826504d206b2053c2b5013b05dc03d8055008e039c2478217064a029c10781d7026a04eca328b050b0e4f944dc82e101390c960fc813902b1029e053817700f6011c0fc80ff064a1e3c3eb432580aa029c1e8817700fe085c02381f901fe40fc03b822f0b1a149ca1d926f1541085e05383d102ee01540a48106814f05dc02a80a707aa04e4083420f83f20562053c17701fe0c9403f807700aa011c0fc848f041e40fc05384d710c60f0a053c5ef045e2b047cb8f9b1e5250ec52a80a7042d0c960bb80550292041c107c3d30779074ea1d86e48397294c5704177808e239202ac48d00a9042693b8f9c80ab01549b0804702121e840bb83b5039e07e422f815900fe16343eb81cb18da461c0d841cb80fe16340e981cf01ce13dc2668899036a28040d8c52707d905de24785870395042602a936100fe074c0e881cf008e039c0fc858d090e04249f982b513c64ca40ac8469097e0a12084c07f078a05dc1ba8a6680ab4d8403f848f0bde4d8403f805502ee0f02023c0e7091e042400f82b9091a06c41e88047028e041c084848f01ce007c0d882b504ca4fcc1da804706ba0f4403f807702a607e40e8809727d2277c4a8832518da315c263935111fe14546c493d3296e18c43f489e10e0e25249f093190bba276a0d8c48f01ce042400f8047028e4fcc1e083d314c50426084820f21620424107910f06ba011c0d8848f11aa224438d83d1028e054c0fc810714d203744f7869d1cd612e40c9420f8362011c2478109270601fc107820d0b1625e43dc94aa841f04241e88047028e041c0e5c177078906c6023810902a60d74073817b92b6132a084c48d008e01fc24785ef008e051c08483d5020e0f1c0b08109008e054c0a381b100fe01ec03b8345091e07444fa817b097223545b188910d3a036c7e8417b87aa039c0fc84c702f627520d8c3d502c2039c265817b149d04263c4804681bf245489840db9156250a023c1f9008e510a06cc1570272186c50e404783f2036ca26848f01ce007c0a5804701be0d740d8848726c24fcc15a8cff01b2072c08d812281bf07e406d848f01ce007c0a5804702124d849f982b519fe0ae406f81cb0246292c1e041cb896212ac59640db891e036c42f81cb06c2264448d41cb81b60f1c0b04089823e022206ec1d303a2083a06dc14b09f613dc27580e7008e07e424780db097e12d423d85ef0212072c9b08cff01920374256812308fe0d741988dbf199111fe46082eb1b7e4a4c23f88d5183511fe52b8a9b154a2aac55488b1154d11ee06d84b5029613ec27580e7008e0d14247836106be4d8467f84ad02460bac46a8c1b1331083e503940081b713ec073804703f2123c23d85ef0212072c67f80db01ba049c09084cd08be11fc190835d05ca083c19885fc88ff17bc1178dbf1542224422a847e81130264284808888f713ec275834501ce07e4247836106be11ec3e9810901b2037414484a5078e17fa23dc35f06c208e40a584fb09ee13ac1a280e703f203b408481cb26c2097423d860710260ce426684a588be3b1c4cc434f8a6a05a21a6c15502b612f472341ad93a206b2073c4a501ce0a120d6c875069e24f41a6904b035906061ea863f140e0602372cac110e917ae2f58e348d674c0c9ac86b31cd5143e90a825e81cf143c05e86e500f6143c03b848f00fe039c22d8cc1041a25cc533cec7121b25e448646e58a1e02f437249d78a26275c0d581d31949275e0cd863f05d51b96a22850f097a4d844644181812e0602356d293219e0a2c372850a8a1f143c0a981f9091e1ab411c85ef13ae0d746df845d07a24d8483b88c093af1ab411c848f0a1e17bc259815302960d8c6df820b0662104422e8cff26c2048a455ca530aee323a356c50f0966054c0a584fb097a12940fc88ab13ae0d7405f944d02124d8406c841108b64fcc08d86ac93af129428784bd09f612cc45580bf094a143c25e84fb096622ac0a9814b03f204249b0944d01b2104422d93f313ae048c15c84fb09d60d141c5887506be046e525811b14b122ae0a981f9091e117408481cb26c20374223845b0a1a22ac1ae8361154222441f3847f824e2a8460d847e91570f1c44889b5115638fc53585f1164d143e0fc850f2312117408440e78b56039a531c177020d143e22c850e841f083c0fc83c1189e0b944eb863e93530f44083478980fe0d8a287c4a50992143c3c4835d13511e26287816100fe1294264814706c61e24531817b80fe01ec0fc84a7214e275c4ef903f02f6025c0db8a8894c712942648a4f9132068a287c4a50a1e0d74502c4c912b741e4093450f828e0f041e380bf0a1d2266107930503f212ac44c89de8bd73c6411d8f5481cf17ac07344a58982130c2528a67094a130c0fc807700f602f44ad860a8d0729ac502417782f605da287c3d308b61d7c08344a58982298c2d886a1094a130426184bb091a123c2d88c6d0bce1a84341858b096e1a54527807700f6143c536943b11c63a3452a93e10bba2f2c5de9233152929b64718c92949f16c4350858b149d299e05e8a8694c701fc8c4845d23412956a1d8a53978217745e14a4f83f246242088a4e8fc3153427687e0949f33446e047e1951a) (ReplayFast.packedGroup 6 0x116c1c4473d8e861cf45e5476581b63e6a2e6d09b0581138e27284e30b9a109a305c1f10c151cce5ce8bc30e9a2e3a397cdbf04ba2a821a6c1f10699127e01b840b10121e54397890a831b00dc24f818d0e5f002c0944727809e167412283fe817f021c5fe87270bf20a8401c851b017d1c8602280808df311243dd46f7890a016a373c2f51f191b961af82ea85b7096c16d940e89af06bc26b46dd835e29a20cfd3bf1956179a0afccf9033e057a35ccebf1c4e0a847eb42e38dba0b8c90846b58456341234bc3011c2d0b3604982cc8ce3085c176465f803e005c0a040c1803e005c0604621a0ce0d0604392be866b01b404f80f2823b0ca408e42d9a64e260a13ec71b066a17420a0c9cd1ce1004e011801304fa0b62080c14102020d02304c253196517fe00f94628bfb007c52245f184aa17ae02e884a8b97017404045c18b3216be1258051056102b604290350ef6417469480ad073e470204cc0990d8116960219387063a215c2024317924e1b9c18b40df9faa374406f8fc08b1b459c462458b8e8e1b222c3c04f047a0ac22c2c5cb208219c22bcc865035d1586021810308090f4e1e9840a8a1f120c9944509908a102a01cc039258e0b52166d243059a0782281d2bd10e6470226bc297032629a2265ccdd2975131e214850e895738d477485ea86ff16bc2d6845f099d04761bf811c894b15d42b89344891b41e4949923c88ff32941778023041d11ee12a924488cf08549224421842a0b0220dc59b0d2e21aa1f6c4ed24f107367638c1b039a0ba21eac2e905d6008c3f5426f8bf609ba1e9cb6715b10e6e89c8c1c86fb509c47c4379856a4f6c13b83c0869f24a47c8433d96ba24e200dc01b0026020600f8080864f17147f443258a46128c57885610e464eaa17fc1e1066a150a16ac03904250ac6019907284d31be4310422f948a029454a4217802a0074040420f80b203aa106cf891b8e092c75741f9879a0f245ad41f3884220020ecc6090511074e2b88575117106c6465860103c106b626484590995068ea3285c0833f1bdc2f88fde82bf3f5c37a8fd8820f0ca41be81e0820b267c58940ff8b36164c7ee40fd8bf63d8a03bc07704bd03ee1b788be81cf1c3436440d9867a1ad48ce40bf8b3e45d45fe40bda1f2237a05dcbbd0bba2eea05cca5d152a177454940718bf601c2059c91720c2090c124896c81630f1c7ba407f8b4a057a034c20b00d200b2007c00f103e10d203dcbc528522e4203bc21508ce496c875841a80ab4de44d84047812e0dec3f58ca4803f011c00f80b101760d3c247805500fe17bc0a484fb09d6011c058807703f201ec05d876107760e2c0f9801f01fe02cc4ee8c7b041625e44fb40b38c7e076c5608cd681630154081805500fe123c2f780b1041a24342c38ec68163015403b804700f6330200fc05500f601dc02380e7091e02c405d801f27e63302058c055028e011c07380b3013e03ec05c816117fe02c205cc09f18f102ce02a807703f2011c03d876101fe02cc02a814702a6011c07383d1033e197c2bc93dc8167011c02a814701fe01dc0fc807b064e1d8202ac055017a011a02ac04726c23762023c0b3008e02fc05c848f0bde02e402a81f90272055c27d84eb24b60d14474848f01b20cc466488ab12f903666df89428173015409c835f12c1015602a80b38206011a02ac047017e0152038c59b10e10156023807100aa05840fc8157016602e44dc407180aa058402388db00e2039c02384fb00aa07e40a58363221e1c7406c40dd99b62a8206cc48f0bde037404f8bff020a03f424a80d91b7e068c25f84b518da08c482286ad11c6343a06ec8b31541036606e84610bfd01c6023805502c2236c0738047013e2ffc27d84f709d601540fc848f068a0d8403891df01fa266466a87650cf101c611c80ed04ba48544cc88a70eca3e846e580711f4502761a3835516e50156023810300aa011c247809d0bde25c448d88da814f13dc0bb409d80aa011c2478b0d11b5015602a8463008d015602380bf00aa03f40234055808e040c02380b303f2029c0738047013a036402a81f902ae04dc0738047013e2ffc16a81f91272123c2f78dbf020e1234a1d41078bde225461f8e8a814f039c023809f03f224e404e8bff0a02052c1b180a711ee18042bd85830d72140a053c09d091e17bc0738047013e2ffc28084fb08c20f14073817f11c6343c39b8d1c813b0d841e34055841a02e46e04047808e01540eb80ff2201015602a8161008e07e4053919f00f60274083863f0736025c1584107808e015494b805502c2467c03d80a7008e07e40ac89b900fe02741588277020d05de09d8158814f02748cf807b00aa058403f807712ea052402381f9014e526c1588605020e0f544f181810c5a23f2083cac113064b0452d8e74814f027402a82b8813b027402a8047091e23544c1409d891e467c03f85ef00aa011ca4d8891187e261c73b8ff906263b9202ac48d02ee03fc04e817700fe015402380e703f218fc0538d2713f2049a053c38b09ee1b041e888dd03a5027602a804703f2029c0d6863f02ee01fc03b809d008e029c0d6810700aa07e41e881db026a01ec9b8871d13b208bc2c683b5036106b60fc8584820f07e4083872f0e421ccc0ec8378820f07e404e93f3014e05dc03d8055008e039c81f839b1a36)) (q (ReplayFast.packedGroup 6 0x60c638876300b21cba087c7d3114e36fc29381531e622b5c439803f0816200c82e880510721ffc82183f30716007c3a980d504fa493414782af166a17ec3ad91c104ce17742ec888d0ec613c496d800b021e044435486990daa09bc33f87ed06d509f6791823f1d51099e3e98dbf003e149c3a9924d055e2cd414788a702a63cc456b8873007e102c4028839115e18742ee84f308c21474585418d9d8a2f7c7ee40d58fa603546df801f0a4e08240a683f5062e280c093823f0b72081c2e9836f1d8a3aec2ca83f90cee06344b5827d24b24b841468b351d7217cc2c187a708fe1d9c969418d80860aa498787cd219e1c0206ac2391b7e007c2938873029a0354a27818d05fa1a1c133829d00861f4c10b855108090a76a1182b884cf1f4c104842a844301142ff418d81aa513c43982fd044215d411c8dbf0a4e21cc06a818d09862b5c453944f003e099c1ae867084cf099c138923884cf4c9c52d810b10c9088625b80d5289e0bf4439418d81aa063411c8dbf0a4e21cca27801f042e010c0a3814d003e005c41f89a704ce1c742ba83ef05fa275c64b418d90e62c2ca278191057625ac01b82d715ae229c97f87ff10121ed43ca877f0252063418982fd0012042c14e8e930d0e0bb4190822085af36fc11c8527029a007c00b80450b62085c133c9a704ce1cac38e868707de2e8206ac2d7055203543e982d705520aac29382391b7e08240a98f31028e136c26184b915ae229c62b88ff14b20d8c1e983430ffe20a4236899712f9136e3e982d7055225ac155828f0a4e08e46df801f041221cc00b8b0b18ae23fc52c87cb0b2216c424f8ad685af1f4c2938dbf04120b5c215cc5705110b5e62b842b0fa6149c6df820905160dbc0a6814705ae074430084b90246269c02180d488571f4c6df82390a4e051c0a6801f04120b5c215924d01a910ae3e981d10b4a06a216bc7d30c020b5c26d42e197360f1a13fc0450bfe10aa06ac27d10ea25ac4398037248a08e46df852702a63cc413f806705c225f44cb8b351d5e164c08880d51616063c3b181291d6a1e2c02285ff105210ae25d846c81ab21cc0888e931b7e149c0a98f31098612e456b8c6d1d7642dc06a867d0ffe3adc414805f290e10aa13fc27d10ea25ac4398037057608e46df8527028e0d8c5d0832124da4a24395862504fe269c0228ad7114e225213fcdbf047209f443a852717421cac1b1926d028e4a2431286b1064225ac43980370576139413f85910b622b5c44ac40b0ffe25f44cb87b5184521d6293868706de0bac177835d09cb042c43986a1078216442d881830ec62b5a13ec2391b7e149c0a98f31028e007c10b812704fa174c27280e507ea280c11f8ec51d6e3aec35f934890e7269473248718fa6007c0a7840490cb060c3b1486380ce0d8a24fc18f093d05fe3e9817e90bf01e40aa485780f201f434448458b3e16647ed481f819a058a2f0c033047a1782409c257128d1fae50782b48fbb007c24847d780f201f401647d3988a1f4c60b8d0b063231d23e9ccd3060231d2055c03101551e8600f8a208f1f4d3409447898cde19a446c477b8bba2b9a3a8c1e71a951cbe085802c817702ec56f4343a95e0d0a394cf8f1d660c3472b47178c720b1a382c7431339039e38280e68b9701142e542cd8982054c1424081803a005404040bf8b3e02fa0eec1dd059907660ec918e84fb1cac13e46ab826a4d0a192c4f506491a4e0f7801f11ad19160f686aa8c8741fc5ee417183ea05c217ec38b05f9190600f8a1a8a5705d429589bd22ee10ec3948179039207c44de8631939a076a0e4c1c92362038a2dbc52d018a2fc2292c93f214d103e2c493ee87a307f4292433d89f6272a0d8ce8f147d05fe2c08288823b11642644067891e0f440fd89011cfa47ec8d1877b023a50740338717028e2d740bf8045080a4fa4245941d25361d4488a83d108ba16dc0d887071d8e1b820bfc77b023a019c48081470e2e0cf473e91a323f607eca0e89af0c8a1d4488a83d1091e103c24a8043041e11840ed8c71190227549c3817f051e1f4c7988b0b13c21fa44ed851d0b79103ea0e864525361d4488a83d10b6e06c4763848f162e2bfc58a87d3160e28ac49a87dd210d019e73e91a30ef60474a0e89af1b7e07ec73e91fb23461dec08e80671202052c20791a323f639f43d0833d0ef60474a0e864527763bdc4808067029639f48d189af25361d4488a91fb03f60f440d887d3126e1e246e2440fa83a26bc3208751222a123c00b840f098212cc22e86930b6e073439745b7876a273a095c9f309da2aec5748ad51591019e033845d023a39f48d1877b283a26bc0338dbf067a47ec3e9926f19ce50ea033c77b023a507432181fb0c8a055c033813702560cf473e91a3135e18c43a8911512020d148fd86550f1e1f5c1478dbf15722b9455886a70b6e09949e1942b24e23644a048a7e8b6f507432286550b6e118447d88948b6f2bd46ca9061287201cc49185b717d11f5e6df87d395421e861da8c5a8f1f3f6c6ea8f511e6e399c491824506d2436451a433d8ef60474a0e929b03f613dc19e92368ba33fac891411d87a21d4433491a323f639f448081fb091e1e3c2a1868f0ba20474194836f13f6007445a848501d51e3e1e887510cd223640934789a8720ffa3bdc66707a21d444698e7d08be) (ReplayFast.packedGroup 6 0x169e2268d748a131684284451f9a1a168418a8083187230d4284c5090a3d0c1629f853d0a7213bc41a88390eb22014182450fa67252221e5c31508c2307a18acd0d0796166c287803b2916102c2db8805108e147c18a8d6f0892360218ac50f1a1a0f2c2cd85b70b4e0c542248c60862b00ec2cd840b100a211c28f87ff2086326418a83031a8e348c81c85d306ca34a466745a79a1a0f2c287803b0b36102c18c8805108e147c2d384491931169e2cd85b719dd143e68685d90a1e111c646831918c1143e2ec8d0d079635442d385d91aa20f2c686853f0a7a173c6ac86f30a3e211c437886d199617d4287843b09462f3a2fac5f5087618062518a168beb14ec29c8bda8b9f17642e745a79aa620b42d345d99a1a0f2c67284590a7e49ac40d8847291d173e2248d508abb14fc29e93a48517021c29f853b28f60a2a1e5c0831a11022626f8477084a285c044855d0795169e2248d588b4b0a84835408388b633940418d0d0b4216dc2318c1e88731ffc182cbd30831020e041844b18c1020e22d844b0b4a118c686853b0a72020c2ec8d0d08c61694225845b0b4e165404185b70be90a2e29d853928fd020e29f853b0a7230a4616845f20aa30d43ff88051016211c21c84330862148460c80830be606441458c2706de0c1461045a78b9e30a46168c370b4e19ac82a87ff101610e49a08c188b9f14ec29c85cf0bb3354422f90551aea176440245cf8b9e17d629d853908be5214a488d588bb3063c30145cf8b4216dea42881525fd16be83492cc8b4b343463b8a11061e336204cc53f0a7a51d204ac095013106ae0b983b7035511d62b985830c0a11d42fa4591a2b639c22c0c8c52796326a2bac1eb24f9158600f801700fa01e4112454b803e005c23e805f044913560f2854a821f175408743ef89aa00b2032c06507dd154675e8fd31c4a3f3c05f8fc48a8f0cc434745438a86257a2a2c545047609247ab45438a8608ec1248e108a8b3c741218ea48a87381c1218df08a831f4c3a945378fa61e22293c7d30e69140e3e988d881331f4c04c45018fa61602279c7d30ac113c63e985a488ff1f4c23f44e78fa6219a17fc7d305fd011e3e9804681f71f4c07d41078fa6041a262c7d3098913963e987e689b71f4c27344d78fa621e226ac7d3140d12563e98c7088eb1f4c4f3446d8fa61f92215c7d311dd10163e988d287f31f4c36043ef8fa6208a1e9c7d30ee501963e9806483871f4c0e143cb8fa6151a104c7d304110e7e3e9854487271f4c2a143918fa615021c7c7d30a010e0e3e984d486db1f4c24a436b8fa611d21a1c7d308090cf63e9903e86531f4c1c143238fa60ca2176c7d3064507863e981e083b71f4c0ed42afa496128ca2941e980be212a0b6c1cb15ce2b8c0f4801f144207b4176816d158e0cf48558b99055d0cf61db817303ea14540d5416d85da072c00f8a2103da07a4573853702da027c19e92870aa62b7c28a91b4867b1b6c5728ae30396213c442833d187e0e7434d891e867b213c44286db15c60eec34d833d073242f219ec5150a2e26ac56f42ed803e28840f48ae515c62b9c0e585370a7202e44bb91a5239e21344278885055e2b1c1e586db073e4a8437f86bb0dd90abe550891d1232472c1da8645156107a600f8ad315ce072c51091c701720abc04f81e9158e0e4c8ae85150a2e0b5e8da8ade83d307c40f442af95ce2b4c0e591c7017207c40b68ac703d307a4584944883d32b9c28b8adf1da625eca1d896482db1f4c57381cb03d202e40b68ad30726007c510915d1a02251428b80c928762b7c0ba877282db072c57381e901722b8c0b68ab1229e2a842db80bb0a2e32b43d0416d803e072c57381e9017207d436d8a2103da124415785b7228a02ec132816d250e21343f1839906d90abe3e980e9039607b457381e90172246c61f8cdb073a460456f81750c6107a628e81e9239e425c86f40b38166289c48b427d84fa2c6a14ece3d1cb639946d188450b5d0a4e61987d084ff075ca05427d814a2a4a134d3230da104161c78a6907220412133cc8f15a508963e981f10d1506e60fe833c833b08944d341938a3a06e20c6c89103261b7206acdd70632368a022c7d301aa043c0c68ec110e608e46df8527029a007c18c8fdd12fa0c4c343944f271e011444182b4808b1f4c439810f1d8203540c6804515ae08e46df8313289e25f418c8fdd1fb63da400f82170b4a4c9c3df896a808b1f4c08780d5047236fc293814d003e0114202819d08b2117426b83f50b9e25f20cec18d01aa117415a418d90e6043c76083191fba508c4be410f833a36fc0c6852710e60354087896b15ae229c13e814d1616063c24f888d0ec60a3c14982971d76044475790790d220d742bc83c6833b06346df852700da054c798887301aa043c4b58ad7114e117c01b840b10064174402883910121dfc3ff904304fa02147638b35093e430c67680a9019a17745b084f2831b21cc087896b006e035413e82391b7e149c0a98f31003e1164585818f08b63b1c59a8593156e140c95e8365042e1bcc3bc818d10524c9c4cb827e821f118c3e982391b7e149c0a68043003e1014087845d114e2b5c439803f0816200c82e944f0ea6035413e8b351ed60acc2fd924d04d20674585410f88ba1f4c6df801f0a4e1d4c0218873028e005c56b88a7021e))) (q (q (ReplayFast.packedGroup 6 0x12145d6400b94d22a1454b8693116e1fe43c3800b091e2a5c471822f0d3603e454685891da62782005c48f142647fc2428a8a800b2f145208a9117162c643a083a703762342001c4e3084900060018cf708ee00040d180830b5217142f384870002123c00b81a30b8a020c2d480890a7e14ec29c844d0916121421b8bd0800300040448005001611746a6400b800600040028d65010612d400080051ad2002c1238c88800b023c08180051a7a0c34633400582060264002800b048f092c01a853b0a7a33cc89887ff101220a43bb89d30935040e04c80050016327c648828b18790266047800b00da000c29e8099192a327c63f84df11e2093408140998006002c036808f0132091c47883808133023c005806d000614f404c8d3709be23c4081c25f15b902660018083096a040a002c0050942321418a808f8132002c001808f1b16325418280031afa0a2c63243058006319400191310ffe0c043da8d1f20f20ce41908d111975023e041808f18ce0c1425a8d82860b327c1cd947c811f002c2438cf30516023a005c00301060c140058325181a2fbc5f58c1d0ffe20a4a3e84b518110c96001815319ed002e18280030112020c29d800b1a6e11346998c5308c612d469f8d35266e51f2005c00b17de0c345f5400b8006002c64a8103861a3192005c30501120234041844d08c612d4005803f061a32342878ca0801702240818017008630f40058c62860b020c0028305098232140a9831598b20c346974305800a020c2608c008517520c89840058006022422e8d568007000c6818083034617142d48005060a311c04c803f0a7a14e45f78c250bda0a2c277823900924b7441d4005800a0262182c3050112311c04c803f089a0c54001cc47013200fc00143159aee143c2318d8e860b068c0448043188e17fc12b8c77061a3362145c1a3188e026401f8ca1064e0c920d1c00119d1045e0fd929c8133107c672408f810614ec29e91310ffe1ed4414849b022e042c626940106420cc4145400b8002022429f853b0a7a113460e87ff101620a424d800b021610cc016805f1abd001629e85390009000e2cb853d0a72000a002d3171839000e98b840a800300040028c67259a023c04481a3089a000a002c08f0002001404c83151b150266047853f0a7a14e427783cb0609023e000841f1ab612649664001800a107c04480011aae023c40b880d0aba32bc28f85f118010006044844d03460004001c7590ffe026440788190a7e14ec00185650861026699f8d7880030224226853f0a7614f404c855d0832105c00380010ac6102c3ff880b0866301c2f88cb4887300cc11e8212800b00142438089087211346b74439800a121c20f8d53011210e42318d84887314fc29e859d2912000c40584388933203c40c808f8112118c22685091ab90236046808f07f1121e25a8082801317ac0224005811211740028c59001200146ab947d105620342ae8caf0a7e12646ad92491802054c2434499810616a492a84879a5e0c34642447788c20222004c53d0a720024415883709dd107e22e808880130014a3e80088517344462040098112117462c40058a7e14ec29e828b093612640028008851714fc29e882b105e203440284170832158c5e941a388c60222004c0090ace17a420c4089890e11240d1808905160abc0d184830a7e14f45d1428b8b6e068a044c487183e0a2c29d853919fa107c23b818f0a42210c4238829100a51f485b844b090e35ac0448d8488ef068c243828b18ba11dc8f5844b0b4e31046358beb0e4e319c27a94a2883f307c1458487010614b420f8c67089631ac85b856d0ffd107e60f828b007614fc29d853d0a72063c29088431092211c3ac8795100a4bfc2b18d43083d169e0d1848708ee13d4981456d8eb202642ae8beb213a3102296c28b0b2e307c01d85af0815121e60f84870a5a521440587ff051630742ec8c3c8a5b121c1458c1f0a7614e46ba8c61031e14844238805183a3232243c52f034714ec29c81a317710c962878c8c834714a4243848f0caa068c1458c1f0a7e14ec29e8539090a2a6452480a5164218ac192852d216e255c3ff856d10521264631818f1b0114b624384850c01121e00f84910516100c21d8469010612a43dc4325983e31ac0c78d8c8347307c145803b0106060c1928487090a005c29685ad0896117c2fa817503460a3c2d38cee8beb020c296845f035e0e2c3078325090a121c34a87150e2214ec385853917b229345ed93c90dfa2e5c4518c4910f6329c591452d8a6a0c9414584030a7614e4234843b17710c96192853b0a7214fc5e8844923690c9629d85390a7e2f440ba8a170a5a270a157c3250e360aba145cc1f19ca020c22c844709760a2c29d85391aea3184a408d6e8517521440d882f188e0a2ca3e8d808bb332641458c8c855f1c6415745cf8b5219bc19485ec8b6f14fc29d84831749169ea42904d2591128626080828797158ca4e8834822f19f408b84a0862b16bc99e408387960c5404185a71872343422c8447186a51e461645a788ba0f2a28fc53d0a72204404c4509a91235421e5c3cb062a020c6868509185235746ac9479089a3542284c51f0796020c2848d8d1932010428785a68a13020c68685b7007e142418c8ca08b6f30f40418d0d00821424635451f87960c5428f80411821) (ReplayFast.packedGroup 6 0x1a1c8c3938f013218fa058c7a103f6423438d929707e21954a5383b701622aa45568aab143207b434d919d027240e47358159154a13ac3528c3f0d8d02c694b83b7294e02ec56880d3158602c416e8f7925820a12069c13903f6423438d919d252e0edc00f90e1050a085c99340bba52e0edc1f8865501762bcc470869b03960eba05dc617252e0edc3d081fb211a1c6438d838b07e207b482c91810a2a02ec0698acf15da453c49540d38e36034c55a8acb0fde4edc09540d395aa453c5578abd02ea46c450540bb8caa467481c8e8715da2b2c36d869b01760eba058caf906962b0a03fc291153d01ae3a3857480b301642404057968a0c54520402d8bca01fc3358239234600b402b8fb71d7a4a941478f6524de0af4383931d034a4f7202bc02d08ba01fc712866b1fa619a433785e50bc6123c00b86550472398475e83df060217cc1e58f84805b01fc2478017005a07c44e68c50805b01fc2f291a300ae178c2478017005a1174337866908b212140a4842309b619ac0698140805b015c37b805708b201fc8c4815b04a602c40e3806b216a37a433585e52346015c2478017082211740bd802d06822812058c07f231237a433591a300ae122c2478017253a314409a8137082200b4082817b016e188c058869c82f70de40a0c3c703190416208844f098611944f2812701f60c5a02bc48b234617942f1807f0cd6015c09d814104ae01e403e8c5103e2123c00b880103c600b4221817b090a109c91b86e305060f0c082872883c704fc242935882f702dc13d414180ae17942f1807f1bd2123c00b880118ae05ea02bd1a30bc601fc335848f002e08e402b81411bd2056c12981e3136a0f1c44341e3891e005c0a081e3016e0de20f1ccf502b60d148c4848f002e05046e089b903c633d4824848f03f2121421141f9802e01ac36981f90e6600b45f6822f04aa2e2c5b48a9117622d145dc821f12b909563f0889d27dd08be0fc8bc316da2e3c5da8b49152a2ef483f821f826603340b382fb0fe1015e11c866b04ae468c02b834f0702087c147939d1281015e11c848f002e19ac03f85e30bca10a412b825500ae14dc1cd421f8bca01fc9ee405783463b0c75a8eb71c7a3ac4749840d0b7e015c3ff82f70eb21ed47578613043e186c65c8ebb0642163c25c930505e210fc8b641cf8782292c1e341c3888e3f220a4c1cf038e12140e1407f8a6e052403f866f0cd20c5c1428127071213342629038812b3f7c14a8f6c80ff052404a866b0472195425f822f04f201fc23084491b2229fc10987af20ba09fc7de90670632406213fce8320ce3a0213cc22f0cd608e413c92a508c229e213cc22f097e05243358239008201fc8fe865306321184185422f8cd6052425f84b10caa068c75a8ec31c7a3b1475d84491d7217e497e822f051e1bd475984611be6468c7f89324843b00cc6d341498292025411c8655043a12f422e844704f236e46ce87311bc909e633586b9047219547e385f90eba3afa10ec4bd0cd63f5c0a4c45d0292087425983191d76122c24780170bc6179428a84b3088e10dc242809504f2134421188e30822391c305834d1bb2094c51b4279843a044c0a4867704f2122c24780170bc6179428a84b3088e10dc018849d10621e5413f854d02521a6c27b8bd517ad09fe0188ccc843b12cc335848f002e14540a485e50bc6111c21b8e5f1cce397437984ff177d052626084471d8a130413c85e50cd6178c11c86550cde19a422e8149061608746788e3684f30254260889e81af035c3bc92c8843b38246f783191c710776733814f9fbe0c647614149891e005c32a8fdf07be17cc1e5812682030c8c5c040eb89ee039204ac25504ae178c24786f70cde19a410e807d00f2468c0a48095011a118424280c70ac20c1407582d303ba4c8487d842a812b053c03c807d043a14dc12a82570bca19ac247801704f2341487d827f20a2040404a841907dd09fe87d91a30e1209fa13cc2570a6e19bc334821d00fa01e40a484f7083e053c335848f002e24bc2c1836b064609e476385010765107e8d185e50bc6123c00b879f04ff0efc4c14279a346087437b825704724de41a7427589d211f413f421d89ee19a433786f704aa19ac13c8275043909e60a4814f00f201f424780170b060dac191846d223e1404016812303a2215c824828c843b468c335866f0bca178c24780170b1e087423a82b5018a503213ac14f04aa095c2f2866b0bc6123c00b8d05253e43ec35882750e46107c13c848508fd107e24780171a0a09d40a782b505661834046898d083311e41074417890a083a1e5c3230b1d0e6e1868be6872327b41c84381892e0d3a1b3c1fd0c7d0d0625686a0864f1684205409181224932172c02305ca0a32192c9371b8a4a544a64315819a15d2182d0e921ce1e0c2b0400180024aaa17ec0010f490bee0008768851700043d1424d80022182123c30d1cb108be76183671d69068e0d189111d69068e020803d1cb1055e33c82fd05f638f2081c1f10352391c0e8856121d503e672381f102ae06a40e88560814b0d04823409981d21242047c12706620a12044c76f197e30545c88a33239e00a442781bb240d002e4da848f00162f145208a9117162c640528741232e033c041c485174d002e4da848f0016147458f8a47172202943a69197019e)) (q (ReplayFast.packedGroup 6 0x124420c844b00c208448a286050ca20e84074833108be118c1a2894309960cdc0b842118112007c24884190896018466f82d309d608445718ae114422ac40138aa0842313ac1a2835d136222ac108441985a6337c022834509d6250c0448a1108b6117c46a835d07110226315808883c716ac0f1429983e20a6464e807d0ec1022620c8067068a002e00f848b000b26d400580052896022444e8a84883318ac0f880670831107e0f8841988c6100629a81a911da4f12169c45b08be0dfc9ee42d193b62f0a113d367248a0b4c16884910e3a089a012c51d00490fbe0f385191885097e3fc825f0f0e487a1e5cb8f07562a521e1c541249904ae0958ae4876711ac97d43af8b3e36c21d6c76b26690e862d6862e873f1b6c3fe43678a6a05aa0aec7c102ba0d9a1cdc0a307f50be600f82f88723005c1c8438382de2e2a1a3c7230a1506360ba818c864b177431042f7a47622b20d0c1ef03da28e20cdc673068e0d545ba417f80ce0f1a0afc3a3074229a203dc1a10336057c03d801f0bde08e43e1945b04d2054c0a8836102960f1c0b78491248a05fc19241a182be01ec2f7845d08b20bda0cdc15f00f617bc0d0819b08ba0bde1b083bf119e0f1a0d0c07b0bde13ac2ab83610705066e03d82f70bde054c0a889f1071101ee29b802d00f60d14275839a80f7057c134807b033623dc0d0823d85920e3a0d0c15f00f6066c134947106de049a0cdc02d0cd20b4c10a82f1197901ee245839f0cd6057c76384610e6e054c6e2802d07160d142758067075a06840cd84d7129a250c03d823d055a1bcc76143ad8cd6002c39b439f82be09a447b93b1071d0e6e0e083ac82bf0e6c33786690a060e6c335848f068a13ac1cf8485075e027c230815f175a291c5e28cc317950ebe44883ad80ce26c21cfc48b07370bdc18b4383868a26c214cc13710bd0876020821c808f074402341a586be0692141c4f50505073614781cc836706cc4b840ad853202b2124c3d90c85090e2a2898481b304e406c40bba7c22f02059c01f09e1011e0e28046805302ec0148249016508ee72a823b0492090c71d423b9c9208ec727420b82a60a140a9820b0ab619b40458754841708d42e88153003e082c2d684c111aa005c14790d70c4e34140228ac1069d08d61cf87b8841716b402e81530f72082c2be82350b061a1c47e402992de3c7a012c029239e06ec012884e86fb0eb48af4307842a026217cc15b0086005c05a4205861a0c1c72b40b5816a081212fc0cd03d61d2c9cc837d0fe2175484d840104bd027604e82f887030e041aa8b3087032ca41a58b3c85f32d7c1a58b9e843f3b147ef8fbf1c5a15ac18d40df81be3ee20cac195043e0be47624373805a098a1b5c06727050d366f98eb91d6a1f7c85b4135826a312c6da802f1bf50d0621e84808657317c9db4329963e2c640c98b0e86472154943431598da05ea187c741292e23aa17ec3011b450bde8ef912285e3023c501405980be01620b0c15b02c22494021820483c717140f1404b8096013417e42dd82724d7a15ec1fb016227f44b340138046004c17742af936a268213dc27b21090a8614285c702f50a562d581e2846f010411b4291807e00f49bf42838a460aba134c57b0ae6078a0f0c1f11271063609d84f723a9035672390e080ab16ac01690ff0dee116c02a828f03c616cc2238459098212cc38089091406161c06a4055805a3faca3685ab21fe19a4337827f08b6116422e818d00aa232c1bb826880ab117422c845b031a16ac334866f04fe1c8c26080550046078409340558b56117422c802d08b60634763841121fe19a4337827f0e46122c56684eb00ce26e402a861f065622f4410427f8652078a13dcfed0bdd09e615c818c84ab37cc0a98deb0d2e11642238df31bd6389470f8e211c4e0c4c18c8e1b1c5a12ec3438201271e388c2869364845f41e40d6400388fa000a0f0c1e106e60e0a10fc30f0dcd078e2f6802d0bcd048e3be8793031e1e3a06bc01502461aac34483c08073167c1508038814b117470c80a51f3e12ec7ca845b014a3e7c22c84bb08ba111c0f18e55092e00dc089821f1f32035c7c9421f9caa0c042d8818f096e3f8a0f1c1e31dbd029634a845d08b6125c223845b1f3e395405283191dcd029622c8f9f0b36117472a8e191f323e4c01b818f0de602920fcc037031e035a0f1ce550226125c7718df70d9a3b7401b80d68397172c02241c98df24dba0e3c01f002d06ae00f8a2a834b007c00b85710af61ad20bdd499005a45520b5c1f50355052601685ce80cb1a3c9f48064828308c40224135807600d40208d92820b071448940bb9d924042059c2431d4d02c60fd813913590266016825c811707ec94b801f01320a1462b808b0176500425b942306ca0ed41db836f194616c489381cd0691022e0fd8067050a446404c8c6d21ca01141f8801f01a62fdc55f897d014e01b40458707120e1b1457b8ab3016203340b58b6081174a5c14283f100ce07ec846871d013231b48729119008a034c0538c57003e0c742148491011612045fa844d089602cc47f8aa081170fc41428067003e07ec2488217063a12fc260809918da439488c804501a6005c0e88419039213cc234860f0115034e00f8a7c813307ec846871b252e019c1f888ad233a026414240bb803e139204cc01f18da) (ReplayFast.packedGroup 6 0x7c521900b022a003c1da8bc916fe3afc39f84d5060641f20fac159152604540b28bc1076a0bbc5e44159979205945e089bd003e290c0f682d9163604540fa800f139a05ac5bf839d02ca2f040978bbb0a2e1b6408a82f702b213ac9c9923485ef0d7446142d9822a07d40078165178204bc5dd83bb21a22dfc5e4851707323ea208ac115179109b65118bc6822b2e341d28165178204bc5dd8517240a2e32007c01f02ca2f0452181ed025e2eec5e486d90e7e14544dd89bf09224a1c29a846b109a213c42988591526426c41e909520621fec0b391d90a0e1e6428291d316362dfc44b8b8d23962d1c1e780cd05820a2c07a80f7058a013c08a80a1014618f4007416597924ddc5c6816f1526079c5e3812f1776146c1d5869b061d04be17b82831766148c16c84831752033c18e8a9303ca10945e48391171a32a41e4874123a61fe43f883d109f61e1c4138719232e0e9c844827d0142028c036812f085a42d4288412f8fc626ec4df91e908e211cc5a384150c7620945bf816523860bec136812f241510965e4838b05b20c7454981e505ee120c5d480cf05062ecc2918391171a1d049cc87f50ff21f544478787104e2f1c8cb83a721121a9413e83c10e820e2c8b6842d06aa1a6c8f484710d922d1c2e0938908490e46a3b82f6863b05bc17bc2d901da12442948bc9178214ac8b78a9305df1e645bf42d9803e290a143c44b00c108ae9528ee483b345b40ec8287244905260a4805d04a219e418b8c6d1a2505267d58dcb226220243d985a51d65047e0f5843681b314c424840b595c22b4c4bb89ff2409005e05a80d900f2123c00b807d13da00ac8d181f108da121408f9379027208ac1c88dd8823f109c06c40b581b201e4247801700fa27b401591a303e2384c2a7838b023e031405a84eb12fd047e06c8079091e005c03e89ed1bb1036616c81f1091e00ac10b80d90292047c174414982e60bbc0218342823f04e4247821701b214d4993903905ee21a426640d98a6a00ac16c846d091e0c740338ac1018a43ec8ce905b01b205a48da946f10d21c6c39186b1023e44540a484cc863b24044c342ef834e444c4c342d98a6a123c10b831d03e20294242847b05de13cc059817305b10bbe24280a503e211b40d491b508d205cc222858305de2fda23dc1f108da031488991b508d211142c182ef18ae06521f0d2fd1f250b6616c86ae873f1a6c1cf43cb83da480c84443058242250a12fcb8f07962f0a015c02b0123019c090402b851e0c14015802d07c100ae14783050086123c12f938708f600ac1fc808d08fe105a015c28f060a010c2478017016a0244236802a88ff0a3c236822b0056181c12d447b851e0c141f0c0b304bd0c16236849684bf11b44a042238e8e243c4c480cd167d06e62d884b6831b284c0c68a3e815f07ac066825f07c1004e3cd8223068a02bc87d872b0d62004c0dc862884eb09d43cd81210a92007c514849082431e6c1a2846d16120484115827596760d545a4422b805a450488a41218456122c399879b02720484584848f068a033413a847b03d60e9c23f806d205a40c442987f707c20e2c24385350609121e54a8a8d152213b4490447f8456122c3998275019a0d1424781210f3604e423d83a721c20d5454a447b8e662e3c5c38b8b09da07b42aa8853206203dc07a806d21c21baa13ac22b09161ccc3cd8121161200b4236834504ea2e3c5c38b8b09da07b42aa929b109a22b484d8215213e11e62428b8484eb08ac066848b0e661e6c584802d08da0d144e3929b115a085413a838b06e601b442082b30f0209942e6427583d603349cc87f90f0e03dc03683728457123c6834229805a4452090cb090f360d149ca822b0d6e2704247822902422e3c59d8b8b090a28cc9ca8215170a149484f84eb0f9e215493c42298912424a090c3450f3619544de8b09024208a42758c97285218a2114c79b068a12142924121a72a08ac11481450d6e416c0f890e102b201f42b08c7b04ea04843eb808d1c9511de05190dc87970f2c8c58a9488eb07940f58a84867703340678b3e834b02240d2833a823f12bc08f83f888db19b43338405075f022414242778b460eba08dc11b056a09dc607444f88c245b2221cb8b14822f0c9348bb08883145427580c501f110fe00f8c6e84f7022413d43338666259a194c32914d110f650483a5117510dea13865c804300842318f9c886713f4530829f0a322992218c2e5170110ae61883c6885311ec9b54427818a14d4081442584e21ba2211c0452875107e71e92a51cb110663a286c921f2154a200c58b20da352a1d0c1eb03ce285219bc0cf0c6e423c8bd42918522390a193c6390e8619820fcc11303f10a5e2c991d6846b483c2484211885a104c69c4089942208440448361083d0846108862b01120d841088235078e0c5a108c0891422235422d844082fb1ab40be8a0c83ef2cec2bb8b44826b0f1c0fb840081132844044816f026a33ec27d937706fe0f1c4da846326823eac14b8c3e82e338f41258e64826b122c044ca110832022400f80170922112c0308211228a1eec1168605242a04d41bf8800826b106400f80890896124410887bb242a134403091450c0a0e84198845b08c6337c10588f1026a05c45f9820d0ad60c9c3ff8829256e3aec6e7824b1f9505c62758089003e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c02b848b174e2624036806b09d6056a04cc88f0faa2f14a2b869b13d2092c18f406b8fe2426c3fa888f0e8e00141ec8b0908da1b3c8dc806a80af02d409c8057068a005c8704057827202d400f874d03de15241f185770ff213ac42a8e7100da015c3698989090a026202bc0b5027215dc2758e71003e1d3402b889d0a2e14542a48005214e026c0f491b5090a2e9205ac01f0e9a015c8e3854907b20014584825f113a15dc276868d09d6485c546405780ae291a04dc13b003e11ac248846d0e9a13ac1ec8b09113a02d404d8057131201b4738868d00a6492c86a929a816b227428a801f148e064c28b818c813703b4235849109d607ac1ec805702762c241f18989113a064c3f8806d0a2e426c7388a8f016a29c42c4908714f502665d58ba707da2e8a035c00507b22c242bb830503ee2f0c1208bb080af07ac1ec800516122f2c1f187f910aa209c02b848509162eb45e29283113a13ac2de851502764edc25180530e4608442854057800a0f645848e13178a2274709800507b22c24471805703c201b424289891759015e7098bc5000a0f645848bcb0b7a15da019c3a30e061a6c866830f0e1e1b5436b829701cd00160fa83d9024211b424780330c8e08a43a78057192e001416a8c310ff2027c03592051482422c548406b8a2a238c061844d02f2067202bc46d006608a43a7871b03ea0f64090805717962f142bb889d0b7a13ac28a949f246e42ec07c81b7094e523202bc48f00ae291403580cf090a2eaa02bc46d006608a43a787190e7207d41ec8121091e015c0f583e30fea1f6c03580c9037e033c8248905042a49cc2428b6480d707d4236803304521ce41ec812103d60f8c3fc8787005a15d407b809f00da0dcc698825d00d6026c236803304521d3c0fa83d9024226c42bb82b907721fa2035c3d9051e224476383bf01360b241ba838f24dd015e520869b07fa4c240d88a3c8067122c035803303ea0f64090848f00ae29042bb889d09d61b4c28a81f1027603e4a4f836d082e125202bc06b091e07d41ec812100660e2c16a87f90f0e015c5a48b4503ee2d0444e84eb0a2a078419a80f880af123c0fa83d9024200cc035805701320e2c16a87f3110a1fc484d87f90f0e1fd444792f301e215dc5e18485174e478c14d87d9178903c624781f507b20484019838b05aa1fe43c3806b25e6027c04dc4eb0a6a03e204cc38b05aa1fe43c383d9013614544bf8a2b15fe13ac979809f01f1015e035848f03ea0f64090803307160b543fc8855005a11b41dc946100ae07bc2bb80f101321b4c5238e8f250e28fa078c1ef16922d045a58b33250e2b545a18589165502663f8909b0ff21e1c236809925e5015e0fa83d90e66123c090803307160b543f8909b0ff21e1c236805714822d1404cc09f019a210415a806d04ca108404c409b87160f64902944b17860ee45be839f178901ae24781f507b20484019838b05aa1fc484d8485091601ac9028a41168a2e9c5e18223213e01b4183406b806601ac245848f03ea0f64090838b05aa1fe442a823908da026c58884470782238c7698681090e063c20f409b8066122c0fa83d90a2a1c7a035c09f091e07d41ec812100660e2c16a87f910aa026c23083bd089a1214245916d00d61ccc02b827d14260fbc51f409b813e123c0fa83d9024200cc1c582d50ff2209c3c3802d0caa26f4236929b018602dc242848b0e66015c0f7857709d6026c5168a3b0da6469c209814281370cec07a4033847211b4019828f0572026c759845d1809026e2368033057207d41ec80c5192d00ce0fa82a308da0b1c7ba848f03ea0f6409082d50fe61f1c3f8909b058e00b47d5809b013e099415382a50b2600cc51691e3090a28ea019c265091e07d41ec812105aa1fc484d87f90f0e00b47d5809f047219540f582d9019a03c401982c085b3027c16c848506750b660fa8b490e8e0f64090857485ab264c1ed81eb14890b1e04d809f03ea123c5158b1d15fe1d1c8cc42a387b248e204dc1f507b248e40fa848f08da026c1518a2b03d60f640908b1d1a961fc484d8aff019a00b411c86551f563acc2cc8e1b05aa1eb434f85df06d216d4163409b83ea0f6401682390caa026c4da8fab1d66166470d82d917fa4ba4177403380660d42177c65507bd026e0c181f507b248e475981f507b248e404d82391c360b6401c8fa485b311b47d641d9813614540ec88e284fb07ac19d857501ea1d1c8188a950fee50b2035ca2b163a0cec035421783da0e0c23a41f5891607d20accb91171e123c5198121171607b439d9421000a2e1c10b8159070a1b6404f8969171107d68d181f5005a11b4a30929b02422e2c2478a3303da231c5c79421170e2e4410b91cd109a426c136838b2472325c92f942504ca2cec8f1847884db2e3c0ac86d9276e2e2210bc515273e31f20fad1a3118e2e445c7848f14660484016846d16ee0e3436d848b171607b4a30879928422a145c38e8f02cb31f40acd12f239904be3898400822b1a1c00f835d2802085c50e400f82b22a4c00783b11791003e08a812f02ca0564805800f1f5104560ac801f148604540fa827c822b04bc0ac81652016003c1368b1b022a389a136cbc9025e2eec0ac8a93071605945e086f10f3a229480586d904d904560978bbb02b22a4c1c581651782027c37887970fc6) (ReplayFast.packedGroup 6 0x48402140e5868a0c54022897701c9030600b80348123117423084ce806b036404880c108da3e746e48655006a11747c84035851e167401a92fd08161d6c7c988031eba115c82e82a91f3218647c740c180ce0abc06090e0802f036400b40d581b205cc06080d482e703648704159889a113a03fcee700761cb42b48cc4807700ec473405988da195402c8ee725fa3b7202cc46d0caa4a9412192fd02b1010e02080a51b92010c2f5802b02f9010e226819b1b92010c2ff80410302031417c84eb10e217ac42587dd016605cc02c87bb252e4f3c022807e830337240208180833701046e4816f0303212c008828f0bd602940bec045125101060e080191b9202940be8eb1008217bc32a802b089a0f847ce417d9d6237242f78067002e0abc00c8dc91fd6020472a830117023de2052c0a51f2105b611c802d039505667a08edd047e400a097d089262617042c041239baa3b0c0ef8f36823f1cec36c851b0dfe228444d888f049a195c364409d813a2a1a056c04f010b17ec042802f00e60fec3b687712086216c05682e304dd02f644593a70e2602f2083c0c9004103b6389857e80d7010c035400383ae000a03fc01900fd03ae0448b8080c700dc091400380c6000a06ec31501d60d7c29a80dd071103ae06c85ee81bb078c06c93fb02de1f7422e844728de120204cc0d9068a05bc0b68ae30132512406e8ae70a2a145c06282d681332b940b78383056e02646a281eb025d037600780dd15a61e840b683a9023d03960229448813b03047384087803213ec169408384563ffa009c0131611008647a8f348033020c2369465184a008400c808308da519423e93e680330b4c041845b0042022400c825b11e2117c266846d11a90066010808308da02243ee808701a64514072865100320a1c35b905b06fe082c478845f02fa041c332895903f60602043c2d3010600848fb804508c6117c044820b01aa00960128ae68043020c2368b0528ca022401087dd08be118c043946f03d203b438e837f224a13ac105897107522512043c0890042117c23181028043116c231846d0fba1384235808308be112c0108fd51c4e3f1c7e08fb9010e165c01d840b0ffe1d64405924921e610d46e88f670be64d0414493b106fe025e04b83f88043020c225846d013a1f7427080890c1e238c0ec84fd00422bd44b18a81080e0c343ff8eb9085e3aa204ec08314d2020c2368b1b0c1e2c7c0d58b190fba07b428e84e1229218e457f408385a60ebc2d68089013a315ca11815908da31b435084bf09820c54a53828f0fba12a404180eb0335020e022825b010634720cdc08919060a1a075c2d301d6083a04ec46d0eaa1f741088089013a07248a2865114520e4c155840505e50276236845b08be18b431387dd01120274326819b02b2508c90c84cc83370224108846d0c5a02749df87250eaa0b6a04ec46d0eaa18b43138211080a0694236845b042208e416984eb0c1e066c10b8757013a0e040d08cb0842f0a3c044834e8337116c1088239051e022410b869b03360d3a10bc0890f363e7a108cb0908da17bc16984eb01121d92107c46d09c21f720cfc65127c503d6236858480b70ba4175801d25c900b6223805b128e00b42d58813033e0b344fe40ed81da03d41a041f7879e033414541f586ae1774382871313d1071e11b821d0521036632a803300ae218a00fc01f01b1004e0e38012834b071c0d241f3803e0e820f4c01f09b107460e387d68393007c11a41a1803e06820dbc01f0785035e0e380d68363007c0e4419d838e08920c9c1c70c15063600f86d282f7071c0f94179803e083a071c1c701c505d600f8ca282cb007c50f4011803e00420acc1c711f9050e0e38dc081ef007c1a140f5838e1922078c01f249903b60e3858e81cf007c51940c7803e291a05ac01f147d026e00f8a2c8133007c512408d803e28ba041c43315de0a7c575403f807e04a48278805267a10347ed406b803e02340634057800a003a019c48b0065009600f8a2114ba2b840128aa080670244019805700d63a8c5c8805700d63a8c0198b8f0e66007c51982171716001434d9421170e020c2aa92f5109a214c38687e3206213dc0f880331d46007c5198217000a1644853806d03d22d7407b911316ee0e343318a888107007c519821717162e3c34d9421170e1adc0f884eb0b22429c2c481e918fa444c1c6826c80d700cc033801f1466085c5c58b8f00d600cc0338b0f00ae04e40418b77072a2e3c00f8a33042e2e2c04c83d302ea2e2436f8165172102660f881d1077e153a041cb0f0a2628c446380c902b1015e033805680d72e1c463942080af00cc5c58033171e2a1464b8b9114a2473c28e840f0f8900ce245806b01360d1402b83d9000a007c5708a41136626dc5488bc30e6607ac3a887f50ff21fcc4478787104e22140418bc50d3625545dc84850b122e9c5d880cf0d4a15d404c80a1031e00ca04dc485003e015c0b78a4107b201ac3998139068a2e9c4c4806d1ce213ac04d84f70885026e0b78bc480d700141ec80b5161201ac02b801f115a026c10a81eb1a961fe43f887872136122c5708083090a2e9c84f8b45045a24ec0bd8f9f0d362f12041d089010502d602b80b480d7015c00f809b00d602d62458bc28137122c520406b890a00141ec8b0903d6352c3a386b70e36)) (q (ReplayFast.packedGroup 6 0x49145d6402f8276031c0028e71152e01345df924b00a61cac2098785125a3a145d6402797962b9c0138b4b005e2e440fd836100d202147cb813309ee2eda034c4eb02ee16f2017c02716962f2c35380c703da152403485770fea1fc42de87db027600bc0df80cf065e119c5d6402f818e00142bb84eb113a0f343a481ed13922714196857500da00bc7388a970142062409682fb02620fea013cae7179600143a480c703da15244e489c50c7203340138b9100d20cb42bf8575110247bc3f885d70bb60a6c84d87e3015a1c5a013cbcb004e13ac2de813b1335009e00286390d4e0f343a480c703da27244e29279017a009c6588851109a175c2ed888f049a1b2c2fb867510d5003e0638005179649e442c87fb109a426c0f680d320fe02f45c885d50bba2b9c1ad894b16960334007871681a72f2c1ab8345018e00145e5927910a621ec426909b15ce034c066871701ea0c9a069cb4b129609d2042c6a7018e49e442887db0a920cbc10a80d2809b0014063851906fa031c002874927a221343f181830a9227244e28b1f009a2d2c019865101d245148c9826517060e5c8c6404d8e924f44429887b206221343f1909b10b2059c28c81ed0c7203340fb8717215e207c09291c9255e4c4402685b90b26021207fc5351de503d62ea800f842a096a002c005001d007e002801e81cb001413d40d3800a034a06dc00503e50366002822681ab001457140c1800a2c6a05dc005036102e6002864a816700148ef4095800a036a048c0050171023e00282668107001461f407f800a1152034c0050491019e0028b5480c3001459b405b800a2d3a02cc005165d01560028b568093022477b8045254a37342c38f2c807b00f418a8e28807b130c71384c1007a37cc1868e190926116c00b844704aa3884359846b03720eb470b403d82b6117422d82790822111c01e8a870066015425d90b50a1a462422d80170b2617542d881b907ee016402d823906be0124466845101220a0403440498902067c02483c711c60a3c6e882b11d7d016e00283450baa2d8c06d80bb287617742a68d0e80b30974022870716c650ea02ac5d503f60d841ae8117022a01842118706807b104422e8ce7026a2a1c0fe8379028500e618c8028806b10ec019402b800a4e141424029805200e414280891d8a0c5c0938fbf006a375c10f856b254a4c6c0154035805200e414280351d8a049c0448017010200f4022805d0df500f60028fbf19b64a9201ac2851d8a0c5c0938029006a3efa01cc0291f7e049c18b82851d8a00dc01ac2390112005c18d8e2d006a4a92015c09505e223ca014c039050a3b140448029005500d6044828f012a23cc1b7803480530014762802d0c12117422c8447055a00a4716403980720a140448017062e3f7422e8e2d00aa3b144848127007a375c0b68bfd0f5a1a7c6638a8304420d7c0a6814720f24fa400181da807b00e414280891fba1174716830b00aa39a4762803d049641ac0de85e10f5630ec5418a03101615a4223902907663f2201cc2850112005c7628e6908ba11647168fd9031e054c2b5803903850156169845d1c5a0c2c7348ec5002e00f47ee80ff088e11647e48fd9017e063c192403b949600ea020c08f024e0c5c1b183e700c900ee198805a806f00142f74033800a1f72014cfc9017e3f6200bce67002e3f6c18a814e802f399c0a780290baa172476180371f7a399c2ea8033254a0a3c4498687002e0104198867b007605d40c1803e8083399c014803712463ef488d88090eee048a00bc037006600a46ea8c1b002e30bc79b403b8226044401d402b8056399a01dcf8b20f23f32019ce671f3a0c347614029800a00a411c80330bde0422019c0050052399c9c2823901023b0c022805d06021bec7c540299d8600dc7de8e6700520c347ce814d0626224c0ee92a51f5a00cc14780b3022a306c1df402b862a00aa01bce671d8600ac761830103723e2a01ac35b077d00ce7618e671f7a4a94186831311260a3c7ce8fad18ae054c0a3899b06be345c9ce81cc80570c647ef40299d86399c18681531f39005e027892307fe3ef2005c1790a4d001606c8067000a002c00b802b006603d2005c00b006e00a2015c00b006e00d423683c7186200ac01bc535018100ae0058005002e1c6c01a846d039e46741188c6d032900a601a846d0855005e06c80d501b2001403680290082005c00280670102036401a846d005500a603381210052005c14780d9006a11b432a80a50806020c952807e8053011400b800500ce020406c803508da00a4015cac1027222b487d82330e360402014c00500da0364020401781b2002c7098035000a11b432a805501ca006c00b802b005200dc12189a30d3a4e541a480a50076016466285f3078a3b4c15f4037800a2a82014c0051c26002c06c805501ca00ac00b8a6900da13ac0148ae50c822aa43a2846f090a2a8a014c03508da19542a18243047600dc0c784ab097e00a40ca83110632029402c875b25da3aaa072c0d901ab09840ad84c101b20a1202ac0d900aa002c00b817e801700cc005409182f64852021c3151305002e021800510c6019c0488ac1001501560ad805504c1030600b80d4812300d400b8c9c808736bc01ac005006a019c036809102a6010a048c005006a0304033848b0bd601b404880e50087) (ReplayFast.packedGroup 6 0x1fe4413878703d624c48ac8c9b211211dc026405b80b62d1202fc0a10146018418f403583761a6c1aa88c50fe622143fa87d507461d2c21e80350aea184430a85d703120614866831f0daa0662012c16f004a016c5a9402582de00945a2405b805e009604d805b004a019c915805e80cf009402d805515622cf402f83a522ba1104a14405f80a62c0a012c02500b607b402a8ab100ce017c03b80211e6a21643fd807300ea0e046a5407580aa2ac403980770fde2ca2039c1f10272158492d405f80ce0d1459d869b03da1cfc1e48d4b05be227421e80350fe21bbc35e805e80cf015402b8ab0804b016c915807500aa2ac41b08077245607b439f8067004a3cd48a894b910a2213c429870f10662214818887b0cba024c04f816301e6032c036903b00e643843b6813b00a61d6457d8b0124921372049c29902060e2c0ff407789d6031c5a04021819227f432784eb00da0082012c0551562019c91580250c2e2bf456a8afa80cf04e447480b100da1584275810680b7016c538405f8cae093202dc05b238e2cea02dc0050f32469402a8ab11666033c57f405584722ac402a805b006e24ea02dcab100ee0d7404e81fb006e017a02ac09300ee029c1dd83b500b62ac404b80b506ae37241ae80550bba019a05aca7516721e645ac409780ee022c03b8ab106ba027495880971fd60112053c07715624a5c1ae8317013b0c54636814080b7027403b83b500b64ddc03b405b80ee2ac402d8b5113d617741ab835d006e3e6a04ec0772162016c5588b510bba42c49158a7316a60ec434d8fab062a3eba049c05315fd01de04d800100ee2d145588005169217741ac931309062cfa03bc0050002026c03b809305be003c538409380020d4c55840778002471c5a5404d8c6e2072016c077011200b401b804d0126116422e8c8104f203e41e3404d805a01dc02980890126111c22c845d006e078c14a82390b861b842a8402d862a16ac01680b904d202cc04e80930112029c09382eb207213242328535057210ac02640a78112078c09380930402292c23284530add02761b58076812f049c27c83168127023c049845d062a16ac0448037056a0ae4059809704fe0ddc3728126812f0f9c044807f0ab2157c0938579039d024e03d808f862a0a1203bc5ab005a02e2038c277042501ae134828c80d34614471403581da1002005c16f006a0f041e3837106de02dc061848303fa13ec0a1800b01ee094406c403589f64fb200dc05302de2c244d88b19001f00142a4801b031a006c000874d03de07c419580a7068a02d41f187f90646003a00dc0010e9a00d400d8345118a22743fc87f10a2a1e1c3f181f106560784036858d065a0f2c420809f035e0b9c1c5800f0a2e2d0c5bd8ba50db6490200dc4eb0036000201ac4eb0002006c1a2889d0a2a027404c8345000201b4040858d013e25a40b686c28037056c01a801b0a2a05841c5915c806b056c3c88169026e212a000c0011716023c0738b8f00d214540f68ad306ae4cec0008b8700d600d49db84a3068d01ae0008c7c80d307b4569835700022e74029855310a2214c447887b00d200144c5898f262207d438986330c6a106c20c4069817a00060b7800515a601a428a9143011e1ce4073802f150a2e3c28d8b8909060a0c5c28b870c6e0cdc56286a5085a21dc8b6800116ed01a601b808f0a5e3f52033c0371ba5018607782fb021a1072009c2bb04ea004a02cc093012d009601281a680ab019c02a806115aa0162012c01100ee01a401b8053216211840ac816b00d61a0c6878024802301a400880531541004603b83b700d601c418a801112e101c61428011876e00440ba845d00d20d9404481b7038e014c00b80f12106049c44f802914be0dbc37d840b10ba0fcc3ff8809100e081c82187b3087238f475485fb00e24a54135869904321e9a078c06900a60edc0ba831501060d74a00897c80ef01a403b80e18116056a03bc36700ee06dc8c4407786ba01dc093907908c2132203bc06906ba07ec18a896700a6020c4be406986c20a140348c6d06c20edc0fd9377062a029c263817508c2113422e815900661b0c3dd806b00ed01a61b3836113060d841f5871906c201a407080f1062a098a034c3e9038a01a41c340d38c721f3c43f888901ea1982067c3b5228d031e09d8790817b006400b40ad80a629a40418c2a810b075c199407580a60302034cc57269d014e043805280bf0104022403d807a388a029c017005e185c002404b881220243bb818b030e01d40258072809b10c415a402f805e2e44026835517950136002802f1722031c46287f90f0e01340078bc502de2a5c0f285bb176e014c5b784fb02ba120c03690891759014e0178b91001e2f140b78a97018e0014099903700a50136002802f17221d2c0078bc502de2a5c4e480c7138a0d1446287f50fb62f2c02f804d0bba2dbc3538c97025a120c5d685811312456402880a10735017e0178b91018e00141a2800f178a4c4c029c48317590136002835f0ef62f2a017c00f26ee2f12013d1450065003e2a48019000a031c0f68bcb004e003c27585bd028a414c85384a3177e013454b8e710f2202c4036805f06be026419f8721109603fc5d6402797962dbc1a58b6f1796031c00281ed004e08e42ee87c9017a2d2c27585bd027600bc03688a9067e))) (q (q (ReplayFast.packedGroup 6 0x92049c0032041023615d82e4810b21f4012407f85c2009203bc2bb14b101ce4a5802480e3484c012406f80063b02033c00318e501960018eb480c7000c75e405f800638f202ec0031d7d016e0018dac8093000c758404780063aa2021c0031be501060018e92807b000c75b403980063ae2008d0450049003e0018eba8017000c759400980a62602001c08700060024020400380a600440018083008d000e0058039062a00240018047041a092c17e400b8086002c029800917f1002e22e82b50006002c1398039098613045438c3107ca10440a1400b8006364415a8265005a0e2c00883450012009442281270986111c2608a870e0e002c00081b5076a339c08b812a8017014c10987b10efa1eac405801101aa18e400191ef00be1fc484d82c50586478c00780d100de002a008c003007a0044131403d807a011e0048127062a25f201ec361007a010e0048156807b00f40298239008500f622e803d0472000c0298d91235a1eac3d887af1016417402383010112014c2cc80171bd6111c09a843f1cb9011e0048459008d00f622e803d0072000c04482b5009209c42618a870781012601c80490602000c01e80390976175412e85d50112014c00188cd0539012626180530472000c6c891ad0f620024023c0531c2e394c0318f86807b08e401e80530087000c0e391ad0f62201c0048a6f226214ca01ec4c10073049c004c009007206e41424039801206e401c803d062e0f941f38053001200b4001889f07ea41ac3d8835d0eea01940ef8a02807b00e4004802d00061eda01cc00908ba002401c831709820b4c02140398012000c01c84c12846130c54381ce80730a14044803900a60024016800306c636440d980710f561ed41908009005a000c44f83f51a220bc201cc03908ba002201cc039001200b40018263011200f4021c4c304f100f618b8039801206e422e8009005a000c131825d0662022411c80531b2201c43d5904300720024016800304c6097419880891496151c08d82b505960bfc16480fb03fa01fa01cc3bf003e0d9400b80391ca234a46f5402f86624fa4044811b047a0ad200fc36f07a9003e06680d10151002e6cf8d991b350026001800900a6002c044800f062a007c11c804512664284189829c803f00240058089001e0c5477b8003038e014c10987b1100e007c1898e651b4644c472c401f80a6302a008c00305420962005c00900a6010c00182051caa0c4c4ca40098006003c004831500a6002c25b84a50091002e0078009062a1a1c001825d0cf60cc4617811906de12dc0e9914507ae00ca004c009001e00bc25f801f013e002c01e801106ba4b02008c3b5002100f603f8c6d096e0d1418a84eb0d0e4e3c1c5815102960e3c27b80c9007a1294000804501aa4a9c0b2403da71e000c12e89f10a8e0b3c273401f801e00bc01e84bf062a007c343938f07ca06a4a11835d17ca02b200fc03d07ca0214343938f03b60f9c62b84bf062a508c001825d06b619ec273848d004603a4222801e807b12fc343938f284623240e7402f801e0c5427586870716000c131897109f60b740aa81fb1289003e14280530006297c44f8039254a05c411c80030072227c84c84a524a900260ad800380060024007845b0986117413c400980a6002495280031cb20c4c7d0400f862e000e001845d0006003c0dc84c308b6002400b802f1bd6398c05f84471cb900be26184bb00a60c0401e8f831f0e07e42238f80801f000c22e800308b6002400b80391bd6111c22c800f017e398a001c003008e29ba00dc08714962de4960835f0101000e00d814d02a6021c1c580530012005c0d1859f04261eac3d89043100e016c3438315271e149c176800310960d7c95292c11a2e23cc1b284571ec242cc7d9400382a6021c00b859f00a600240d182130f62201c02d86950f5a1a7c3c987ab10520d149528ce11f6e396470e8fbb00c63ee425c8fb50006044c7d88129000a00bc66384d30d7a047c24d405b8346102c52f404780a60024952401b80a60024952801a80832fdc17a830d1ca5006e12380a4801f397418c8fc8801308e4004800f00e6000404083531caa0c4c7c78285256a2fda004c2390012082c1694009801e08e4039800100a6002415a805b00ce0d4c7cd400f80ee00240448041003601cc0b680170b3e00360a6814704722bd40a9803b024e29bc383800d062a25f420588051072001400786848077022401d400d81120ae409383c10ebe0ddc636800c8083017411c801b041201cc97180410592149c3d4804702ad006e1a2823900e60004029816d001201b43f580c10036057c98587f50f7a01dc10a824f0baa0f1c04480171f42052470d4077808a0c540154073847201cc087807580c2022a039c239010200dc022805d01161bec4be40678472020a020c14d0082006a030c14d00830d749a88c6d0081017e1ed930b01b5002611c800900b708e401b404d80a6035457087a1005e297448c891d239e1e640268ac680ab099413890af004901368e583b50c8a009201acf3510aa034a012c0551562016c8cd8b3b004a29c40f3802f004a016c53b804d013600143a5835507ba1a6c24187f90f0e1fd43ea87f100a60f2402a894f12a62cfc8ac9089025e00d402f404d800a01540468a7516b201342418b4c809b1d2c9cc87f710f6) (ReplayFast.packedGroup 5 0x9a00ac007006e01bc043805f0016005415c401b800e004c00e838b000e1e84009805f0006016c018803700de021c00280170cb2164c033800101324e6404887f9001a027c22e908b00960192006c007006e01bc0438017000a19641c5800127321fc484d82b50126015473940038026021c00b8007006e01bc2c98003003601140b680610bd6003415a40038026001c0a68081010e000c159815705724c9c1bd84f28037001c009801b003b0ed41ae8c5a8037001c3d0806d006e01bc0438017000a19640098345000202642c6832d013e033403f82b48027001c0248b0900260fc40268007161200dc022807503a9005606284610122064402e4013800e529c584400380060c5a007c3b526ee0b42001c029051e017c1428089024e000c22e8459088e0ad4021805d17c6174c0fc800e8007049c003803700de0a1404480290b2a297c0098015000600ea00ac007006e01140514013800e00dc03780290346054c0318cb90d7e240a003c007062a001c0168013002a0394001c461062e0aa42268002802b00ac0034003851e01940d1801701fa000c4574013800e0c5411c800700260a1412980e504d202cc016805f00ca0104014812700b6415402780eb14961ffc01182eb0f6a01dc10d4013800e0c54009800704ae09a40598195010e0ad45258b8105d604f4046808518a1004e003825701660c544c18195010e0ad45258b8100b200941758015003a027404b80730326073a003c239051e017c0378087002e00bc009805b04ba001c03284bb08b21174007805d0086024c08981f9015600e402891eb0079001e2c9913107fe1ffc0038051101600f481491eb08d6366401c4013805e017c147805700de004c043802f002e164c02f80650346102c3ff904306c2051c0a6801b06da0744085803f08c201740c880470015006e03c814d028e0d84032808700be08e4147804305720ad400d849f0a0234740e884b901ad015e25d84c3001e0174223845d007207e4021402f8026017c11c8029062e049c02b805b04ba0ce4007806900ca1174017811c80d300c482a87ff101220a43bb820309a24854837803c80af01bc0438127062e00a4009823904a201042dc815300c61afc32d8065035a11742e982b4802701bc02f828500920284035800b0d0e4e3c0dc8065000a1cf403482bd00c6015c0094069810e12fc25a805d001e044c27d803f0066060c03440578d8a015c5c780af0bf9028e032805b0f1a0102023c28f018a0aa422683c1008e504401c406b9806017a012c2bb00d5000e001911c8027004c0124027804e0092050c0030611027621480248137000c1a640978176)) (q (ReplayFast.packedGroup 4 0x4ddc000400380a600340028003000e014c000835d00161744004400b845e049a003c001000a000c070400580a6000c002802d001100160008053011623a400e80488007000c031800100a60d840fd89fd020a0cf40074003800a000402981970e3a1ce41b09147003213ac047825b000600d401080730022007c0ca84bf18ae1304019802b002613dc235807106ce0fe490a802901bd000e02980068003000c029801b0092005406e8001190e00dc00540158006014c004c02300dd000e001816f004d000e00c80170006002400a83450049009e01b8c9700150096029865f00610056029807d00f2051c0318033001e11ac00a854b033a04fc071401580a600bc012809308b2112404d400980a60054024400380a6000c1a284eb004d000e27580a10006002200fc003003d00de00183c68063000c194402f800606da016c00300f500ae00182928053000c3414027800626c2012c00314d1008e0018082803b000c1a4401b8006261a00ac003138d004e00188f6801f000c34e400d800606aa003cb190007001c01b806f000a005400d85dd00060eec0074003800e000c01b806f00260d14006859102de13ac04a400d8026001c1b18037002a006c1c5800500de17742fe8087002e195c1a2800300b609140008d250272024400682a907ae) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27709 : (runProg 6 (evenMask 217) (s27709,get4 s27709 0) p27709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h74 h76 h82 h88 h90 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z7656,(R u1 Z3 1)⟩,⟨(R u79 Z794 79),(R Z4726 u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5991,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6911 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3832,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1065,(R (R Z5128 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2029,(R Z6188 u82 82),Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z7129 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z390,Z4178,Z390,Z390⟩,⟨(R u26 Z1296 26),Z5321,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2303,(R (R Z6390 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3201,(R Z7261 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z669,Z4502,Z669,Z669⟩,⟨Z1494,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1494,Z1494⟩,⟨(R u113 Z2533 113),Z6659,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,(R (R Z7493 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,Z7852,(R u65 Z27 65)⟩,⟨Z943,(R (R Z4774 u36 36) u100 100),Z943,Z943⟩,⟨Z1808,Z6051,Z1808,Z1808⟩,⟨(R Z2778 u38 38),(R (R Z6951 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z249,Z3876,Z249,Z249⟩,⟨Z1095,(R (R Z5198 u36 36) u100 100),Z1095,Z1095⟩,⟨Z2109,(R Z6227 u82 82),Z2109,Z2109⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z7184 u82 82),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4234,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z5393,Z1341,Z1341⟩,⟨(R (R Z2370 u38 38) u42 42),Z6432,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3252 127),(R Z7292 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z711,(R Z4546 u124 124),Z711,Z711⟩,⟨(R u26 Z1511 26),(R (R Z5752 u124 124) u126 126),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2549 49),(R (R Z6731 u74 74) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R (R Z7512 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z978,(R (R Z4864 u36 36) u100 100),Z978,Z978⟩,⟨(R u102 Z1906 102),(R Z6107 u74 74),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2834 127),(R (R Z7041 u74 74) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3971 u126 126),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1150 u24 24),(R Z5245 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2176 106),Z6288,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3087,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z555 79),Z4290,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,(R (R Z5467 u36 36) u100 100),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6492,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),Z7335,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4580 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R Z5783 u36 36) u100 100),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2621 113),Z6767,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,(R (R Z7535 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1021 u88 88),Z5069,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6139 u74 74),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7090 u24 24) u74 74) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z4122,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1241 26),(R (R Z5273 u36 36) u100 100),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2236,(R (R Z6361 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u127 Z3162 127),(R Z7233 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4452,Z618,Z618⟩,⟨(R u76 Z1437 76),(R Z5606 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2503,Z6572,Z2503,Z2503⟩,⟨Z3322,(R (R Z7401 u24 24) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z757 79),Z4682,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1630 u24 24),(R (R Z5872 u124 124) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u36 36),Z6829,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3579,Z7567,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,Z7679,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4751,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6007,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),(R Z6915 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3854,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1072,(R Z5147 u126 126),Z1072,Z1072⟩,⟨(R u104 Z2064 104),(R Z6199 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),(R Z7163 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4186 u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1300 26),(R Z5350 u124 124),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2339,(R (R Z6395 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u63 Z3234 63),(R Z7268 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z680,(R Z4512 u126 126),Z680,Z680⟩,⟨Z1499,(R (R Z5712 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6676,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R (R Z7498 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,(R Z4783 u126 126),Z951,Z951⟩,⟨(R Z1815 u100 100),Z6063,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2791 102),(R (R Z6956 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3880,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1110,Z5204,Z1110,Z1110⟩,⟨(R u106 Z2115 106),(R (R Z6238 u24 24) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3030 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4244,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1361,Z5432,Z1361,Z1361⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6442,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3256 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4558 u36 36) u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1515,(R (R Z5765 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u113 Z2569 113),(R Z6747 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,(R (R Z7518 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3749,Z88,Z88⟩,⟨Z985,Z4879,Z985,Z985⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2846 127),(R (R Z7050 u74 74) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3998,Z300,Z300⟩,⟨Z1167,Z5252,Z1167,Z1167⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6300,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨Z3093,(R Z7216 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z600 76),(R Z4306 u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u26 Z1396 26),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2454,Z6532,Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z7341,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4587 u36 36) u100 100) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5787 u36 36) u100 100) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R (R Z7545 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,(R (R Z5078 u36 36) u100 100),Z1037,Z1037⟩,⟨(R u102 Z1975 102),(R Z6162 u74 74),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 Z2891 104),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z346 79),Z4138,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R Z5302 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,(R (R Z6367 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z7237 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4460,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1469,(R (R Z5613 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u49 Z2514 49),Z6591,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R (R Z7408 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1653 u88 88),Z5954,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2695 u124 124),(R (R Z6884 u74 74) u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3594,Z7587,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7686,(R u65 Z19 65)⟩,⟨(R u26 Z875 26),Z4757,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6035 u82 82),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2755,Z6929,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1081,(R (R Z5153 u36 36) u100 100),Z1081,Z1081⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6211 u82 82),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2958 113),(R Z7173 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4202,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1304 26),(R Z5371 u124 124),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2345,Z6402,Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R Z7282 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z690,(R (R Z4516 u36 36) u100 100),Z690,Z690⟩,⟨Z1503,(R (R (R Z5716 u36 36) u100 100) u126 126),Z1503,Z1503⟩,⟨Z2541,(R Z6713 u74 74),Z2541,Z2541⟩,⟨Z3417,(R (R Z7502 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z965,(R Z4836 u124 124),Z965,Z965⟩,⟨(R Z1892 u38 38),Z6080,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6979,Z2806,Z2806⟩⟩,⟨⟨Z275,Z3886,Z275,Z275⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5212 u36 36) u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u106 Z2163 106),Z6256,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u127 Z3057 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4252 u126 126),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1369,(R Z5441 u124 124),Z1369,Z1369⟩,⟨(R u106 Z2387 106),Z6456,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3260 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4570 u36 36) u100 100),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u26 Z1519 26),(R (R Z5775 u36 36) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2575 113),(R Z6752 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,(R (R Z7522 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,(R Z4899 u124 124),Z1004,Z1004⟩,⟨(R u102 Z1956 102),(R Z6122 u74 74),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2852 127),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4012 u36 36) u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1176 u88 88),(R Z5257 u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,Z6344,Z2189,Z2189⟩,⟨Z3097,(R Z7221 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4330 u36 36) u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1403,(R Z5504 u124 124),Z1403,Z1403⟩,⟨Z2477,Z6539,Z2477,Z2477⟩,⟨(R u127 Z3299 127),Z7368,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4634,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5828,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,(R (R Z7558 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3816,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1051,(R (R Z5092 u36 36) u100 100),Z1051,Z1051⟩,⟨(R Z1999 u40 40),(R Z6176 u82 82),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2907 u88 88),(R Z7104 u74 74),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z374 u24 24),Z4148,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1287,Z5307,Z1287,Z1287⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R Z6372 u24 24) u88 88),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3191,(R Z7245 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1479,(R Z5648 u124 124),Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z6608,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,Z7423,Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4706 u126 126),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1657 u88 88),(R Z5964 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6901 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3614,Z7624,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7747,(R u65 Z23 65)⟩,⟨Z924,(R Z4767 u126 126),Z924,Z924⟩,⟨(R Z1787 u36 36),Z6043,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2771,(R (R Z6947 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z238 65),Z3868,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1085,Z5168,Z1085,Z1085⟩,⟨(R Z2104 u42 42),(R Z6219 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u26 Z2972 26),(R Z7177 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4213 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1308 26),(R (R Z5378 u36 36) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2352,Z6416,Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z7287 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4538,Z695,Z695⟩,⟨(R u26 Z1507 26),Z5747,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2545 49),Z6721,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R (R Z7508 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,(R Z4857 u124 124),Z970,Z970⟩,⟨Z1897,Z6095,Z1897,Z1897⟩,⟨(R u63 Z2815 63),Z7036,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3931,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5237 u36 36) u100 100),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u106 Z2168 106),Z6272,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3068 u124 124),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4270,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1376,(R Z5452 u124 124),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6476,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R (R Z7319 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4576 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1534,(R (R Z5779 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u49 Z2598 49),(R Z6760 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3501,(R (R Z7527 u24 24) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5060,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6131 u74 74),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2870,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z328 79),Z4034,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1181,(R Z5267 u126 126),Z1181,Z1181⟩,⟨Z2203,(R (R Z6355 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z7226 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R (R Z4430 u36 36) u100 100),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1412,(R (R Z5508 u124 124) u126 126),Z1412,Z1412⟩,⟨Z2492,Z6555,Z2492,Z2492⟩,⟨Z3318,Z7396,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R Z4644 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1606,Z5863,Z1606,Z1606⟩,⟨Z2654,Z6817,Z2654,Z2654⟩,⟨Z3574,(R (R Z7563 u24 24) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3827,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1058,Z5116,Z1058,Z1058⟩,⟨(R u104 Z2007 104),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2926 49),(R Z7123 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4168,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1292 26),(R (R Z5312 u124 124) u126 126),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u76 Z2275 76),(R (R Z6384 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3197,(R Z7255 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),Z4484,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1483,(R Z5662 u126 126),Z1483,Z1483⟩,⟨(R u113 Z2529 113),Z6623,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R (R Z7489 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4716 u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5976 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6906 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,Z7640,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z7664,(R u1 Z4 1)⟩,⟨Z811,(R Z4728 u126 126),Z811,Z811⟩,⟨Z1712,Z5992,Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R Z6912 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3837,Z194,Z194⟩,⟨Z1069,(R Z5137 u126 126),Z1069,Z1069⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6194 u82 82),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2943 113),(R Z7135 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4180,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1297 26),(R Z5325 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2304,(R (R Z6391 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3203,(R Z7263 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z671,Z4504,Z671,Z671⟩,⟨Z1495,(R (R (R Z5671 u36 36) u100 100) u126 126),Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6663,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,(R (R Z7495 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z948,Z4778,Z948,Z948⟩,⟨(R Z1812 u100 100),Z6052,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2779 u38 38),(R (R Z6953 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z258,Z3877,Z258,Z258⟩,⟨Z1096,Z5200,Z1096,Z1096⟩,⟨(R u106 Z2110 106),(R Z6228 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,(R Z7185 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z455 u74 74),Z4238,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1343,Z5408,Z1343,Z1343⟩,⟨(R u106 Z2375 106),Z6435,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3253 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z713,(R Z4548 u124 124),Z713,Z713⟩,⟨(R u26 Z1512 26),(R (R Z5762 u36 36) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2550 49),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,(R (R Z7513 u24 24) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R (R Z4865 u36 36) u100 100),Z979,Z979⟩,⟨(R u102 Z1907 102),(R Z6110 u74 74),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2837 127),(R (R Z7043 u74 74) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3978,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1151 u24 24),(R Z5246 u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2179 106),Z6292,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3088,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z556 79),Z4294,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1393,(R (R Z5468 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6496,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z7338,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1550 u126 126),(R (R (R Z5784 u36 36) u100 100) u124 124),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u113 Z2622 113),Z6776,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,(R (R Z7538 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5071 u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6147 u74 74),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7091 u24 24) u74 74) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z4124,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1254,(R (R Z5274 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2237,(R (R Z6362 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u127 Z3163 127),(R Z7234 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4454,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5607 u126 126),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2509 49),Z6580,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R (R Z7403 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4688 u124 124),Z758,Z758⟩,⟨(R Z1631 u24 24),Z5874,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2680,Z6836,Z2680,Z2680⟩,⟨Z3589,Z7574,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7682,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4753,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6008,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2745 113),(R Z6916 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1074,(R (R Z5149 u36 36) u100 100),Z1074,Z1074⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6200 u82 82),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2953 113),(R Z7164 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,(R Z4188 u126 126),Z406,Z406⟩,⟨(R u26 Z1301 26),Z5352,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2342,(R (R Z6398 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u63 Z3235 63),(R Z7271 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z684,(R (R Z4513 u36 36) u100 100),Z684,Z684⟩,⟨Z1500,(R (R Z5713 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z6679,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,(R (R Z7499 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3699,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,(R (R Z4789 u36 36) u100 100),Z952,Z952⟩,⟨Z1817,Z6068,Z1817,Z1817⟩,⟨(R u102 Z2795 102),(R (R Z6957 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3881,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1111,(R Z5206 u124 124),Z1111,Z1111⟩,⟨(R u106 Z2116 106),(R (R Z6240 u24 24) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3031 63),(R Z7190 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,(R Z4246 u124 124),Z512,Z512⟩,⟨Z1363,(R (R Z5433 u36 36) u100 100),Z1363,Z1363⟩,⟨(R u106 Z2381 106),Z6444,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3257 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4560 u36 36) u100 100),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1516,(R (R (R Z5766 u36 36) u100 100) u124 124),Z1516,Z1516⟩,⟨(R u113 Z2570 113),(R Z6748 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R (R Z7519 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,(R Z4881 u124 124),Z986,Z986⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6118 u74 74),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2847 127),(R (R Z7052 u74 74) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4002,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1168,Z5253,Z1168,Z1168⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6311,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z3094,(R Z7217 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z601 76),(R Z4308 u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u26 Z1398 26),(R (R (R Z5472 u36 36) u100 100) u126 126),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2466,Z6534,Z2466,Z2466⟩,⟨(R u63 Z3273 63),Z7342,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4588 u36 36) u100 100) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z5788 u36 36) u100 100) u124 124) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,(R (R Z7554 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z139,Z3810,Z139,Z139⟩,⟨Z1045,Z5083,Z1045,Z1045⟩,⟨Z1977,(R Z6163 u74 74),Z1977,Z1977⟩,⟨(R u104 Z2897 104),(R Z7097 u74 74),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z349,Z4140,Z349,Z349⟩,⟨(R Z1283 u90 90),Z5303,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2242,(R (R Z6368 u24 24) u88 88),Z2242,Z2242⟩,⟨(R Z3175 u126 126),(R Z7238 u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4464 u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1470,(R (R Z5614 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6595,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,(R (R Z7409 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z766 15),Z4698,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1654 u88 88),(R Z5959 u74 74),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2696 u100 100),(R (R (R Z6887 u24 24) u74 74) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3595,Z7596,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7694,(R u65 Z20 65)⟩,⟨Z887,(R (R Z4758 u36 36) u100 100),Z887,Z887⟩,⟨Z1765,(R Z6036 u82 82),Z1765,Z1765⟩,⟨Z2762,(R (R Z6932 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1082,(R (R Z5154 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2083,(R Z6212 u82 82),Z2083,Z2083⟩,⟨Z2961,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z4204,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1305 26),(R Z5372 u126 126),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2347,Z6406,Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z7283 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,Z4522,Z691,Z691⟩,⟨Z1504,(R Z5730 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R Z6714 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R (R Z7504 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,(R (R Z4849 u36 36) u100 100),Z966,Z966⟩,⟨(R Z1893 u38 38),Z6084,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),Z6982,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3895,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5220 u124 124),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 Z2164 106),Z6260,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 Z3061 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4262,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1370,(R (R Z5444 u36 36) u100 100),Z1370,Z1370⟩,⟨(R u102 Z2389 102),Z6463,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3261 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4573 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1520,(R (R Z5776 u36 36) u100 100),Z1520,Z1520⟩,⟨Z2594,(R Z6753 u82 82),Z2594,Z2594⟩,⟨Z3496,(R (R Z7523 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1005,(R Z4902 u126 126),Z1005,Z1005⟩,⟨(R u102 Z1957 102),(R Z6123 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2855,(R (R (R Z7082 u24 24) u74 74) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z315 15),Z4018,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R (R Z5258 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,(R (R Z6350 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3124,(R Z7222 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4331 u36 36) u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u26 Z1405 26),(R Z5505 u126 126),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2478 u40 40),Z6547,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3300 127),Z7389,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4636,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5853,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R (R Z6803 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3563,(R (R Z7559 u24 24) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3817,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1052,Z5098,Z1052,Z1052⟩,⟨(R Z2001 u40 40),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2914 49),(R Z7106 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4150 u36 36) u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1289 26),(R Z5308 u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R Z6379 u24 24) u88 88),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3194,(R Z7246 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),Z4472,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1480,(R Z5650 u124 124),Z1480,Z1480⟩,⟨(R u113 Z2526 113),Z6612,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,Z7432,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z786 79),Z4710,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5968,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2700,Z2700⟩,⟨Z3615,Z7627,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,Z7766,(R u65 Z24 65)⟩,⟨Z938,Z4768,Z938,Z938⟩,⟨(R Z1788 u36 36),Z6044,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2774 u38 38),(R (R Z6948 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1086,Z5195,Z1086,Z1086⟩,⟨(R Z2105 u42 42),(R Z6220 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u26 Z2978 26),(R Z7180 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4214 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1310 26),(R (R Z5379 u36 36) u100 100),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2358,Z6420,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z7289 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z705,Z4539,Z705,Z705⟩,⟨Z1508,(R Z5748 u124 124),Z1508,Z1508⟩,⟨(R u49 Z2546 49),Z6723,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,(R (R Z7509 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,(R (R Z4860 u36 36) u100 100),Z972,Z972⟩,⟨(R u102 Z1899 102),Z6096,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2820 63),(R (R Z7037 u74 74) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z287,Z3943,Z287,Z287⟩,⟨Z1129,Z5241,Z1129,Z1129⟩,⟨(R u106 Z2170 106),Z6275,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3073,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4274 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1382,(R (R Z5454 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6482,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7321,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4577 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1540,(R (R Z5780 u36 36) u100 100),Z1540,Z1540⟩,⟨(R u49 Z2608 49),(R Z6761 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,(R (R Z7528 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5062,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6132 u74 74),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2880 u40 40),(R (R (R Z7086 u24 24) u74 74) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z4038,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,(R (R Z5269 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2204,(R (R Z6356 u24 24) u88 88),Z2204,Z2204⟩,⟨(R u63 Z3128 63),(R Z7227 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R (R Z4432 u36 36) u100 100),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1425,(R (R Z5598 u36 36) u100 100),Z1425,Z1425⟩,⟨(R u104 Z2497 104),Z6559,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3319,(R (R Z7398 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z753 79),(R Z4646 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1627 u24 24),(R Z5865 u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2658,Z6818,Z2658,Z2658⟩,⟨Z3575,(R (R Z7564 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3829,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1059,(R (R Z5117 u36 36) u100 100),Z1059,Z1059⟩,⟨(R u104 Z2009 104),(R Z6184 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2929 49),(R Z7124 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z380,Z4170,Z380,Z380⟩,⟨(R u26 Z1293 26),Z5314,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6386 u24 24) u88 88),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3198,(R Z7256 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),Z4492,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,(R (R Z5667 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6624,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R (R Z7490 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4718 u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6907 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,Z7641,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,Z7674,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4730 u124 124) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5996,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2733 113),(R Z6913 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3841,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1070,(R (R Z5138 u36 36) u100 100),Z1070,Z1070⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6195 u82 82),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2946 113),(R Z7136 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4182 u124 124),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1298 26),Z5341,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2318,(R (R Z6392 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u63 Z3232 63),(R Z7264 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,(R Z4508 u124 124),Z676,Z676⟩,⟨Z1496,(R (R Z5709 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2535 113),Z6667,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R Z7496 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z949,Z4780,Z949,Z949⟩,⟨(R Z1813 u100 100),Z6054,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2782 102),(R (R Z6954 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z261,Z3878,Z261,Z261⟩,⟨(R Z1097 u24 24),Z5202,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u106 Z2112 106),(R Z6232 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3024 63),(R Z7186 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z465 26),Z4240,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1355,(R Z5411 u126 126),Z1355,Z1355⟩,⟨(R u102 Z2376 102),Z6436,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3254 127),Z7296,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z717,(R Z4550 u126 126),Z717,Z717⟩,⟨(R u26 Z1513 26),(R (R Z5763 u36 36) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2551 49),(R Z6735 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3464,(R (R Z7514 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R (R (R Z4866 u36 36) u100 100) u124 124),Z980,Z980⟩,⟨Z1923,(R (R (R Z6114 u24 24) u74 74) u88 88),Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R (R Z7044 u74 74) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3982,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1153 u24 24),Z5247,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2183 106),(R (R Z6294 u24 24) u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3091,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),Z4298,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1394,(R (R Z5469 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6516,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z7339,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4585 u36 36) u100 100) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R (R Z5785 u36 36) u100 100) u126 126),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2623 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,(R (R Z7541 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R Z5072 u126 126),Z1023,Z1023⟩,⟨(R u102 Z1968 102),(R Z6151 u74 74),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2886,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z343 79),Z4126,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1273,Z1273⟩,⟨Z2238,(R (R Z6363 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u127 Z3164 127),(R Z7235 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4456,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,(R (R Z5609 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z6583,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R (R Z7406 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R Z4692 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1644,Z5890,Z1644,Z1644⟩,⟨Z2686,Z6859,Z2686,Z2686⟩,⟨Z3591,Z7577,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7683,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4755,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6011,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2750,(R (R Z6918 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,(R (R Z5151 u36 36) u100 100),Z1075,Z1075⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6203 u82 82),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2955 113),(R Z7167 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4190,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1302 26),(R Z5362 u126 126),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2343,(R (R Z6399 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R Z7279 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,(R (R Z4514 u36 36) u100 100),Z688,Z688⟩,⟨(R u26 Z1501 26),(R (R Z5714 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2539 113),Z6695,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3413,(R (R Z7500 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,(R (R Z4803 u36 36) u100 100),Z961,Z961⟩,⟨Z1871,Z6071,Z1871,Z1871⟩,⟨(R u102 Z2798 102),(R (R Z6958 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3884,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1112,(R Z5207 u126 126),Z1112,Z1112⟩,⟨(R u106 Z2119 106),Z6244,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3037 63),(R Z7191 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4248 u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1364,Z5439,Z1364,Z1364⟩,⟨(R u102 Z2383 102),Z6448,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3258 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z721,(R (R Z4565 u36 36) u100 100),Z721,Z721⟩,⟨(R u26 Z1517 26),(R (R (R Z5767 u36 36) u100 100) u126 126),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2572 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,(R (R Z7520 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z990,Z4894,Z990,Z990⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6119 u74 74),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4006,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1171,Z5254,Z1171,Z1171⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6314,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3095,(R Z7218 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z608 76),(R Z4310 u126 126),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1399,(R Z5486 u124 124),Z1399,Z1399⟩,⟨Z2467,Z6535,Z2467,Z2467⟩,⟨(R u63 Z3274 63),Z7343,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4628,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5824,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,(R (R Z7555 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1046,Z5084,Z1046,Z1046⟩,⟨Z1989,(R Z6168 u74 74),Z1989,Z1989⟩,⟨(R u104 Z2899 104),(R Z7098 u74 74),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,⟨(R Z1285 u90 90),(R Z5305 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2248,(R (R Z6370 u24 24) u88 88),Z2248,Z2248⟩,⟨Z3182,(R Z7243 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),(R Z4466 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,(R (R (R Z5615 u36 36) u100 100) u124 124),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6596,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,(R (R Z7410 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z767 15),Z4700,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1655,(R Z5960 u74 74),Z1655,Z1655⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6891 u74 74),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3596,Z7604,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7729,(R u65 Z21 65)⟩,⟨Z917,Z4765,Z917,Z917⟩,⟨Z1783,Z6040,Z1783,Z1783⟩,⟨Z2764,Z6935,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3864,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1083,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1083,Z1083⟩,⟨Z2095,(R Z6215 u82 82),Z2095,Z2095⟩,⟨Z2965,(R Z7175 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),Z4206,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1306 26),(R (R Z5374 u36 36) u100 100),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2348,Z6410,Z2348,Z2348⟩,⟨(R u63 Z3244 63),(R Z7284 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z692,Z4534,Z692,Z692⟩,⟨(R u26 Z1505 26),Z5739,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2543 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R (R Z7506 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,Z4855,Z967,Z967⟩,⟨(R Z1894 u38 38),Z6087,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),Z6990,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3911,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5235,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u106 Z2165 106),Z6263,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3062 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4264,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1371,Z5450,Z1371,Z1371⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6471,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3262 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4574 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1528,(R (R (R Z5777 u36 36) u100 100) u124 124),Z1528,Z1528⟩,⟨(R u49 Z2595 49),(R Z6754 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,(R (R Z7525 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1006,(R (R Z4903 u124 124) u126 126),Z1006,Z1006⟩,⟨(R u102 Z1958 102),(R Z6126 u74 74),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2859,(R (R (R Z7083 u24 24) u74 74) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z4026,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),Z5264,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2197,(R (R Z6352 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u63 Z3125 63),(R Z7223 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4424,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u26 Z1407 26),(R Z5506 u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2479 u40 40),Z6548,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7392,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z750 79),Z4638,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5856 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R (R Z6804 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3566,(R (R Z7561 u24 24) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3823,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1053,(R Z5100 u124 124),Z1053,Z1053⟩,⟨(R Z2002 u40 40),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2917 49),(R Z7107 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4152 u36 36) u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1290 26),(R Z5309 u126 126),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u106 Z2269 106),(R (R Z6380 u24 24) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3195,(R Z7247 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4474 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1481,(R (R Z5652 u124 124) u126 126),Z1481,Z1481⟩,⟨(R u113 Z2527 113),Z6615,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,Z7442,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z787 79),Z4712,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5970,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6904 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3616,Z7631,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,Z7767,(R u65 Z25 65)⟩,⟨Z940,Z4771,Z940,Z940⟩,⟨(R Z1789 u36 36),(R (R Z6046 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2776 u38 38),(R (R Z6949 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1093,Z5196,Z1093,Z1093⟩,⟨(R Z2107 u42 42),(R Z6222 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u26 Z2983 26),(R Z7182 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4215 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1311 26),(R (R (R Z5380 u36 36) u100 100) u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2364,Z6428,Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R Z7290 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z706,Z4540,Z706,Z706⟩,⟨Z1509,(R Z5749 u126 126),Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z6727,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R (R Z7510 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R (R Z4862 u36 36) u100 100),Z973,Z973⟩,⟨(R u102 Z1900 102),(R (R Z6103 u74 74) u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2821 63),(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3959,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1141,Z5242,Z1141,Z1141⟩,⟨(R u106 Z2173 106),Z6276,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3079,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4276 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,(R Z5462 u124 124),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6483,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),Z7331,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4578 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1547 u90 90),(R (R (R Z5781 u36 36) u100 100) u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2609 49),(R Z6763 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3510,(R (R Z7529 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5063 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6135 u74 74),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7087 u24 24) u74 74) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4042 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1236 26),(R (R Z5271 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2214,(R (R Z6359 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u63 Z3137 63),(R Z7230 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4448,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u76 Z1426 76),Z5604,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2498 104),Z6563,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3320,(R (R Z7399 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R Z4648 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1628 u24 24),(R Z5869 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2665,Z6824,Z2665,Z2665⟩,⟨Z3577,(R (R Z7565 u24 24) u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3830,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1063,(R Z5125 u124 124),Z1063,Z1063⟩,⟨(R u104 Z2010 104),(R Z6186 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),(R Z7126 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z383 104),Z4174,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1294 26),Z5315,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2295,(R (R Z6387 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3199,(R Z7257 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4496,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1491,(R (R Z5668 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6655,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R (R Z7491 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4720 u126 126),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5986,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6908 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z7642,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,Z7676,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4732 u124 124) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5999,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2739 113),(R Z6914 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1071,(R Z5146 u124 124),Z1071,Z1071⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6196 u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2947 113),(R Z7144 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4184 u124 124),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u26 Z1299 26),(R (R Z5342 u36 36) u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2319,(R (R Z6394 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R Z7266 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z678,(R Z4510 u126 126),Z678,Z678⟩,⟨Z1497,(R (R Z5711 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2536 113),Z6668,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7497 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,(R Z4782 u124 124),Z950,Z950⟩,⟨(R Z1814 u100 100),Z6059,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2789 102),(R (R Z6955 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z268,Z3879,Z268,Z268⟩,⟨(R Z1100 u24 24),Z5203,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2113 106),Z6236,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3025 63),(R Z7187 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4242,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1357,(R Z5414 u126 126),Z1357,Z1357⟩,⟨Z2378,Z6438,Z2378,Z2378⟩,⟨(R u127 Z3255 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4552 u126 126),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1514,(R (R Z5764 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u113 Z2568 113),(R Z6738 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3465,(R (R Z7517 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3746,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z984,(R (R (R Z4867 u36 36) u100 100) u126 126),Z984,Z984⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z7048 u74 74) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z294,Z3986,Z294,Z294⟩,⟨(R Z1154 u24 24),(R (R Z5248 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6298,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨Z3092,(R Z7215 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z599 76),Z4302,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u26 Z1395 26),(R (R Z5470 u36 36) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6519,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z7340,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4586 u36 36) u100 100) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R (R Z5786 u36 36) u100 100) u124 124),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2624 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3528,(R (R Z7542 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,Z5077,Z1025,Z1025⟩,⟨(R u102 Z1969 102),(R Z6159 u74 74),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u104 Z2888 104),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z344 79),Z4128,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,(R (R (R Z5276 u36 36) u100 100) u126 126),Z1280,Z1280⟩,⟨Z2240,(R (R Z6364 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R Z7236 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4458,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,(R (R Z5611 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z6584,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R (R Z7407 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),Z4694,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1645,Z5930,Z1645,Z1645⟩,⟨(R (R Z2694 u100 100) u124 124),Z6875,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3593,Z7583,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7685,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4756,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6022,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2753,Z6920,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,(R (R Z5152 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6204 u82 82),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2956 113),(R Z7171 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4192,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1303 26),(R (R Z5363 u36 36) u100 100),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2344,(R (R Z6400 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u63 Z3238 63),(R Z7281 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,(R (R Z4515 u36 36) u100 100),Z689,Z689⟩,⟨Z1502,(R (R (R Z5715 u36 36) u100 100) u124 124),Z1502,Z1502⟩,⟨(R u113 Z2540 113),Z6703,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3415,(R (R Z7501 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,(R Z4811 u124 124),Z964,Z964⟩,⟨Z1886,Z6072,Z1886,Z1886⟩,⟨(R Z2801 u126 126),Z6972,(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R Z273 u38 38),Z3885,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1122,Z5209,Z1122,Z1122⟩,⟨Z2135,Z6255,Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4250 u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1366,Z5440,Z1366,Z1366⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6455,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3259 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4568 u36 36) u100 100),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u26 Z1518 26),(R (R Z5774 u36 36) u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2573 113),(R Z6751 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,(R (R Z7521 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z995 u24 24),(R Z4896 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1955 102),(R Z6120 u74 74),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),(R Z7065 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4010 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1174,(R Z5256 u124 124),Z1174,Z1174⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6335,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨Z3096,(R Z7219 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4329 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1401,Z5503,Z1401,Z1401⟩,⟨(R Z2475 u40 40),Z6536,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3298 127),Z7352,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4630,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5827 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,(R (R Z7557 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3814,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1048,(R Z5087 u126 126),Z1048,Z1048⟩,⟨Z1990,(R Z6172 u82 82),Z1990,Z1990⟩,⟨(R u104 Z2902 104),(R Z7102 u74 74),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z354,Z4146,Z354,Z354⟩,⟨(R Z1286 u90 90),(R Z5306 u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R Z6371 u24 24) u88 88),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3185,(R Z7244 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z645 79),(R Z4468 u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,(R (R (R Z5616 u36 36) u100 100) u126 126),Z1478,Z1478⟩,⟨(R u49 Z2524 49),Z6607,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7412,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z768 15),(R Z4704 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1656 u88 88),(R Z5963 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6899 u74 74),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3613,Z7623,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z7732,(R u65 Z22 65)⟩,⟨Z922,(R Z4766 u124 124),Z922,Z922⟩,⟨(R Z1786 u36 36),Z6042,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2768,(R (R Z6946 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1084,(R (R (R Z5156 u36 36) u100 100) u126 126),Z1084,Z1084⟩,⟨Z2102,(R Z6216 u82 82),Z2102,Z2102⟩,⟨(R u26 Z2969 26),(R Z7176 u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4210,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1307 26),(R (R Z5376 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2351,Z6412,Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z7285 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,Z4536,Z694,Z694⟩,⟨(R u26 Z1506 26),Z5743,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2544 49),Z6719,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R (R Z7507 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z4856,Z969,Z969⟩,⟨(R Z1896 u38 38),Z6091,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z7015,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3927,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1127 u82 82),Z5236,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u106 Z2167 106),Z6264,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3063 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4266,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1375,Z5451,Z1375,Z1375⟩,⟨Z2401,Z6475,Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4575 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1529,(R (R (R Z5778 u36 36) u100 100) u126 126),Z1529,Z1529⟩,⟨(R u49 Z2597 49),(R Z6759 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,(R (R Z7526 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1016,Z5057,Z1016,Z1016⟩,⟨(R u102 Z1959 102),(R Z6130 u74 74),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2860,(R (R (R Z7084 u24 24) u74 74) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),Z4030,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R Z5266 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2198,(R (R Z6354 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u63 Z3126 63),(R Z7224 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4426,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u26 Z1409 26),(R Z5507 u126 126),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u104 Z2491 104),Z6551,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3317,Z7395,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),Z4640,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5859 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2652,(R (R Z6805 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3572,(R (R Z7562 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3826,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1057,(R Z5101 u126 126),Z1057,Z1057⟩,⟨(R u104 Z2004 104),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2920 49),(R Z7115 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4158,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1291 26),(R Z5310 u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R Z6383 u24 24) u88 88),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3196,(R Z7254 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),Z4482,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,(R (R Z5653 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2528 113),Z6619,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,Z7443,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z788 79),(R Z4714 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5974 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),(R Z6905 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3617,Z7633,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,Z7768,(R u65 Z26 65)⟩,⟨Z941,Z4773,Z941,Z941⟩,⟨Z1791,(R (R Z6047 u24 24) u88 88),Z1791,Z1791⟩,⟨(R Z2777 u38 38),(R (R Z6950 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1094,Z5197,Z1094,Z1094⟩,⟨(R Z2108 u42 42),(R Z6223 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2986 u42 42),(R Z7183 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4216 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1314 26),(R (R (R Z5381 u36 36) u100 100) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6431,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),(R Z7291 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z707,Z4542,Z707,Z707⟩,⟨Z1510,(R Z5750 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z6729,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,(R (R Z7511 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R (R Z4863 u36 36) u100 100),Z974,Z974⟩,⟨(R u102 Z1905 102),(R (R Z6104 u74 74) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),(R (R Z7040 u74 74) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3963,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1142,Z5243,Z1142,Z1142⟩,⟨(R u106 Z2174 106),Z6280,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3085,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),Z4282,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1390,(R (R Z5465 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6487,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),Z7332,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4579 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R (R Z5782 u36 36) u100 100) u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2610 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R (R Z7530 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1020 u82 82),Z5068,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6136 u74 74),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7089 u24 24) u74 74) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4046 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1238 26),(R (R Z5272 u36 36) u100 100),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2217,(R (R Z6360 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u63 Z3140 63),(R Z7232 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4450,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u76 Z1428 76),Z5605,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2499,Z6571,Z2499,Z2499⟩,⟨Z3321,(R (R Z7400 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z755 79),Z4680,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1629,(R Z5870 u126 126),Z1629,Z1629⟩,⟨(R Z2670 u36 36),Z6826,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3578,(R (R Z7566 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3831,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1064,Z5127,Z1064,Z1064⟩,⟨(R u104 Z2013 104),(R Z6187 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2935,(R Z7127 u74 74),Z2935,Z2935⟩⟩,⟨⟨(R u104 Z386 104),Z4176,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1295 26),(R (R Z5317 u36 36) u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2300,(R (R Z6388 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3200,(R Z7259 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4498,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1492,(R (R Z5669 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2532 113),Z6656,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R (R Z7492 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z792 79),(R Z4722 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6909 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,Z7649,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27709 ok27709)
