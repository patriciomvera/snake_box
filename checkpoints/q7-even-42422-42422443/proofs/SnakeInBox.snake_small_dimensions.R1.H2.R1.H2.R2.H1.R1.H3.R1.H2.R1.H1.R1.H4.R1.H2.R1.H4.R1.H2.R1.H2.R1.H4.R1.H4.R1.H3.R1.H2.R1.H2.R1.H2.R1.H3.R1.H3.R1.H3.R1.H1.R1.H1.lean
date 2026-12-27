import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34088 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 118757188206612) (lf 90117)) (node (lf 417827) (lf 1116999922857476160) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 864786792409727022) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 1004400584578973734) (lf 16175177957) (lf 16175177957))) (node (node (lf 92368171745412) (lf 3440987) (lf 118760409694244) (lf 92368171745412)) (node (lf 7315365931) (lf 9150404794865009737744) (lf 7315365931) (lf 7315365931)) (node (lf 8117540287063797563540) (lf 8043735284817523802176) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114419) (lf 1099000916571226162) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161191059) (lf 819744752043212816) (lf 14093533244) (lf 14161191059)) (node (lf 35737953558569) (lf 1116998268757737496) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853205) (lf 12818907144) (lf 14832853205) (lf 14832853205)) (node (lf 8389615723) (lf 990902975072010314) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 878307491728326696) (lf 990900775847247932) (lf 51131384569869)) (node (lf 1153027620231119008) (lf 9298122869240100470812) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986815079) (lf 122605478903828) (lf 7986815079) (lf 7986815079)) (node (lf 2023615) (lf 107761266884616) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3359035) (lf 891794094777925652) (lf 1597579)) (node (lf 127005338443943) (lf 116561319559252) (lf 127005338443943) (lf 127005338443943)) (node (lf 16107815056) (lf 1116988373153349678) (lf 16107815056) (lf 16107815056)) (node (lf 16040943791) (lf 12819185706) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946296333) (lf 3309923) (lf 107763280150566) (lf 1946296333)) (node (lf 131403384938639) (lf 819740897712504856) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 954876377143345230) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 1099000916973879352) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 89620666875928) (lf 129755660517446) (lf 14295408787)) (node (lf 136901614297257) (lf 136347495694360) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 945860934235734024) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 120960775348316) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084564) (lf 927848737299611694) (lf 9002920942854914785348) (lf 990879889489084564)) (node (lf 6912860231) (lf 7084369471799921393704) (lf 6912860231) (lf 6912860231)) (node (lf 8121032807) (lf 1004418175557320724) (lf 8121032807) (lf 8121032807)) (node (lf 17249050873) (lf 1044909887320457224) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 9002956945263654748180) (lf 10000343173)) (node (lf 31338833158153) (lf 131948912312355) (lf 31338833158153) (lf 31338833158153)) (node (lf 8043744303020015894674) (lf 9298113876334496874550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177961) (lf 13289119814) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956875) (lf 3342709) (lf 134151828045866) (lf 9731956875)) (node (lf 133602945163411) (lf 92365419511832) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978123) (lf 1117009263874277460) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926621122665) (lf 909834883244310596) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13745439023113) (lf 136352529055768) (lf 828760191998033970) (lf 13745439023113)) (node (lf 1126004372998078634) (lf 783712103512260636) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 1004384090159480844) (lf 1876163) (lf 1876163)) (node (lf 139105067180253) (lf 630578717038575624) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319067) (lf 981891933365026870) (lf 9002956972751445442630) (lf 1319067)) (node (lf 1663051) (lf 9298023796645367906344) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 778276) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 801717702841630732) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 13153894436) (lf 13355835527)) (node (lf 3959808043) (lf 1080943082922508304) (lf 3959808043) (lf 3959808043)) (node (lf 119311307530437) (lf 927843784262795322) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 16376127604) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971768328) (lf 3383707) (lf 101167015591986) (lf 1224996691971768328)) (node (lf 93694038668630720082395158) (lf 981884780365135896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 1135043453861691488) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 1004418178912763974) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361555) (lf 981870486713819164) (lf 8117450199120411656248) (lf 10537361555)) (node (lf 516151) (lf 7600923335263932383260) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 891789698409218060) (lf 7047258149) (lf 7047258149)) (node (lf 1007727) (lf 118756382900232) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 102265520914490) (lf 9003002015344788996178) (lf 2214830097)) (node (lf 1663173) (lf 1080956277062631464) (lf 1663173) (lf 1663173)) (node (lf 16040943819) (lf 122609640030244) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 14496661516) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 9002776801278559600660) (lf 77978150488493595035746308)) (node (lf 2751766533) (lf 963883583041880142) (lf 2751766533) (lf 2751766533)) (node (lf 12322920488879339946054) (lf 7822347324439237607470) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 1004411579695415334) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3244381) (lf 118760543928356) (lf 5033271307)) (node (lf 7315169293) (lf 927820694518611984) (lf 7315169293) (lf 7315169293)) (node (lf 9003002018649834291348) (lf 9298113881832055013440) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104933028069) (lf 1004410481391730744) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 878307490117713936) (lf 15838576700) (lf 14161240211)) (node (lf 66524279136297) (lf 1117005965339246616) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 860288693024784392) (lf 14832853149) (lf 14832853149)) (node (lf 8255266907) (lf 1062972121162809418) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127663781805736280076) (lf 981891932425502760) (lf 1098993765584617532) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1080949679992864796) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 14966489108) (lf 16040927463) (lf 16040927463)) (node (lf 9445859000902036996286) (lf 120955406614536) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3506491) (lf 990873288056471572) (lf 1089541)) (node (lf 6715398561535624495238) (lf 981902379597906006) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 63228026183699) (lf 9150422830154240180278) (lf 63228026183699) (lf 63228026183699)) (node (lf 8855513644349823500462) (lf 1004413778987139114) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246859) (lf 3285391) (lf 828753594928267302) (lf 10537246859)) (node (lf 1071961176664227982) (lf 981870486713761816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 9298140911126400680014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130803) (lf 111057050353724) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 107214061027352) (lf 120960372670546) (lf 954848892909928580)) (node (lf 136902151184553) (lf 1135043453861691416) (lf 136902151184553) (lf 136902151184553)) (node (lf 1585320401457348640) (lf 118756383383560) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68727329366109) (lf 129756868477023) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270363) (lf 107214061436974) (lf 9002956971651933814852) (lf 270363)) (node (lf 127008023044231) (lf 8855256902879259574312) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032805) (lf 1004423673115541524) (lf 8121032805) (lf 8121032805)) (node (lf 17249018049) (lf 8117450172732132589576) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 765703198936973348) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 136352529055840) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1744981) (lf 981884780768084022) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 14966931530) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 3449251) (lf 9002812842170206535722) (lf 11745222795)) (node (lf 16443138197) (lf 819750793317302296) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357961290) (lf 981902372954128470) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872528070710259515448) (lf 118760409915460) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330320810210796666888) (lf 878294296783290396) (lf 972886383109128242) (lf 10330320810210796666888)) (node (lf 4362575931) (lf 8043600157037493141532) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 1004393985764278284) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 7231754255613330292744) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826977) (lf 1116999922186387510) (lf 1098997069622706246) (lf 1826977)) (node (lf 12175256455500754599946) (lf 9150512894450206359592) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621465768) (lf 122607894986788) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522833) (lf 6272640659568023879692) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3195219) (lf 1769508) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 8043483056850111528976) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319301) (lf 9298140900131284402234) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 122607492366386) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715085) (lf 95668450910254) (lf 127555295051826) (lf 10805715085)) (node (lf 101717107957927) (lf 1135007169977434136) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 14967046207) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956185305) (lf 990900776048754758) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627475) (lf 1080953531236483100) (lf 972892980581646392) (lf 12550627475)) (node (lf 1564855) (lf 9150449837458353291292) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 945832893937762316) (lf 7852564549) (lf 7852564549)) (node (lf 115457138689183988937637950) (lf 7231871349203642138632) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346521) (lf 1116994973108994106) (lf 1062977069904658536) (lf 4362346521)) (node (lf 15906463941) (lf 9298239969427482083368) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 120952655151140) (lf 15772246187) (lf 15772246187)) (node (lf 3490079) (lf 134149814779916) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 108861583835156) (lf 1335429)) (node (lf 30239724216359) (lf 1080977173353726030) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893198023) (lf 7896161322331974303790) (lf 13893198023) (lf 13893198023)) (node (lf 7449960495) (lf 118758396649510) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476770955) (lf 3408225) (lf 120960775323684) (lf 11476770955)) (node (lf 1351139265865875468) (lf 9298113855443775946768) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 12617996332616565440534) (lf 8855419045659984740416) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114405) (lf 1004418177973239864) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944596496403) (lf 963877532305375248) (lf 14497120324) (lf 15944596496403)) (node (lf 66524816023577) (lf 1117009263874179096) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053717661) (lf 74773166522376) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 990907373118521426) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 1134999476013858856) (lf 1062977062656868412) (lf 121506572230805)) (node (lf 1663171) (lf 9298239962830412316700) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 81370236289044) (lf 16040911047) (lf 16040911047)) (node (lf 8658067553) (lf 7305712368694143107080) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 8117450179329202356244) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1135024762163740739) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020455122562727954) (lf 8855301946572114755638) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 14966734898) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246853) (lf 3457393) (lf 1044953871946678310) (lf 10537246853)) (node (lf 63225878470707) (lf 1134992876326060056) (lf 63225878470707) (lf 63225878470707)) (node (lf 136354006221012) (lf 9298239990318203011150) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577880279) (lf 120952655151164) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659603) (lf 113262784528408) (lf 15571026024) (lf 5838659603)) (node (lf 67624059232307) (lf 7822176177757792567324) (lf 67624059232307) (lf 67624059232307)) (node (lf 843877) (lf 1044909887320743944) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 1044956066809110620) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 1116999921649516590) (lf 1098997069488488516) (lf 221207)) (node (lf 1035945575395639430) (lf 837761896110571560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032745) (lf 1062972117538930708) (lf 8121032745) (lf 8121032745)) (node (lf 3187075) (lf 9002956938666584981512) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 1044926379994693668) (lf 2617319431)) (node (lf 128105521160329) (lf 1135039060579942512) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327135158341) (lf 9150666024534118629430) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 1827032) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 3375485) (lf 1062942977796046890) (lf 13892968591)) (node (lf 134152768077972) (lf 954858784151683096) (lf 134152768077972) (lf 134152768077972)) (node (lf 121510733439131) (lf 1080983764853325914) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554793) (lf 1044942872669577284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345582600) (lf 878301993364799516) (lf 882806686598266936) (lf 10330428900450345582600)) (node (lf 8389107771) (lf 9297978754052024352796) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 12818939916) (lf 1925283) (lf 1925283)) (node (lf 1153060609606910172) (lf 7748299118475156291592) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1826971) (lf 878307492936286266) (lf 8117513259410799607882) (lf 1826971)) (node (lf 14698537163) (lf 8855392010868080934952) (lf 14698537163) (lf 14698537163)) (node (lf 7315742763) (lf 107758515421220) (lf 7315742763) (lf 7315742763)) (node (lf 3326229) (lf 765688906493804556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1677860873) (lf 3342675) (lf 16375513124) (lf 1677860873)) (node (lf 1053944579064422562) (lf 7084306408210998558736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134705007239381) (lf 9150666026733141884986) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727597867109) (lf 1004413779524010034) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1812111379) (lf 89619861536784) (lf 115461069619256) (lf 1812111379)) (node (lf 100617327796375) (lf 102261024309272) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 860268901815189512) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445854497302812360920) (lf 1062958370959122502) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698373275) (lf 1134996726765027356) (lf 1098997068683182136) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 9298086840443081441308) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 990868890211549196) (lf 16443580645) (lf 16443580645)) (node (lf 2105567) (lf 93467615510536) (lf 2105567) (lf 2105567))) (node (node (lf 6510092321) (lf 927848738507571264) (lf 6510092321) (lf 6510092321)) (node (lf 1613965) (lf 7822239238048180518958) (lf 1613965) (lf 1613965)) (node (lf 7584194661) (lf 127558314950692) (lf 7584194661) (lf 7584194661)) (node (lf 3260709) (lf 1062926485121630220) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 120956211920916) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 963886881576763476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1974479) (lf 9298113871936450363438) (lf 1974479) (lf 1974479)) (node (lf 16175194343) (lf 1044957720237375526) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 3514795) (lf 1099008059235991588) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 1080943082923098128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804250415315) (lf 1135012667535917120) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549845) (lf 1044957721445335096) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981044251920580612) (lf 1080971122617221136) (lf 134153572876356) (lf 10182981044251920580612)) (node (lf 12416639145) (lf 1080983764853276696) (lf 12416639145) (lf 12416639145)) (node (lf 794719) (lf 891787499385962504) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 1062964968028889170) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 837765199141748782) (lf 8707755023276515573828) (lf 121506840682637)) (node (lf 15369674949) (lf 783718700582027304) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 891794096455729172) (lf 15503777959) (lf 15503777959)) (node (lf 8658034753) (lf 8560117987306438590472) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 9002902902068126203924) (lf 2483200005)) (node (lf 57727112241189) (lf 1080983770423492698) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361361107) (lf 8855364996966898057270) (lf 133605361361107) (lf 133605361361107)) (node (lf 1657395039200706664) (lf 1826876) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301739535) (lf 3178869) (lf 108863060230186) (lf 5301739535)) (node (lf 12282388627) (lf 927833887449874456) (lf 12282388627) (lf 12282388627)) (node (lf 16644776150) (lf 8855419056655101018196) (lf 16644776150) (lf 16644776150)) (node (lf 9150697582724241866934) (lf 129757338239036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 119859854393368) (lf 134155183489116) (lf 12282159239)) (node (lf 102816351084699) (lf 9150341751067296202780) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1062972116733624328) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852565098911132447113276) (lf 1062977062656868447) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 778263) (lf 878304194132918326) (lf 9003074065242245660740) (lf 778263)) (node (lf 7047012361) (lf 7822284270745919422504) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803301) (lf 122606686879780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293443) (lf 9003001974662858768392) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 1062942977795899428) (lf 10134560903)) (node (lf 1044936279962468488) (lf 819734300642705424) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995510293) (lf 864793389479493690) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 15570821224) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 3473789) (lf 8560181056392919564330) (lf 10035172900632860393480)) (node (lf 1499191) (lf 1135002771930857496) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 9298239996915272777818) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456441) (lf 1099000917779185732) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 878307490923020316) (lf 1098979471933276216) (lf 6107144219)) (node (lf 68723839311901) (lf 837755299040804892) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 1004403881369075724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056887) (lf 828737101985251336) (lf 1056887) (lf 1056887))) (node (node (lf 1826959) (lf 963872585778118714) (lf 9003074068540780544074) (lf 1826959)) (node (lf 14698504331) (lf 981877084186689576) (lf 14698504331) (lf 14698504331)) (node (lf 16040960235) (lf 122608834625572) (lf 16040960235) (lf 16040960235)) (node (lf 3490073) (lf 9395732492) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92918464454789) (lf 3490135) (lf 14496006180) (lf 92918464454789)) (node (lf 4093992997) (lf 9150341744470226436112) (lf 4093992997) (lf 4093992997)) (node (lf 134704738771093) (lf 8855365002464456196160) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724936101522781798484) (lf 990889780932476978) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570453523) (lf 756694357259911184) (lf 129754720993336) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 954868679756480536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839366271999406669852) (lf 74773166325768) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445854497302006923448) (lf 945866978798223434) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129505521685) (lf 878301994170105896) (lf 990899676335603772) (lf 51129505521685)) (node (lf 106115624272032) (lf 9150539909450900865052) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443547845) (lf 1062972117002059788) (lf 16443547845) (lf 16443547845)) (node (lf 2056415) (lf 8560054936911655288840) (lf 2056415) (lf 2056415))) (node (node (lf 105563922071696) (lf 105564055797824) (lf 105563922071696) (lf 105563922071696)) (node (lf 15906611397) (lf 7822257252446690033710) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091627) (lf 134153237332004) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309863) (lf 8560172032700990390284) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 765693304540315668) (lf 155653)) (node (lf 1368227) (lf 1135012670153392192) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 8855301942174068244526) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517101) (lf 1004403883113906214) (lf 16980517101) (lf 16980517101))) (node (node (lf 92368641532038) (lf 3490139) (lf 1044942872669356068) (lf 92368641532038)) (node (lf 7315218445) (lf 864770299735310352) (lf 7315218445) (lf 7315218445)) (node (lf 9003002018649834406036) (lf 954868680561950784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 101161445589048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 878301992559493136) (lf 1769532) (lf 12013723795)) (node (lf 35737953558553) (lf 1135012667535654936) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766869) (lf 9127583752) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615707) (lf 1044946171204460618) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 927848736896958504) (lf 1044943972181000252) (lf 85835946946058649289785356)) (node (lf 1597507) (lf 981870487116922908) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 747678908379611156) (lf 7047274567) (lf 7047274567)) (node (lf 1958111) (lf 108860778528776) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3391803) (lf 909808493555843092) (lf 1335443)) (node (lf 100616656707719) (lf 1080980471888609364) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 9150666020136072118318) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 11409285162) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946263557) (lf 3342691) (lf 14496874534) (lf 1946263557)) (node (lf 855780147877691534) (lf 837755296490422296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 8855392031758801862734) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 107758515421244) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 107212852920344) (lf 14497169482) (lf 10537312389)) (node (lf 12953526441) (lf 138546787385368) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 945830694914506760) (lf 1827031) (lf 1827031)) (node (lf 68727732084829) (lf 122610312216668) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 990879889489084556) (lf 954870335063883822) (lf 972892981386952772) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 7600878305864728363048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274537) (lf 118760074805268) (lf 7047274537) (lf 7047274537)) (node (lf 17249050865) (lf 1062924286098374664) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 990910675210174484) (lf 13221568645)) (node (lf 57728185999397) (lf 131952334995552) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929188018558074372242) (lf 963870382258569270) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248952557) (lf 13288333382) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956871) (lf 3252619) (lf 801734196187250730) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 1080956277062172696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 1135023662652194900) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122617) (lf 1004413780731969604) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 31337759301653) (lf 138549404860440) (lf 972878686527619122) (lf 31337759301653)) (node (lf 1126004372998078618) (lf 9297942725255005323292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 105012755988492) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 6272523563778688778248) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319063) (lf 107214598307894) (lf 990910678565617734) (lf 1319063)) (node (lf 58829979639883) (lf 7822347321140702724136) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063144) (lf 1826852) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440913) (lf 76969840771084) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 13288128548) (lf 11208417415)) (node (lf 7181033515) (lf 1116971880478343184) (lf 7181033515) (lf 7181033515)) (node (lf 134704738771155) (lf 954865382027067450) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 16375513183) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 3441023) (lf 11945869362) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 100062001020952) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817045) (lf 9298276037806919712880) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238745) (lf 118760544919622) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 9002893914660080746552) (lf 10537361547)) (node (lf 516143) (lf 7822284264148849655836) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 1004411577950584844) (lf 7852630117) (lf 7852630117)) (node (lf 1007711) (lf 1044909887320260616) (lf 1007711) (lf 1007711))) (node (node (lf 4362346525) (lf 107214866743354) (lf 9003056058540317540434) (lf 4362346525)) (node (lf 1810635) (lf 1116985074618466344) (lf 1810635) (lf 1810635)) (node (lf 16040943787) (lf 14497079332) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 120955675049996) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 101165002326036) (lf 1106053)) (node (lf 6778331173) (lf 981897981551394894) (lf 6778331173) (lf 6778331173)) (node (lf 12322848423038629232654) (lf 927837187193028654) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7584211023) (lf 1004413778718703654) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885804043) (lf 3277149) (lf 1044943972181000228) (lf 2885804043)) (node (lf 7315365901) (lf 8043735258429244735504) (lf 7315365901) (lf 7315365901)) (node (lf 1761367) (lf 963875879816708160) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 891817741928415288) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 927848735286345744) (lf 16375513148) (lf 14161436819)) (node (lf 66524279136281) (lf 981901273039798296) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 828737104602660872) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255135803) (lf 1099000918181838922) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663780156267462668) (lf 107213658783784) (lf 120960775323708) (lf 85837127663780156267462668)) (node (lf 680003) (lf 1116978477548699676) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1004400583371014164) (lf 16577798375) (lf 16577798375)) (node (lf 2105473) (lf 127552476479496) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3522875) (lf 1098959680723976212) (lf 872488965)) (node (lf 8486322024707362447522) (lf 117660831187030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222141603906) (lf 7600923349557583544374) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 1044957720505810986) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 3375473) (lf 7231952430489609371686) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 85768349646872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 1080977167783559246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 122609103093820) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 107214597963800) (lf 129756465823826) (lf 1237015)) (node (lf 1116998273120780456) (lf 6420223628153316507676) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12987084341976450695200) (lf 122610043125768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 129757339123820) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270359) (lf 1080959579020197934) (lf 990910678431400004) (lf 270359)) (node (lf 1035945575865442498) (lf 9150404808059149271080) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121098345) (lf 1044916484390510612) (lf 8121098345) (lf 8121098345)) (node (lf 17248952513) (lf 9002893888271801679880) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 882786900221427845) (lf 3227975) (lf 11140382756) (lf 882786900221427845)) (node (lf 101716168335497) (lf 138549404860512) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995625029) (lf 1080963973644025910) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986913395) (lf 14966997074) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892706443) (lf 3506553) (lf 828755793951522858) (lf 13892706443)) (node (lf 16443187349) (lf 837765192095219736) (lf 16443187349) (lf 16443187349)) (node (lf 104576584825608357357961242) (lf 9298140915524447191126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164280) (lf 122610043617348) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428900450345598996) (lf 783715955829489692) (lf 990910677223440434) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 819740900531290140) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 860280996711710732) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131228) (lf 7305541231908302716936) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269911) (lf 1135007172595253302) (lf 8707854103567829532742) (lf 1269911)) (node (lf 12175328513094792527882) (lf 7896161319033439420456) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664621449384) (lf 6375833636) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178773) (lf 91268860657676) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3227987) (lf 14764703780) (lf 1122313)) (node (lf 129205167055019) (lf 702640713149677584) (lf 129205167055019) (lf 129205167055019)) (node (lf 117112149942421) (lf 1080966172667281466) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 882803389875388466) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 107214597963811) (lf 12348522552) (lf 10805715081)) (node (lf 101717107957911) (lf 864793387331960856) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 127558314950719) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956185273) (lf 1044943972181205062) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111123) (lf 1080971123422527516) (lf 9002956965054864048184) (lf 14698111123)) (node (lf 1564847) (lf 9298023790048298139676) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 1004418175020449804) (lf 7852564517) (lf 7852564517)) (node (lf 2105595) (lf 7305658325498614562824) (lf 2105595) (lf 2105595))) (node (node (lf 6509830169) (lf 1116999922454822970) (lf 1099005866923688040) (lf 6509830169)) (node (lf 13624713357) (lf 9298275998224501112872) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023324234301610) (lf 122610311200804) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 801717703512834060) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 111060607123476) (lf 1597573)) (node (lf 30239321546759) (lf 1117005970372755534) (lf 30239321546759) (lf 30239321546759)) (node (lf 16040714439) (lf 954858784957300782) (lf 16040714439) (lf 16040714439)) (node (lf 7449927759) (lf 122610043371558) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 3440993) (lf 127557845188644) (lf 13624254603)) (node (lf 1433647) (lf 963849491537641488) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 9150566950839874437184) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114389) (lf 118760075100216) (lf 16712114389) (lf 16712114389))) (node (node (lf 46731190542357) (lf 981891930814890000) (lf 120959433146436) (lf 46731190542357)) (node (lf 66524279021593) (lf 1135023662652096536) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 882810539452432392) (lf 16980353181) (lf 16980353181)) (node (lf 16980598971) (lf 1004423677276291154) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 1135014319756378152) (lf 7748524331441874059332) (lf 121506572230797)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 882786897200971796) (lf 16040911015) (lf 16040911015)) (node (lf 8658067521) (lf 828737102253850632) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 9002893894868871446548) (lf 1409392645)) (node (lf 1384489) (lf 1135024766928781398) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222074355730) (lf 9150449851752004452406) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657386792662171752) (lf 12819300408) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 702640716170477700) (lf 3482023) (lf 101166478721066) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 819747494782369816) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14564376788) (lf 963886874932985940) (lf 14564376788) (lf 14564376788)) (node (lf 16577880247) (lf 122610311200828) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 116561319460888) (lf 15839461484) (lf 5838921751)) (node (lf 67624059232299) (lf 8043537106642709839900) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 1044957718224109576) (lf 942181) (lf 942181)) (node (lf 114852675792889672658419772) (lf 1044957723861254236) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221199) (lf 1135002774548742190) (lf 8707854102468317904964) (lf 221199)) (node (lf 8486466157489704943750) (lf 8855274917277769089064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 1098983322371915796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3219847) (lf 990910674404868104) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 11408850980) (lf 2617368583)) (node (lf 101166412513416) (lf 1135043456478969976) (lf 101166412513416) (lf 101166412513416)) (node (lf 46734814781461) (lf 9298239977124063477814) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 14764728412) (lf 7986896979) (lf 7986896979))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 7305793452179133595690) (lf 7600842263877932630150)) (node (lf 134152768077972) (lf 95663954444312) (lf 134152768077972) (lf 134152768077972)) (node (lf 138003407855819) (lf 1117012562409160794) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554777) (lf 1044957722250641476) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269787) (lf 837759151358033948) (lf 909828284765143096) (lf 1269787)) (node (lf 68723570860061) (lf 7084387479601361141788) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 9396019212) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703836) (lf 8117233999950018412552) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1237135) (lf 927843788759089210) (lf 9002956974950468698186) (lf 1237135)) (node (lf 15772278987) (lf 9150539916047970631720) (lf 15772278987) (lf 15772278987)) (node (lf 7449960523) (lf 122608700391460) (lf 7449960523) (lf 7449960523)) (node (lf 3375385) (lf 972870987395973132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2751602697) (lf 3359063) (lf 101159096746020) (lf 2751602697)) (node (lf 1053937981793255562) (lf 7822176171160722800656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510599237781) (lf 9298239979323086733370) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727597867093) (lf 945860937054306354) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 107212047581200) (lf 14497022008) (lf 3422724115)) (node (lf 135801968418983) (lf 1116994970222805016) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 666607518017028104) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 1062972120894373958) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618171440365453450) (lf 1135014318951071772) (lf 891820483057057852) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 8043735265026314502172) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 1044912086343999500) (lf 15638241477) (lf 15638241477)) (node (lf 2105535) (lf 765686707470549000) (lf 2105535) (lf 2105535))) (node (node (lf 10805813393) (lf 954870336271843392) (lf 10805813393) (lf 10805813393)) (node (lf 1941725) (lf 8855256906177794457646) (lf 1941725) (lf 1941725)) (node (lf 8389533805) (lf 129755190755364) (lf 8389533805) (lf 8389533805)) (node (lf 3309861) (lf 7305793435686459179020) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 127553281785876) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 981901280086278228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695889) (lf 963865984212058158) (lf 1695889) (lf 1695889)) (node (lf 16175194319) (lf 1062940778773078054) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 765703200144965670) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 1134986279256850448) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748119) (lf 9150666030031676768320) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547861) (lf 1062950674377728056) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981046450943836164) (lf 1116999919636250640) (lf 14497136710) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 1117012562409111576) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 1004411577682149384) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 1062972121699680338) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 878304193596047406) (lf 9002902928456405270596) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 8855220874082240544808) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 1004411578487455764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8657969249) (lf 882780298319200264) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 972888580119150612) (lf 4630683653)) (node (lf 31338833174537) (lf 1117012562409111587) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361377491) (lf 954863183003811894) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 13154902084) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301723147) (lf 3228021) (lf 14496907306) (lf 5301723147)) (node (lf 16308953267) (lf 954855485616750616) (lf 16308953267) (lf 16308953267)) (node (lf 16644776148) (lf 9150566961834990714964) (lf 16644776148) (lf 16644776148)) (node (lf 2039929) (lf 134155384815676) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 13087014936) (lf 129757942218856) (lf 14429642887)) (node (lf 138001260109995) (lf 9297915703657241051164) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1098983321566609416) (lf 1892581) (lf 1892581)) (node (lf 114852675792886373586534460) (lf 1062977070374420584) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 516111) (lf 878307492667850806) (lf 8117477228414757322822) (lf 516111)) (node (lf 7046995977) (lf 864783493874843688) (lf 7046995977) (lf 7046995977)) (node (lf 132506789388457) (lf 105014769303588) (lf 132506789388457) (lf 132506789388457)) (node (lf 3318163) (lf 81373255860236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 11945787428) (lf 11208302727)) (node (lf 1044936279962468488) (lf 864770297587499024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045589) (lf 8855301948771138011194) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 15839256684) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 9002956957358282653738) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 837769590141796376) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 9298276025712291807322) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775325369) (lf 909835982755938374) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959644171) (lf 927848736091652124) (lf 7305793459875714990136) (lf 3959644171)) (node (lf 8389107741) (lf 8855274910680699322396) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 76972189777932) (lf 1876069) (lf 1876069)) (node (lf 1056879) (lf 74770817515528) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 963877535123947578) (lf 990910679370924114) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 8855419032465845207080) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 111057050353700) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 107761535320076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 756683911430455428) (lf 3539287) (lf 127550328635428) (lf 756683911430455428)) (node (lf 2885984269) (lf 9297915697060171284496) (lf 2885984269) (lf 2885984269)) (node (lf 134705007206549) (lf 9150512907644345892928) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936103172250566740) (lf 1044932977064927282) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10134659219) (lf 878294295977984016) (lf 134152767569976) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 981890277923356696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441861148) (lf 122604673597448) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854496202495295672) (lf 1004418179181199434) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 33537050976269) (lf 837761900606865448) (lf 1044942872669356092) (lf 33537050976269)) (node (lf 140750441922744) (lf 9298113862040845713436) (lf 140750441922744) (lf 140750441922744)) (node (lf 1099008067021611204) (lf 1099000914021089292) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2056383) (lf 97865662087176) (lf 2056383) (lf 2056383))) (node (node (lf 1335331) (lf 107215269396544) (lf 1335331) (lf 1335331)) (node (lf 15906414733) (lf 9150422825756193669166) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 134155384815652) (lf 16175177963) (lf 16175177963)) (node (lf 3326247) (lf 8117459182130410602508) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286739) (lf 3359023) (lf 972870987932844052) (lf 286739)) (node (lf 1400995) (lf 1135014321366990912) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 9150449847353957941294) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484325) (lf 882796792805621798) (lf 16980484325) (lf 16980484325))) (node (node (lf 92368641532036) (lf 3539291) (lf 1062957271447273508) (lf 92368641532036)) (node (lf 4093943821) (lf 9150449830861283524624) (lf 4093943821) (lf 4093943821)) (node (lf 9002984002601856041108) (lf 8855392024062220468288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549875) (lf 882810542673657912) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161207443) (lf 837759150552727568) (lf 14764703804) (lf 14161207443)) (node (lf 66524816023607) (lf 954876376337989656) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 14966390792) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615675) (lf 1044957722653294666) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127537679366701088780) (lf 954870334661230632) (lf 990902974870536252) (lf 85837127537679366701088780)) (node (lf 565315) (lf 8855419025868775440412) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1004393986301149204) (lf 7047274535) (lf 7047274535)) (node (lf 1958079) (lf 115457848393736) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3440955) (lf 945837291111677972) (lf 1597587)) (node (lf 127005875314855) (lf 1117009268907638868) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618231379) (lf 9298239972726016966702) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 1004410480452206634) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 3244397) (lf 120957419880486) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 864776894657298456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 963883576398102606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 122608700391484) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295474325) (lf 107213658325016) (lf 127556905664586) (lf 14295474325)) (node (lf 16711688377) (lf 1117024657037197336) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 1004418174752014344) (lf 1827023) (lf 1827023)) (node (lf 68727732019261) (lf 127557845188703) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 990878240020267148) (lf 963877534318641198) (lf 8117513256112264724548) (lf 990878240020267148)) (node (lf 127008023109831) (lf 7896026211044618059816) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 122610043224084) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249050817) (lf 7748515291257270468616) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 1098997066267262996) (lf 10000375941)) (node (lf 57727112224777) (lf 131948912312387) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206032956583854226) (lf 8855401025763917086774) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17248952553) (lf 14966898758) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745239183) (lf 3375481) (lf 7231925411090868355114) (lf 11745239183)) (node (lf 12416606357) (lf 1116985074618007576) (lf 12416606357) (lf 12416606357)) (node (lf 67626072694859) (lf 9150666041026793046100) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528306077753) (lf 945863680263340100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338296188949) (lf 138551552344088) (lf 118759201669170) (lf 31338296188949)) (node (lf 1126004372998013082) (lf 7084369465202851627036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 76972189581324) (lf 1925351) (lf 1925351)) (node (lf 141304224719069) (lf 76974940848136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319055) (lf 1080963977066709046) (lf 1044953874094161990) (lf 1319055)) (node (lf 50033081278475) (lf 927833888658145320) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080992019110461608) (lf 122607492284452) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457297) (lf 118756651335692) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 13556596772) (lf 13355901063)) (node (lf 3959775243) (lf 1134986279256260624) (lf 3959775243) (lf 3959775243)) (node (lf 119311307530389) (lf 8855392020763685584954) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315731) (lf 16376389748) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956873) (lf 3506559) (lf 107764085456946) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 1080963973643681816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 122606687084582) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238713) (lf 118760544133190) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550643867) (lf 89620667432988) (lf 972886383511781432) (lf 12550643867)) (node (lf 1581247) (lf 864776896805077020) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 909804096918732812) (lf 7315693637) (lf 7315693637)) (node (lf 974959) (lf 91268592222216) (lf 974959) (lf 974959))) (node (node (lf 6509830173) (lf 1080966176089964602) (lf 1044956074325377116) (lf 6509830173)) (node (lf 1941707) (lf 1134999473396383784) (lf 1941707) (lf 1941707)) (node (lf 16846250187) (lf 14496292900) (lf 16846250187) (lf 16846250187)) (node (lf 3440927) (lf 127552744914956) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 9932603412) (lf 1138821)) (node (lf 10773348921001831055364) (lf 113260637192270) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339945998) (lf 9150512897748741242926) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 945847187588923430) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3318163) (lf 118760812396580) (lf 5033517067)) (node (lf 1351139265865924644) (lf 954842292282884112) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 65426781003847) (lf 8855401031261475225664) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980582645) (lf 891813887665029176) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 954870333050617872) (lf 108864805060676) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 116554675683352) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353237) (lf 1004403881100640264) (lf 16980353237) (lf 16980353237)) (node (lf 16980599027) (lf 118761350226002) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736230924) (lf 1080971124227833896) (lf 127557845188668) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 1134992876326617116) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1004403881905946644) (lf 15638257863) (lf 15638257863)) (node (lf 8658067577) (lf 129751499767816) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7748515297854340235284) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 1080981571400237142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102157552558725185994768402) (lf 7822284278442500816950) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946281) (lf 1062972119015325738) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940485) (lf 3408241) (lf 8560118003799113007142) (lf 9731940485)) (node (lf 1466419) (lf 1080949679992307736) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1117005965339394126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 122609640030268) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 107214866432024) (lf 134154512400466) (lf 3691192343)) (node (lf 1531963) (lf 6862945485923151052828) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 990896930509520904) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329235005) (lf 134154915668084) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270351) (lf 1080971124630487086) (lf 1044953873959944260) (lf 270351)) (node (lf 963883583311200390) (lf 9297978760649094119464) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 1044957719029415956) (lf 66528037642281) (lf 66528037642281)) (node (lf 1157563659344281792) (lf 972886380290555912) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1105927) (lf 3375433) (lf 828753594659684388) (lf 1105927)) (node (lf 128105521160359) (lf 138551552344160) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045651) (lf 1116992771199860790) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255348851) (lf 1769663) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222791) (lf 3539321) (lf 7231952432688632627242) (lf 11745222791)) (node (lf 12349489300) (lf 864786790262095896) (lf 12349489300) (lf 12349489300)) (node (lf 104576584825608357357895706) (lf 1080981565830070358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259417144) (lf 990899676335603775) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428896601853558792) (lf 878297595318222876) (lf 1044953872751984690) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 8855256896282189807644) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 765688908842614796) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975724) (lf 8559919828922833928200) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269903) (lf 1135014320695902262) (lf 9003002008747719229510) (lf 1269903)) (node (lf 12175328519691862294538) (lf 8043735271623384268840) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925227) (lf 14965768228) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 747674507984289804) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1677795335) (lf 3277139) (lf 15570108452) (lf 1677795335)) (node (lf 129204361715851) (lf 9297861653864642740240) (lf 129204361715851) (lf 129204361715851)) (node (lf 134704470319253) (lf 1116994970223116346) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 1004410480989077554) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 107215269134371) (lf 107764488110136) (lf 720655664502898824)) (node (lf 101717107859607) (lf 954865381221548056) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 630578720997998600) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956054201) (lf 1044957722384859206) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550627467) (lf 1116982328255512604) (lf 990910677626093624) (lf 12550627467)) (node (lf 1581121) (lf 8043708243428550230044) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 118756651819020) (lf 6778560549) (lf 6778560549)) (node (lf 2105591) (lf 7748380183268449107976) (lf 2105591) (lf 2105591))) (node (node (lf 4362346513) (lf 1135009371618508858) (lf 9003056064037875679324) (lf 4362346513)) (node (lf 1810629) (lf 7084369475098456277038) (lf 1810629) (lf 1810629)) (node (lf 1941613) (lf 127556167467044) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 828739301277106188) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 115458653700116) (lf 1138823)) (node (lf 56628540153895) (lf 1135020366734786638) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893165199) (lf 8855392014166615818286) (lf 13893165199) (lf 13893165199)) (node (lf 7449731119) (lf 1004423674323501094) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 3473761) (lf 134154915053604) (lf 11476787339)) (node (lf 25841409253391) (lf 981863890047156240) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248573974) (lf 1080969471202164800) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461525) (lf 122610043519032) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182728842672787832836) (lf 107212048171024) (lf 127556503011396) (lf 10182728842672787832836)) (node (lf 11511308765289750265880) (lf 117654187327512) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1135028616763703452) (lf 882780300131205128) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846315739) (lf 1044950569250971730) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 819750800632234030) (lf 972886384317087812) (lf 88521223348365)) (node (lf 1613893) (lf 7600842277067709333544) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 1004410478975811604) (lf 16577781959) (lf 16577781959)) (node (lf 8658034801) (lf 7231952413996934955016) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 7748524305053594992660) (lf 2483134469)) (node (lf 31338833174565) (lf 119857706958938) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410953392339) (lf 9298023804341949300790) (lf 120410953392339) (lf 120410953392339)) (node (lf 1657395039200723052) (lf 14966784056) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1171471) (lf 3506545) (lf 11408998442) (lf 1171471)) (node (lf 11289920815357025861650) (lf 837761893560287256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136354006221012) (lf 8855401042256591503444) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577781975) (lf 127558314950716) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 117658683621400) (lf 127558113624156) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 756690505747988508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1062954524547579912) (lf 942183) (lf 942183)) (node (lf 114852675792889672658288700) (lf 1062970465587028060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778267) (lf 1135014320159031342) (lf 9003002007648207601732) (lf 778267)) (node (lf 7047012421) (lf 9150422822457658785832) (lf 7047012421) (lf 7047012421)) (node (lf 132506789404841) (lf 1099000914557960212) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260675) (lf 1044953869933412360) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 118758664650788) (lf 4765048839)) (node (lf 127555698237606) (lf 1135043458626453624) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135158293) (lf 7600923351756606799930) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 14967079004) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187857) (lf 3416479) (lf 8560172049193664806954) (lf 1187857)) (node (lf 16376021140) (lf 1080959575597105176) (lf 16376021140) (lf 16376021140)) (node (lf 138003407855771) (lf 1135026961187078234) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554745) (lf 1062957271447494724) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1946378251) (lf 878304192388087836) (lf 945857082320977976) (lf 1946378251)) (node (lf 4362575901) (lf 7600896313666168111132) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 14966423564) (lf 1990819) (lf 1990819)) (node (lf 1153060609204256988) (lf 747672307484622856) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564823) (lf 927848738104918074) (lf 8560280153176907939914) (lf 1564823)) (node (lf 13893197963) (lf 9298113868637915480104) (lf 13893197963) (lf 13893197963)) (node (lf 8255266891) (lf 108864469516324) (lf 8255266891) (lf 8255266891)) (node (lf 3424537) (lf 8707628891700623392780) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751668233) (lf 3408215) (lf 118759604289572) (lf 2751668233)) (node (lf 1053944578863022218) (lf 756683908678221840) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134704738771141) (lf 7822347334334842257472) (lf 134704738771141) (lf 134704738771141)) (node (lf 112434676557187077582389332) (lf 118760075051058) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570207763) (lf 734172510832263184) (lf 120958627840056) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1135009369000722456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 1004384089891045384) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812229816) (lf 1098987173548294214) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 783718705078321192) (lf 909834881834975292) (lf 1286173)) (node (lf 11806492703664705568800) (lf 954848889352650780) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443613413) (lf 1044957718492545036) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 7231889363602151653384) (lf 2056439) (lf 2056439))) (node (node (lf 12953329821) (lf 963877535526600768) (lf 12953329821) (lf 12953329821)) (node (lf 1810573) (lf 9150404811357684154414) (lf 1810573) (lf 1810573)) (node (lf 8389501029) (lf 129749620613156) (lf 8389501029) (lf 8389501029)) (node (lf 3326245) (lf 7748515293456293724172) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 129752305074196) (lf 1204363)) (node (lf 100617059377319) (lf 116554675683363) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174932113) (lf 981880382721572910) (lf 16174932113) (lf 16174932113)) (node (lf 16175194287) (lf 1062972118746890278) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 3162467) (lf 101166210285606) (lf 1155085)) (node (lf 11142328850567594819598) (lf 9298239956233342550032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415303) (lf 9298239982621621616704) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513108) (lf 1062972119954849848) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046451145187332) (lf 1134996725959720976) (lf 120959567364166) (lf 10182981046451145187332)) (node (lf 106115288719529) (lf 1135026961187029016) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 909801897895477256) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 1098993770618060882) (lf 16846119099) (lf 16846119099))) (node (node (lf 720662262378037388) (lf 864786796906020910) (lf 8117477227315245695044) (lf 720662262378037388)) (node (lf 1630279) (lf 9150368779262130241576) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 909808494965243924) (lf 1908841) (lf 1908841)) (node (lf 8657969217) (lf 891787497708158984) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 972892978165727252) (lf 4630814725)) (node (lf 57728185999399) (lf 1117012567442522202) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953375891) (lf 8855392018564662329398) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194349) (lf 13154115652) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723143) (lf 3277173) (lf 127554758180906) (lf 5301723143)) (node (lf 12550824083) (lf 963862685005709336) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 9298140914424935563348) (lf 1794139) (lf 1794139)) (node (lf 66528440393785) (lf 891820484734795844) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429905047) (lf 131952334995480) (lf 134155988795496) (lf 14429905047)) (node (lf 138001260044443) (lf 7600842270470639566876) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 1099000913752653832) (lf 1925349) (lf 1925349)) (node (lf 139105067245805) (lf 1099005867393450088) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778255) (lf 927848737836482614) (lf 972892981521170502) (lf 778255)) (node (lf 180326886850568) (lf 8855301938875533361192) (lf 180326886850568) (lf 180326886850568)) (node (lf 136904835899561) (lf 122606955348004) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326211) (lf 747674506507878412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 12348489764) (lf 13355786375)) (node (lf 127555698237576) (lf 954842291477086224) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327135043605) (lf 9150449853951027707962) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 15838576735) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784716) (lf 3539325) (lf 8707854088174666743850) (lf 1224996691971784716)) (node (lf 65424767508519) (lf 864791188308672536) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 1117024657037197408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 1004413780866187334) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107127819) (lf 954870333855924252) (lf 7748515317645549535288) (lf 6107127819)) (node (lf 532543) (lf 9150422815860589019164) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 882782499154460684) (lf 7852597349) (lf 7852597349)) (node (lf 1056863) (lf 882780298319003656) (lf 1056863) (lf 1056863))) (node (node (lf 1318945) (lf 981886984287633466) (lf 1044953874899468370) (lf 1318945)) (node (lf 120410416439435) (lf 9150566937645734903848) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 122609103093796) (lf 15906726091) (lf 15906726091)) (node (lf 3473693) (lf 108861046964236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79174032212100) (lf 3359067) (lf 129749620326436) (lf 79174032212100)) (node (lf 7315218469) (lf 7822203192758487072784) (lf 7315218469) (lf 7315218469)) (node (lf 134704470204565) (lf 9298086860234290741312) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028083) (lf 1044957721042681906) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 783715955024183312) (lf 13153894460) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 105559559241752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788973043740) (lf 747672311309844488) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056315) (lf 118760812568650) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 878304193193394216) (lf 1098986069003108412) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 8043744272225569259548) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 105013292859412) (lf 1892455) (lf 1892455)) (node (lf 2023663) (lf 101164197019656) (lf 2023663) (lf 2023663))) (node (node (lf 303139) (lf 1080969474624847936) (lf 303139) (lf 303139)) (node (lf 15906611341) (lf 7600923345159537033262) (lf 15906611341) (lf 15906611341)) (node (lf 16980484331) (lf 12819152934) (lf 16980484331) (lf 16980484331)) (node (lf 3424553) (lf 8560181039900245147660) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 548883) (lf 3408175) (lf 8117333085738890510356) (lf 548883)) (node (lf 1466531) (lf 954876383787122766) (lf 1466531) (lf 1466531)) (node (lf 61028197556239) (lf 9298023799943902789678) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063399416036) (lf 1004410480183771174) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1138699) (lf 3178845) (lf 1098986069003108388) (lf 1138699)) (node (lf 7315365925) (lf 9298023783451228373008) (lf 7315365925) (lf 7315365925)) (node (lf 9003002017000365523092) (lf 9150539929242110165056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 882806688410271800) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013756563) (lf 878304191582781456) (lf 15570108476) (lf 12013756563)) (node (lf 31339772715033) (lf 113256140750872) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353243) (lf 1004400582565707784) (lf 16980353243) (lf 16980353243)) (node (lf 8255332443) (lf 1062960569982378058) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736280084) (lf 963877533915988008) (lf 990907372917112892) (lf 85837127663781805736280084)) (node (lf 581699) (lf 9150566931048665137180) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 9932890132) (lf 6912794663) (lf 6912794663)) (node (lf 1827007) (lf 14496628744) (lf 1827007) (lf 1827007)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 118757188403220) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 1135023667417153620) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026216531) (lf 837769592691966006) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 1004411579963850794) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940491) (lf 3260781) (lf 127554489745446) (lf 9731940491)) (node (lf 1071961176664260750) (lf 954848888546885656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 981897974907617358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 108864469516348) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 95668450738200) (lf 14497235026) (lf 14295408773)) (node (lf 16711622825) (lf 1135039055815114776) (lf 16711622825) (lf 16711622825)) (node (lf 1585337444088922204) (lf 118760074706952) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889558109) (lf 127558315868264) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 990879889489035404) (lf 981891932828155950) (lf 8560235113882099269700) (lf 990879889489035404)) (node (lf 118211393151111) (lf 819747497601056808) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584161893) (lf 990873288258060308) (lf 7584161893) (lf 7584161893)) (node (lf 17249018097) (lf 972885280778911752) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 9003001981259928535060) (lf 13221601413)) (node (lf 57728185999369) (lf 131954482479200) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 9150548930943806783542) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731837160) (lf 13556768842) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892722831) (lf 3424633) (lf 7748434245155675324458) (lf 13892722831)) (node (lf 16443187379) (lf 1134999473395925016) (lf 16443187379) (lf 16443187379)) (node (lf 50033349713947) (lf 9298239993616737894484) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710259515496) (lf 1004418178778546244) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31337759285257) (lf 756694358065217564) (lf 972885283597484082) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 7822239228152575868956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 122604942032908) (lf 1990887) (lf 1990887)) (node (lf 141304224653533) (lf 630578718649188360) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564833) (lf 1080971125167358006) (lf 1062968272603676742) (lf 1564833)) (node (lf 12175328519692063694914) (lf 8855364989270316662824) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117020816129425576) (lf 105015708942372) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490065) (lf 990868890009763852) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 14093533220) (lf 13356032135)) (node (lf 7181131819) (lf 6198808649475800924176) (lf 7181131819) (lf 7181131819)) (node (lf 121510330785941) (lf 963872581281824826) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315699) (lf 1004403883919212594) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940489) (lf 107212852977692) (lf 120958225186866) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 1116992771199516696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 122608834625599) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641107641) (lf 122610043633734) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698127515) (lf 107212853477404) (lf 972888582535069752) (lf 14698127515)) (node (lf 1564859) (lf 8855301932278463594524) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 1004413776973873164) (lf 7315693605) (lf 7315693605)) (node (lf 909407) (lf 6789149491433807593480) (lf 909407) (lf 909407))) (node (node (lf 2214797329) (lf 1080971125435793466) (lf 1098999269853921372) (lf 2214797329)) (node (lf 1663117) (lf 9150666016837537234984) (lf 1663117) (lf 1663117)) (node (lf 16846250155) (lf 14967046180) (lf 16846250155) (lf 16846250155)) (node (lf 3473695) (lf 129751768203276) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 107762072190996) (lf 1204357)) (node (lf 1368103) (lf 113262784675918) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 9298086850338686091310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 1004418176765280294) (lf 7449960527) (lf 7449960527))) (node (node (lf 9597722763) (lf 3375457) (lf 118761349333028) (lf 9597722763)) (node (lf 1351139265865924620) (lf 8855391997673941401616) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 47834326425623) (lf 981890278326222912) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205973) (lf 1004411580903374904) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 963859940119330832) (lf 115461874925636) (lf 1220629)) (node (lf 66524816023593) (lf 1080980466318344216) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832803997) (lf 105012487749640) (lf 14832803997) (lf 14832803997)) (node (lf 16980599019) (lf 122610043732050) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 1116999921246863400) (lf 1044956066809086012) (lf 86322065875085)) (node (lf 1630403) (lf 9150666010240467468316) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 81368088805396) (lf 15638257831) (lf 15638257831)) (node (lf 8658067569) (lf 134149546344456) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 972885281584218132) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 1117010368419266646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438002440724053245970) (lf 864791190456238134) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242088) (lf 1099000916034355242) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537279629) (lf 3441009) (lf 118758396362790) (lf 10537279629)) (node (lf 32439284424723) (lf 1116978477548142616) (lf 32439284424723) (lf 32439284424723)) (node (lf 136903762043093) (lf 1135020364117311566) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130743) (lf 14967046204) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 107215269134360) (lf 14765719644) (lf 5838675991)) (node (lf 33539064487979) (lf 7084306414808068325404) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585337444088922144) (lf 990866691188293640) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68726792364093) (lf 134155385634932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778273) (lf 1116988376039227438) (lf 1062968272469459012) (lf 778273)) (node (lf 1035941177349128326) (lf 7822257249148155150376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161833) (lf 1062930883168428052) (lf 7584161833) (lf 7584161833)) (node (lf 3162371) (lf 8117513223126915891208) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 118758396182564) (lf 1006706695)) (node (lf 128104447402121) (lf 1117024662070427760) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995624981) (lf 1135007169977778230) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 1769567) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 3187075) (lf 118758664798250) (lf 13892706439)) (node (lf 16376070322) (lf 927837185984806936) (lf 16376070322) (lf 16376070322)) (node (lf 138003542139091) (lf 1135024762163822678) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710125199416) (lf 990899676537126980) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345598984) (lf 819744752848519196) (lf 9003001997752602951730) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 9150404801462079504412) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 1004396184787566604) (lf 1925315) (lf 1925315)) (node (lf 1153060609606975708) (lf 7231790284410349322248) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564827) (lf 864793393975787578) (lf 9003074066341757288518) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 954855486422417448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 107764957872164) (lf 7315742795) (lf 7315742795)) (node (lf 3293461) (lf 93467883945996) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666230281) (lf 3293523) (lf 15838576676) (lf 22541666230281)) (node (lf 837765199679471754) (lf 6715371526736136437776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510599237829) (lf 1135009369001033786) (lf 121510599237829) (lf 121510599237829)) (node (lf 68727597867123) (lf 1004411580500721714) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 116561319460899) (lf 108863999754296) (lf 1204243)) (node (lf 135802102669479) (lf 981886979388424216) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 1004379691844468744) (lf 68725987057749) (lf 68725987057749)) (node (lf 136904835801273) (lf 1062958376529264710) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698111115) (lf 1116999920441557020) (lf 1044953873154637880) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 927827291588378652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 122610043158540) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 8560036922513145774088) (lf 2105583) (lf 2105583))) (node (node (lf 6509830161) (lf 1135014320964337722) (lf 6509830161) (lf 6509830161)) (node (lf 1941701) (lf 7600878309163263246382) (lf 1941701) (lf 1941701)) (node (lf 7584194667) (lf 127550328922148) (lf 7584194667) (lf 7584194667)) (node (lf 3227941) (lf 118756651532300) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 14496727060) (lf 1204359)) (node (lf 56628540203047) (lf 1135020368882270286) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 9150539919346505515054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 1044926379995160614) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3490145) (lf 1062970465587003428) (lf 11476885643)) (node (lf 61026049777679) (lf 9298140877041540218896) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748167) (lf 1116998268757999680) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 1044936275599810616) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981046451145187346) (lf 1080953530431176720) (lf 129755526299716) (lf 10182981046451145187346)) (node (lf 12953526455) (lf 119853210615832) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1004410478170505224) (lf 1826911) (lf 1826911)) (node (lf 16846315707) (lf 1044957723190165586) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 878301994572759086) (lf 8117459212916736180292) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 7822203205952626606120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 891817739512496148) (lf 16577781927) (lf 16577781927)) (node (lf 8658034785) (lf 7305739390291907379208) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 8117459186528457113620) (lf 4630618117)) (node (lf 22542605918217) (lf 119859854442586) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092925651) (lf 927841585239539766) (lf 133605092925651) (lf 133605092925651)) (node (lf 1657395039200723048) (lf 1564732) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154255887) (lf 3539313) (lf 107763548586026) (lf 3154255887)) (node (lf 12550856883) (lf 864783491727163416) (lf 12550856883) (lf 12550856883)) (node (lf 136354006221012) (lf 981901273442500692) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577650871) (lf 129749620613180) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 117660831105048) (lf 129757136912476) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 8855193845887406506012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1062924286098661384) (lf 942187) (lf 942187)) (node (lf 114852675792889672121417788) (lf 1099000919389798492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 188431) (lf 837769597188259894) (lf 9003056050843736145988) (lf 188431)) (node (lf 4765294601) (lf 7600923341861002149928) (lf 4765294601) (lf 4765294601)) (node (lf 136904835915945) (lf 91265840758820) (lf 136904835915945) (lf 136904835915945)) (node (lf 3285391) (lf 1062968268442927112) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 990885382684229668) (lf 9597689991)) (node (lf 127554691580040) (lf 756683904919994384) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045637) (lf 7822284280641524072506) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 15570108479) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 3441021) (lf 9002893906963499352106) (lf 10035172900632860393480)) (node (lf 16376070292) (lf 1116988373152940056) (lf 16376070292) (lf 16376070292)) (node (lf 9224371956933029675210) (lf 9150666044325327929434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456473) (lf 1062972120760156228) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959660571) (lf 864780749122306076) (lf 1062950674377441336) (lf 3959660571)) (node (lf 8389140541) (lf 7822257242551085383708) (lf 8389140541) (lf 8389140541)) (node (lf 1597603) (lf 1004400582834143244) (lf 1597603) (lf 1597603)) (node (lf 1056891) (lf 9127100424) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 954870335869190202) (lf 9003002010946742485066) (lf 1826967)) (node (lf 15772377291) (lf 8855401018067335692328) (lf 15772377291) (lf 15772377291)) (node (lf 7181262891) (lf 108858027065380) (lf 7181262891) (lf 7181262891)) (node (lf 3473689) (lf 101164465455116) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92918464454791) (lf 3424599) (lf 1044936275599491108) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 8855193839290336739344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311307415701) (lf 927847082797678656) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724918087124272316500) (lf 122610043469874) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570256915) (lf 878287698908119056) (lf 127555697705016) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 927847081589604376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861204) (lf 105012487553032) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9187586568371679461560) (lf 1099000917913403462) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129237069845) (lf 878297596123529256) (lf 118760409694268) (lf 51129237069845)) (node (lf 141300197695649) (lf 8855392004271011168284) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676933) (lf 1062926485121916940) (lf 15906676933) (lf 15906676933)) (node (lf 2056431) (lf 7305676339897124077576) (lf 2056431) (lf 2056431))) (node (node (lf 12953329809) (lf 981891934036115520) (lf 12953329809) (lf 12953329809)) (node (lf 1941645) (lf 7084387489496965791790) (lf 1941645) (lf 1941645)) (node (lf 13429788193594314408036) (lf 129757338239012) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162407) (lf 972885281047347212) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3277113) (lf 134150351650836) (lf 1335435)) (node (lf 96218610196615) (lf 116554675683395) (lf 96218610196615) (lf 96218610196615)) (node (lf 1974417) (lf 1080959575597514798) (lf 1974417) (lf 1974417)) (node (lf 16040943823) (lf 1099000915765919782) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946263563) (lf 3260771) (lf 11140562982) (lf 1946263563)) (node (lf 131403384971431) (lf 756690501989793816) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 9298276011418640646208) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 1098983324787834936) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 1135014318145765392) (lf 127556637229126) (lf 10537312403)) (node (lf 136902151184567) (lf 131948912312344) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 1004413776705437704) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 1099000918718709842) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117288054694580748428) (lf 878307492130979886) (lf 8707773037675025088580) (lf 8117288054694580748428)) (node (lf 5839118407) (lf 9297942731852075089960) (lf 5839118407) (lf 5839118407)) (node (lf 7584161895) (lf 1004413777510744084) (lf 7584161895) (lf 7584161895)) (node (lf 8657838145) (lf 990866690986704904) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 8117513229723985657876) (lf 9463472261)) (node (lf 57727112241161) (lf 1135026965952036954) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056162730178) (lf 9150539923744552026166) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194345) (lf 14966882372) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301985295) (lf 3309941) (lf 129753781469226) (lf 5301985295)) (node (lf 16308986035) (lf 981877083783626776) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 1080980466318442580) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440295481) (lf 1004411581708681284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 963870385950048390) (lf 131954482479128) (lf 134156257230956) (lf 963870385950048390)) (node (lf 855786745484361882) (lf 7822203199355556839452) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 666609717040283660) (lf 1990885) (lf 1990885)) (node (lf 139105067245789) (lf 1099008066416705644) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614215221262) (lf 954870335600754742) (lf 8117513257211776352326) (lf 86441664369572614215221262)) (node (lf 180326886834184) (lf 9150449844055423057960) (lf 180326886834184) (lf 180326886834184)) (node (lf 136905372803241) (lf 1564708) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 9395535884) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 491556) (lf 11208351879)) (node (lf 1400875) (lf 79171279847440) (lf 1400875) (lf 1400875)) (node (lf 121510599237843) (lf 9298023806540972556346) (lf 121510599237843) (lf 121510599237843)) (node (lf 16443662515) (lf 15839518828) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784712) (lf 3359103) (lf 9003001993354556440618) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 954863182198259736) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 1135039055815114848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283609) (lf 945864786217418822) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 972885284000137272) (lf 6107389979)) (node (lf 516155) (lf 9297996768450533867548) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 1004410478438940684) (lf 7047258181) (lf 7047258181)) (node (lf 1007735) (lf 891787497707962376) (lf 1007735) (lf 1007735))) (node (node (lf 2214830105) (lf 981891933633462330) (lf 1098997070428012626) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 9298140890235679752232) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 115455096930340) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 115458116829196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 756683911430455428) (lf 3391835) (lf 891820483057057828) (lf 756683911430455428)) (node (lf 4093992973) (lf 7084369458605781860368) (lf 4093992973) (lf 4093992973)) (node (lf 9003002018649834406084) (lf 7896161332227578953792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641320661) (lf 1062972119552196658) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013707411) (lf 878297594512916496) (lf 13288128572) (lf 12013707411)) (node (lf 1515577) (lf 1080969471201902616) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441811996) (lf 1004393985495842824) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615731) (lf 122610043666506) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569877) (lf 864783498371137576) (lf 118760543928380) (lf 51131384569877)) (node (lf 140750441922720) (lf 963856088607408156) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449944167) (lf 81370236092436) (lf 7449944167) (lf 7449944167)) (node (lf 2023647) (lf 9127297032) (lf 2023647) (lf 2023647))) (node (node (lf 319523) (lf 1080971125838446656) (lf 319523) (lf 319523)) (node (lf 1062970471896088716) (lf 7822284274044454305838) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091621) (lf 14966636582) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375405) (lf 9932406804) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p34088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1e1b3834686830d9c1a0433f86ce0cfa117c203045d08ae101822a8463080c1184275840a09d2223c393088d11061c984408453080c11443b1871e0ec2256c523095912ae29184aa8953148c25442f586d20bd217cc36905f148461b392108587081c1614277840a09da1d7c38f075d0eae1c783aa875b0e3c1d6444587261112252c5230949129e29184a686f70d941bd437986ca0de226fc52109bd136e29084da89b3148426c44dd8a4213721d9c38f07654af61c992bca54308149504c338aae30ca98cc1f52515490e2919242a4a30da49285317a0e21174830531582964c4e44987d591921f52153c229045e164c15347fd91921ff2988c81b10f3226443c48179192205a987d30b0ced4c3630e8646a617210c45f530983ea0dfa983c7cf117d165e2cb858f0de54c162fc85ff0ab10a863c482a103b50ece033859907654c0e10387130e1a0b0a980c0cd0192009a97fc549003608b297ec5190f3e14aa97dd019220a05ec7f152f98f3e13c40898ba124fa4bb2978c34b25e14bde97b845508a240ba97bd03d08ba468a97ac7110a161d3a221c39308854bce1aa92f189e24b3a977c36b018a48ba976c1e306964bae0ab8186a5d311548d252e78f2e147496f842510fa21fc47088d5111e21d429581ab09254b963cb84f117424b8e0f292e19136061c3f0c83b0fc14b3e0f892cea5bf057c385842509954b7638983408a5f1464297439b80860e6a96dc58f0b8d4b6630c86170ab14b5e44988c79192231a5d0c51903ca13c42954ab3a5ae2e8455b830515652e86188830b17414b5e1898309061e2b7295cd2b9124a0c444c052b986260c3c49751e18b1e170a8c4d047236a114c8f04bab8eda1dd43a544438cd2110a573cbab15cd45f61c9838d09092d7695c8b6906922d72815d02b2312114c8be52d5a232407c229912c8887042c22152d396020d2457952d1931e28041868940a59f14643cf852b259b49d49074c338a92006c117434386ce0d0a5d5cc33061a0c0c5d54c33977e0c1c6194ae795ce2b141808b00a597040422252c98026006c03d52c7a5764afa962d08f08964202961c52309694b06161802704d205b41a252bf80b608ba95ec5210a4610fa95dc5970b261e22159c20105654ae61a7835518b94ade1458fbea56b0e4c0808442a5671c4c1a152698f4649a21bec7a506f94ac61c98442a55f260c498830d13e14ab60208080a5570bec09c8080a5530e3c2c683ae90db080c2c7822a900b21b440252a783e6144c951434586ce0d12952c3670e260d12951c16503454a862f4809904e90aa61b582a8a53f0d940fa8378a53b3f3c7ec82811fcd4a6e15292998c4a18842ac51c5a38a46b41dc9194a38b0eec1db91c4a52f00dc94ac565072d210e44688428f9f22343e75293862619da948c38502fa491c93388450fa320b43e84fb99f5e3ee42288fa8a4271664909528f8f4a1d42946c60d06c602dc14d48ad91a62354456528b8f4a0dfa1b9c79106ba07c41ab8372a51318342f98634a50f1e4c1b8452d8a321e6c29651b983ee0dfa843d27b0f421e22375c6d90dd61e22406c8cf10194216842856b0ace46e2842d0850ac6421a942c10b088d0b961b082e4a4e70d7493942c1804e485c16082f8a507148c90c802702c2076a940c82f24ff238440241858a3214b40c2927d91221f6e46a87daa4f71c3c3868558845b080c11652138406484a1c0c365070149e60ac84cca4ef183431b5275906e225e44c8896a4e707c41ba527186c20844306829d036e0b9a937c045244e009a936c70b02be0cd2935c3670e3649a630b8788834f03140fb80ec834b06940e081a6a4cf1174079811aa4cb158410646fb81ce01fa37bc6fb0eda1bda931c7a30e9549860fe82450419497e43988e10fa549762a0853b075d496e394845b0cf14966059818f032a076a92bc3b522bd495641f88a591862292929c72b0cf11ede3db88bd0cf1494635b813d05f1214e42988cf1079493e00a800d00f9493642988cf0fd9492e00a800d2493039c03e52478ad200ec22e8396a48b115407a811aa4871adc09e84a8a48307940df852b0fc62384447523f8716193c07a8430a47b046c91dc7f10f9b22a43e652398da21b743c45237825e1a840a792358d9a48ce3ec8899119548c60e281c305521df417d522f8c3a0aa2916c361025a1a8c17386cd102623844624085812202ca041c0850016020a915c5c124531b5c3748788a44f03f407d81daa44b203446788b8a0af0dac15347fb8a4a189c20b47558502415a3a9c7530ed61d523dfc7bf0ff5488e3b4863711be21b647088aa908f233c42947b18f62211a42dc7b710d9212632085c48f671ecc42442a386d60a8a3ddc7bb10b5488623b921e8fef233c3fb521f871a0e6a90ec0e1243722543e2c8b30f89486609b813b004d485e09c8135004d0dfe1b2837ea42b02dc06f521380ce08ba908c1f506fd06ee0dd81b30e0a0cdc39b882111c22342907c35d06e5483603b8079004d482e7e78289217d48267df906f240f0a0c8295205a2be112c8b452038386072c0d152018ee21dbc1c78391082d47fe0e281cd034547f622b844b22d53eb61da83bb1f5947ee3b9876b02ca0d0a8fcc7730ee247de02f806303b547d63b8876b02e2136a8f9c28b05023f3a8f8c281050e414a8f7c1f106e1) (ReplayFast.packedGroup 6 0x4dda9f6c1e502264fb45d0540f88fa487aa06c103004d4e16139826f0bd24e12a05c87f1121502690781890fbe20daa03c0b901b95016439888f0a5d500e3d591b8a80305840b1920ca7ff05c40ed528381564a0a9e0c15727814ff64028634a7f705840b18026a7830d4c9e053f9825a053a945c1f725154fde0b381a28f9316bc03986330f9203823f3c7c50fcd4fd64558634a7e716bc0399336a7e34e8c06f52a582ca4a929f7c52f27db4c4c0a853d78c1a02dc447889524fe1f14458928d27ae03729f5c76d0eea1d429f4c7130ea14f9e3018750a7cb098485a53e38d621e229f0c6150819198e3318788a7bf07d49eec7ab06fd4f6e30a829aa7b307d495153d7850618d29eac83727a7225c29753d180ba01f29e7c5e704ed4b0605b860d25814f360ab834b03114f2e1ac8793241d4f2605b80dca78f1e4498e53c58eee0d129e1c15727831c1419b53bf8bbe09c29dec579243d4eee3c993b9a41e1cdc9dbc8a9106121464288894a76b098419b53b391424ec643b8494a75f01c406f53ad82ce4dda9d5d3510c694ea60f78071274f14bc989814ea65b1e6c996931aa70f1e749c353a585460aa43108274a7471f543e153a180e203849cfd21b0a5d4e7693f87c0a7370dc49ccd34f029d4e5e90b82faa72b02fc207539389e64d929c8c71d09bd4d960f280a126364d9444a81b30f8a03729c7c39f0d4e4e360998494a6bf182c9af538ba41e4db406e53898c1a4e1e9b993530c694e160b884dc91bb1cdc3f0c7e111b94cd699a80dca707016c116538184e60d1a9bfd36d241d4df60b384dca6f7182c206537982b213b4266c70309994dde1e884dca6cb07949b2534b8e0a2b9c3068261115649fc410934b053506ee38287370376234493f829aa6eb0f4431cc1710e3a1372319c6390eb618ca9b9c1e326dd4dc64488895115222c439b87610c694dbe3ce920ea6db1f1c41b536b818a415a148d20f0522200c41a53698f3e483a9b3c6050d2a1d2a9b2d31b26c749f40c45361818a4cf29afc0b908194d762b885c6a6b722c431b535982ae06229abc71109b94d56305839f081d4d4e41c88b6a6a34cfc297534f8fb220da9a6c39f07794d2e0d98336a6934b7c03f534782b24d16381842509954d0e3058636a6834c7499fc89711694cf630e9056a677189c82b53398c2a0a7299bc0df0f9218da99ac7c50fb94cce42d8840a6631c0c26548ad915a1cda997d31d265b1cdc995c8a911214ca690d80dea64f08fc836532590861fa2991c89f111d4c863de888ea63f01bc05080e0a5cf07d41c052df80ae01640ed47b98f721fa2968c56f0b85487690e931aa58f06fc3b452c181ba18d43e4c7c9116d14e64518538a5731c0c45e52b78172037a955d0610ad241c294dc791252b13cc98e529188a2403a944c12f24814a1e4588634a4f3187415252699056226a933c25f066d499610392c085430dac1505259808a4962160c3690581490628c9240854f080c153525b8d424b9a918c369255548b61b5929aa3df080c963418583ca0612295c7970a552b9e3c792889567158c92d48e5861648b2471c51b25bd2386387926891bf4ae496848d5850e4ada469cab315cd233e1ae928691930e1494a48c380764a4245ec51b24f122ce0e39230913307f4932488d8076499a37dc03f0df50dd61ae837485370d8c14d43cf87120f3a441c1ed24290b9e1b082e6843707fc10d421983fe086214ec36305390f2e1c483ca85c70d8417142e186c20b8214cc363053108360fe820c856b080415a483b86ba47ba1b8c35d06e10dbe1ae836e872f0e141cb442f871610ba1d1c387074510ae1c5842a88670e2c219442d871610b2266c51b0999103628f840c8993146c26447e590761f9241cc83b107120ae41d882a903b20ec40e47c990761f220dfc899037d1f7e44c87de90cb2264432482d9132220a3e3c8990f8d1f6644c87d8801320b400447f5905a1fd2408c82d10211ee644687b890df223443748b1916622c2431c8b310c521464598850901722cc40548039166200a43bc8c910ed213e464884e91532354469487f91aa21fa411c8d51045200646a8800913f238444f47bd91c21ef243ec8e110f921ce470887290bf238442f482191c22082409c8e11025228e45488bc911722a4445481f9152207a444c8c31111215e4618856913b233c44e47af919e1eba433c8cf10cd1da647287689143238c3b4489f91be1da229cc89f0a71227644e85388fd7228c29c47e9914214e20dfc7e9037d1f9e3f381be8fcb1fac0df47e38fca06fa3dec7e3037d00263de80088f731ee400447b58f6a00223d7c7af00110cd61af8334866f0d7c19b44cb8a36132a249c51d0925124628e8490892b147424a440b8a3e102a204c51f0811103e28f840e87930e241e443cd87120f321e3c389078d10c61c58430a63b146429545278a32149a294c5190a514bf60f892fca5bb0d9c96e439b871a0e6a1bec36506f94afe10192bea5670d9c95952a7815e4a9a965c39325954c6e0f7852ca4e71e7c93952858cd24a12923c385248d497602e925ca4db0d7c936522f86d648ba910c57324410a961b582a485570dac15544178a4a105a137c20504dd09ce102827284e3081413844d78a42135a1efc39107bd0bde1b482f685f70da417d42fd86d20bf221fc393087d)) (q (ReplayFast.packedGroup 6 0x4fd40fb8c71280623749458b2706b613cc592879703ca0c5c06294510122522ca3a809d26c551eea4281e527ea0c5c0fb8c7111ba500c06294510122522ca3a809d251651ec5928b270f2e525e2799496a8f752140fb945128ea31c446e9403251617241fb8175227616b4a3d9108a93309d429e85df23c216bc89d5485a7ea0c5c0fb8c7111ba500c0629451291651d4945837f290a02bc5585485812203140fb8365015e2ab42f980ad232250d4551817115521394a4c5435865a0d44a1a8274a907090483653f583ee0de2638c325169b1ea41c048dda8064fd45a6948503d607dc06294510122522ca3a809d18e2520ca4d82750a8a14f42ef91e1293e0d6ca4e88dca93f2ce4a4ed0f920de44ec18b8245257e3e32a4dd48318e22d34a4281f7018a5144048948b28ea0d941bf8379062e526427984e5170e02b40b89190a9330fdc1fa9136a92f0d6c056936383ee0dfc06283652322054c9b14cd78fb6224498e4c71a8a202bca018b4d290a1e440f581f7018a5144048948b28ea097c04e836518e20dfc1bc83170be62e3ca4b80ad232205c4a368cd698e331c42f9949786b62e3a9fac1f705fe0de2638c5f3171e31c427993c302ae4fd246ec791176a2ce45f384f30be623725a6c1f7169a0de2a4acf7d21ee091482e549183d652528c7c893112a231c45894910d992d36a2880ad03ee4f741bf9475018a5144048948b062e0bfca4186bb290a1e440f5820f013a0d948c8815307ea14bc2e488931122225440b88c70fb622c48dc8b4d0b561b3c366918f29231d943174b4d969a13cc1ad8188a31f1cac394918ea90702bca28519198661dc43b591f903b608bc8c89482a90b5244a4254958a5e524e8dc881d903a226aa48d28b03ee1e2c3cd879707020c94a018ce2a90b07dc062948b041e5214a47c31706f1523690b802705720be2a45c2a929131dbc1bf5485a8ea07dc1bf87a927ba514494580e70b9252245f58ce30b5e5212a44c1eb0a5e224c40b91b9175a16c4a42c0751f1549be048820524dd51de13a854f040a009ca409484a8eb07dca06546d83ca05642739363a6c64c72a28c1f711ca50361918378a2ff337c591917f189d4ffe1859476a3730c2c09686a305cd23960fb88e506f12af67f2828920d9239655e81a723721ea43d580c50ede0aa43c581f728ea4a2c4725191840a09a4a06834291cb0c5c95f85450a76172402d820f0102003402088e4969716ac5f048e584ea181ca36945127fe2d2c5f08c4b0b6223925a5c5ab11ca2d2c8c88c4ea8a333746708b8b0be60d6c88453ff95562c845918b1f0b5646461ad85f3232145fe2d588e4957b069c8dc87a90f5603143b782a900b61dc40fb947525160d9420d8abd29020de418b947f01024afc006853b0a8a151c13a860722fe111c09f93fea2ff495c25d845f086a51428bbd17f22ee0ed48c64abd8836069c8dc80c503ee4a2c55e5485a542081426f809702d609d42a78026a6e316ac5f54abd957a0de292bd06922660a247f05165a2de495c8b251f5827a12b255ed4750ede0aa402d8081290a0104007800d28fe1ea43d5820f00d60d9417f8317257e484c29d85450c0e2af2570c4e515612af63b8876d0f1609d455e83ff23ea0f7a55ec4e1157a12e425d8527095a1404238889302560b543ea8817055a0b846228aa115ca2ba457081e50be60d6c623c703265d31160f5814e957b129409f81db06720b543368abd03d64c7444987d5118e053c096812f188e31145d285af0d9d2af62938893118e4dc436794870b622af29b8cb25165251ec2f99370a90f1a843645477825a51daa42c041001a4a7ca368317257e520e2a28274a903042408281daa8ff010c040547d83464a8c0b18274a8f72abc1ad8b28a8f3003400a8080a8ef1e5c9d3c1eb274d51d682b82a30ede18941c08323062e4afaa39c1f706b64f7466e85f307ee4422a38cf8d076e4482a37c24d0b8d51b60b2819ca8d70d9c0b281daa8d3059c1eb84dca8cf01c49fc54659652139458d546389de4b3aa30c79b0be61c0c2728736a8bf07d4191837ca8bb09ec6df545ba0be3f6413d90b4a85704cca155457866e515c907536984c20d24385815f26d2516619b9457904620c2a2ac0911007177c13947ff8c1a0d24130828f0ffe200c93f8835053606b49b7545383e24da2a11c5130ea14fd6a1181888b97227c9fa45c98b9214ec2e5545187be0ffaa27d29b289b486c06e4227819a089c15447e78fce0372a25c1ef273e037aa24c03f0165511e21a84a8a88b146409793210a5d50b6313942ca88701c40a754418e061cdaa1fc04100f904d609a82f490c7218c44a543d89de07ac995543b827a12aaa1cc8a9100d4cae98e932b0e69303605c80b7181950de2238486a86b177c88441bb84c206eaa19c25f26754cbe3c8932ea8634c04154542f87260e4426c542d81a20aa2996c261251a4cb419b542b8d4e0b92a14c3d9276305bc26e4861a7622182a13c31d07021db43b7941ea84b1f840c454238fbe20a2996c823100d23760ab870511ba0622943c5f30f224c6c99688950ec24a1aa10c0450165507610e82a505461df4a0e541f843a0aa4a0ec1d305f5506e2cc806707614cee068933aa83301ac107859d04b5505e02092df004d5056995931ca8270d54a0454118faa20cc1ba53778e22) (ReplayFast.packedGroup 6 0x93412787f310860fe467880391a01348632e92b09a2715c423a921e9a0334ec2b88d011a26487c23a8d269a0333c41cb84532a260b321fccdfd29e2542c6fe81c703aa1fcc1fc836906d635f42c78231001638ec3e78573243e34842248f2d1b4611a40a38d011e193486224847508c236cc78e81471a0303d408c43f986d20dac436858f0462002c1268e9f0ae23a2c742921f08ea3a4a0eac1c706d237f41b5886d04660fe46be820d038e0fe43f9884303aa37f4a789247076e365a0eac7f1114638ec6fe836906d6163c118800b0ae6487c22483ed0ae619b41b48dfd06d621b412681c70b1e08c400581d505a65364241921e83ab15cc1b48dfd06d607542c78231002e002ca7883670f02487c23084ad09721aec33b8649058639ca1fcc1c71bfa0da41b5858f0462002c4368233049e33c401c820d0fda1fcc3f888670f9e210c45192471a2615cc753921f089211842378d211a5a193c07a92450cf213b421841c786d237f41b5886d049e34040e383f90ad60da46fe836b10da08cc017820d07f200bc73081c70ad619b46fe836906d621b412694f10fe6210c71d839708a23b7a753c3691bfa0dac436824f1a4d39861b48dfd06d6163c118800b244237e61f78de387e2495a1fccdfd06d20dac2c78231001621b412794f11baa543c6e792211bc5071e6fe836906d6163c118800b1d4e15cc0e3940f1bf1071e1b48dfd06d6163c118800b1d4e005ca7583f11cc211f409481c7039e068c1fc920b04f64a72753ce3b1bfa0da41b5886d049e3b8c6878ee31bfa53c41db8ea69dc70da46fe836b10da093ca788ee31dea34ea771d5111dc60a1c1b48dfd06d621b412794f11a6a0edc7774ee39dc60da46fe836b10da093c6804ee38ae237f42c794f1076e5424771551186d254446fe4ef5876e3bd2a8ac6e30b81544e1b3836929b20b0c32f8f1caa230dac436824f29e23754a87c3b719ed543625c864f0d7619da76fc2cf29b20edc76f550b876e3902a84c6e32a0f19042e04e8b86d20dac436824d049e3424a7883b71d1553ae1b3836906d609c4a75826eaa0b03fc161550381ce50faa80c12f290e53fe919814aa9fb228c33b54fb88f21be2a7cc77b06ce1e141b4836b29f215142f58231002a09baa7cc36706d609f41388e20a9ef21143fa8898a9eb00bc44c4e7591722aca739c6510c9e39d42308e729afb00bc0168d7ca9e7147c05f81be94b329641828a5aa99303cca6454f186d20daca77c59900ce08c2a76c039028e5322a75c545002a08c2a74c4ad0961539e24b94e580ba0ec2a71c08d0bae0f32a70c843072d537e02e9248a9bb2fb41858acca9b7197434e54d986ce0da4a6bc10b0cd20b0aa6ad4d5186901260249220a9ab0c2c58154d399360c2c61854d186ce0daca65530786ce0dac9df52938ca203cc98382b3101e20343e788b925260462983c307061204649838676a97f0124a5f54cfa97a0832a66c573243d532e048826ea993046491d8898a98f00e408c923b0419531624b92b4a987195c07c842ea98315e423a839aa97f15e4a0754bd8cee52ee45187f0a973012490f54b78af20e6aa5ac6510ced52ce9888494a96315cc1cd54af8cba4b2aa56c36906d652ae02d8228a953183431a54a786be1c1444f54a5902620baa51c79d271707b49c554a1840a080c152549f8f4e16fc32346638cce198aa4ec7050e6d526635086c6a7c302fc9f054978eda1df43235489815e07cc0d1548582e21c7426d532b8f224caaa3dc0c10186009a9b6d36d06e951de0ab8705066951ce3c884e5263951463cf9362a86b07bca03536383de14ba8fcc6a702660b9a8c8c1f7169b0ca45a6517f85524e943b7921091bb0d6c13093c2851f07dc062828f2912415a412c4f30311205609786a109250a3e0fb80c525165144a3a8c712806237414780ad015e2054a45820f06f20c5c2f9917e902b0244a45829f041e31c404e836519ba337c5c4835b163e077c40a837f06f20c5c62591912372054c0b8881b19a21f7ca4c481583be0d6c12f827518d6179c9e18157104a20a440b87df2372062462584ed044e33442909476851f4a2ca2881f718e2500c46e91f9018a0244a45820f28ea097c04e836519ba337c58f93f5062e312c8dc881510024d8c1bf828f06b652145c4536384be02746358351051d47e6a4b93f5062e23740fb80c528a20244a45947518e20d948fc837f28e650d45c5948518d947e60fb80c528a20244a45947526c6525c9fa831711ba083c04e836506fe51ec5d391b9103620543ef882323f252740569190a93b054c0b28171166a2f640ef835b293313b40c451f984be09d45d885450e0a0d44117833702a647e2a3dd45103ee31c4a3a94030b920fdca3d549783ee0de418b88dd03ee31c4a0180c52916083c945917ea8f716b489d517f99c21e548bf536391ba4a2c59181f7291e4d8c0fb8c7128060314a288091291651d4a3d949911ba07dc06294510122522ca3a836506fe2aaca42c0ab02ca4642a3dd36311ba07dc638940328ea172459085ad06b6441a9b1c8dd28ea2b0246ec1f718e20314a288091291651d404e928b11ba4fd418b948503ca4d8c5638791292d4d8e0fb947518e22374a01928b28f64d8c2e485f3165216b4883828720d9447e88f83b72229526e156866d05a94d8ea2880ad290a))) (q (q (ReplayFast.packedGroup 6 0x54a47654b7daa0e148c2598f0e911b2df4a83888d097e392a5b9c5df0c0d2236290809d0392074444681a316e52236a838181111a3732675d33f0c692df675582851bb92db62bc94b895f754a46d2496192c23622577c4bf1c752586236847d089200244b08dd31bd637846ee855f006e0e5c25f883d10ce38ec1648dc492c311b423e84490012223601a8561050a3a947598ead1d5612fc1cb883d10ce38ec1648e6880130024a958f27110b148c34984b887d31b1c46388a08177144c0d04009817600241f88ed28177002476980bb1e4e54c47768d750a4607240e885210a4a12cc237846108ee3ccc78b8dad033e05f41f48f050fc712fc5b6839f16f90fa675383e91c560a0c79d40bb81763c1400483e11da502ee6ba8d330056002476980bb1e7a2bbc0e481d10a420e2404487e31e663c9ca94846108ee3c5c6d6819f0c9e12fc07a817d12c210c403687b590b61ed23f1c00915f502ee224952a80133cf400484491d690026004803d1be1002679e8569072e210445180090c9e02ec33b4655a5ae1b3205dc5230d765492004c0bb1e7a15a41cb8841114620f4406884515de33ac29185170a423c5c1c992851cfa00246d695091e4d002632887d10ad20e1444680f30cf219dc0ef81590caa0ad415984ed09960d4c0968881110a205c41587e5237200249e140bb9e7a15a41cb8841114621143e8883d101a0e145778ceb0a46148474c8f1707264a1473e82010ca255347998f272a1236b444680f30cee077c0bb82b3017613cc33c40bb8a46145c29085251992329c0998815017621dc3f1550988ca5422aa6cf3d1082228c42287d10ad25534390954f08be3c9aaa7c5230a420e4c9428e7d2a1214546d681751119553679e85230a420e4c9428e7d2a8b194433c4e999e7a15a41cb883d10ce193c71d84311cfa03d46d695451e663a643b8877f05fe1bcc793847325853a666d682c51d31552e09781eb0f224c5498e55459e7a15a41cb883d10ce193c21880f51b5a38ec73e87710efe551479392c32a930b1437955459e7a108c27083952a8a11faaa3c313246d55162b483970c9e550e42088a32a83148ca9fc6770d7612e2a9ec853119100062e7886b10b6215c42083cd00022322a9dc0510f5d3ad622e84511d6a36b265ec729197954e622092bd2a6f003c29f921eaa6b11a4a8355338dce4b0aa98c5230a4a53aa3dbc7b7108154be23595089d4f148429280990bd20f7a577caef1e4e54ac224847308de117c2388dad1da63c5c79e80f5091f00ec7539246891b123c246840508064b1aa96c015016554ae79395298a4612ca75ad5091e2d2bee1f68ed2817702ec05e87ae95df3ad4799852115f62aa457781c903a20b2c0d053b7a76e1cca75ad5291b5a3cf4799852115f62aa409295091d6a3c5c396844d162554a6799852115f62aa40e481d1021e0682a93c5230a4253caa32c5230a4214941d583ad0a8a00541ef4afb8ef21dc457d874e963b08942ac4aef8ee21dfc57786f30a465492577cf330a422bbc57d8aa99552519458b84f31639519627384ed16452bee291869915f52bbe74c8f330ef2075c3b88523039207443bf8eb50702068409282c905f20d0c5778afb8d1a12d47934aef8a42519457d8aef069a2c72a32c52128ca2c8c57e8ae309d20c1458686931641519627284e316062ba458983050d265192a92c4b91e4d548e37984b89d4f3a9c42253db817e4f6aa90d4f3090d547e3018420aa3b544c98e551b8c06191aa8cd35b06e9545e3cd931b2a274cfc31b535ba6b620d2a88c05b0101543e0808446aa17148c29080ef01ea03cc6b58d570cd2111aa84c5230a4253e2a83c65d257953e60808440a9e70e4c94254f19ac60ecc6a454eb80ba0eb2a70c7910e75537e38e817106894ee63c987032771195632a870505695366101825495c3146427786730a564b5c3644aa995522b84555540f88d20e6aa04c0eb08414cce1968274a4a7015410c52498a6e10c2910c62b0b89203e437880e9e5b1c4426b4f1d89763bd43d387889e1b059c26f4ef589761ab42594eef8112173c1e54ee385d208ba76fc8711d4f1f4408c4e9f8d6e47d2745d333072d3a163f988431ce700f42b683969cc331a436447b983fe084c10a87b89c83078ca044e3b81f2195c2184dfda9e61da218ac2db062937ce364837518d320e446647eb98d231bc2738b5e8f9b00fca6f408b856a20443f5405382361f344208396801307fc0458053001137b608081289bab153434e47bf8f7e21126d1c03d1b45373e03e82529b7715bca834db388aa193c9294ac9860a0c445644da387f208326cbc6c50ced35f607380829a97192433b4d2d88a60e5a1fcd4e10fe5075604484bf0799071e0e3839507f237f46a58d2d03a9352e6fe94eb07f209ec71041c79c76071c6fe94f11a870ed472041d59bfa53ac1fc8d4b04fa0752696c3fb07d653e40ea4d01807e4922678c4630df1071e0e38e5887f3340467883f89a0334046a18df31a5a0a0c6dd4d2da9d637f2693c05b287d340667883ef1b9d33c60e38dfd29e237b41da8dd4838f071c6df43f987e2373a0e3c1c70ada159c0eacdfd29d638ec72d8e2107f609ec6a841c786d237f41b5886d049e071c1fc823303aa08321fcc0391afa33c20eac1d5038e37f41b4836b0b1e08c400b800b10da) (ReplayFast.packedGroup 6 0x20567858ea71c5d1f8e32882b28f771e5c0f594051029050602681c903a216740a087bb2a6a28ec6b78f0f0056043c1f6819f0b3a00ac791817d0a46148429283e10fc63bfa51dc3f10f7705046b3804c8d83219c21745a38a46148432e84468b4300e491e820c88df0fdc76b4141828238fc23a9528812701342d0859d012600ac1f88d488127013404985a083ab12fc92481d48127168c70780931c2604c4360847508de387c70a855d0c9e0fc46a483e107de382c70e87b58b9e0012360d5291c25168e709804d147616861da8e068a630ed41dc8d168127024c71f8141876a0132049c141089214fc95e857907da024a0a0c4490736013422483b92a5234aa049c0931e6e1154789409388b6113c78f404d809a148c2928b6c809b1ed40268eed012632ec32785a319fe00bc12285610a4611246ba820d0fe2228ca9f4093809a3bb42d18cff048a1584098859d028200ac67487bb1d5635d41c58cff005e07f429185210a4a11e4734825d179a2f0c5e5820d084e1fb444e85cd0786024c72441418f7616840268eed0b4633fc01782450ac253b465e8531299208340a087ed101a219c3604cbd8b4633fc12285a129da0b1c701404d809a32eca8384631ae90136291852107264a142988cbd19ca112422e8441257a54dc0264ce58b4633fc12294f50fe2228c6ba86510ac2550265ec59d19d254246ba404d8a46149402647bb88921ed6a948d748d83195c159842f23f21a9ca5945a181ea03cc2d08eed0cd214c22d1d5311c891686291852101de03d42238eec8b07115433b4581901a080444e82b50b9a4cca298c5230a4a3802098c5830b0a15f42ce8ed31aea16840988eb51c1214d467f85310f6a33a229ac0431a6514c62c185850b4632ec6ba85a1026233942c0857f0a6214d429185170a4200b465e92610fda1fcc3f888670f9e228c36087bb1dd91b0607a8455085e046421886770cf204bc36087032765168e2d081310b0616146ba8ed308ea54ca2d0c5830b0a168c2d0844908ba114c65d95071dd916862c185851aea3b4c2d08cbb0dce160c2c289611ae916862d1803b0b4232f2672c5230a4a339c1d98ce48b47160c2c28d751da616746748cbd2a1239a401e8eed197611442d0c5310a6a16842d194ce9e1352ec1064f0580720462769c5830b0a3b4c6ba4e019cde0ecc7004eed8a46149470783b31dc13b4e3b885230efe1674a91852309723aee34984b299ff148c2928d1b076633fa75ac5230a4a0eaa701c5230a4a3a3c1d98e029d670914a7a4eab8a461494a784e9984964afa65ec5230a4a32f273ec09104e539a637384792585350602d947e99d300240158d4119d20fc46ca40938a42149404983de9acf0ed47654d4f9a9e3a9c6b34e3b83de4872716cf3f1e6e1cbc75d4e2b9e1212fc78d4cd999b22e426f8c0f90cae022a6f5c2831b7933a667483b51b3500ae01580091bd651947224deb87c20ed471f4cd999b2139c66f4dcd851209ec716402b8056370c1f98dad8512397a6d4c0f9056936262ef8274997b16142c18b6d9b720ecc6ec488d83e21e7c1ba927525f910a63d78429113900ae004888d005636a46cf8b6d1b2a32f46cd8ce9aa620eec67a4cbd876a36525b6cdb5001236942ae8a3b1b42193c2268cbd1b36160c5b64cbd8a4614941d5857d16db00141f785cf1b6128ee29185210f771184a9c4035801e487a015c88d1caa00ac3dd8b6d0f6a54bc00487710efe1bc428b852119d23cbc78784bf1476362401a4b6d9caa223401587bb2a5e00245b68cbd1e5e1574787864f089200242d080051b13173c1f78f2a997b3cbc3bc87710a423c3c22684bf07de1d2c65e8f2a99833cbc3628e9496db1aec291847709611eee77f87b588ee54a2015ce55111a00245b6950900560e142af80370f6a1eec77d8f0b0896193c1cb883d198222740fe8ddc9983148c29285850b06382c1d98edc8f7700242af8cc107761eea660c0370896075442983968f770024a848d252a620ed477047b59caa22345b6802b006e00242af95090f6a3c7c22b83971082228ca848f1f0a6e55023dac88d0f763c2c72a8b6d0056002429b80370abe112c3da47bb9caa22345b6802b006e00242af844b072e20f443387710a461dfc57787bb1d02552425c47bb8a6e223472a8b6d0056112c01b80090abe1ed6aa183968e4702e4a25402b80563b0a002c4bf0712075442c87bb10b61fa400284308263148c29285850b06013670383b31d7d00d622684bf0c9e15741c481d510b21eec451885b0fd219d421584310afe16042c187230e4e04c49d9402b9db25424763844d001202243b8877f12c21bcc0158ebf0772345c6a58e0703fe01541628e6d0f6a00d46e9402baa123b1c04485230a4a0ecc1d68e07009a01740ff8d1700561ed41628e6c8f6b0e2457780f90f692db6765877f111a1dc43788e550012157c01b8cc1072e21143fa8f2f16da1b1474a8d891bce08e444c4d89801235d47098d4b077234aa6bac5230a4a384c1d98ee69a970104699c24b2a21330622b8f2e9977148c2928e1f07663bda5b6cb6d1e5d2df629185212a1d2db601b855f0a42115c1cb884111462db423f8cbb1982139433d4b6d88ae157c29185210202352c2234afb80ba4ab24b0c52309712236004896115f62db444695291e4522364468b7d0896)) (q (ReplayFast.packedGroup 6 0x420ab0dc54f0c51508e3bb876f28451a0e341874a887310e41e884d695c307ac57056198bb2181ab09c6992c25585e0b282b706855856101820705ed584e3bb876f0a1a1d3aac7c1df263a224c44887d50fb6563c0a556118eee1dbc3a6560f8fb2232c2d586ccac1b16242e0431d863a5542701c6231c05582e15f8342ac131e3433986c8ac0f13c4089852926274c4c0a4560582ca4aca439c8732b75521e3369486ac0716ac8455601843a0c84acc55ff8632096aafec045025157ee25484a502760ebaafcc393071e1292afbc2bb056e4a6401093a4a84f081c1c986690ab122ce18e9427043a22caa0cd49127fe5064a9c531585760be2845c3052a71420e0f58113262a2e82462d08b076e420a439c6a110e6231436655f5886e12eaaf9c205040653d2367d21909551b2e36787590d9557c61a687050ce61cd2af7c50709b9557e35187972abd4b860f284f125c157b604a82729e4f04b479355eb83d604b4aeb4861817e04cc43055e98e6a1f863f08186abcf0d5c18888cea82b5054a4e55e586ae0c44aa94861873e1a9c43055e384e6025407655e18f224e9a32ac6a30ca9577e0898150a6fb059c28484dc8a17142c9be55dd911e208446e54ffa9fe1b22aedc2ff04b957663cb852ea5c34b8429455d7a62a14a2aeac13d05f953860ef878d09e65054a7055d386460deaae8c13309255576aae93a4ab9f01bc9ff55cd80d6095a971d2e32639572e10e8254ab931e5c5f355c785860b4aa84c5ab2a112186430840e98a30c441818c50ab8b13cc1ac9554ab8707aca7855c1843a0c6412a55bf821e0b5aadec12d274d56ee0978494ab730adc95955b783960bf2adac12d05c94d660f2834f26b156ce3cb9490892b0e7c3508494ab631e6c29755af825a052aad6c79b0a4d47162d594f09f4f47147d3507f87760ee483f55ab86465542ad4c03d072d569e64b9509185d56960f5860929e1568e351830b0d9953c63cd94f10a5d56863cf93a6aaff1a6cabf559f8f364e9aacec4bb086a12e2acdc48b09710e8e2c383a282d305c40b48444a467053c91986c8ab3304f417d5597807a08328e3c01700f946be8d783b5238d56563cb959383de14bcac8d21b01b1494e2c39252aad7078c1ac88cea84b21fc418524d8dde55aa7dbc159284a51020d5cfb7235e0edc8e3418d8dde17220c5c40d249a0f320a8c18b035206320a6c15103560532ac7c1b1030d563638284f3265d562e1d780cd0545519eaba806728cd562628783feab0f05a4906539b8f324e6aac2c31315fd560e5618bbd06062ea29cdc1e92735560619384baaaff0e642bd557d80b212b2abdc7970ca955e6283874aaaef05c41a3557580ce08b291ac6a3246a4eb2aaec0c92ab952963cc81e9294955ce0f48fad86e231a43664fa79f6a3eb47d3557180ca127c1d8556fa8f209caab6c6a3025a4b1aab5c6e70af555a602d805905f9559e3cb956583d614baa96c00b2a59558e2098067075d21361cf934d092a21cc42654a5a37252941b8485190a214baaa9c1e92aa555860f88654aabf079432a555d81220a8aaadd3150a5d55660f89552aaaf074c0765555a5fa49d441d55538f3e4f5441d555183ee0e02aa7c70b2645553600e80b2aa9314343a546558caa14baaa1c4710975550637384baaa7f225c29355398d461b32a9bc2c503394c969929246aa670174954552ba5ae14baa92c0c52a1f07cc05780ecaa131e54351862f0d9a541e46388aea9eb031415154f1912a53b6458862ea99f2ef45f383111585532614f8628a80b1a8c4099404a96707040e680eca95f07cc0ce5483825e4e9aa3bc05d075d51a65f483571779519e3138eeca88b106c314543d88263bb2a1dcbc106b62cbaa09c1f301d9503e07987e2a80b231436453ef802a09ca6f8c38b1be14f360f593eea79707aca2253a183ce4e8298fc1e1263d0b062a982c09b2f15746cb4ce589c63392696c03b1a592b863c68ae0988f139462353c38072532255ecabd227520960f28824a7671e44a1e53ad83ce519a9c4c79d27114d2e1a8934aa3df52b48f74f138b123c4a49bc1e5126d38060f78e0099cf139c6735393807208329bbc037072d4d9e2869366a68f07b49e4533586b64e4a999c4eb268d14ae28c852a9e7b093c79e53118f560e02111c1390445383e35b8e0ea5870d549b952bd8af2503a94dc35328ed4a5e23294c4a50b1424a34527183c64f2a930c1e5253549262839376a47b14249d64385870a4a5a90ec3090d4649c241dc79f1075386623694ae8127024c70c51f58d6e50ea79ec5710dc64b6a79dc5890b161e2218ac23506290b9635182e49e6f4c74431840e9e67010c03e4f2780ea0c1c6224f238efa1ddc33592d89e3f15242a085c09e2f01941d64f138bb215bc2ac4f0b84a2020a776c591075d3b4e03081da8447088c17d4eb5848e520a755c1f30186076a734c5850431392616281a09c5f07a40a54e1589264c44a154e1384060e3c2cc927a9c1f47d409e8463095524de273931c926b24d449b85589c1722244354e038c3e1562700c0b7289a4c6a6bac1e50f3e504a6b3c5f30f1e18d26a4c09104e934ce3b787770e9533fe3d086f099cf05645e64ce591c6502c2944cbd83ca061a65dc1ef28e52f360f2818897970c141818b2096db078c05080b9266a4f3251dc797290d) (q (ReplayFast.packedGroup 6 0x4432b69c6970d0a4b625d8cbbb166a0d2c5d856cf97c24b3c5de56c78d1a33fa0b0d6cf02c25b1c92b56d19f0e44441db911aad9f0584b66c3f52cad5b2e14f9652ad931dbc3be96a2ad8f0584aa4d5490eee1dbc25d96c58d1a1d32b60d4712d865b047a282831ee15b0e8308fdb04f642dab60c3b71fba0a0c85c56bf858e1d32b27d549097519a6334964ead7b159c10656bb8aca42125a7cb4f16c955263bb876f0d325522580c5bf16015ae687690ef076e3df2a38d471222d59ce1a589e2acb759ccb2d56b78d2e15eab5ad06d217a09f489d56b3a16e09f483056b1a0c609f485c5699892e12cab39d1f1217e09e4837566784fe47cc85f507dad3241f2b2dd0b5221209f482f56578eee1dbc3a8561b8f36544a868c79d26b64dca431c86327c12d3e1a78c5895430c2cb14482795422d3a405c82710164f6a83ed6672cad3fc67f890d104f641f2634c79918d20dd25adc35506922d6a550c311154147b613093da989b56c42d59512979716ac31b4ae38efa1644afd965c8c4b2f2c626831115c505863bb876f0c060584312862707e60fbc8f694772cb61ddc3b7961b0e9e1a64b1bc4bb2d5d57ceb1b9672a07f40fc2289030a3db05841fb83ef07e657cc301876f0eee555c8f6961b2cb71a343a7487b853e094a415c82b10f55966b2c8aff2cb62d9ab38c15909ce32f2b2ccb67190a324464a815925c147b631386050efa2c0412b965923da4a641c984ad09723e9a8f6c7770ede58e256ec4e7259d058656e8603015e144ca44841b02c60584a5991ed2ce24832b57d13122362b961da911095bb180c3b795ab0bb217b43c287770f06106c1f9962b23da59c43148f1325762c0412a831915ca2b72b3ac79d06e958deb3a83112c6d5a763ce8634ad3711cc16b568586aa0dba948d2912029569e99f8632a757312c1818b1ea7134f5493940ff81fe04a2841c26105312c063b7877d064e5a9256ec60916020bfc18c938915ba599c3cb93ab21053ff61db8ffca1071e5c3bb876f18a259ac841557385ce5a1414c4b019602326c64b81eb27a71e6c9d553898c12569a841cc3116ce420c6424add95fe542456e4ae5ad322b94b4c877d2d364e2441b879f27a52b9630487992d3a2b9441b93d32ae55ab60f896ab8f3e14bc93a9452ad3b1e641ba920f06220d54b4e55738c124e243cc8375106620dc41a87d510ca22c431a8c4b17122c7c60f8cab0d4604b41aa93952ae60ee40a756a986aa0d245ac56a78ede1df4b52c68d0de55a8e34686f4ad434d4c9b7538997160d546108cdd27122e2a6f9c7990d761a8c5e58df2963b0c64b0a813d2b324c5458e4ae586220c1457255f5a5ba57d4959569bad325a6c17f96a12ca22d74a29936f19b95a865a78c4d06aa514ab4dc36f06ea1e74b4d569dad3a2aaab4fc47309755a768e28aac95cb2b8c8e28ae4ad370d545c75699acce07a40f18aaaad2f5a5c1a6835916b15a5e637834b17191f8638281570fc15a56381815909da132a3f0c7e10e6d2d3e5a78303155d49a69309269278131365e58c4c98530c0c6145673ace62502b49c5030e955a4633984ef26555a3e25689f498d331a4365568d80fa095ab45c1592795086e02a821aaa731674a9c5689824a069294ac78d25294b1e28e86a1258d5a1e34282d4ad0b202c40c5683859a0b3c3438128ad0307c4297567f91521cc2ac8d5912639593e08584449f5b0adcb27834295031a8c1828fac874701541d14a63807e01f252cca6314b20c441858a7e94c72a145318303150159f60f7957aaac31e64ab0567b874e01a2b3cc63b2c3559de080847e9b5319446d446838eee1dbc3414aa1954a0c145504adb95d60c1456d5675ac6e0c14495567394020c0c4e4541589e65052a9bc1652a6e0d0aac3c68505760b3a428c16d2b0d0ef642883bcace3152c2a88628acdf1e641b8566d96ca31641a98c98acd71a643a742e1825a0b82b34c7970f3232527d6c7991f59030e0618068a9a72b941828afe98a33144a6955738f3255cab33c1f12ccd529664a94a51895599e0f281eb15495996111948c9f6746ac7d983b72385598ea798482acc315c4b06565f8ae65832b2ec5910755555e0e19556acb7044c642565980ce3bb2a0cc77d095a50641c98e028583088c16046cfabf21b3ab2bcafd03be2d92b0dc56f2c19569e64a85ab2b4d34ce3c287770f061dbc79d960d0a7a18a234ac6951a6547b62a4961aa36b46d48f683b52399595602380b280c301841d756538bc609cab28c2b72566593e0e582f8ac9b0074094564b8a02135aac7c11309ea1e44ac753b38e0a0d449d9554f8a32553c49b564989ce056492056478726521451f4cd789e6335c41252d786464b5aa83d5070d9559162f18270ac87005406693a4a8335064256564186160c44618563f87e60692b1ec355166d4b9608992e4ac770c2c96b56398d0a1d3ab1bc92f061626eab1ac903061623cab19c77d027a58cc74f838f2532080c10382fcac671884312877d0726509c94c820305f958c628684b2aac71644ab1562f873e14bc4319394ac5b080c129562b8a8e15343145629825a1a8ca7f5627873e1242b12c5130c0634cab11c2f905ee04e411655f582da09caa0cd5f509554b5e0f595d925ae1e5ca0c56218c061d32b0fc1c106fd587609584acabd313d4af45083825a) (ReplayFast.packedGroup 6 0x59d2b91c7a5064a5a92b90c79b26c50f761ee8416ae3f1e843a5571d8f2a4d8c4498895118e22c4363971b8eca18dab8cc31124e55c5e35684aa89fb116c923883f09f95c5630680b727e5533602394ccae27048c05881a4ae233e1c89883bb2221413e8278243047a412ab87c3ab2cba5c362ca8788853b02fc14e570b9e761702b84d6fb0b915c1e2c78252ae0b506c15486272cb9478e225845723c55c0ea5080272602016c154570184060aaaa83c5ab2a0e2f2ab7fc391071a0ffab7ec1ed241d0a763068635100a0a725e5c7951795045601c820d247604526eac5751baa181ab7dc2530b1e1702b7cc5470b815bde2c685c089ff20fc27f56f38c165bb29bfd37f01c15bc62a38060a03f407c889913908ba4062b71c459221d5b8638281a8adaf14ec2a28606ad9f444c1dd8f889cb32f4c2d58bd09a87350c72c56cda22644a42299018ad9307841ad80a11f6d5b1e192837aa8af1ddc3b58646989b1e546264823821e4bb2403c5b90b6649ea0d4c34904c21e7430681a9053606b40d994568353201c93f8823105e0cdc0d4936ead8b16d42dd927aad770504004411d8ada114c07a94c6822f04740018116ad4f16342e25697849a0632b36c1c5245d54763cd81e52a3959a62c49514ac3705f40c0900cac035a5cb3655b58f361e4464e5599993213b4647557d99a2337c2768b88aaeb2f942768b34aad316bc31955499fca09ec85e4db38ac636ca9b4c1f126d1496e271925aa993178ca6454678bda5aea9cac7952cd14e1e3d295d2a62b1acc98a52858d5e5802918c30b2b69447630a93948a171c4428550b18d6e56623fec5992ae910a638c928487170e2c214448d8a3e1232045c2010115186687b956921d9164e02e957c82c3058430c9479223a1ff491896c90b2641343be913321e63f8446982832ca242c485d52318b265522858c5e304e9429eb0d95b0a0ef43e482e82891fad413e853823520d9164e9c387fd02c21864826863d01ce03ac1f796132d4e17642f6877d28f243cc2c988d32ca248c417d82750082072c8279069217642c40cf827920ed164e2c994672d5d58ce34c8486ac2718ecb6b5569876a43ba858c74905ad413e8588243047a413a858d093046a42c2989c30d061e2c4296ac1eb2625482e007801701011ff620f87fca40f006c0404ff19f863fc23fec7fd0c320584903928b0d1a0b1c3be832b2ad2020401f9644a40f1ff430c86990d1a584c0b084b725161a343428697065604f4b1992d5241547ce2c485730b891ff63bb876f2c261d32124c2490ffa20ca7e8ca2d147210945114fc3a3e6481c7e1827d1fa1481e1449206ac9f004400c8080ac27106c9c381612dae18648c686052c260e6cb57518d80ba3bb2857d069217609e48815079a31a42bc11c9078ac8b41a47f08285220552eea5d867aa5ab016cb7050498396136a444c4f7107f222441f4fbd9f7a09fc8245291adc64a4496a4fcb9fca08e47e55209a412441a80fd645203e115c807564588b6116488c5209a0be08e484f511d81ce186255ed135223a0ed4889461982c21df4b668abd0c7e5914b6394032aae482430c82fb11a643ca30cc61928ce5b62b22cabd0c7e482431e96a72c9d482655e861d2d9a18f4b2290bfa41242fa905c31b0eee1dbc3be920b0e9933ae3cd8ceb2b595ade0f5892ea417482c19556398b2608aa9a0c79b268218d2867d0cf2ce957de15b92dca993164ca644abdac722af4b5b95f702c2172475a4abdac721ddc3b796c515795ade3bb876f2d892af60b085c92d9a57dcb1c8abd2de2235492b904d2c720584b5b84e12d9e16ac5df92cf17c55ade3bb876f0e961a6425d55f7abee1a343bb876f2c721d32afbd28b2d9a555c0b085c92de658e4b2b877d24120fb41029645053e5adc062832b2bee0bf2b7ac07515fd5bce3bb876f2c725b14b78d6392cae05842e496f09fab0a147ea56f19f1a44ec1f696bf8776445a905c2c705f94826904827d24155aa6b54913aa17f3f9c837827b217d59163bb876f0bc65914b5f95f4ad533e34122906eac730584b6b83ef221a17643bb876f071e16442098eed003218141f996390ab1575e0f595d6969f5aa45a756ef87e61d3ab76d0cf26dd41de30494cf20fa41dab75c1f12dd5078e5dd81e316695bae0f28b2eadd343dc87683bb1ef94e1e3bb876f270d5b9e7a583b51e995b962d885af19894e1e1f9874f26a71a6434684baa19f4d4cb4e4fc9850a09e47e44fef9fde41e413d90ce9e8709e47a14fb188ae112c7d85077a0ee4f4c59a5077a7a64e1c5dd50519fca44f488a901b21d2230c89a504d83ee0df27b2c2411ec903fe16b80ff059d3d6616b82e905a93d568268f671ec63d5411e8f589ecf3d9c12182351edd3d9e7b38f98a09b4134123823b04824142826d0ad209a08fc83b50ad848a08dc85656e18b2608b2a4ad13f08ba40727b3c2391ecd37b62328deca5574aac2b5856d223145aea4a845d08a645aaa4ad16308aa4572993d0bb04fa44ca7c5d3271f165b847ab5327a92a4c9c8255495848a08dc8534eb5a92a3ad47c582431ead5b8e96a845508ba443ab70c24504723d92b6fc64f0cf15b767c696db9eae09f47b856cd87ee5b32b6cd11b1f0e0ee489856d78b125b562b785c4a23f3a7c25c510da21a3e2c7c183b51f01443688f83b90776))))) (q (q (q (ReplayFast.packedGroup 6 0x5f962ec85db0f115f8e096830b18895f66bec837ea917070c0e9948aafc34a642ac85df20ad5f7e2ec85df26d55f76348857a84db09b4310936aafb7197422246898cfa1a242ac525f825e053c92f8490afab177cbea57d9838a0aa2bebc65105692be61718af8afab3624138809505515f4e06282a8afa316bc9a8c79b26a157660f795d8accf0d843518768a53b599c94e57cf91aa41bc1428fe6abab1adcaea57cd8e360d1abe5c4111ebd5f262a3853f0b8121b6117886d00be415abe3c05b049e0202be2c7cf022d4dfe0f6835501424dfa9b9c34b26e554261859508af870c0c867418982ae0d4c0c44fb789da3edabddc30327f15d5e22b9376a7c7148c9f1571d8a8e14fc2e3571b8be64d02412c82109e6055c9e08353293a0a0c4124b25849e59e415441ad98a22c92070c0412ead036e06d81ad01c15b1e3ca8833106a231c458971b0d99582e1b0812d0fc9569e0e58342a9471e4c0ac84ed1c81516605c94a2960b0d2c9b9815728b10b8e1718b1114bb1ea4b6347c98e9e0fcc3a642e385c62974ad38aa701422c145878b0d2c162aec3e480731c751f265828b0f2c162aec2d682e314ba569c5538b0d266a2c4c3d280a109c2139c58587c90e2217b43a5866d2e39582e1718a5d160a2c3cad38aa7161a4cd49c38b129fef17ccb644b058f560b8c52e95a7154e028435d81e108322c3425d8b050f2e576405c8893112a564c46387c500e64f2455d8ad111662b7c351960b0d9a167498683f707760fbc7fb560b85fe0deaa76c23b047e1b32947c7ab06f5206638b960a8c631c4c94742e3851e5f04588863104be569c5538ad104c22bb4a0194df161e2c2c3ca860d05c62c4cbdd835b0be651d4a208abb11b216b4a7642e3a8062c3c30697c116221e54318825f03ee1e94afb871325ba0df4ad58adf055a0b1c17f8abb04221a8c3a685ad05c617b4a768818af8307dc63857bf8f565542318c63103ee523a318c63125162c4abdec5ed0e995eeead397bb154d18c656f9403161e51d455d85f30f1e07dc638828f16222b442d682110c1a0a644028630af7713cc58655a7ab4e5cac58847c983de1f22ad3d3191626569c57683510d7607d41bc93df06462c3c55d85f3221216b4b6b92d1220d569e0fa837927be0c8c55d816526322c4c0fa8b0f0be616b4984876b23f62c34a9b8e4909c2569c0578a5cab4f569c98d54398be61c14130873328724a32bdcc5130ea55ede11a82371ef93d967b2909caf6b1a3437b55138c1a1e6ca899720af671e6c9eb9720a82319a474f414d829a07a4a08571581f25c52bd8c5b70b7a1562bd7c77509595eb62a585430b8156161879584a37b2c941868c9aa32b46f48ca45c38a9215042e157ab8a96150c2e157a98a8a14f42e05701840a5c02bd3c5bf0f4e0c8437c57a58d5e0be2bd1d2d90c8d4d76371935c94bf07a40f68a5e90c31854430561bac363eec0bf8fd8af43121c259579f8a461494bca4d41849e3502b6fc45126ee4c2cb6f4f098ad63c24b6f51bda39211448de445581ea11543278430af3b13cc0f2932aaf375c8493a967491c713a4471579983860e0243fc6ad094921d643f8874af2f1a3c33f8558af2b16341d5416b82de05aabc9c6e3097536467588ea308b236422ebd7810bae13721edd7810ab20f6c26e579182e21c741a1578f9e32114c76a578d85fe0e029d5d3ab19295e2e2a185550d395e262b8869c8d633b54a608d368baf0e442ba85d682d705ac013443baf0210ec2ac83d709ad10ee21d86b12bf5592e1eb964aa46b0c2c91a578783a612b2bc2c58d09594e460b89390af07141c26b57818e2a1c642ac577f8022008c094564d801a5932bbec58b0d621562bbdc4571e415de602093d0aeeb05f442c976d911613e26b0c047243d175e2ee8558879f35a4bb68d6119da151cbba408d8a3e146c04685d7079d5dde28e851918ce0d446675775a9ce35b2bacc3c72eb25d9abb9c7f51d655dc63d386ad0de15dbe00b8128aec7147c28d9762aedb35a469f8d61252e35b2bb5c46725955d9e28d85192ecd5da628d851d0c9e10aa705c51b0a3a193c22697691c1610aabb4c51b0a321ca422684f6aecf1ca427b43c78a3e146c2e783c6aecb090c9c9576381120f22bb0c17d2eba382c27c575f82fa13e2baec51b0a3a03d4216575b87925d664238886aeaf040401357158cae0acaaa3c7a506f547de1b486af0f1143560f3806f2a8d434e3ce97149ebf019c7af507f8b7216cc2ac4f758d5a1bca7b1d1f704613d7686990d507723dd2462cf5d20fe23127afc599075d3d767b18f5d076a3d7abaac6b509555d4e30e922f2e8f5d1c15257518a8a14f42e3574f83ce01bc91b574d802a0324ba5c22f245d5d261cf8ca88ccb0e7c5b846618cca19843c45747819209d2ba2d2a90b1a0184033922eae87196c32c8788ae83092c041573f849a4b6ab9ec1e106b602840c444398e2a10e2b9dc70309d21cc2b9cc1ed2e6f0d5c9075301823e048c980573583da59c61a4920ea67302fc99c4e9586b259c2749ce951d26076ab99c56f0b815cc63ce938983e24e22b97c6ab0d521562b96c1ed060650449d6572b8f520c9497353058f4e4c14354867d0de55ca63058634a6db07b49b657278d5a12bc378536da6da037ab92c7a92aa14d469a89276a887079ca21534fa69e) (ReplayFast.packedGroup 6 0xe4c35186a113763a7c4fa5097a3ee1ab44dd89f502664c842944f9fa71627ec1c8838d302e2424a3983ff0042004c05981751f3e28143f3809d1f5e27c405c97832b2a280434587529f3f45644fb809d1f5e27c40f780b90f22425c2729591112a01ac3e291b330363e7a8d9c38d071e472c1db91b2a8e717b43018a0528e65a22b64c125090d5a264ac83f72d121f9aa39c4f32d91425e9309473212d60868ac89f6b02f0fccc0b581f856e0b3ab64c1ef0f224c7444887db07220e4c1ad973d2d924cbc0a989f70dfa137ac0ec5090a1e27dc4f986732e75605e7d789f1121227ec0f780b9302e144c2848a0513ee51cc44a87c501be605c9c58909303a01cca4f8980b03b144c50289fb121207bc7d789f10a1227dca3988950f8a224445487030f22143c4f98a010ce65a44b9d981b851650d2c0bc4e1302d60662708528b02f25647d789f112124e2c4fd81ef0042004c05980a1302e527c5008797263a22543e29434b02f242400d8013130201fc0398f44b0233134500538b92124e2cbc1c071125d4e2e48489ff1f5e27c405c89fb03de037c3e288952e41479e4fb91db87220e4c3889782a38714248ac4faf8c4e3eba8d5c9d10e064e444fb509793ee45644ac4faf871e0e4406884169e9f072c0e181a08fcf454c7a787e7212e3ebc8d551b5815e06928d5c553003615041c68013071e0e4c25991db238646ac7d98451076a02048f391e50b7e1a727d7d0970fce0e3c1c9938b0d5a57e425681cb0386480c0d08faf0dc646d4a2fc38f071a4432a02c38f0722186c20b51b58036004ca44807c9f5f006c1c6838f072650147d791cd236a0edc2df92ad1f7150161c691129f5f006c1c7839308a246fc1db95031f5d4e2e3f3918b8aa615041c683930d3a12ec8ed91ab08a2479a8c0d0970fce45642a98541146e29348c08a2b23161a7452486730976479a8c5c38f07263a7c4e189fb0d5a24ec25681e9060604b40e581c30342043c71787d510660d5c4675181871e0e4c21291bf073e106450750978c0646027a9c7a30ea21ddc3a997930c8d1d567a98755212d46063d187510e2600842a787e70eee09d43a986472f2643768c58f5321213ea61c6839323b646ac22990429ea709e414390dc8fcf45641c6838f07220e4c7a98a370a3613a452687a30c060ffc9f58751013a02bc20c8713122a283c4f180b906be057c98c89fb03da0d2406e87e727161f04095875b10be12b4207839f14553d4e8ac838d072213bc2718a3f0f46180c1ff8751015e1c4c48989df1ea24c644fb4f518f3e605a7a7d153004a004c094841f1246006c1c6801311ee01f40388f511e9e3ea42298f529e9f113c2258f4e9ea30e341c98f511f5e11647d2515982ce50ba7cfc38d071e45e48c083b71f3d454e4ae852b83ba2882171c777082d07760ee81671436146c0b289d706be07340e0815305c624340f7852b22a627cc98c8a2709ca4f744998a2328c24c8498d515383ba0734171890d0a56059c50d816502a61e7c0f7851b13ae0d7cb9a883722b206fa171c2e303ba059c50d816513ae1504010854f071a0e4413a915313e6500c1ff93190c0d454e1c6839103e21e7c1a4936913464d84511920f106a22c41ff85ed08365a743058a0685c707740b289d7039a288417189f322a61e7c04e852b06924e2a9ced435273a4f6a171c1dd039a02bc486852b144205944eb835f02ce286c0a981ef013a146c3f3946105c54566a3089328a570e3c1c880b7017260420eeca21126607ac295945f13ae56e495989bf22b227cc0ee98190f3e5012c0cc7130e9e1e8c511979b254e2432a02c66d0d1a2894a02981aa2b31e940fa9158a8bf24cc29581eb28c260644f9945f2e5660344c28a25021e0c4c3cb955ab0331e7ca449818a8c30e3c1c9812d025e604a8a9c0af121914aea178a1b144e13948a989d70a562894b9589f3069a4b3a295d15313ae50bc50d8a2709ca24cc0f5852b113620e4a3089f3069a0c4441d5461912222a4a3047fb81a21feaa30d15313ae50bc50d8a2706a251849ef8a22a2a750bc50d8a2709ca24cc0f5915313e65cac512852b1126205cc0d91fb2611606e15682b7246226fa8acce4925cd454e5138933285e286c27281dd06ae55520eec1dd0a9e0bfc1888303061a28944df89850d5e0adc17b833f043a39f20eec1a5034607740fa81f3126627cc4868a213036275c8a9915906ae289abd2c2b72f49456651089332b724acc38989bf05920c0c3a787a32f36288a8a9d42f14360e341c9981d144e56e49599153137e0b14181915922a245547f696df8ad25b7ac0ec38d07220ffc2f68c46b037068c51081f513e61e7c0f99819921a605eb9a9815906e225c9b1515387220e4c34682cb144a0c44aaa9155097e454ac09c9bf1d3e2862c08ca070ff6268ac07c53b0a8e16ccbd156238d5e0bdc2cb9622b01b07d40d0481d83d64a5440e9230b01710647af5809869a5a42c03c05d2ffa600ac02c50d090d600ea168eed055160063c484d32fed1d063a387410f115ffe15b831b2f495ff620d8f5eaff707ac0f88afeaff31a4437b57f78cc21112bfac2b705f95fce24b8486afe31e6c2d583bca5c7079427392e2a93b0d34a4e57ef8b620ef2997c4f303ca4cbabf6c7a10de61be434584b2afd75b5cbf4c41b28ed5f9e2ca86ad29c9)) (q (ReplayFast.packedGroup 6 0x22c1c68393179a27cc28696ff302e02744fb841f09ce05644ff879b030a043cb194bcd979a27ec177895909e2112404580c505420e341c780e707ea3ecc3a887a109752f364fd82ef12b213c40f2808b2dfe107c28389ff13ee14b40ac88910fb624bcbe78113197923562708ceb13f522ce20f808a85df022c20f82ef011600842a792a704ea170e0b0936a86f30e341c880af0a260ffa177c08b051e27fc2a0854f140a181c04585f3221202bcbe7408b9f3e0de417785c305b2022c27088b311aa4f7c4b9896703de1e4498e88930faa574c4a48f271245235616c88b301163ebc46a8bcd12b625cc4b5878f1dc63fdc4a44ee38646259c96b896f19cf1ea41bd4bcd81161384b95812d03ce0d8416c8faf003615241c7839107264a7c984982905fe0c8c3b6876b0ede08bc786948b055212b405a974f0a324c74447889510be1ef43e28bcd131a573c5274bcd8caa260c4c38989131e4dec26387ba8cab079c32a48d5811613847d789232e5624c449f89410c164a7c49d8323179a2492459c8d5263222cc49148d58f4a006c2a4837f270e0714ba548b3811613847d787a506fe4e1c7a345c385de3e7c1bc808b09c2235467387a50b8622cc7d783171dc63d1c1c04ce7871e0e4c6738e9f11660c5c7718f4d12d62634516972b25ce01bc0978a4f0f160c4c9d38a469e9b3ebc7a691e512b628244c1972b2d12284a8f2cf4d1fee4a7c4a44ff783ce3d2a7a6c78b0f1e4b9c4b94f4b8172182c9f94f4783ce07d44ad894912ce25ac05c806f0f364ca498e4ee3862e4a3a673c1e71f5e25444de89cd03ea5cac4e4878d253e0c8c4bc806f19ce4f744e34ce78172182c2d6933691ab23544954bcd8b5a545a46ac2ef12465d4c7cf45c3a6322542177cf9f06f20bbc2e1465580de037a2e1c08b0b8602840ba8021002602cc00d807f1e8a01cc03889248b87170c04580a102ea008400980b303c213847d788b311aa195450b893106b61e440388cd70366564246aca0f138624ec48880b900360e34009838f00fa01c47a480d91e960ed43e18f4d0faa16fc0a7830b149119560f0865506b602e405084e107220e4c3c892612b2222443ed818919ce01c43eec939272224b232ac8b30f562734526894507e61874986949f0b3a29543cb830b0ca9170e04581750042004c0598faf0a82153c303802107220e4cbe790bf04ea4e4405084e10b864d9451c8a510fba339a2e1ca47149a28dc3c78ff685df05d47cf83790116008400980b301424e1c96482ef1276262c0378f4485df022c0ba82ef0042004c05984e12a8e4e1c3d281e1003615249648325062e0dfc5e685c3045e071446a82a91f1618249a0898c979b02849b28f47127e01bc4c642efa51e4e1c3d2837f0c3a0dac0e281c9054248bc3c482ef186524461c78393025a04bc412c9c30e133a7c515408b811624520b9c275217d022e04589190f5600842a7817304ea4cf40e2837e82e7022c48c91e511ee0e441c9939112261c2444893dd251e07149178173251e22cc19489032926246a0b9c8f703ca006c2a48173045e247c18f929512351c268f288f701162464412839307224e44489815903ca13843ed88a9030e2f34384891f0f221c0c39b828920bd209600d854906b64f74947891f038a51cc1918ee3245d022e0458a5d12351c26286890d022623ca383c9031d3e2442045c08b120e0d7c3cd84e123ca23dc0f28faf12164c7444888a90fb6225c447860b0a3e1c1c47d88b312062094351891f0ed2141c385891281171e6c27091e511ee07947d7890b263a225c305851f01161c1c47d88b32cce240a383c5ad2a39022e1c983912722244c19684e10e061c24383891f0f4a022cadc83170b4b07041c0408b92061e6c0f2931d1126231c40b838311e658d4af594912b4648c408885850b4a022a8f2cfaf1216147c270839107265d4c48183612e56246c3cb86a323ca24643059211111e227c37e8f0d12261c0c289891ea4231e5c29351e583ea1eac988921123c95d4e0fa948ea92724543cb93dd038a23cc917820f292624da8f2c54f064630ccba951ad871a0e4c8f291dd089646b2b0fc8f722b2244a1bccf9f06f2587ac14d82914921e6c52758298f2a1e5c523574f93162924523893b145616b4ba7517f895e472a724c38d07260494240437d83ea0df21bcd82703ea006c2a48379291e08ba1bcc1f506f200848bf81cd03ea153c9848e490ede47ec13a82a4b04f07d4a06561f9f3e008400980b32c3d3d0e7a18a4cb04b291c2738a38a80f2624273898a8fbb07843ee87db0f8a22449309407141d4b5e18592d6b047254474f895eacdb01fc886561fadfe587c00d80132cda190403f945eacdb59b4b7f85410a9e181ac0dc76b06fd3d0e2738a3e9e833d1c7a18f40ad1316b486a566dadfe180c7d78420854300842a787770e2609d482b41738f4a006c2a4968902e651cc94793dd1dc659b20b9c025003600842a785492ea609d40b9822f267a07140ec81d307020bbc15056898042153c38982752d124f72c0bc39107263cb2bc1c60b27a5587e1c6839107fe587cae9c7ab2ba55a260e2933cac3f15042a795f9a70e181aa39c7a52c3e4aca9c5d38b09da13cc51b538b92ce13944b15321a64213d42798a20a643257427789669f3f3e7c30e938aa3971ab4afc51b3871e) (q (ReplayFast.packedGroup 6 0xe341288ae523593d0e4c0801b002628941938080918330cc1c6839320ea457c8b491710ada195c228867711821fd4771823317993cde8349103050e0a1489983fd1fc13a2e1c683910726457c8b4916722da481457749f5871a0e441c9902f090240ec81e9043097e112c4fa4aef9d162bba619cc330466260400d85410a9241a412191310df6212492b4ee38ada565a619cee313020e3c1c99069224e446c2b683b52b2e44c43f6880d2e2a0b6416d90a3049e30ca771c38d22213b36acb84512979380635782f6940328048404d2d8116268a675c165067d32f61c6838f2d5d2f364c08a058026481a500d089076a424a4ffc38d071e0e4c8ca83b523ba11448f549fb8722448a219c51d0a3610ca18ac6bb062927de03e898093eb286cc0b91592642289a4f9c7912c9127c63c88cd693a30adc17b82f50eea569a4ddc6af2f4d267e23d83fe93030e341c796d092b318343058a13125f3ebc4d8490987220e4c3b587a509ae28fa476c7750ed61bd246ac7a12d45086e2c3821a8f7f1efc92948bd871a0e4c97b91b1208a114c8ef48b38eea1d322cfc59d0c8d131e74f8a2e898b273474f8a328717138427984e52c3d0a6e14193c083c314a444988c7003615041c6854900260e3c1c985c1305207840408fa709723a7c14d8925131a263c4bc85ab2b450a6e009801b0102022c97f8f8a83c302f40fb940d017b02f450291e70116267c1c589f1017e18544fd829b12b2079428c81e106c60e3c1c9815909ce14a4447885f223a1ef41cf812b13ea107c25689ff0d5a60421c5c41b03c10a6e0f0838b017a28140f0829b254e274214dc08b133e02fc30a80bd140a27ec0f0841f06f227fc2f6879b04c24ff414d42ef8042153c13992a483c307844fd42ddaf0e105a0f0c0bd140a1314c0b89f705ba027404581e113fe267c48480b70042153c0f78e0101ba139c3e0895924fe4a34139826105dd131616e809d03c227fc484808b133e138470089fa85bb0b744fd440f84c23dc216ec2dd1212022c0f089ff03de267c270879b27ae4c6a177d2a513a10b7648481ef0116267c0f089ff0c1a5bfc2f693d283c3022c4cf8909016e02f45028363071e0e4c3d182ef05ba1384289850712b227dc4fd81e102b2146c263841913e260644478895112e217c3de87c5081e1034095839f13ea148c256869f0eea1df484b8a010f2e1da426280a1071a0e4c06c83b71fe9131e1fa82dd898e27cc05e8a050c060bbc045899f121202dc1b1838f0726605cb7f89f713f6106428d81ef09c627c416e89590a520564447885f0f7a4fac207812b073e5a3a263c0bd140a180c28683c58d321d4a16ec09d121202f4502808b133e00842a78273254a4e7413089d0817b167c45e841f078a02f44fd879105b90f162cf88b3017b27ec05e895909c21394c1042dd921207bc98e88930faa226c44788d510be27ec48481ef0116267c05b87910a3202f44ac83c506c6006c2a48013071e0e4c1778509113e27dc20c89f1081a58bc4fa8e9f046226ec497807d275a582c03882dd098e3db246ac59f117b17cc4ff48b38bda27ec3c8808b133e5bfc04e88b3121202dc0f7944d263922ce05e80af12b1167e4fd8791017a25641e288b322b227dc272859f0b4e1cc22cfc59f13e622cc05e8959071a0e4c33696c88fcf54fc3b4459f889202f4459859f0fce27fa459c2ef0b3e27fc4fd87910a3202f44ac83c50116267c1b1838f07261384284850f13ee27cc459981d0e62280433687a7117a224c44787d510fa227c46a89f51d3e26ec4978f27130216fc1938f7491ab1a7c3d3808b0d4e238c4dd89d106360adc37985bf2c4522f627089fb0f22167c4ff931d03de107c48448b389c227ec3c885a7aa7e236a0ddc3510375167e2cf808b133e183446a459f93f65adc4fd80bd12b245644fb84e50116267c3069340880b07bc9a040bd817a27ea1e2c39107261c148d540bd85de02f4500878d2366022c4cf836307220e4c28c81e509e64c7444788970ed2529c8d542ef8116267c306861513fe10644f840bd878a27ec3c880bd05de27dc8bf89f50116267c1b19649025e24ba1e2c08b133e02dc05f89090717106c4f842ef817a45fc4fa89fb09e61e44045899f06c60e3c1c88393272214044e884d7285e055c3bb81cd082e27c405f9289125d02f64fd8391072627cc05e939113a20d4c1c98391272227440ab892f02264b8205ec9f313f613cc0f281750e4200941c68013071e0e4c4fb8515017a27d474f89bb125e04a40968113206e40c41db9606817b13cc0f287912666502c98e408b817a022c177828f140a0f144e88705071622cc4ff89590be64cbc4fd43c5817a022c177828f140a22cc4ff878f07260e449c889f712b213b41c585f32882236c44b926113f50e2e04582ef017a0a3c502835b12b106169c58f4312e502f6045928b23ce06141f982ef12b227ec0c28faf13e2056427381e50bda147c1c6838f072614a4447889b117a180c4ff860b0f3653c42cf85a7017a46947669197098a10141cf889f0fca27d434f961c817b22f41e183c509ce079429488930faa23b41c7839307760ed48df8f3707ee06dc05e8ffb125e05240518d2d071620f245ec4e703ca14a4447887d0bda0e341c78391233a46ec45e83b50ec24754a78864113fd0616177895913f6) (ReplayFast.packedGroup 6 0x1c0c02888f309e607940788359017a500c0f040f189e61e440f2931d112222a439b841f0be624fa036c38d07220e4c9c88501125a121c1a98157021e061a028c4f30f22079498e88910fb60564b9e404f80020e341c9804f01e2248a027c001071a0e4c02780f112dd013e02787d51126559a027c11100020e341c78393009e3a7c02880f112be04bc622806b09722602028c1eb05fe0c4404580bd253e01449fa88f680a3253417f928f2f6625aa027c04f05fe0c2caf9929f12a1013e0f58791071a0e4c028848709c24c7444988c7009e5f8c287895080a3043c092814b025a2542027c1eb0f2214641c1838d0726205c027806d02b604b435192312b4646e40a586c9040203cc2ae823f0b0a0144087802d248a121c3e584e10fee203444e931d1cd208644478611294d056e1c6839312a203c6092850f090d01b6329866f0d91013e40b81eb071a0e3c1c9804f029604b44a88125205a0edc81a404f83d61e4428c844907060e341c9810f005a121c270931d111e226c02780f102361f2c406815b030a057c0ae821911d601b43d742198d4648c4beb86c882b70e0c1c88393272214144aa88e712a2056ca9d91b8809f21f4270802d08920e441c99331030a4e442828955091a2544a5386cd2462582c8dc82970afe03cc027823f0432046c3e787f8830b0e341c783931382568c1dc83bb2325044618e8f43128a07ac52a8797063a138498e8893118e205c3ea800108920e341c78393030a043c088917d0972122c74f89cd061648c4bf195a30b520e2c32883b9077619e48c986c1117106160f5879709c24c7444987d5030a052c0a482ff00d65a6c4c0431d928a061452a81eb00020e341c7839308fe121c087956711261f540a5830b223e27320c2c38f072604bc09684c4800319b4000894514aa0614ab38893118e0e2c17f8311253e02f20c2c00114aa1e5c4a281eb0cda1504010854f12e606142708471263a224c463838b06220c4c04580bd132609cc43595d30c0d06163cb81eb0a320e3c1c98185011602f44da836307fa232c1c583130616264c4e68e9f146604bcab3888f119a592405a80b7017e247c50b9201063923361b18a3f121250bc18e8153123e02dc3de43fd912e559a1c5c797071e0e4c1c541858f2e07ac1c78393062206141c5c6c914760dc635184c4830b232c4668897107224dc1b89647069627ba000c449030a0e2c1fe800093eb16ac4e34987871e0e4c4cb8e9f13491d561c78393130e3a7c4bc448d871e0e4c35086a33045000633680010f2214641c78391072613cc9c5892312de4e44a1784d703d625540a981cb039a1dd437e877706be105c256895b12be04bc3508431129a022caf383111cc110c630a8dfc80031e44010854f07220e4c7f0808b04e600041ad875513ea248c2f6939103d6258c98e87031b1d00061c683910726123437e87030dfe135c51e8963127253840889179230a461c00084309fc30e441c981f106ae4bf4995889111361bf438188a91072135c801893887fb13842388fd30042153c045827310d60ff44fdc9fb1fdd0e2e0c2866d0a1e0e2a7e9c357259d0e2e08791591fa6139451e89392bca45642728791011602f44d3980d034a07340b2809d015e277c1c5835104c250e49ce8a39280a282a7e9c10f0f223f4c98e81ef03d646d44794fd3a2b21e44448889b115220e47fd81eb200602f4c0681651fc217cc7e9873506a24f7c4f3500386ae579c6198a3c9ff7456449c87030e6a0d441ab892d017a0ad60b2980c830b0ad40c281251ff645643c8866d0042153c81484e5147a24e40f590050622022c05e89a7301a05944ef826104e6400a802c38f07265404b14900194523a7c4e04ffba2b21e4433680210a9e0d441ab808b017a09ccc06816513be24b438184e503d6401c98e82811b1f59fc44842b58042153c238847b2002409c1ab8279011609cc8024185856a11e40c2448daf3a4cac0f58922830b1e441c783910726061481190211b1e409481484f32716248ca1784d703d6054c0e581cd0eea1bf43bb84ad082e257c246895a830b19b47fd8185203140be1da86c69ff71e441c7839107264e44a1784d70382072c3ba876b095a3fec1a9834d124625bc4af80bd025e07ac350838105fe53fa7fdc79113d624b44aa89db0d4204bc0f5835929fe5e3405e49f586b60d444aa42b587220e4c15a89f50592452c8a284f327160d449c889549fef4c6405e4ff5ace6259a063c0c7082d3f863988fd38e0a1c0c4ef4fc586ba0d8c04589a89f670e7c88e4fa9946e4e444f14f9f84e642fa7bac79d0c6d3db626f8a369e9b182c3068f47941e3ebc4d44f438a1e14344b94f378a26259a74ccfaf13453a2e3068a1098671c0c3c9873495df028472049fb93f60a1413c8fd293f73f1413f905490d74c9c834481183a21e2215ac38d222200842a7838d07220e4c4fd908d211e424407c8657097e4b14218887110d6204442b82b529c60cb413a905493f727ec1c9912f0896449a4fdd12f13f60e4c8938ae5807a15b457748c1871a30cc79b88c115ca41d48af856d007a3a2a572c981071a15241c98ae5059612045128325064e0c6c372868d017a261474c8a2706ae41e2572c2cb071a0e4c4fa8fa9089e11648d148c19e6e0e341c7839308fe23047a191951302004c00d80811302)))) (q (q (ReplayFast.packedGroup 6 0x226c206808b13620d8c05f894100da1ef2206c41f12360d54524879f02b2000451284e315dd0b962948a48822329240008a25147a138c20c8a130aa6150434e8a550a2a1c0c20f891b022232ec5178893111e109443b887d099606c4b134111871e0e4c74f8a49000228942718111117a0b7600084ba822329244e4810f128257ac9ef95f280030444524838d022200042868391098e60a430183ff013a0b9448d855714261d6c16e808b136202dc1b1894103ce140c51e851b071e0e4c3848e9f00e2272406c812d0f821f143de885f112a103426185288aaf131c20c9828898f04444a082e51236079c29788950f8a044416e808b13622504172891b03ce00042d493c90142293c04e896f0c06131a16ec2dd0222292417281110d9606fc2ab46cb82220b9448d80b91492155e1ae836d022225040008503147a0e3c1c9879f2ab257cc74f8707145e5a2c4b742e58222292417289b101160db436595590aae237a365c11114920b944d882dd0115155e0888a4905ca26c4045836d000257cc10e851182c25f4a172c111128207ac17280bd0f3e5a0416e92cc85cb00043d295ab022225040f5898f2fa2500c52742dd822200041aa870712dd0446088800110460b742888557083e559c44988c7071e0e4c74f8797071a1b04096830b05ca043c35186c90cda6012360c0711205155e0008111071e0e4c4118e9f05ba14449ff841f0832240c3cb838d072226f4286860307fe02e404e95928a230004088838f0726208c74f82dd083e23cc2bf892b06122494288859d2cfa4e1caf943098b620c24b3e451185ba107c00d801300fa517a16ec38f0726208c74f81110f2e000436686c1017a1e9436584210aae1cdc3e98893118e1444336874f071e0e441c987750eee0b723e9d5672bb223ca39bc7a52f19155e2ab8541071e0e440e181c52832105a365c7370d831b341c7839310463a7c088836d2be60e3c1c98e9f0f2e0e34b408893118e14443368487021e1b044959603127d1b060f8838f07263a7c3cb955b025604b425689f50d3e5582288c6c90d961a8c4fa42e583d6556a088c82500020e3c1c9820114563a7c4e1893b061604441729829148e1c1c4b3960f1276077c1c783931d3e270c0968001071a052c087869930090b9617281e905df500c05e42e5883a283c185812d0a0628dc28d8fc505ca204c8dc820f25de26a405f87bd02b2057c4b382ef13c50b9641782e513c6144438389668a23500c05e834b2cdd0b961728967280602f41aa966e85cb1444360411192760e3c1c98e9f13860c2c0968503146e24540f381110fa64eb2088c9150222146c7e288130f7a1f74172815f055a58144f14495911e217c4498877092a0e7c0db840a919b0e3c1c880c6904b122c411c0010d3200041c683930a1a12e423f47098036004c38447f98f2e24da3eec9671f8a24540ac81110f791cde000928b01791c2625c89f68a07140cc0b47078a220e341c986992d911b3628680008d831e8c38993e68ca70ed48074371871e0e4c35083708c2342cc82e827d21f116a60f797b28b0b0e441c9889f294e1c0c7d4457f8aa615042a78549071e0e4c35086a3126a3a7c4954505a166417413d8fd6898f0e341c89588898b1e44c0a973887fb07c41f4c79127aa0dca18ec60d1899078630a962e82a708047e28f4d0b560fa2000c0011492054c4b381e1148e0494526878d071a0e4c2878e49090e19b410c42d1817a0a5e3d592e684332924100893b12220e3c1c9841f122a12e40f380711d3e48cc18589c283c318ac0f04201871e0e4c35086a310490786000815312ce04945238f4d149a29243c68fc5071a0e3c1c985ab0a1e39248ac8487097228dc3368e9f0a361c0c1f486a3138506fe48d8a13016e24ba0c2c51d0a3628a20aec5ab2469054e0008a4d000224ec5248185122a05744d4841b141e02fc30a815282bb061448a878d071e0e441c98faf0116283c1ac815d0a3e20bc41888a9083e291c7a681bf146e4e4428084d713c650bc3ba94a7039612b43508a2a837f13b42f99440830b244408881531e9a291c20c8a0f0c2a26a40458359062201c49cd415d862255aa0a9c78d03be24447e2838f07220e4c0ae8a370a0250bc26b815303961dd437e84ad258e28aa0aec78d03be24447e2838f0726146c3818159037e55b43b489c30d421c22088c0b9016e3d1a028c0e724ad013e1c883930fb900060288111009e00040ae8185011602f4279879103ca4c74447882103c228f44d38201021e086446e89de843313cc3c881e5263a224c46388170faa08644e0881d23725f8cad182ad047e0b44191898884330c5c15b82d0840313cc3c881e5263a22443ed88930faa0e3c1c9820113be08640a5954b025a400210cc2ff0616607c4e0420186a64baa0f0c4f30f22079498e88910fb60e341c7839107264e442808487285e135c08781530382072c3ba876b030e12b41a989db07020bfcaa5418589e61e440f2931d11221f6c1c68391072657141888a3d272214044f58823090d0576279879103ca4c7444d883902ba49c405e415d86da022c0ac870309e61e440f2931d112222a4010854f06b609cc66b8737050642d20adc38f072626f474f8a0881e30e3c1c9870680db582c09784c713910146088804f09e61e440f2931d11221f6c000806d1272) (ReplayFast.packedGroup 6 0x100c7a68a0f0832291a263c33300da19cc1c783931d3e0b643c68705091a28a40af83512d221cd40f888d1011620849da8986891b01b492d833300da19cc9d9893886670cc4078806d00020e3c1c98a2712e60ccc74f8a33149a496c8e18a3e866703c452684c701e20cc44b9833300da0dc40008a2706be14643cb84cb147e138c908888f113e14ac50b8faf091914ae30a89b50692022a263c0f1066225cc8e184c6899703c419891c312e5131e0788a4d01e228fc28d89cd066225cc199806d06e20004513835f0f2e138c908888f1136227c24688390116130e182883a891b131c4da433387220e4c37e870b1e1a28fa198c5530a820004078869d065a01b401280210a9e055c2468a27098629343cb81e5263a223c44d8839099614ac04582770aae0b0c19892e512890cc61c6839306660cc486290c908a2431a2abc48d01e214ac05e806d149a07943cb8001144e130c98e888f113620e426586fd07220e4c3858a3f09be0704a47452b81e212345268001144e4be44a244cb90421e5c28c837102ae0d7c44f84c7136a022c1a5883b060a0cdc17f830f139a097ca0e8992898f18543068a1708322942261c4f1149912360ba8001264212340008933091a06fc1a9806d0f1a1c140ab835f0002077ca3084c31346131c50384cb083602dc48644cba4822882263c51f0861130e000806d01160c44aaa8a20891b0d4c03681750aa6150400080f10d3a00941c68013072619cc094902a81e3476c078415d8f2a0572206c5ab244506fe0368001071e0e4c26140f180da06fc0788a370f2e1064505840d083e244a206d363111e226c93f88392e6a022c8f689a682233f247de40f1837e0cb400080210a9e180c20680f1083e245420c8a0f0c06057c196838d072204441ff84e116da3cda088c41f06da000451083f5230224540368799000228844b38ff509d62bba078c603000203c4088806d000225743fc88910fb6223c41084e7065a12341a592ed2aaa49b408782ff055a0b32246c0010042153c206c08b04ee12ec43541118a260772078c603065a0004010854f09c603c428982751ea64372078c4e300da496c3cb84190c061c2c28d87a306be0e3c1c980f1091a256c4af8e9f12a20444045894d0c2a1f9a088c79725fa224c44788c7113e422c304859e81e303c4978808a81e301b492d84190c060cb4010854f04ee21ac07892f1017903c60f2806d0f2e057c385851b06be0444a0180f0822301b43fc889b03ca057c28d840d1342261c05c8110881b01b43cb835f00020e3c1c980b72c9204ac206815b0c2a553c34f94e8881b1fe444d81e50f2e057c28d835f0d46582caa78615126103c648588ff01e202fc30a956d11e506fe0368001071e0e441c99829037e288c5238a3924b6138c5168e9f138e103430484c7011626b430a8a11082e074c25d84a6898f0c141a49554881b0e3c1c9925b145a3a7c4e386a30e161464271829b86be1f9a0dfd829000206fc50d8a370536282c7d7841b134e16a4489429b8a320d7c1c783930536258c0f281571742226c41c92c30116269c05f89392796582c800429b9fee5a0444d883903e259c20dfd82906be01b428d870b037e08047a6889f11560a6a1bcc4252ba10a6e7a68bca837f60a40368001037e0a6c20d83790c16183450389a124b6138c045815b060a22321bcd82900da00041c7839306f21034261c6a10d46604a206c35f2a9e2574289852a86f360a40df829b05cb01b40008f1f0976260407392570b560fcc8d6429b8e16146c1af806d0002243492d84e301e21a8c14d889f111e484214dc60b0c1a242c7d788fe837f057c385851b06be01b400081ef2e42223c0df86a119ca0a6a0dfd721111e146c0368001071e0e4c0df8a191d3e26fc351829b913e182c3068e99140d06feb90888f0a36138c0df829b0d46227c305860d14123ebc4d2429bae42223c0f782e5113e545c35f979b0b52022c4c341bfae42226c44781ef071e0e4c0df82e5113e1a7c256812b0fca02dc05c829a85cb182c306829b82b63ebc4c341bfae42223c0f786a3113e1824305860d037e022c182979a837f5c8444d81ef071e0e444d08417016a0446b05892881b3182c30a89ac80db29240368a4f022226c406c85a91235036608889b1037e2254458888f24fe036451e806d149e2564c148a490836284c31a93db0bda17cc140828314aa51b41bc896e822306fc0369829149e256444a88b10c6a01b452781bf113620e404585f314aa0444961896e8223144c08841bf9492000451280d9147a138c03698290a4d04465248001144a036451e84e300da60a42938111112a22c42f6806d149e2564c148634822329240008a2501b228f4271806d149e0e341c883ff013a02bcad6891b112a07bc3e280dd286a06fa06cc0d9238625ba06cca4923b629541c98391272227ac0368a4f305207941a985f3282901b65248001144a0e441c9806d2722476c4f58a550f220364284896f03ca2e841a98157111e505466b882105350366524806d23b629540008a2509de462a036ca3d01b229240368001144a138c8c540d980da29240008a25147a138c20c8a13071a0e4430183ff083e027448d80b903de14a444a87c501b201c44a0406d949200045128a3d09c610645098519071e0e4c088851312de07940ac82e5111e)) (q (ReplayFast.packedGroup 6 0xe4447f80bf12160b8c7d6415b82a606cc1c9839127220bfc000815b134e261c27282b725fa223c43e9331084a268c34982ce82b702fc306839307224e4400097a5056e072c700820f0836282c27292fd111e49fc19f825f0531054e4cb80b7017e240c20d89bc81ef1abc17d406dae4a0002028c2ff017a339c000404faa8e02f2000c06d009e00043018f1f05ba32f2000c001097601444c040d98c164712036c0010036004c25d89f6809f013c526815301ee01b4339878d009e056c28f85530a82000434e80d9071e0e441c989e31f8a08049c88a3709d25cec0c288d10b0a100c14d83f323b1054e02780f701b20e441c9815309d23ea20a9c15301ee01b4339878d009e056c28f80d907220e4c4f18fc504024e4451b87030e6a235c46888c70b0a582430a89a901160c4449d415381ee01b4339878d009e056c28f85530a82000434e8725037e054c10c8a46830b47341f991ce809f154c2a080010d3a01b43cb81dd05ca03dc2779211112222a40278185071e0e4c74f80010ebe1cd439884b5037d06161c78393009e3a7c03680f705ca13bc9088893118e07743cb85530a82000434e838d0d8e167425a832e809f01b407b82e501b2013c4dc81851259013e03680f705ca13bc9088893118e225c3cb815b0a3e036419883610d460614b04830501160ccc3b48703009d0cce30a892886630e4c1c893911382154c2a080010d3a0774036879705ca03dc2779211112222a4b9d87030e6a12ec0df42e583ba01b407b8393072203644f79391147e138c9088893118e0e2c1c782e5139a3a7c19941dd80da03dc3398393072203644f79391147e138c90888930faa0e3c0ee841f123e0ccc74f89cd06621b149d689448667056c07b85530a82000434e838d071e0e4c51984b1073e4652198c3712cfa0b96185894483bb03dc0ad840114a20b94210415b81ee01b40ad8673142e0774526415b82b603dc2a9854100021a741c6841905ba3c7c197c9ff236107767d7806d136a106c20c891f14a216aca8941bf850e42520adc0f701b201b41c88393142e2754507878d2722146427792111416224c4478891112e1c0c43b88c710fa22a4b9d81bf02b61a84212849303624cc20dfc78d06c21a8c36387692c1218b417f830514224a3c05e40f781b201b40008391072606fc4eb8a2727221e3450d851b0e060cc407b8a071f5e10644d18a230c1a103207bc001144e0e442a985410d3a0e34510832f12ba077419980f7234245d41f9872b233d03de199806d0002289c1c9839101b2275c9c88a1b14421394908888f10be21f426681b308161c0c26480f70a361e340df8331113e184c3078893118e23bc1c1835d0ce219bc3f4886f092a10ba1aec06d0002289c3c681bf205d0cce0008a21065e25740368a2707260e4406c89d72722286c27292110a361e344478703037e0cc444f86151346022c0ee860b1446184c3078891115223bc2a985410d3a0e0c1c78403080e0d74199835f20725a7c8e4435f80da1e3400088ef070619c4337889d107a0e5c9bb80312b26107c486435d871a0e3c8cd917307e61cac8cc433386660d5c61943338ce219bc992432f80020e4c1c880d913ae4e4450d851b00da289c3c68a2109ca48444478703037e0cc444f88910fb621f42a985410d3a05d495c8515065d0cc61ae83631a590cbe0008393072203644eb939114360f0c27288ef00da0e0c1c6838f0c26100c30a9197239a268c338866f0116227474a830f907a491a168c36308610616351818485370e341c88393233a474422891d681e31dd43a740d981b20cc4036833312ce00044ae837901160084196854f04ee19cc2a9854101e21a74012838d00260e4c14d90db21ae114c094900885370cc4036833312ce00044ae8379011609844a640d98666000406c91590536288451b84e905a10a6e06c83310002454c8ac806d06661e3438285530a820004078869d065a0094010854f0ce613bc1bc830f01160b0c13b914f21be0cbc246418586162b8206cc4e100da0ccc3c6870506be0004284830f01b206fc51089bf0a32130a06cc4e10a12061403683330ce60b4406c93b30afd036627080d90a321e34382829a81b30de405e808b09c21e341c783910726182426380d9082e074c29384ad11261db4463960905fe4b9a06cc0d91d162682263c37927be02f2246c5a70e690de638281f130110b46199806d0ce61e3438285530a820004078869d071a0e3c1c98201146e146c0af8379099a054c5238419141e0b44201821923290b463c6870506be228444f88c711a25824af882ff05a1054e339878d02a50de6100878d0e0a0d7c440887d105a231c46887692c1257c47a682ff017a4a3c5234185861e0ccc0368185091a28ac1008a3713860de443a88e2891b0ccc036830f030a19cc2a985410a9e152424693b3126906160c2806d06661e34382835f000206fc51089bf0987132c503953f106e1da430a89a301160d34261430f80da0ccc3c6870506be00041c783931d3e061426381bf1442286c0af84cb140e54fc41488370ed218544d1808b069a20ec187833705fe261412f941c89973ebc20d84191346243451197210c1a4c8a263c38f07263a7c0c2806d06661e3438285530a820004078869d06be0e4433984c71456080451b88e3084a20b48e991c10ed2) (q (ReplayFast.packedGroup 6 0x3aec1b9412f948e04bc02895590692056c4f342019f2e0ed47cc412f800202f43d4808b025e4bfcbcc80f6825f022c00080bd232208041c783931d3e014400085bf127e28b44d68919025e079c05b944300e24fc2100c25d000202f400d8013140a464403e41e180a243ca0a9c24f0b8901b6320910c80a301b449d820100a20d24036892d03c21c4c0a980010f4e1a34b1041e180da25141fe805082a715042a781e102a6181c1978a4c82a70a842a081530a92171402883330f3e08041aa8349065e17b4b40889511620d7495389e72ad225f21aec9492ad225aa197c2a1040215040a985490b8a0cba199c05105fe00044c5830113861abc198432fa8be039cbe741e180a20d5c10081e0854315040a985490b8a006c1c68013071e59b2100d6ad00a1054e0a9805100da24ec1fe894482a7054c036893f0c0600042df87a11602191a0a9c15300a207b406a879d0c560784a2896ab112a226c4588839040217b4a54969d2e521824150851307ee0e3c1c891ff05b3105c21042a185b23ebc1aa895a840301440f696ab01aa00842a784211f5e09cc94e80210a9e09cc0289451112a1f1406a8013013a02cc9a392a51ea2266a0a9c15303c301b449d415380021e8402881f106e2054c0f080c505421a343e441e180a21e74b40889b107207c400087a10042153c13981e1254a1c4c16c860d0d1a5ef49e941e180da24b20dfc01b0a820e342a48013071e1714040910c82a723cc036c1bf02a60004036835f03d607848c880bd06060dc44dc41e1837e0bfc000832f2e4a02f2036c1e10c5606fc0a982ff000215042a486af00da02f40f4830d0402262c2e2897d0662264c1a696aa84030bfc199820104b90b66961894c840306fc0f082ff02a60ccc03680bd03d208042ce95b1112a22c43ce80210a9e09d4a0e96ab0c6e0d24306899a840301b405e879d13c63d34a2f859d06924d6c90741e1866626040df82ff00020e3c1c982011d3e1abc259869300da02f40f0830d148e0dcc4c541e183d6080416c8333037e054c17f80210a9e02f4186879f06ba26343aa841d255e07844bb827526c10d760f5800113020e3c1c98e9f09661a4c3578373071e0e4c74f8a2d0f3e094c10e835c86e71e9c2df86f2840306fc1b980bd060608021b9c1bf05fe01b21afc1bf0002270c18383031316464405e435d935a078420d8a108667004c00d8081037e0bfc0009725017a07a418181530042153c13a833306ba1674127835f148e0dc44f3435fa9ea0004b9280bd03d20d7c4cd837113510d7e0009725017a0e441c9860d06be278c4e181a901ee1bf438581cb1ed90dc61a496aa86bf07a4ae191f12d550d76009801b01020004b9280bd197a0d741af80012e4a02f41b88a4707fa29421afc00122fe00842a782752e4a02f41af97ed0efa4daa1b8c0210a9e09d40009725017a15043038371283a0dcc4f189a92dc229321b9c0210a9e09d4073929d2d550d761c7839306ba12cc74f837193860ff44e6435f800245fc28197ed0d5e26e44cb89c326d227021aec0011dea0cc2199c41f037d0cc63d096a4865f0c0c186897884335edc7b241bf82a6006c2a080210a9e1524009807d037e086413b92ff065e0c3405e83310b8a3e2a198c2ff0002008400987a7070207d405990bf0c82413a197c0210a9e09dc00d801300fa25f447d897700e2103a171c07111f508660df801b002601f47d7808b06da0c0c18692af0eaa23ec1cf8071071e3e0a0dfc01b002601f417f821901160c0c0df82e30d8106fe04581e91f5e0cbc4de8903017206fc06f432f8036004c03e82e3843a094a10cc2190036004c03e82e313020004371823300021aec1c683931f0a3e047c78f5725560b963278ecc85c7006c009807d2bb5086610c807111fd0866038802102a6153c13b890704c2086216ec7770e9d08661c6838f21720edc85b41dd877643620dfc7c5112a51444e1415380a20c0c0a981dd037e086214dd21b1105086648181e913861e7c9b188950f8a1b0406f41bf80a20c0c0ee89c303ba06fa100c41f138d077617f805103d20c340ee815b80020adc700821d02b5077600082ff056e1abcb28839307224e444c489930e06262c27282cf06ae19b4995415baf4a072c010854f04e60cfa0a9c051061a0c0c17f800102a63ebc0ad80b9137a260c10e82b71c01056e0ad80510606270c0ad80510606240c0dfc0510606107c4e3879d03d214bc44d883925860dcc4a892a7139906160f980af2545056e0288303061a054c17f8001056e380410e88fb083e0e3c1c98e9f00020adc700821d0d5e004c0ad9511130212cc34986f30ed63eb20adc5410a9217120a9c2ff0002054c35781852ca2056a0c2c0b5000200842a7838f072202dc05c89a12f4a0adc100415b8002054c357838f07263a7c0d980b507224e4417f818502b61e9ca0281bf03ba02fc4c189bb0b7e3aec37941dd80021e9c4d38977130e13942df92fd0de6223c349887d268a268a0dfc9a9016a50140df415b82a602d417f80010042153c1c7839102b6077447f97a5056e06fc100c1cb082e1ddc9c041dd883626a40dfc0bf141d06160008021136a247c05f97a5056e285c0e581bf1c01056e0a982ff000200840c2815b135a5e9415b80bf0396380450881bf919a1ddcb658346830b000435780b5071e) (ReplayFast.packedGroup 6 0x52c4194321840e080c1908e0080ff150c2a8807f2806181c157437d840e080c1028341067e1dd4adb42af840a596a03fc2af00fe006410180111b9d0abe191807e81ab07d49fb407f8a861544102807f0c0e596a03fc0d500fe0abc039840d080d0abe1be88f880ff0abc06a8011003201fc103801f040a103c21280b31e82109c19f81c127b9109e4a980a112091096103820519d6004400c807f081e24140b881ef242a107690d87910a5d103e0b8820506a209847b940d58022006403f8171055e081c102891d01aa07bc90a87c124fe103c67589ed04c24f6c20c8a14881f247400f8205002202cc4b880a11e811036103820506b60d444bd8ceb128d0abe52582af040e08141ad835113c233ac4b2440b846e3dfa157ca4b055e290c203c01f00224f7c0598208855f150c2a8862b0be6181c884417182e2080c10294f5055d0f0eb9583c2880716b431b43c3840e0c9416682cf0d265dfa157c171055e1084101820524f10e4e3c99738871f13cc967438b83d20c34027438386920d544a9437d80e601d4478437994060d444e7437193fa0d244f2435f83da5bca158c34d2df90abe06886272e01099e2a182030a961714377825284cb09442e2417182e2082e102820907ee596a104c20528b505c60b8899d06920d5c4cc835f136505c61c78995124e08244d7830b02e225d41c182070a8615441028323059e0b34947907321960df413e860722ad08260b88975071e26541c18207003e080c00887a90652464447e92e7129602cc0508fcd1fda0b6c7f54171924e0e3c4ca838302e22664474830707160c94119892707060064008820906e2500c1bc88fc84130e0c10290b50412082c474817113320e0c1c7899504ce09941c983c305620abc3dc43c3840e438a1c9c3830723080c84f438b840e080c10290732282432c1c590a8871f0c5c103820305ee0bd43b69798871b1e3c2f987328717099c13282b1055e082c10487b886fb1a641be977e870705c44cc8351069e26cc98c894a86f301ec0378f5a86e325d44d789ab2f5616b483d4171840e081419f81c130360d02045c17101150d7e103820525b90d763cc936c868f1cec3ab873886671dd43b685a506850a6e14d945082971a8c09687d5102e231c0a59231065f1b24087949a85df163c12792be85cb125ca0d42e38bce39f2150c6d30dbe1e2214ad50301ce492c02c805724b1078631e86432e8506fe2b6855f20d904ce355859a825f000438b871b20fd03564c880731239030e27584f509e2335205ed61b25f5022e10382050e3a0d1a028c1471f0d013e3ce9518804b00947cd83b922f500961db83b51f41008610f80c2802707a49a78e2e80030004009862b037d00060108051071a0e3c0128619071a0144876839321e208cc00086bb0dc643ec95582e520b90096193800080432f344c0805121e6094465e401b83de4b02009c00100260c9c028838f21de008400d800100260c9c02883b521ed00860008013064e01441c690ec80370004009832701aa04bc028801b0042153c1c68549071e0e441c985bf0dc6271c045915b03c2288c8bf8a2d148e04cc1cf8a111f5e26b411890ab0542121c2708025272209cc51c90cd009e22344b5972b0179013e09789c706c2014414a888d13e6013a012c2a10002004c193812f01aa1b8c2a980252b8d0a8600080130b7e03540f08a23148e022c1938051071a11cc092916112d66094279850314a107861c6800100260c9c02883930116457406a86e322c616fc8b5844d127e0784523408b8002004c06a86e3064e022c16741e1825e271c02895ea809f013c528408b8002004c2df812f138e014415681e1144645fc5168a47127e1a9ca1581eb103621e43ec938d076e022a0f0c001002616fc06a86d70dc601441c6838f072611248b591fd03c212b4523893f0256575a0f0c393072204bc012855305864e4415689c700a228b47e886a70266385206ac013046604bc02880010d76154c012838d07220e4c8e581e105864e4419380d522d241d48af85bf0ada00f41068a2d1fa228e43f884490d26109c451867722e1078600086bb118226040098051071a0e3c8a19147229209441da914c81ab0144000838d071e0c9c8b2408b80a24fe2009c1bf01aa0bbc150801b025e00041c68013071e022c0f0807f066626020f0c01b0a9208bc20e92ef03c20b8c4e141e1865e08440f0432f85c626a20f0c2e313520144000838f0726283c99c88090faa205c8fc8a2b0d5a12b449d812b03d2053a045c0bd0116006c2a4822f00020e34009838f065e240c03f88ff1302078410886ef1ed63dbc1da8f68865f00043d3801b071a004c1c7955101020cbc4c04333865e07860288f7c81ab004c00d80d500fe2604000838d071e0784197c6ef22190786009801b01aa01fc0f042ef854204bc4c6897905de23ec0288925025a510c0f387d51126262c02895e12b4214a44c980bd09c24c64c0b940712910bbe492812d00a2262cad082ee85c7014410042a18542107c49f8075131904be000831b025d0a86150832f12490a8603a82e284031e7c9c4412f825e0a844c6893f00a2006c2a0838d0a92004c1c780810b8a01d41008f94854304bc20f82a0865f01cc47942a1a5920786028838d071e5ae20adc3b71a1904be0f080010d5e0e3c1c98e9f025e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc043858090e7148c1c3925f146116062908525113a16042e685cf07be38a2392c0390b3a08343f987f10f9e228c71c810f05fe22f422484e10a4607240e8852502fe1cb40d08b8d16e22e0459d81170cf60c6419383230e4a1e7c43948ef8a46148473f94f31e3523ae45e810f007208343f888a311d611846b748eb917a11242708523090654346b545a1aa4e3712049c0930b42002441388bd0892370c71f88e98472368a43ac7f51dc516861f88009104e22f422485230a42370c6aa8239005605f42d080f301ea21d471848e794da29a42728a6a91c716ac2d78b3891bf157c01d839691af3a4c69581471b4923367428ee29183002cbb748bdaa523942450c3bb0011227e2b4930f2b51223639488838e5a3ae2440ca8b09de2a5a43cc7790ee259aa43ad4f31c9521be43a886f1d4e37346f58df690df38ac144886e90eb35e46a38d6b04fa12fc6a7486f9bba12fc6f0486b9dfe12fc7874861824a6032428c17f1d5920ee2448b7d08fd209e2ae85611bf52096a938e6c90471e449d44333862e0ccc7d682f90ed65e6240dc5fb0c021252408c5fd0c0a183a405c3252099202634886810929201e12a80828ff303d4229842e8fcf15a422b87290f6e23223f2c0a1289d1f8638895788fbb1ab437a47d38406095c37282528f9307bc06e47c18f3618da3dec7db2e791ee6130880b11b91da632090be8ebf15bc303475b80ca3b4a3abc1f3015e143c3aac66f033d1cee04c85e904e51ce610792bb0b1e5aea39bc0cf004d1cce1aa92ce815702aca57473182d24aca392cc3516d6557c64f470b968a2a945b2963b16d11c2663b8c01185e218464547078c8e1b4e3be876f0de5054e2c781528b231644b86400180025f82344c0010d111b36000980e8d970004a1840e180020382364c0012f611b0600097968baf00042eb443b800210ea1edc00107b51afe00097808d670004bbe46a780025e8a0b5c00102d51a8600097028ce30004941466f80024fea316c0012d89185600088068c270004982460f80025cba2e5c0012601169e00093968b4b000483f459f80025b4a2c2c001163915fe00088508ab30004a004557800259922a9c0011c0515460008f228a9f00047894549800251ea2a0c001291914ae000926e8a4f000494c45038002505a275c00125b1133600092648997000491644c98002421a263c00124f5130e00092168983000490c44b580024832013c001004d12560008558892716aca4c448d840e080c18d8e008873234c28241cf839e2042218c1e52b19109e0f289f085631e4c158402180ee0082212c44b15c9103e3c9949c881b18347ba43098d460c22203c35929450f0e3889692872307c4bcd438383da434a1bec5712cd107ee0fd8f668417155410543798f3e5a021b8c7112bdd0d8e2b4975686bb1584bb242df83e2297a166c1ed2ce90b063cf95b4855f140421c4263ac82529210cc3530fc1085e0f7959084230db4413420b8d660b02104c60b2b8507ee12090ac8297077c94a411186164eb2011c2192096417411d8f56803f15942fb40118416008c0b882610022007c10280af02220a147e74111840a414a011c17102961834008801f040e081401192dd06c6080c057851329123f0c08889e102ce106c28c879b13ba274c31a80bf116a22ac432927f27c24d549ed89d904f209fcaea8fc11f8e26dc26082df0b95052e0088207040a008c96e814b25160dc20a5c41f0023081401180110c06596a03fcfcf04f23efa008c01f00464c64008407b8b3a013a00dc79b0035004603f814b00f6006410180112d1901ee03d897e8297081c102802325ba052c10481fb069227a2104c07f040e081401192dd0411052e03f8207040a008c96e814b041301ec1a4897a80f70064101801100f5052e3cc82070406082410888f103d20c44b3a8833118e052c48095d50632243ca4382ce8423084417f94d8842305c405b82032b9a0d72104c79902e2080c48b893d016e07b418883751066052c1ae89c500d657fa0fdc023040e1a34045c327059d01ee03d8f8a80ff081c01197ad0d1a0b3c377820520d209e485d401f80fe081c102802325ba05c41308953003e0044105835504f209fc4e7928b01663efa03fc207040a008c96e807f03f6022c4e741fb840e081401192dd003e00440fd80b3084e3f3a03fc20500fe0d3c85a41fba516008a03fc1fb004605c403f89690c1a08241a48957078641341918317124225b417f8947129e084409686a32ae5082610290b480ff081c102802325ba500c03f895683f708140118171003e00440598fc303f6259447a820912d2085c30182051faa416210bc023040a180c7f842098c1a1e6c9fe928c83f70d3c104408b840e081401192dd00ff0e0c85a402380460fdc15740238412008c03f8207040a0d5c1ad837919d6255a011c07f040e0814501802306920d544f68ceb12e1008e0b88205004626441c8821113960df49f289ec804701fc501802305fe0c6419384068047081c1028171081a09844f6833f02ca098c0118011059a0b3c04586930251022e10382cf059a27b40458e1906fa272c03f8a0302e207ec1018a532f160c1423e914120e642a48aa9151042e15b46f8440d80fe280c1038203040a426c86190cb05b6272c1908a530622250a203c9cb1286294c0f487992cde) (ReplayFast.packedGroup 6 0x394445e84490a4614842b492471082228c1d9814301de111c2a386490a7e19dc35d85c70466368c6e24143917a11249238841114621143e8856900761e0c0ec85230a2e1484292848f0236050c0a2817d02ee05fc25c86bb0cee19ec154864d0c961c9c39484271f6e30741688ca68767491c41e880d01e60eca1ccc1d7000e1dfca9382f905de22f42248d8d1b6a362c6c2856905b60e64ad48d80873319442918521107a21043fb880d1146086c3f18677046603bc35d971d088d056e71f88bd09c2085424382130732056c1db8cf482b7001c0ad952707d603cc1db8d0687d714c41f588bd08921f2c41e8119248e051c69e4531917a11246838e81028e123a1f5c80d117a11241f583b38ca20ecca0743eb876e34f21d9c569248e123c420830b29f90e661cc803b006233d21cccd95005a345a1c4c8bd08923c1408b80f510a1085672886e312c1084ebcf8dd92f3e3afc45e84490ada368c0038e512f3e3a3c45e84e103ae148c3bf8521046608d41208e091a363cf4177805b05f24ab4a9041419b8637fc11a82148263107c04140939bce22f423e88bd08922334765404d83b2075c0e481d111ad001e003820f0262024c0268009049a163c0a083990b8a19041c480930a46149400383b302823bdc2b5820f009a002429886bb117a11242908ef30e520fac45388a30cea084c3278e6f29e63b821f5c57d0126148c29280070766050477b8ef30e52083c02680090b1e093409883990b8a18ac1c4856b0bee0fac2e78edc8afb024c2918525000e0ecc77981411dee0e2409888bd09c23afc41d803d0c921f9a1ccc8bd09c214fc1cc4531800e09340a08131117a138496d971d073315cc41d40938262001c45e8093073214c42be8f2f07de1ca4795457d917a001c29881310a4614941d984e1091220ec6a5853f2e7e3e9a298c20f0f0e1de43b887392d761a6ca374399800e04c43b888bd0d261dfc378858f064e024c2708399107614fc42485308733001c0988771117a1a4c3bf86f10b1e0c9c04982030ef20e642e2857d058a54bc298866b103515f645e86930af914d62c785c4812722f427081c903a221e42d08093021e05fc0d08534812704c46d285a109c222f443c877903a204941628343012614d22d0c1311d5d15f609888bd09c2148c290966305a914d629185250cca2e02298c4e1111a38b21c4c1311bcd050610787870ef21dc439c96bb0ae21b94a374131800e22f427085230a420504098824b0a6a016c6a584b92416121c2238547063608ba098c007041e15f4004804d028222f41c48461077204c445e84491a7a34942ae864f07e233bc1f783e11a721ed468f4389800e083c2be80090a6201320a0c20f0f0e1de43b887392d7609349ae40078a46001c1c48de7028200242be8e508283001c45e814108ea09961f783f11e560a246b74141800e050411c852304ca0e2637384b884cb158445e84491b463b2a0fec4e51665024e290834f06b61faa003c093000e07f41c4856f117a13842be883b0a8e0fdc132458189c222f441d864908923cbc765889f1bcd09960ec81c9083e09940764389871214942104389800e19040494215917a11249558dc31b4638fa0fec3ef000f024c291852503fa001cbca8ef6800f07f40038093117a08541c4979f1b3611dc77343eb9d4e0fac71382831ac50e2629185252f2a3afa10ac1fd0126148c29282150e525e5477942159b8615ac45e84492b522104451839503fa024c2708213042a15f423f42158a461494a9397951cdd084e2b5954483fb370c0038093042608541c4857d070e22f4270883b0c9207f42c38e1d1c0e00f43f341fd8ad607f445e84490b0256a476b8679117222742e785d11d863a9c71245818ad61eda1c4c093000e370c109838703fa22f422484e11c3e3cfc76c858728ce56a441e857d107619241c4457d8a46015210ac0930a4601540038dc304260e1c0fe88bd0892138441d8649042a519c3948e1f1db2161cad4883d071322742e785d1102908564418f3e842722f41098db108ee3caa109c8bd0ee21de4270874b0a461484292821308ee11846da8729042a5d2466542159b4212fc10a8d9e84271dc43bc84e10e963cbc29085250e523694a9782132e9221ac10ac3eb10dd084e291852119960f844354007800e37ec6dc8df70ac607fc0bc827d042637747538dbd28ca37641c385870fd2210c14192471a8e0fac6e942139bf609f40ff8df7042a084a13ec64f0ca216846f042158a4614942be858707563762109c38902f237ec2b1889d1ce905e62e785d11bba3a9c6de4007800e159c2b58f3e800f001c732408787e235ea003c10f012622f42708523000e108c02a8482800f37fc0878093117a138429180070912015637784b8800f1dc43bc84e10e96024c3928e5f000e2acc328828907e235aca938d56800f1ca411b8233021e0bfc45e84e1117222fc45d87cf114a0a2410980070a6e17dc31585c90dde120ca938e30800f5e7c45e839903fa0154003950b07d6021c2e7889d0bee15f491040878a4614840434055807207f445e84490a461484292811b1e0a05e443980551c8a161c44e85cd0b9e0f7c043ce7129e63bea02ac08728f21ebc02a8d1a842700e413e88bf0f9e22e44068729046e07f445e844901e61944a07811b1e0a0854109817910e6)) (q (ReplayFast.packedGroup 6 0x43c6a0865b00320fbc17b841f002216d417f9533296215cc02183e10c8a18fc927807d00b2082c7cf90bf0a9a09bc0cf86b905ae344c23484a68417016411182f504161dd424a85eb056e09ba2c5c64b20e10bde2b985c10a9652c4021864d021e006421080770eae597c6a097d307e21bac2c585450cb60bfc1f683e101ca19ac17b82fb0b4e072c04d82b704e119ae05e866a80674194835906700663efa375c65b05fe4fd421046c1898212b234dc16103a119deb9297bf0b9119d635f84d68ba31744a6b466b85fe084438541ad98a2534c0d6465b8cb6199612880188cc75ac489046618ad64e4a32dc3f107de41da326d4b107de0fc42fb847724ad192e7f48289227d192636081408bef3ffc7dd828920391796917805700f9135683190b904f63f721efc5e507bd073e26a81ce8033006404141458d7e137208dc367025e056a019c0f502fa00cc0a287cb02350066a3f8043083e47cc2b985c507de0fc400c805b002e1b2c2a280151f3d174631c94f28b47218c93045a186925ab22c8c60d2105161eab392752e31030606580c108411606a6f86688afb1e5c0f780732fdd0b3603781e7061a4e641664333856e0cca2afc4352c9505b6134816d278a415a2abc56f2d4d018e031805f028514c632787f88a57063c0a145258a4a14ac8208457205914ae225844d2065149681f90468a471c4c3a74521812e050a28bc3190aad086e074821a8a071a7426486590cb618fc322815a89935be434e4007800e1d6a247c0070b210a56003829483c3001c0f042a1800e0a82241c0072fc91206003980088df001cbfb4447800e1d02213c00724510fae003970a8767001c3304399800e5d0a1c4c0072e1d0e1e0038f6285df001c9a442d1800e47da159c0071d5509f60038f3a84cb001c78e423f800e198a11ec00728d5086e003852a842b001ca404213800e140a0ffc00725bd076e00388e083b3001c95d41d7800e47ba0eac0070dd5074600384c88393001c91c419f800e49aa0bcc007245505de003922682b7001c3c44143800e076a0a0c60f0de9024e003875b075d002600382030e7a1d0c2fe92bb0929001e00480071b8636b46aa40878a8e14fc2e2404d82b24b8a015c65105b6503c9128d96800f001c1fa8e548013001c1f98e54800f00ac45e804d08fa0504b5d8009000e11240438dc91d121584474408782820134b5d802b117a11e4004823d0125013601581770a4612e40038141001233042c082651bcd00ae0a188bd110a021c0a080092d7608f4674802b000e22f422485230a4a01340ad8ecb02f2237c16d883d0fee086ca758ee682b70504003877f03ae5aec10782fb2a6a001c0a087710efe1be4674802b010e13840e481d10a420fc41f0819f1ade21ac0be8b8706162d22043c1410012001c45e844909c2021c744855f02b61224b5d88e91b91056e29184b90282001c45e87710efe1a4c37940878282001c45e87710a461dfc0ad800703b2075c0e481d11d2500ae0a0802b19d2021c45e85210d320494554402b8282021cb5d8009005608e42b088bd08924e4ca6387f301de1f3c2d18388810f0504004802b0ac222f422484e1010e075412181ff021e4f0c2438da3104907fe0a08ce90282002401581d50486021c3bf80070ee21bcc2b088bd089214846d18ed90d8a04945578b1b09ce2c820eac0071c69021e0158007010e0fc46ac83ef05123a72043c14103aa33a445e800900561584224824306ba4f0ca6387f30fe203d43e788a3022e05f404388eb0d8a0fec33d872911dd075645e802b08ee09920adc4752a4500ae0ea815b0282002400388bd089233ec6e48dd303fe37ec1f8827d1a8e00ac0be8d972f8a22fa0ffd4c11bcd07560a0800902b633eca9883b51bb105e645e84e10902549c73b415b8282056c67481770a4612e40a0815b001233a40bc882702ee001c45e84490a42330458d8b211bce3cbc27294bb1d6505e60a08009117a5aec23c823f012505de0a08007117a1dc43bf94fb0de5056e0a08007117a1dc43bf810f02ee056c0bc8cf10de505e6087817702b6549c0e481d7000e00b40a08009117a11240ec852303a212e473b8e9301e604641dd87cf1d9622fca9a8f2f0ca2365a0adc141117a056c4508ec708ea3c3a0bbc06b021e050400488bd0846056cb5d823f02ee12fc0bc86930282002429184b928ca0ee47734179828222f44508ec308ea21aa0bbc00702825aec107852104b62afa0adc141000e22f427087710a461dfc37984b909050516423886703a9050672888bd028211dc23a8143800e0b5a0a0c1411ba63a94142828708de357a0a0c143028a0104be381410286056c13e85691ca2148c25c86bb042622f42248db90cee161c0ff827d0ad20e1c45c88bf113a210c0bc83631bee0fdc6a3415b9ca222f423c8dfa828b050410983b719f5050645e84490ada368c0a282330482341472888bd028611e40209511028105160a18e51117a11e40038ea108ca3a4432784490a4612e435d889f1b91050e1098007117a138410a84872a4e38fc0ad83990076050c7508e670ca2230c3f38d5907ee3a720a1c3990076075c003877f2a4e0be417788bd0892050c7408e1f05b605141cb856d1bf5051607985230a4220f43fb880d04360acc11986492416111a0a1c1d7000e1dfca9382f905de) (q (ReplayFast.packedGroup 6 0xb5a4c6c5af0b562efa10cc4f50431253e64e843118b51a864a7808328f21a840b0898bafa62616401807e8d43482ca3c832b026201fc00885df16e655bc6c48575056e1a824a7c32b05d2016c1b4894f255a3d64b438008929f0cac02d808302625b5c9c197df0c0e15d49568f588473428411c9060854f52b402d94ab018a0a9a350c2d50082352c4a786a10efa0bf2491d209124526065b9807e82371e9c08d421b81c6086a004c605001100060088000921707a44c247f7883e1fda326c63b0c99124e3ca84928d97528436547178f3a26022c2c6b70b09132e00884ca86831c5c1a0455f8f2a242a0b6c7190abd0326064816c8a471e94291481b8022206a2ffc5ff0bf22626008849483b3083c0ec49878f2a463a4c2c60d2f85099e13397ac93070d5457749818b5e4d0a2a0d6150a8125fe23194da925724ac881497d81a6050a4bdd061222e0a247ed48a7889e229c8d4480d97a62ee41888aba8b4f58542d346258c4a20324bccb230606313a4bbc303187525d66448b1306063102083c10702852566186830115bd24b6008854891ef256458148bb91762b1a1a0c2bf068109de2bf8276919f330c631834d190522863c993b7119d0cf619e871e8f6b23dc16a477380f212d4260821509591b3630a892c84ef025c13b4613a3122284974852480d3130424b806883b716fca6c861329b21e8c3b994970d9a1ed40ed868892e703ac0728142911b22340ad49718f4e1b32218c3530861102e82f840b213d25be0cf82c292db197416a4671827619c20ebd47903ae1c4c6c44695856e57d211dc713125908de08f8123004d08d60e38237047608d467b4237838e342411b8dc68c27184c35583308d071a54341496b841e08ac0ecc1c703b11a0e34184ea92d3315c1a78b6292cf42dc1dd8f7092cb00440d181a5008219ba0b5c16b09b1258e19d93be83c75bac0f149618396026c261495f86920d541888aa292bb15d434e495b8d5e120c470495997820c1c61a495796162c342728b128eb72b045dd8303174d07fe0ff875a827b1adc09e9615262a12524aac3990d39254e24a859b8d6a166a13dcfe920e209ec860495180221a243a6494f89860caa4a6c53b0a8e1a72498c5e704e124be497893116a60d445b5494b8bce056a4a4d0eb20ba0a1c87c49478f4e1b34a4b86470de6185e30b880887131e9c3788781071125165f28943ad5a2f02385c0070e16050a1c4c7a70de25dc41c449419aa2396c1448dbe927f2a7c597955316690e263ba8388927b424c1238f6092770eec7c64939a20e3dfc1dd90fc926f5acc88b46638cc651c4b5983b72db524d609e86b72fe924ceba6827092630d241ab8b5e925f0d541ad834f18bd24b63d1874c925744cc143906892533d5c83183b720c1249e1f7910c924b41b483183b520c109e671082791b7d01fea2d807f050a09fc829403380663ffa491d05f1b4643f2333c667059d246e983891a924343ac7eb828520b9247ebe7905f1fb20a248844653a036194c808491d890e12ea48dce2128ba354248cc03b1ffd203e407910e922f416c833880f20e124560388a78922750b42104873873221ca488c4a102b5243e04b8274921b15bc47d490b8f2e1e3466f49098ad215b4a339098823b051c08e490799b213cc2728b84920b1df43b786f4913f1c5c38d86c8833f0d9c0ad819f113d240e0908026901f36a440794c292032fb4566830b180923fe241880891fb46bc8f448fb8906181a47cc41b18f119c6052867091ef535c243471d8e3a55da47ac7a30c8d23ce2ba8b7291e34944a0d48ef87664ac2383c7a70e0d23ae031822891d307641c341158ac20452470c31b10121bca117c05f045d1e0e00a8782917322e4b7383bb1ff9235e0388a76917f1abc18d8330917b295c1818a6e91770c0c5d6464b8ada192a45ccff31ff20ee47a448a788b21492450c52508ba462244fc71709291e0e0058782911b4f8c35a8494842f565410b84e519252216a6a8c9e910712ec7d3480d985e203464b4881950629fc54295b314b5138e44084e309ca2a4243cc1eb14b521ce1d9848690df1a24369486ba5420ffa431c6bf02d61372428c2750a9a0b0a424d2d52ac90b4e40482d28dab1b54370815a90773d7c7d342a5afaa0a92413c5df0929209636d86ed02b520563168750901b0c2c57e47f986b62c0a3fbc1612c311ebe241860702c21eba3f5d0b109711fa65b3834f18b51e165fa830315ad1dce3b987850c8d1f8ebf984b883bb3d743f181dd1eed1f8e1da83b71ef11d5e30786f2804b00943ab91728f9752cca5747b78f121dd419847b58da6527a3d7c7390c0d0bce10781c7047e0bcc24184948f131a343c3c7a10e991e0e00b86a0834307340e281a083331dd43b586f2832706640c981428eff1dfc1ab835516f51dfe644835b16c51de602e8f5f30051dc6a1d835506ae2cea3a0c56f0bbe1d023adc13f02851d5e8c183bb1f391d06303836b053e163c2e087398c1e0742393c74307311c961cc84948e17127c1d646eb80864f42335c58d1b75196e20c83aa8c9b58ac2a7464b88b2368a2f5d24f10051796927944888d3017453143df98f630ac1858af685ef1ca4397910a841752c410586930cb60bfcadf864c85eb131c3a5426f8c164342111c6bf07bd082e1f88d4105ee107c02185e50c9a) (ReplayFast.packedGroup 6 0x27be8309115048a3e024f6c191118127aea0d924329dd279e05e89e692fb4ad4a7c854702890bb603182ed12f9132e99d8f5f09965bc415149e9a0d644d41228f8884531ff4114963900be105a4f3c20116ce041c9e9455f8abe1e443cd8ce28e6f032c39b42dd8ede0b724f2d52105a903c63b680f093c70e942cd41978c1a182c5ca4191832e06440a14911aed6133c48889da8137026c26049e184fa4b424efc4c70e9d2776b6389a493b70ecc95a49d9a6e22fa24ebd1e3234e11348db49d39f623e942268faa917b1db445e4131a9be19a409849cb8b5a49da4e3cba715822f845dd812d0025261e0b384d892f30f9416c496d8b5a261a45ec7750efa22323c0c7750efa1e0444645818b02535a40ac48f09291fe6334896d08891f965ba80a115191e263c48c9906b62d923c4c35706aa2e323bdc1ef0fc91b1e3cb952b0f2e1b1a3adce7d2cb51d367bf90fd076e43fa391c4c70e99001e00381430126032c0134095800e050c04a80268c5b1e8c3164521812a1482385c00f2a990b4638582d115491c2e1aa87f88d73127435c468f88ae1ca44dc462d80222052240cc3f0606321a1b4c30b062230b2180c62d24c5075e24c848082a7271c0a981d71c021e9c35786f30cbe03dc0e986f90386072c858836900220c04491857509d6125409984190e150c063d386af0de6197c37c80110d4e1a3c25941d7a51e271c0a996e9083e00444a386030832096c180893906ae3d5445e875b03ae2adc3c880710e451c7e1d284b28b4b0d5ca31436792f232621b2cc99069231ba168c357156108d619d871e82a7271c0a987a70022380415d85a5124616e427582d10bce596a0a9c9c713963934371823506ca16fc20f8e33117a19043bd836706ca1e2418089d300e22adc0a98e36917b22f453849d5a21644243949104939727544e3413b8276272a4eac0110c7e16fc1fd86d70236109c371866693a7343c69d872b1a69199e333899e939f12bc4399436939b3f941dd8f44938f094c4e349b9937223224e3c9c707f612e4858928f11a5271eb748641138e5ba24e5c0cf2cf5272642088a31b65271e83b8253138d252ea68894b1a91271eba886111cfa50b4ba296b8938b0284108c211168a2a941858b689387166c40d496183a625824e0cb2b04c22cb24dfcbd517722f3c2628a72937b119423182d693770d6c1a88b2c9373495400f45e989da334a111c47308e20b5a04cc5e90132088c44641fd89e607f24dac25307f526be4d78b0306a22baa406c80d26262be41898c86933f0b3ca8282d691ef011416b455b8ae652e2180c8f70602156a38fc5e70e3d0bee7af82fa8d570fbcb88447d88fa267a2cac58d082d01468798051202d0fee4da85950d561bdcbfc86930d1a26e45b983fb2e2126e6b888d6124ad1aae4da892b215e15bc10286aa936f09f424a45958b2a0fbc6f1859487f70fec4fd4595ae2226d42e442fba1620eac78b859505f526c631389b0936b37e44d197109367190492b49a38c8224aa49ed0f3127a090c4d149b181a20aaa436c58f10d926be1ab834915e91ae60ad848f0d7126b67c68f5705123d12355c5c905e21aac3af49ab8bc6179c0e442c382060b0a4d4c1772bf9269e41a88b1133926960f496749207049c48149a384823ed24d0c4ed152926762f98632933718349e94999818a57b24cbd28f08410d2e5ba8c830696318a4cad67506ea4e5466e498f8c1a2ff2485c54d1329229e5a58be28fd317cc64c41078c1a182c59e40299afa00a2081c103020d184e5ad87e88a4b184c292845b114d22ee48588ba931b15d4241873d0c0d262e807844b2029256e3d086f2927f00440e846d58bce178c36a492386d21abc241490b8b62263464d48bb931a2ef2378c7a10ead1aae30788d48d431e843a74301861a0c04574467b968e2d8c5538b7712162cfa223c161088d156e45d88f68a834cec95087fa86831abc2a0433fa99e56148de42f18a8a14f42e240298052247a169c05d28790a9e3ba876b0de109ee885900d08ba43f211cc73b217d075e55c8ba306062eda0a9cab5069a2b1a061c0c3177255645e74131868205a419f40c3975e2ee41a68bd481032ee45ea8359166100a609880290ade020c0a987f728f2262a014c6a10106593ca3c8029010222fc3d0833103ae1aac061408180521a8404194792c9e04c4b6b80810187265c03f4081a8f2593c04194ad00b6544495f822d12b60104bef82f105a500a6041947907de1a8435d831b01861c8434687a102c24aac0eb97d310065b0c11c813300ba0fcc57d8081203e00a41cb8841114619ec13d42398d420fbc04180c306361e840eb947902c25f4c40196c32c9e08e4b5786db1a8618140e84239afd2020a0ebc08303ae0a9a061c6a106360bfc04180eb18e251e41f781312dae5fac1f983e5257e01fc5b98d890ab618e40c28abd04721dc449f80c3124508e64c8823924120ed44c79062932f177c40188090da65f4a4adc05b257e08b44ad97ff0ede36249b549958a7e181a11cc2392229238e4718b8f0b622cda350c6a101060a3ca3c89849327149c15449919fca41b41429106931f0a147e5492188ca164a350c6a1131e234c490498f8d4259144c887eb0d42561c1b4805b0012263a4c8c6a12c8a1fac09896d70d42020c02d93832fbe181c2ba898fa55a)))) (q (q (ReplayFast.packedGroup 6 0x21cc4e1413b892e254a093c0810d5602541f7863d0c863e2c09383f3034a180c3b88938824f0b5400883252fb212e403f85df12c6180444640bd8fc6443204ac2570d56020421083f307ca0fbca168095024e1bb418d901f0bda069405e867b2e4e1ed2093c2ff03f1025619284bb0972121c24b910c81030fdc355807f01020f9421083f3058a004404a812701e22884302813b062e5c8c3d2822909721d3c31184c682770f9421082ff03f250b418d8228824f025404083ef07ca10841f9801104fe0c5c1928229097612e4092812708ca04ec0b5899111c614ea13fc3ef07ca10841f982c5021e0bfc0fc831b04523e2ca168939138e4efc3b88a271436264429d82c12f22049422b83bb279a255a0fcc8a71321025604083ef07ca10841f98011064e0c8cac084b9024a0484093846503f21cdc04a82dd082e0e9c1d2849f1206025c003409583f212e42ef83e508420fcc00896d712161eb414284132ae20e9c24e815b000e05ac19e40818c060fcc03f83ef0bbe020419283270636025420c8285075a03349f7409587de12bc1429213092e3e2c48889be81030b1400884bb097204940908127012a09fc18b8a172baa07e4040427f87de12e424584bb08ca11242ef863d058a004419593dd038618043c084ad24265f547c5880e812b0fbc25d81270242049425c80110646095c0fc82850103292c24f80948017247c13f831700420fd43a983f1015e02b4008841f1eb20cb47c5800b203e020213fc91f00420fc407180ad002209fc00584bb125509fe19581f705aa0a3c475827f2cb515eea4a9116868741ac89b82891fc50cb600882d50af63d6415d86ca842b16bc6714021864e29441268215083e5ea401083f72cf21d7cbe982c514710086528841f2f52008410dc75b123d008610a8a51058a106c1268233083e0314be994f52a1e1ddcb2f891f2aba086c19683431182072c22480212f2a122c3c38465125529b63098b4f2f0624b2534cf5f124d24ee49d911694bf1834a8349e78bce09ca0c8c1f30346047c0918190842b0c9c528821507ee107cbd4875f07e61f2c12696792fa64a2c17f859d0bda106c83e8917817a279c5b28b89020e013a10ac91f14a209344958011097602b410a480f865a1e1e48b88cd21ca203c88c47658eca55ea153c01119fe0a9c408878694b70984636413f80ca04fa3f1c3270fc65602528ca5108360fbc527825694a3095cbfe8a5094af0244b2d4a5194a2247a51bccad27b63082496c92d16aa0d245b0492d869e0d5462a472b86e25b5c0a2421587e2002e07480e307ea1224243821500151c961fa87528017038c0538027001612e217bc72d05ee44fa370d1370e5644e211ac23f046a056a0c8c92d03211b562bc86e10daa1c924e9d2a92da122ee24783b090f328dc59c408194ae2ee45cb8b3117a2020443c48a79176274c4534a57adca396252ad41124a1294e49b96dd07765ad2528c3f12219293e7af910c921324248424a4d9dbe48fa525c20300ce009a45cc629127d21460d38523277d0ce637185c883bb0774012427f812e040c19c885083bb077413f88b894931e042564a4789ce35d24d8ca2116e52636a0d82ab13625972462c7750ed62632142c8c511720a140124a4386aa2d4238cd485254209d438c84d6947f16acb6349d38b6216bc4e948a78402229a471c5e90b62276451f88e290f3183486842df85be21e251ec2df147a079c5414a3f89da13cc5ec42ed8022130c17682fc947b0b7c43c8afc81af06dc06b41bf837e41842b09114947755248364a39944201fa13cc2791c6d21e60f78878821b0044013810d01652056241881493c7115c225912c81a7023c06946b98bb61ae424149d78aea25524c9c5190a3a147c652409b81365c5a4b8d12908a244e2488c91113fa0eec4eb48ff8dba1b4447f496187e60f9426c448d92c203da086c66f02190bce24682f286830c6c1a049418022264a311c62313c5246e3c9973691c3246c4a0454b8a9625c2413c31900511ebe1028826842f1e4410b4069883e1eba005c00b00d10bce35788e0840f081c17945038ae2140a2ebc5750bad25463d0895093af275c89a4a3797ba139c5f14a27944e4182519c6390e2250a46c444e989d214fc95a45e98bd22e2c5c984e5170d1e163c28c049463182c605409b8396074c04d4a2f86922d5a516c2dd2c3128ae15482a5039a4aca108c0bd042128a65ba820116c5289e87e82851fb52896b6b890b0001288e33781a28bd317a427984e719b528862ef95f5277d25b63cb896c943741c488582851fd1274e66e820119351e063b6878092fb3ad48f080229223274c7dc446788ce24421accb27155a0d6457f4229a4261fec11446cb8a4e0ae436544e9a9f2059c4be44e389c613a250cc2510051285e232911e942b003c8e34a139f7e23347ed4a118d4604b49194a0f864e00a204ac097012927364e68fda9417132ca774a0988ae2332503c24d0a69132e99d84ca819b5c1406680d1075914eeb6791348997132c7af853b2b15281639e874307d5280eb3b848893ff073420b44e989d22a322f4c5e919c127965f58be309e62ce23dac7b50c722792274ca9b09d22a52488c3b3122127f68879119089a444a4fbd6cd089e5b8a4b6c96d0a5d27d61028221053e1ce24f9c4470e8e1e024f8c3e50ff5) (ReplayFast.packedGroup 6 0x2136531883f80b61a6a407c575091a28123e5c56f2dae203c2e041918f9652ccaab8190833b3524487819c9047405c22c912e901f1ba436b890c8fc709641fd46cd883e1b3455b47c98bbe148413a47bf8042097223fca0308fe509cb4141bb8c1a17cc0dd46cd977a2eec5db81eb2f05160e32785828643004434686cc849301d40f4879d0b5e092419047b5841e42c23c3c8bd09491db62bc84751ac11d6e1258028823b090408e47598b1a1d562b895148883172496d8152805f15ac0178241041905e62c68101252e125c220853f0e2a5e5420981788e9701046f64745849e00a239fc0690105045e91d81168e47177ca2a95e28d8315c437184710d825e22384c0110f4216dc2de872281bb03743e48a3c8ddb1db445946cbab720caa360c7450e7e0e644db46b9883e4b6c359c08302a51aae4c687fa85df00fc07382ee8d5320fc1cb469d93fa278c4b8469b84aa00a215dc5ab05751a1e0cc874a8ce3004433892028cf70bec74f464d8f564c32317c517010218bc28b856f0aea09542a4805b099b50fc16b433b933e0b3c15e833b099918be1fd85170105188e909910c8a2f15bc2bb97110aee15bc20d925d2d5d068e31181a28247048c28b899e8c4752cc2fcc5590051012e091804a8a9309741fd448d8f4615c439e85f90c761c9c4db448b8152130a1b0d0f520163f5c87690e1118643ea179c89f05e50d663c88823036e512a194c20f064e096a0edc32903b50c86186837485a700a41fd42bb86222772104c22d02a50486090879b2b9104865f0879517c5039619280e5041212ec09080110a920b1401481f701da0a3c25d846508f211dc22484b909160fdcb2d880f299508266fc841f00520c942e4971081cb0394022891e81cb00340208045034e2612034c0690836082a034c06904ed026eb50840c80d303ac073802901ca464403b806920fa0fcc4b240698bda00a407285bd0b6e093c2ce80690136082431794f0841317b40738029232201dc03c841f00220fcc1f288631632082440888e10d35082607580e7083e2c9c623896506b1026e15d80690bda0b4c07580e7005203942de91910b6e093c03b80790b3a01ac20f809b064230c40088361025a106c1f983e50c4631e443186ad192208243268c03017e123416088492c92043c3aa8b66891b238449f4321883e039c1818379111e106c93f8c3904122fcc9ed825f00fd08263fb97d2813701a42f68029049e167404d95a52fa5026e2ce8029049e03948c885ed00d2026c2ce82d30bda01a415d841b06060824a7842bb81ce00a407285bd0b6e093c03c82511c020c841f2848d05761eba317c6090c1a182cbe9841b159d188e31194f10136182430697d31599188e20f8c8d083631e4426839f0eb20ef204dd5c30c125f4c20d862280d300a4072824f04a201a41908e0101361ba449182bb0d91026e014824f04a2039419080e700f20f94246802901ca16f42db8251083e1ebc2ef86a911aa1d7a034c02901ca0f9420d85b700d23934317801111fe00a40729191002254cc073824f00f2094420f89052fa6026c384462f805203948c882d30a0a01a420d953307ca17b4073807904a21674035841f0f3a004433d8b070c1618bc457884f269a026c58a467b805203948c882d30a0a1e74034841b2a660f942f680e700f209442ce806b083e0c0c61b860b0c5e22bc427934d1886026e356809b11aa177c3af4505883e4eaa034c02901ca039c36b88e10dd216f42db801100d10b4e0148251049e03942db85bd01ce00a4119841f0a0a41dc4708b7321da42747eb82050f5e177c408867d0e72106c1f988b921f60b4c87a829321de1efc1b14209841218345f74623ab8608244c744c9929e2d9a255c6ad0d810faebd697a90ade5ccc359978481cb039413bc0e7123d039620d820b01ca039c20f97ad2f5200a41278251046601ac2b78b2507e61d7c82684ab04ee09c49838973254e1c4c83e83eb0f161d0cb22812b209a17b420f84bb0972126c22490b1090e043c2648625035a21244cd9783159d132651388cd20b912ae073807e893f15c426443ad81060fea19ec56f0e725cca196c44b1ce509fe3718502827f127c09f413b8a260692040c3f711c20fdc04086411e1610841f283ef027615bc50383272f5259e4b99942d0b1a105caf6807e8277155c2e486ef2da102061fb813b065a020209dc0810276283c2ba82cb07de1084a8f83f307ca190c31e8955089259142318083046609fa09dc08102760cb6ba0924f285a261209dc08107de004421083f30bf61804321863d141e5914ba084b909761e04196848710e604ea196c921287d0a16a3b96ae812b125c2cd408187ee02042ba86ab0dce0a1418c83232b024d4c25c847508c61a1c12b809505d31064527409588421eb4b0c860707ca1ae404a42858d5602049a980810d561b9c2ba82cb058e05ac0f0869d089211d4238846307ca17ec20c82850dce12e419595d51ebe383a142c01127ba12e40e18781095a3d7c7c5827f944e2334019416b8aea260205ec3a5095502061fb8080812b1fec20b81cd038a074cbd788e881030254040841914d1020604a86ab01020fcc1f780bd07de0f941f9842105fe08a418b831b05d2229c8284127a1d23dec122905a812b1aac04080950c8618f4093832707de560425c83f30fc6)) (q (ReplayFast.packedGroup 6 0x1d0c7c682871ead12d611980291f15126e13c856f0dba1b442db84830d1223ea06bc0710fb21f1c06b94428903028459b447f895e21fa1b4c6e52cc10c1623f836915be0c1457c447f89022c42223c5670ac244ea21bc7f11146160a07fc41f01fd09e613c88e08807010423983eb942a04a21eec4971a410ebe034807c870f107c2e4800a870b5c9c2a583aa86ff03d4526436b8ac619e4985838486830d6cac7433baace224c46387972b661a8ca7693fe85bf49fc409921c854f359c2f9878f11590a963ca8402852b0904a6340d181a21aaa139c6410c5909c613c829484d3279c9c240eb89de03aa05ec6b50179032e06583dc84970b7c51e4079883e01e2059c045016608f60ca82790a5508c64e784888133081404c4211a4e626520fcc23312f9075e0eb88ee838f141c519413f8022288a082c31905f647d2031c20f038e0e1c031834081ff020432340eb83d64f1a06cc0110479025e2b988e304160f842ca40958102152203cc097005201dc03c83f3020a1c9c51685df01d60fdca3e83ef01b2025409f82712faa0874110833b08fe03fa09fc02900d208142bf8819092a09542cc96ae81b3041404b80950e4e00a412583f3145a5f4ca2a9644812f04141f9813f012e522406c413f812a1c9c5b981f9054e4c1c09f80210bbe266411840d996e61c9c09f9307004202540fc82a70bbe266410880d90463200c6c4828f0d96070407640d9812a1c9c5b981f9054e4c1c09f80210bda029c04b885108361b2c06c4211812a440a0fcd3070e4e04fc0108b730fee07e40ea8535122107e69838727027e00842e4413f812a0fec5b985df040a04fc9df8a21057e0fbc24a97072e2104fe10285df012a0fec5b987f7260e1444110841b07de0cf4083cf5f2d5d041604a851681db0fdc076409591e604140fc8029027e1d6c826907d012a0fbc03483f70e42031439385df040a17b420d87790c0a0fcc37884c7042212e4083849b14da44047ec90fd2dbe442a108c36b0bbe081411089f51ebe000425d84b9086e29220fcc3ef027e02541028741034f106c527413f820a144404a4105812a177c3af8b730aee04141f9841b0a7603143bc8abc820b1384b6b85df0ebe0254062836b11e61c9c2f683f70836041406687791ebe0ebc24b81a70f7e3e2cbe99643290a41f4366860911661dc4b76410589c22dcc2bb85df0ebe0254062836b0e4e081409f8269221a00a4075857f096a041c0a1810502ee121c77a413f827e0bfc5b985771216177c3af80950e4e36240068015221a00a4ae5833a827f0f942708b730aee177c3af80950e4e04fc31c890f09ba25843bb959d054a06643ad910c827f13845b985770bbe1d7c04a836b11e61c9c2f688b31552443430c806b005203ac12597d30efa18243b781070f920dfc095907d0422567c8678b64820f03ac062836b040a09a42bf84b50ee625cc08281772f41025647985df04be17b404a93070ebe2dccb6b8273277e1cec2bb8015012e0fcc31c841b075e04fc17f81f900d655bc075897302562af44598aa92b3e08445b78b8d020e2d046b3880527b50846acf81df029e1f5c3ea88b1106618cc4d285ab2b322d342f441f98bbe2dcc2bb875f221904fe2ef82730e4e02549df80152dae2dcc2bb841b075e1d7c886869b303e08c2063d6fb04b9025604a81f9042218142ef827328f21c9c22393bf012e007439d930728aa23cc10285ed14421c4c3a7878b05ba12e425d852320fa01a40358585057e125409f859905ae26f4063810f08ee29240958619035a18944c888492f0616ac584413f897201a42cd813f12e5025610881f90c0a12e425d85df04e651e40348727088e4efc102824b05ba288416282bf092a02541f7848684234efc22387270e261a820fcd3bf0e26111c39386a10e4e23cca2a8447260e1cec2ef95ed277e148c3a38723038608443df88d303f1084625c84bb20fa17b42ce856f07d616542328211122d1d1e2ef8273012e56e49df44c78f02183c25c4447ac624c1c22387470bbe08143be86b5098d23ce0f985df015e0fcca3e47278aea2dcc2ba85df040a1c9c34284948e4f15d42a387430e7a0764490872700d226c4163869a8e4f23cc3a1873d0e4e177c102930704fa1a24407492d8b925c1cb9947278e4e15d45b993070d0a0b1c0b0800914562882393c57516e61a343fb87430e7a4c1c2ba85df040a1c9c446800909721f8a490c0c51281244638982a5126106ee3c781ba898f1814263888c921b1764314490785fe4a7a481c323005123fe0d2877e81bb07bc9cf80dc900f201c12d48eb846600a2474c42703aa0fea471c4190415099630d826489ab5b0c51d83b509a9235688988cd20d5081e9288207216122f60e982f9045d036683e8b5d125a2d3c06c86129173130452448b3920e55f2453c8a707ee295a453c12528411ba627989a08dc316fc37485b713be1f2a2cad60d0b2a17022fcd64d28410bde4ea82f70dc1150e5698b2326962bc224fc0a9004d111612d8a0b00490e6e014815284f3534413c43738dc6127a091c12308ee0e6c2a1823d87da17e4a444123808201f402b805908ee2854094924f01064f441cd85430a7e52dc0248ef5097612ccac08123033212ac1b9823d114e1112091cef52b02048a453d23d281103ce079886382fe014e22c803b00a5) (q (ReplayFast.packedGroup 6 0x146c28c84f6827f115c22e8da6825b069490192cb14910326038862d2746052203bc811066101ce0068a7d15a2079c0398171019201dc5ff8303061a2fc45cb86af027e3054096859d0b6e16f40a78c1903a218248538c12829f04b42ce813f182a003453e807717fe269c1c9412d80ee2ffc0648ad106062fc40968072827f01dc5ff807315a203241818bf1061a2e5c2df812d917e30641ab96ad182501de06482ff2a8e032460c812d18320bfc03b8c12825b032409f812d167d04fe17f8296825b304c3c88ad1001a29f405093a08193304c0648bff001a29f4568807300e20d6460c812b2e4230540ed80831f0e00340398c1314fa2b440388359183203245ff812b2e4230540ed808303ce05c477a812d17e24eb43eb87c5256e302413286152e4504b618f8f7c825701c40f38893112a1f543e2814f036e18b2081c3252a8d03261008c1280ef30540068a7d253e4cd459f4073982e2b440068a7d00e2079c03b8c09182612ec03987970a5e4ffc5cb889317e221dcadd8105182101de20c8c15182e16ac609800d14fa1e5c9b188951162224c463884f03de2b4425d80712fe20efc1ce807702ba30448fa8bf080ef003453e85ab0f2e1eec249864f133a4e841b5863280e7305c609800d14fa15f41ce830917e216c403981ef0f2e2b4425d8313246e47d4608400d801a203403b80c917aa040c1aa834916624a9c5d74103883e2f4455d8bcf03d2228c9b740c9979e2aec0f483e880ef107c4068077161e02ae65f807b861a080203bc80d00f601dc17f895926260c3458685af01562c4c4d3891a81571abcb2885a115d901ee0f881e9161901de4069675106a22c441b889706f21c5c20d8ca0801b20340b888ad001a01dc03d841f015614ac110825d0ae2170437190f28157107c05580c92fa6598412b40c9849a5504bfe96d881571b9437396d92e22132c12b8221053e1b5203bc0ab018a1d6c03b9803296e01a4aa096ae815701eca5b8069018a601c30c407b86da0324413830506ae1a344ba400d915a20340b8800d0156031403d80210eb6039c15180d980f2247a03dc36d20fa107c0649559143e28745868cbf21f60dbc8798833147e12ec2598817250a30ec06c860900f61b4a06cc12d26d65f4c03c820f21f20b8417385630bde52d432886a50a71032641396ad116502ae05581f3001a0314064821f06ea0294a09896507e6247a064c0c52aba590cc0190ff2826036403490fd076a441a055c0c502ca040c10f80c90155040e062812a801b03141b6800d11761dfc081812b81920dd429580770041040e1b6877f03e6031415197d30c4255749d289af033a504c290810f00d604ac467879f10910036062841f041e088410e821f04d607cc0818375001a007413680a502c604fca09875b03fe267c29f85590fb2247a2acc90b123d0dd611b80ab05ae15640104103841e088410e826b043e03140648165015707cc11b80ab05aa040c013426b86aa0db43bf88c50e26107c5bb8aa7168e1e740f4830306ea170c419807904d6205c4a891b916f123161aa8a2e91770314be982a300f25842437c86f0e7114ae06297d30a560a8a459c977161922b6609880d2d5a16841ab835517f230649538b3e914720dc44b8378911b12ec1fd4873883e01a401085c8901b20344398af92f82107c6428c8303d6106c63a860b2f0656c485385f3112616746448877117e30b42d7938f177231fc3568386901b2be4406828f28ea228c4468c1291470a3c9458c19083e17cc60a488d83d62e5c189841f12da3052406c6bb15f2107c5ff8c850f2a16ac4068827185a568c46588972ace320a413c0c5043a0c64ae097d3054601a443d480d95f2107c4068bb90b9201d425d916f1f6a209c1954873990e0a3c60b480f8022203a435c9c514b117a611085e8870f0c9c198427984f20e1a161c2790585099613c82648f9709e43e5480f84f2203a0c8c27903211b8613c86e082f309e40bc452184f21482177c27905dd1b0613c86c0891b09e4246478784f21e1a338c2790ce1008613c8020867b09e419e427f84f209fa428c2791175209613c89a8801709e4005423584f208d236ac2790da9205613c8814903309e44eb42ed84f20bb2409c27913c1201613c89da8fef09e44f647d984f227ca233c27908cd075e13c81d6846309e4118419384f2064a003c279000d026613c80988f9309e447747bf84f226aa081c27902051de613c88fa8ee709e4462476584f225ca3a7c279111907fe13c81fe8e8f09e4439474184f2209239cc2790e71024e13c8092891f09e424741e184f20782150c2790541120e13c848288df09e4237442784f2109a1d9c27907650e6613c8398856709e4159427d84f209f211fc279047d084e13c821283ab09e40ea41d184f207420e4c279039105de13c817682b709e40ad414384f2050a393c159148d1c8ea23843520911b2e12e82790e460814365850384f2140a391c3fb0dc65c74bc446cb93561a0436446b5a01a441487e864b20bd1aaeb6688d48d1302bc472467988ea4ef2324cd4910d518b60f393ae8bd35d1c4a0400984f200222cdc92f220516561e887fa8b0b07a4bdd4583a0da0a1c89d457f84f223a22bbc1df2b5d152662685ab0ec914ae20f8627299221ec03482548a471be42de86488a2f12bc52a44c79efe) (ReplayFast.packedGroup 6 0x4de02a813707a2386209bc41107c60dac08781ff07a210441b5801300aa1d9c28d81af037a1d7428c8a35083610641ea82cb152a33449f98bd91dea12b425d81cb038604dc371821304b907fe02a866d0a3606bc3ae8519094a21fc25387750396136c0ff401387c6043c02a866d0a3606bc3ae851908da11e41b592430026104423f84a5094e1dd40e584db189207fe6698aa1162d004e1f183e500aa11e41b5851f0a3614646538a0d02da0dbc3c081ff00250dbe02a85712afd004e02a846d08f20dbc087836b0a3e14646559243186e10840098c7705965542009c51f0a322c1c18181b900250dbe1b7836b86d60f444c9436f8022015423c846d07c6147c28d85190832329c0b6836f0ae210ec2c6878686df146428f841900aa0f8c28d8ca702da11e400883e52afe1e04a2b872286d7146c28e851919910c3e1a995e886130b2402a42a1876a091e6a98e3d048e0154a5f83ed07c20fbc1508309296e4af4224830f0a3614647808d9d2ec23be2187d76310b2216c6c3821d2eba3c42184c055297e0c24132c2651b5d0c261f68309061e0a246f4821d1bb50c3e79a821d1e0d0c2602a85790892487c00783091bd20a2479a430988920154227830906d61974958836f092e0c3c1dc82890d610dbe1448f2886d70a2478c430f85123bc2184c05519f237946ef83b90cba4ac424b8dd685433ce41448dee848f38f41f08e3d1aa6391c02a83ed297e0fbc72e80550a3e146c28c8eef051221646bf8de9111605f410e84fb08921c8413f8de483ff1dac39140bd87b6154c2a280bd082e292423184bb09a60a8207cc65701f210ca09fc84b10ae0f1a046c5db039101561238055027e02341f68d70811b091c09f81ff1a7e02346bb80551cc6116cbac83e11ac907fe09f824703fe35a40468d7700aa398c1f68e0b1ae107fe02a8247011a04fc6bb8e630a3614646a281ff19da0fb41f08d711aca1ca41e38d6d10b21d2c445817509f507fe123813f00aa11ac2ad8d73011a35dc1f08d65078e5dcc42e413f87e2015604680551daa37441438ea280ab0154184808d1cc6115c79a8de9050e3ac202ac309027e01540188375011a0f9c0ff8f35063e3c020ffce630ad20e5c420888b011a146c28c836f09ee1cb475b413f8612091c0468e631aba3b540ff8ece80ab0c24123808d1cc604fc6ae8ed51d9e01540ffd75907ce3b0202ac13f1a2a0c2476782471aba0154731845b089a3b246c9836b1d8904fe02a83091cc607fc187845708a204fcbbd8d2f1e220daea1f874b047b016402b823c861f07fc184808d061e3cd46f4803d063e0de2187c1ff011a398c1b5803b06de0c3c69b437f84662332187c08d1cc600ec1b7805506fe3ce43a28e1b007e0e4c77882a30f620c3a1c9c05527a10dfe01f8e6300760dbc04683b527a23bc21b5c05503fe0dac0468e631bea35fc67c9767287e349c443805d1b6e1ec41518dd686d70234731803d06de36bc1388d3683ff398c18482471ae2115c1ba803d1a890156184805503fe0dac1bf8393048e02346bb8ced00d235cc7318e0b076a0f3a1c9c0e71a050dfe1238d7101ce34ba0ffc3091c7a398c0ff837f08ae394a1bfc0311cc60dd418f836f06f30f9c780436f8ad20dba02ac309011a398c28d810f06f200b402a81471c7a04fc1db837f0726397202ac379061238f40168e63021e04fc2b4808d0a360e5c41e8867076e11541c98f291de23c6474d849700aa0eec79c43939cc615a41cb884111160c7cbb38f111e023ba40f88f2086f3043c184808d1cc60dac09f803b06ea039c69b831f07ce34721bace630ad2091c0468d771ae20dbe354976686d7091c6ae80e71a290c7ea9e83c686130fd41238d45048e02346bb82871ab50b9e28f8519132610d465042e18a36147428c8ccf0a0e3322151c51f0a3a0e8a136c5f3171109ae1448dde848f091c0ff4265851235fa123c2891b810876044851f0a365d6c12341ff811a39720f8c4970822264a0edc47307662014bb58499099e056a046c3ef011a38f20e8ced102c70ee468a414988ca4a5c24b81490a8e153429f85550756104c39c84b0811b058c04683e51cc6147c28d856903b602240e883c90892114422b885d0fea0fcc09f8f1103e23ba494b84970a8e15541d884e9118107c61da83b71e6234bc39f8de904663b8a0edc3f71aa5058e04683ef07ee398c1f98e3d0ad25dec0e88d6c811b02341f783e507ee398c6b28ec11b3a058c1f98f0082c7146c28c836308ae20f4420886711165da427c8ef902ea076c76d83b71a3a1d2c0b141db83b6115c1b1883d10ce5da477c87211dfa052694b84970a8e196c485408d87de0f941fb8e630a3614640a4808d1d8211740ff408d9cc60fdc1f283ef029202342ae81f104ca02342ae814903e20872123c51b0a325d7a0a4c51b0a32357422e83f3248e35c4420888b09f205fc6ad408d84d6091c6ae8d651ae615bc32083f3248e35c441e8841108e222c04681491a9a1c845b9424784d6146c28c82471d8207fe1f992471e0207fc420426b88ba099622d83f31d9d091e10e856903a1087628d851907e65d8cbba8ece83ff05f4bb641f188ba07420edc51b0a320d8c22b888883a35d8c429937682c715a401b8397107a211cbb18efc82bb106c63d414f829e33e41238dee829f090c1208d308293))))) (q (q (q (ReplayFast.packedGroup 6 0xee4bc98ed0837301541648e6a836b0fd476741af87e2004a0c3c01300aa060416483f11cd5060600983f11b25000e0098003089606041fa8f208303000c2258453030203e443888690fea1ecc0894181802606041fa8055059239e20c0c01307ea369a0bdc2c91cf50346bc980548007000c41e88450f62219c3fa83b705460ed4bae817a8007146c28e80d1085a10ac0018533072d034643888690fea1ecc1db82a301a20ed40bdc0bd02270ed41518055022605ec3718f3d1b0611e425d417b802636ac70b816981ce349a089c2a3076e33f408983b51a61044e02a85710dc6032c96d8d3719f208cc01e96bc81a321a43d982a3076e21c43fa8055076a02f40688d3119fa15c437180cb25b634dc1198565272633e2068c03b076a21a43d988710fea03446f780290ada0356119939281a30a8c3a280cb1192386a065c3f7002502f66948e110e8a3c9201bc4532eb9004e28d8519002602f45c1851f194e354c20d80a11529004e1238d5300aa19b43b1851f036a06bc0de875d0a32034427083e307e6140428380d52722032c0098ca1198600dc631841b083205ec5468cbf0e6a236c46888d90f8e2084458833704be4cec03992770776037a009c0131b0e035406883f3048e0e546a9978f08a609aa065c0d10a0e14041f980bd0a3e147428c80ca81ab0344283850107e602f428f851d0a320354065cb7f16de2dd45c680cb083209b206ac0d10a0202f46a9851901aa0b9c20d87e4806f004c6a98247006e367418f8dae81ab03441f980131aa6099428f851902262c1c6a9817b01a2141c27087670ec6146420d841901422a6c1538a9881a3034420f80bd1aa6147c28c841916de028454440d1817a091c1ca805501aa4dd41e8841b07fe00442ba87730e5650a426b81cd1b1219742a9841701c2034421a84a11baa1de43d4892f02d103463b181b50a3a1464633977715263334068932d183503862ba87430bfa123c24a40d5817a354c28f851916de2c1c07083e507b20354141818105ce1c6471140e18a3e146405e8b6f01c205a20c0c0130226361a0b4c013048e0e546a98ea9201a364410e8eb081c3004c6a9817b0302369a06ac0131aa636bc0be8f34817b02f4009963e817b02f420c8247072a015428d851d0a32035428485130a1e33246688cd5196e03840b4827f0be63ce4bc783b5092e3bc20b4c5f31e51038600985f31b5d035600981a48197004c123839500aa36bcbc7843d1e520f7413f8ef101930ed479c40bd8a36146428f8ca7002614240d240138026091c1ca80cb07fe138402a80c905c219740dc92b501aa004405e8419038e146407087fb05925e440c38b8d16b22e240dd8b4081c3032402a830901920b840098247072a032c1ff84d101aa105402a865d03724ad42518143074e104c23384e10836004405e8419038e1d9c0d781bd0eba14640c38b8d14d62e249f98b3501c258043d483770a0650fc12e40e18ece1d8c15340cb80aa091c1ca801301920b8432e81b9256a035400880bd038e14642ba83f312ba154c31c82cb0d5a032c0e6816f039e105c3d483a72c02038415040cb80aa0b840e382cb0192004c1f9863901aa004432e85750aa6091c1ca81b9256a02f408085190bae13741d2876b082e032c0e2821307020dba05ec65d0a12059c1ff85750bae480c8ff83a5017903560e3805505c219740dc92b50192004c0878247072a19b43b1851f035e14646508caf02d2077431c83ff09ba0b2463085ed0ed60b2c9288c3704322dbc06a8c77160e0c1c1a688a0843306bc3ae821883bb146428f80c900aa14245b78309030d05a628c851f1942015432e866d0ec606d40d7875d02ce05a45b7830f18c1071e02a82e10cba06e495a80c90026091c1ca850b0e220dc428381cb07fe15d43a185fd038e00443c08495102a09f4baa874b03b90b860878013019206e41709391048e0e5402a851906d63cb426b84d9130e0ffc3ba876b0eee07040e580fd103212a43738129070201041b7d60105410dae064801327221d9c3b1851f0a3213842838509030e2dbc5c68b5908322e241a882a6830f032428384e1021e354c02a866d0ec6147c0da81af0eba14641b581870fbe236c39a8caf0836028454d436b8192141c28c834f06b631ba170d39100aa19b43b181b5035e1d7428e85191966319c1b782e10a120daa1b7d3910a32147463380550cda1d8c0da81af0eba3cb44c38ccf06d70c3c5bf41b98192004c02a847b08da11e426b84d90eea072ca23899308321dcc23e40c98a36146458b851f194e043c0d781b9037a106c0648a9486130b24bc842a1848e354c7548e831b963444bb18241026f21d442e401380260c24087851f0a3614641b581371942329c1ec83d706de30dc1508b0706ea147c28c8a0d0a36329c08780550cda1d8c0da81af0eba20243469791075232bc6308237061e2dba150c519026e147c1b78c370a36329c1ec836b00aa0de416583930dbe1b8c58383071d1a0a8474b43078a3e1464181830718ee2f14ad5899687270dac09b85190026147c28d8ca707b20dbc61b84bb06f3147c28c8247160e147c28c8a0d021e0dd43568ee50d9e0edc0208d2886eb146428f8cad00aa19b40d7875d15410dbe1b5830900aa0b2c92841ff9ebe3a7a09bc36b00aa146c28c8411026e0f4470c8e9f1891) (ReplayFast.packedGroup 6 0x5d40df965b012202c401380ef025a014c2c1813520d6218c8304135850e5afa029d10500a643f2096cfff203a0a1c80640db844e036a08fc0bb005201dc09d811d859604369a983fa817701dc05d8749021a069403f82c9017601dc2ba873d0e860044b028a21023a056c3428526823b177c2ba877d0cb217a43d7410d87ee02ea085d3e91295000e00192228213000cb0540bb80ee1a642899423017609cc47a40dda03a116489b40bb8212247c28993eb00ee1a3498c810b01765814b2882bd0592252418280d50ff20f9c28540bb8216247c28993eb284602eca0f80dba996596a05dc10b00ee1a340689319049602ec06d90eb2d5a189206dc66d0692036c10080dd18524b4a06ec58715b5036e6368df3184d02ee085891f00ee1a3406893190176083c4a4809d0c4a06b452c85a90f36037405a955d120102ee346809d0496220405d8625035a56c42d4879b112a03743e280b901b601ac1ef810d0a821e145f695b315990436032825c8217247c289807701a20b1c16596052cb63d3c0d092a129960244aae821f0162043421087fb2d3224aa084c91f00ee1a5c6b040bba6a643ca047c08f12324182047c03d0072403a03bc5130ea60b7405d80d1021201dc00883f723fe0f9420b808f04aa097403384cc81770344210807700221e8c05d96252a3502ee3208300811f17f4301858d067901de05d8125021200a41fd808f00225ee403b84ba811f04240478029021604ec3d183fb024a012416781530b1e047431d823f0bfd047619084ba82175ee42b78109011e004401483fb010e0bc42ab851302760494024844109661e8497a812c8213034404097b8817704ec047c513011e03440408752811f023c16b819b023e0494167930300521a84446408f802204240e681c50162042c05d808f033608dc078805f0b4d042e0588109011e07140e680d10022042c0cd811f058a172c078873705d9042e08481c5039a02ea084c10b11ee0044084810b0cde122c0a1819505ad042e0848011021602a411b410b82120b5417582b903265c4c008849e8213034400a813903261d4c040810181660b5a068c0af01a103564fb898b2d9903460f980110a26068a065c3270f6d02f60b38860806f00dc02ad061008f0a1c87e40378b1a18fc32280110ae60fc420c92a92f2a5d1400a849d02b6067c9e78fc2802715c41cc84948007393c0dc8003027e01542b8858d0dc617040848003002204fc2c680550ae2004c28f851b0a320f9c20c8675194d000e0018013006e0344001803701aa3baa01bc0bd008e05a40658047006e02f403580550a3e06e4080810b1e623a5c78a814f023a112c6d58479026a3c0c20897cb04b22f0a09ac0bd1d2e04746d58055084a05ea085c0d5008d040602381010179032e02380bd019604061dd8dee819702f40358037019624f417281fa8197011c01b80bd01960eec74b40cb808e02f402a80cb02d203e623183dc8197011c05e810102163b8c3f883bb103e3c946d58e7b05ca04240a383151c2d011e01b80bd00d6015428e80cb008e06e47688dd11d0e3b3c12280f91d8a118c24b83dd05ca110c12c8e05026a39ac16d8ba481f3032c0238ed1017a37441228561006e3a1c08980cb008e3b4405e8dd11d661fb443380f9030d044e0a380f5089e531a01bc037022504260dc80550cba118c24b83dd03e210fc00b810926ae25341d84047808e004a01bc0bd02d2015437381b9059603547988dab006e04dc78a40379bde00dc42d8841065903561dd80bd80aa146c28c8181017a035467c81b9059634bc67984591ce6210444584f902fe344209bc463092e12da06ac003036a390a05ec003002602f468587cd1d1902f60c0800300aa02f46948d1919f2053c0dc8d2f1dc61fcc4218e73065a112422c8d2319e61974a6240bd830206bc05e8de5048604dc00983e71dfa0f1c06a40bd8006004c02a81b5017a366423c9503047a230205ec1af000606040da8dd700260d743f988430376116405e41bb8302237c0d741b58f9a004a0d7c00300263bac3e68d308303000c009805501960604a6087cd1d790606065801300aa1db468a416987763c920b1c8f1141504fe0018e42822706bc71e40d187e23af205ec3f51dd101962b896f6800f019400b8045031e0654003400381a202f400183b51e4903561fb8f2881a3000c065c1af1d9102f600181af1d92004c1f380cb000602f442588571e520f1c77e40bd8b3a000c1db82a301790326407873d039102362a785712e66023424a400380aa000c23180d1002603541fb81af01910356009816901ce058c0d780d51d8204fc0da40d582d2058c1da85651e060f1c42e88550fea1ecc089802901aa37ba0b4c169076a0edc6984169835e0742064c0c91da9000e0d780030026015476283b5076e3c5469180cb1e7a3c6470682a31096215c1e383e71df1058e1f380128007004c1f88002808f011c33c80548007000c02a8ec902c6364c23c816882c706040018ec9002603d4bae88690f660a8c70281bb037a3b440738162837b0a8c70281b5037701542b886e31e7a032cb9f8d151daa3a1c0a38dd10ace0a520dac2a31c0a004c76883b91a2a5d0442641818006004c22481690302113c0da41b987ea004a0b4c0031d92004c0dc80f910d21ecc1518e05037605a468a41bb80aa)) (q (ReplayFast.packedGroup 6 0x30e3aa800526b903068588225040d02c612a8d2704b902b61f78152814f0bfc94f88d281331e1456494dc812b1e640a640638c0a17f4437405f80f24daa02cc05700b21fda028c00504ad009e031805f00d20fdc04a8027009724a41439470804f025403180e9083e01a402880270096172463880e302c218242ce839d2a1e41f43c482d105820ef4853807528d10256031806900a2009c02f83f520be102c87e910b14124412031c02700a21624034841f00965b5448f404b8042094a013c16100be1ddc3b780690406558c04a95ab0096018c062829f043e02c401394b3068a0262013c0e9015a029c0bb802681630254034805100420b5a031c41b00d2558c20f805f0b1253244868662809701a420f805f0b1207cca92841b2a1e34cc05781cd0182012c0314095883e1624b6a956300be01a404a829f0cc50266497874c812b107c17885892889014602f87770ede01a420f8369012a0df4b30809900a21a4c05880e901c602bc41240518132107c3bb876f012a0da4aa880692cc20df402f868d016202bc02882d1220502c6349868d0c3e178c2ec85e10ede55443bb877d2966555c1ff81910a2a137c05885812f9a166a058c2f9020a110a04cc069083e1ddc3b780952cc21f4c2c4880880bf1624034841f2cbe47cc02f87d310120fc42f1807e80bf0fbc20f806923e60fc420d805f004221ec03f405f883e0fc42c486290bc642fa003c00700be030a003c05f07e2001c1fb8707064e107c041910c80bf0fd41f880070f4e107c00880050c7e037402f809924f248bc0e681c505de054c2bf86d9025e252a04cc3f7083e00442dc85b3000a00a42bf87750d7e0264117831b07f622f428b94f30966229c243405f87ee18fc1f8800700be07541718a0f0cc5017e20f8419000a18fc06e85b307e2017ca9686fb0411017e002841f002202c405480f5084e0b8c1cd886d00be130c08040f5883e0eb206ec6e301b9034e002873e818700441fb854b0f4e185c323405f80be034a059c6f303321abc4b540998f4e004430e930d20ae046c4a5401790464442009c12b0a51001e08580130dce1bbc20c83f70f4e0e1408580130db61b9c37783f107ea106408c8017083e11a47af801109665a641d48099000e230204cc3f72fba1e9c00882f5064e0c9418d852501321544323409985fe026415f8f8b0185026600884eb12dd004e085801307e210647af83f70f4e004404c80b301e904661fb87a71dda4aa4323410b88323d7c1f8841f08d2054a009c41907ea0fc43d3841f0022004a059c6e52a66054a009c3890b6616e431f92a92f2a075436c801300c257ec35f8015002e11bc059823081eb1a4435340dd8dca0eb204cc3990cba186c5714093926609d202ac057082d00de002841f100d00d61f69136803f233488b4005800a268a009c1cb03861064049400580aa00dc01a80050b7616fc32085b50466004431586450c7e042c009808f0b9a026400f906f1ffe11644dc872f20bd007e31582330c8216fc01a803700aa042c2da80110c7e191400985cd07323b8c46687ef0892037445297890e42007a04cc5cd20d644dc77187ef114a1aac00f872112fd015601a864100aa41ac89b82872209015601b8035000a16fc1198099119a407c02a869c8133190401b80990c563d5c837907100621a3c29b87e680ab119425d40378c82001401b9116807b1d1c25d4037800a015201ac0050c8200d41fa897a806b04e42398641006a0fd42fb4035806a04e42388449000a1904119803d12120fe433083f50b1500d63208005027211c422f8473089216fc047906120de3ffc8389067119220f4433959b0a6100b688788cd20cd003e466897a800b00141f683f10c820d0a002c3f10276001422d8137005a190400884e10b7616d411986450c7e003c08e90670b7e566c00280f50276193c08f8137005a116c21788710fa201c408c400f88c200d409a400589c216ec2da8011001e0fc409c84490c820044270813b0cda0c0402483950b7616d41f084190cea405480e8fbb2026193c01b87290ac6173c25f800520220e84654413b827211d432083f10b1504de1f880990c8226b208fc3f10c82107c00884e1027211d41808137009216ec2da83e10cea047c0d288e6827316fc25d413789c216ec2da8011001f118490f800f0c8a18fc09ac1d70f9211bc0a28499039d047e3748a9709ce2a6a08ec11d1fbe0a24895411d8cc21fcc3e787ed10ce3c2422a84ed2489026631f864511c6036c12782510b7616fc32085b50466107c08e90b1083212ec22495d3023e41dc85f897b013223341ff8fbf0a1e21aa08fc27105ad04762df84b8821711e42df82730a05036e20f80110dc615c4336859d00d6286479e979308e2118c23c80db0c8209cc947810b013a00fc92794490342092c53184b9245e01748588593117205b434f84191292296431286c70f0a303414d82171109042e320891e81b72864a6086e30ae21ae2068c6e306fa5ea4be486c081770244a2440958ae209f42e2407783b208b2029c0bb00ee0344008868d0052014c06d809526a601da06dc73d0e8612344094053817600a403b811d017600a403b810d0a264facb2b811f00a6042cb2d405380ee0b1c2898f4f27d602ec346931906560bf4b0296570052047c34b87a3098e036c1f891e10022) (q (ReplayFast.packedGroup 6 0x37e05c8013016a1c8406980df28d200a40c98f7e81bf02d456180a517a25cac59b834117c102e65d480b501a629dc56181e7014a2f443c686730326065205bc4f50142577a05ac0b5177a2fa40298b37014a05a45e840b597d21e94081801306f60bfc5f48053166e02945e88be11586034c3cb819327d902965618be102422fa405b926111221f6c44988c70faa02e405a80130f22034c53b81ef014a2ecc1998ba90d462074185832f031102e605b80b502422fa45f08bbd067e571205bc12117d22f840698a77016e13145de40b797c204845f4879101a629dc05b8907166d02de0718ac2816b02d40908be901a629dc5f081ef016e107406f40b781a6064a05ac12101a629dc5f08be901ae2cdc097850f036e02dc05c8b9b178e189c0cd84e517b64dd41e8923d027e2ecc4c386fd073a108c21a8bd72836124441580b48337034c53b812117c22fa406b8b37025e4b3cb958bbc81af13cc06b412fae5651a2090cbe101a629dc00881210f4206fc5de8053166e12041aa872728a62f6c41b8711025e1f1c9b380ed286a066c5e341bf820604865618be10242034c53b93a100a61202069c0d3177a4fd4069800b1779034e5f080d32c7a5ab2069c05317d207cc0698bd1015e143c0df834d25462eca0dfd6ad17c1034e5f08169166e16940694169a5e62f82069c05317d102a6054927080b30164a1f40c98c82247cb2d81691cfa034c1f880c882d3596c0b4813a837b1cecb29805483771834b7641b9883e2b546018311184503c607883f30dd906d64e882b72c2e08948fd871b05e5066e1578552832b0c2c508418f836e4ca20c4c30b0aed050e30786f8815350949bc40a589e602840c4408b81160fdc495408b81160294259408b8116029605788a6811700440cd818f0152022c05282b3046d02a6022818f0022065425d80a90982050c0038421019e08da05ac0b50366499c15541af8cd20b520d2d115201e4464850802b21c9012e0d286ef009619040d741a5809619040828a1901931064ba28065a8e224a4143874c80970194377804b10e60202032c6ef0276596c0d286ef009621ccb4b891280971bbc2e4823300222864165806501a2032448f83f100961ad2064c37d01921f2a0d7c13b0435069673e891e828b1d0c0a241a38f2a272a0cfc30d0491022e0e1808a82cb002c33b412f8d1604ba09bc4752f25010e02183ae826315bc370412b86da0842092c7a10d0d022e0e98670806f020401b8165025500de693803701161d2c0408011008200a434d943f07d615bc3e5840308f203c43708593097100de6938081006e00a2045d43f024a014c040802900b6022c34d800506e5022e014805b00ba005409280810022010425d84b3095604c409b808a82cb493c401861d2d961a6ca1f837d0ade0164516412ba87e493c3c18802817b0b0c16a401b80420caa009cbe30026006c4f28beb167202f45f3841f14f2035e3bd926103661ef444840bd80362fac00981871671006e05e801b02422f9c0098b3903ca035c270887926ea2f24bc1852f0bda226c318883925862efa06bc01b17ce004c59c80d714f202840cf8e3a81af006c0908be700262ce40f280d711364c7206bc83925864a2c5df40bd80262ce45da834f017a5ab45df40bda516004c59c8a790142006c09093a11589006e20f8a7900262ce405081e508322f24a1a87c5112a006c43c85288037180c3d187110a0e1d42009c013177e014c1fe8bea8027006c5f38013052d006e0d1801b173a1a2453c879b158a02f404e93a0817b006c5ce868914f2035c27084ef09ca2f4c05e8bdc81af07d4943835126124a7c5da876b2a6d006e2f9934b15ce2ed445a8165112e006c53c9489158a13840f5852c8037183400d8405013a13849ec401385fe2b140098be3035e2ce420f8a7903ce04ac06b852909e22f4a009cac5083e245417f8a79034a107c53c8ac503ce2ce40da8bd317c613c400941b5958a107c53c891517c60d6434c8bea81af107c53c81e7035e2ce405080d7106e06d4b428bbe836b06bc20f891514f2079c3d58be302560d642948beb10f2180c1e141af883e245453c81a597c60d640d1c05317d5067e48a8ac48327235c561418786b6079427985f32e361d84997418186ae0a420bdc0912ca905de4788e0082db41847ab83bb20d905a62f185e703a904a6002825c81fb0f4c20b40ed8f4220440ad40e5907e3cca071c12b26c5032e3468709019503669fa800b81c601e420f83230052036419285c9062e4a2c07e828f1cfa151411583f1096a03944ec800b125624e449d95430e5e14ea06cc0d901c70c8c48180e32dba0c9420f85c92d6a42fc1f883bb126d038e48181f701da038c03f40fd8b06441a07dc3eb025203f407d876482cf10dc33040db81b60ce20a7c5710215015602e805480b311cc02c414d8892407c965869c82671a143a183ef0e7a18142fe80110aa61254004874f019204cc34c84b12d5d05161cc8008827f1654210413b8a8a14f408541398f3e4e82024c6e30dde012416b4137888642c4a6b4135884e09f4085412f8f420f0a03bc0770969047e4628968823b1dcc3a1839901c1046e14e8c00823315bc12e410b8b8e00142e040978086082c1d780cf012d04161f7810187e2247a07ac89f084d03a600280f481bb2ca456b934b15e5) (ReplayFast.packedGroup 6 0x1b5c05b87110e26014c059800c824b041406f8125095e506c8864125820a037c45f8ef5070e188a043c161020a037c04380810dde49343a081251c264432092c0870dde12d2043c23301be021c01180b38f420584346841f0b2e02ccb6a811e81671e84059805f0a1a049208fc2230789021e3d081610d1a03c40ad87130e2208cc198880b00a6003683e859d083e021c00680ab023e052a043c4b3083e021c0ad8105029a106c0c181db035d060e33d86668297183404d814a809f17cc3058b23193233840f485ab009d05ce65585f3195d05be60385f3180505a663c83fd1961057e59196ad1605055e25e957503fa139c59d414ba14e320a0a1c5050be60d9a061c0c30149050620f97fb193a311c648413f826e04e40f48542827306ec51896ec826f3264600934b18b104be20f80a50d9a5ab45608bc503d25bca08dc41f2de9044608d8c768217182c3068c0e820f16ac2d7801280e301c409740ef81de03e2001c6bd0d861b1400140ed883e2e441aa8c9c8057406485291390056439a073c8cd1249037e073827700f201fa06dc7a1020d035e2db86d10dba019400e82050f7e148a068cb03030e2a92061c197214d019606186e50ae2042c2c68a1901020192061c081020101a630580d6803b007409b80db000a01a400880d101860274046842101be08e41ff401d81da007406d80050eb21b8c03480110ae2583409d8421082e074c52484b881db036c37184bb089204dc11983e71425007632e86e308c615c44bf80db000a1d6404680690276583407681110cd25f6c398801d02e5044621083d113fe4922076c0690dc6118c2b8897f01da5674bed40ed80a61c2a06dc13701b61b8c2b885c901921102034c41f0dc615c402580692e11035e3ca8636817b0c5c05e4093883e001407681050126012c359409381da19042c780c30e4a10647af87a30c8203b42c780c30fc2012c08280d70276001411d87690c92024c2868a55096103b64d983f100a6107c076952d0832274a076c053083e179206bc641064101ce039805301d901ce076811118c602ac52e8c83151a004466188cf0e0a0ac441b88310f8e21944548b0d00e606cc0d8815f196e04fc09c80d6827f0c9c32a8bce81af10a406b937d247a0f049af8ca081af1c540cc86c9059a2f3a039c11118c6330c52e88cf0e0a320c54682b1105e208419b825f0156035c2f9807306be4cec65040ed94ba320c055811118c62a345ba9373106222a44178821106e1f7c0ab834b03da03b4661870525360ab43f28183021e0b5409cc66d071903b652e8c83015604446318a8d16ea055c1a5879d00221a343f2898328b2138465081392e3e17b407687ff0c4e01ca09cc0ab0dfa06a4582943300e5044608880ab151a2974641879d00220c9c586807126fe2dd40da972d187504460558a5d19061e7454681ed179e0e0c7a58073194250b4107819f1619041e48286f511da03b45d540d7a65a2a32055cb0f027e2ddc0a08121014a02ac06b8cc5151e4c7c3e187d5022102ae0838cc701ae33140a080a5027e2ddc0908a8f187a2c3c0558c85062e0ccc632835302ae1c1409c8cb524a20ab419a8829112e052c65f41398f1a16c486a410781ae05040528b0f015632140838c3d02820294662833b197d041e18b810681af04e4642832501ae551c66341418282321409cccbf027e2ddc0908a8f014204e458741418282035e65f813f16ee048406b8a8e82834e1c663413f961e014c663813f190a1e4c0908a8f03da32fcab2889b1072246a09fccbf00a6331c0908a8f161e01c44838358825f07bcab2818f10910486090928b197e331c090800b2e4a04840058b0f001a331425d90f306260c2c0528c3d0666609c6328b772bba4982090c12f00a604bc090800d161e32140f48cc7123620bc93f813f18ca47b420d8ca2827f14240c2412f990a2ddc1aa96ad197d04866428cb902422ddc1aa8add197d048665c8c85024204bc0c28c64825f00349b48cbe824332142708513197e3f4c6634107820e04bc0528b0f061a0482097c011161e04bc6628311024104be3d0868d019602dcb77412180a62ddc1aa90ea820f551c642410383d6429a054c0a92d2a12fc9dc40df844250b2040c0df010103ae38c816f12c1037e03c80d387ee01fa063ca6714ea13cc53d405d80ba214205cc029221902de387870d0d920662000c00100160202000d547017202dc20c82d3000202e405b862f2c32181c2ee80550836298c5b989fa81730b4cb6b864108320fbc0838254816f0b4c1f780b71b760a1400040b7816e15d42de86f6816f2d340e2972500221ea400080b70bba17642fd84832fce0b62000c11901720fbc00087ab018d02e61f787a900030e040e29551023258b400080b70bb217ec2ef892312f2282c129400187020714aa88119017215142a685d90bf604ec241800112f21f8c03383b1094227aa05cc1192bf2190420c883b02a502de05c808d016d02e63d48142816f1ea40a0408d816e001400896d71b761a0404640b7800a203c05ac0110935029605a8ac3014a2f4405c80b7002619cc5f085a527662ef41998bb2816f2f8405c80b5158602945e880d314ee03ac2d28891177a1f6cb958333166e26ec05b40b9816a2b0c0528bd101a629dc05c801301be560cb958be1166e03ac1ad927d016d)))) (q (q (ReplayFast.packedGroup 6 0x9c2d5895f0135009e5ae809b2d5a296c4b34025883e33741888b1e8037307c6558c9527b64a04095400f80160034bda400b883e009400d8cdf015e2e241ad8b1f03be002c64a8793001e483c41987d5014a0c3406f8075004e1614625831b1f25009e20f8b1f014a01d418680af1712077c06f8cdd0b9216c463480951f3219b4087808104f1002e00d841f004a2c7c00780a5020a037c0fb8c7119ba0c4c00581652dd1009600d800f015e036420f8789083600940b9860b004e16bc3f4838b21a22aaa013c5f317c9009620d878920fa00943ce920f2dda20d430588b12ad22f12012c78901be107c5dd8afd0b5e01d401296d72daa3e82012cbbb15fa01d43c480df1f45006e06c8025015e003c0139261111e21f444987d5030e13cc399841f0036316c0a580a506b61e440828f2718620adc20d804f0bea017c648965928da013438196950892028c087979d084619b4242807b03fe24d203dc41f083631e408d80df191a12e4a41839f063605dc9498f9080bf107c01280af001e009c0c384f30e6602940a5926111261f547938c310036316c15b9790809f107c052811b01be050438e80791f19009e20f83fd16ce17cc0274025801e02bc012802701a2017c558807b16d5017e057800f004a009c83e841f058214bc44a889b116220e496185af0f82182c20d8c7c804f1dc44a14025801e02bc20f81f718e20a3c01280a516762e7c0f2860d13b2429a012c28f03ee31c4057841f004a2e445588b43172607ac02f4025851e07dc638841f004a2b645938b29004e068c19988ab05be2ba2012c28f03ee31c404e828f03ee31c420f8ce3004a0cec1998c52813b079420f855f0a5e2254458809d0836042a04ec41f0abe18dc152821480bf16b49a8402783ca2b6418e80dc804b107c6718b27184a31ccab3888f24fe106c8f68cb0803710c493088910fb613cc9ac828324d1003ea3a8233015e41f4012801b004e107c66f8b89192a1e4c082805f09ea003c04e83f7003e0602007c01b083e009c66f80af1712017c27a823320fa00943c48c95123620c44008105013e097c03c800f0519027e057907d004a006c3c48027083e337c5c48c95123620dc41680a919a220bc41094df18d6237460f882701e21414875405f846602bc83e802500361e24013841f19be2e2464a841b1956246c41b882d0152334441888a9100221945208a452776103c1a387610e021bfc635805f013e028c059828d04be537a059c56b041a1fb4423889d079a0e84204405fa7761c043b0891b106222a41a38837105a02a443287df0f26060472081510ad600e410681b302aa062a013c41b015e006c3c4802520fa041406f805f16ca326463b89f915fa1e3c3058635116a22dc43280b30186300408880bf27c244747d9820f07820e746458935185e54240848c9702b20c9c647863904b20fcc01380f5035502ce00d8afd015e1e2401280df083e03144138c2f2a12325c19391090232289202fc10501be1e7409c920f2dda20d430488b100be24ec319401b804a02bc83e801b009e106c1fe96ad06aa5e0c5b8404fa0fa106c02781872f0631f2027d78316c1006e20f82c1004a02bc08280df01a2052cab283fd0992223c5b3927f10be0d6c0a0841b18f2006c60185a327b644741e0825f073a18e41f983f52d81009605780b3004a013c20f82c101a2052c1fe956516ce05bc4478891112a0d6c279841b24fe1f6c4588c79025e168c9ed83c1050651b4aef8c910242140431c40d1883e03b4b568c9c809f107c01282c1016602bc83e80df0be6013c068816f2aca106c306888f18fa3134081927f2672327c2ce8328809f17cc20f8025058202cc05781372aca5ab4447828106aa49fc5a1841b27b62dc2012c13f083e106c0578789020a037c027831905f605cc2f9860b171a3264868859d0049013e09f841b0be6013a09fc41f083602cc0578c1f19be2e246558c9524e21ee44178c6b24fe4f6c12f8283080e537c66840b3815e041406f8827083604fc2f9801b0f12050c49c810501be009cbe9824d1ebe5ae200dc0af02960a4c0b88827020a037c20f82c107fa2d9c618926109e6224c44788c71042006c2ce80272b464dacbe98c9b04be3d7c9e096d101ea316a00dc10501be4434b88853b1ebe02cc12d95430035052e20f82d1155a2c7c1c78afe827f106c41380af009e04fc09bc2d102bd013e057810501be107c5c68789028605cc66f8c9904de04dc027413f883602bc83e8105083e04fc0a596ad0606290a0a5c0af20fa041406f841f193a31f4442860b214e04de2ce8136827f0b041008c9d18fa30d42a4860b2b7a327c85383bb064e43b209bc0b32e2103c6040965a8187107c06180f1027d04be5738c5b15ce47b40b440f186ae0d92061c137192902de20d8bfc815f037c0578190816702cc06f8105034d02cebe0800d020a037c25a8257016e02cc1fb841b025e06443b840b7883e029408280df0be625141458771015e2732059c93b2275003608280df0d1a0584059800d0a2202dc0788330816f02043a087131262294a043cb9917762ec404d400d8dde1a340b0842701be107c13380b71016014c83e80b30a221c4c38886d70b3a021c3d0800d029617b420d812f01862ec20a5c6ef023d049620d97948167202c3d081610d1a080c09286ef084e) (ReplayFast.packedGroup 6 0x2fc4ab88cd00e2003c88c40018012000c01096d70002105403040018012000c010800b001a00043d6808104aa0084ab1862f144a0122006c00307de008400480810016095417283f307ee003401b816b12390036040825d001700240018021010202bc1f7800d00164cec0668627144a01b435b92510c5e00a41728eb507e603ac11a87ad253e004604c853a801b02041698003004200243fe84b507ee0f941f980a507de02bcb6b8081005255c400681070a76273404c80c700d24dd485e80a11381003603c80a72dd100261fb83f307de5abc55e910d017200dc119804f144d000e008800300420204004866b2cf2023405780e7019e037c0108011001a0026040800304aa0024009805b01bd004e493808100060954004825d00ce020406f40098c0a00840408009028a197c0578627026626c40b14011800602043d0801104aa18142fe8063004e0312008c0030102008405a83f301a20042001c05300420204057860507e6000c3d080c30026256c0089613005204d46738713004202bc2ab89f10a6a167401080810bda008c05281e30c66017c04340138cfa1cf40708132800700842fe8605015e02042e48003096a01b41f780b92836166409e40038042172405780a500260fbc1fb83e5080202041f98021020e02e487b8e57222a44d48928fe508260224078913d06c620f442383cb0ba61754001404981020954a77808104aa0304a0d40438042193200cc3e1012e52c4065804300ae15cc10580190b6e02c433f866500aa012448240b1931202c407e400b8016244a02cc00b00b101ce0058072818f002c06340118022036a01bc00b006d03d6005817a81e3004408e40bb801602ea076c00b0bf1018e008806281cf002c4bc40e180220382072c00b114d037e00584cc81bb002cb2a40d980162132068c0110261032e00586ea818b004437840c38022204205fc00b09c502de005870a8167002ca9640b18022154a042c00b010902be0058420815b002c530407d801601f2054c00b14c9028e0058a90813f002c54e409d80162a6a04dc00b150d024e040906f0126445a04cc15717be07f45ec4095803a26d2049c081119a08cc014892b00965aa2041d05b1f7e3ffc83088c320e101e685880f7097101de0829176805700ac89a40758042515c03b405187ea008402892630126515a028c7a30022167c03a86990d2e3584008859f0d1a014403c407b82a63d7c44140798042009422088f480eb032407f4051800a008447a8005000e106400880210d060fc4b1b8f5f231a0142036c3e5045101a631c826912624ec202fd33f2b61017600580b0807b002cbbc4025883e020c00280110042251c20f8083000a0954c05841f010600140728025000a5aba012c021083e020c1198005109a039425d844901ce25ea010c02507de008432096ae804b009432080810052095420f83f307ee00dc1f780210bf600f411085eb09a900f6321863d0c8200440408601103607843ab803c809f194c3258924804b0fbc012404d82fa116c08b8660804f1cf40ec402580da008604084191ebe02b420c8029083e54cc0408f5f100d006e0ad849d00b9003e2b58166801b0204496400b81be002c007800d00360204086401b801a002c9a9892a801b0034040891f001600340408724801b0b5c005800f01be0fec00684bb023e119403c800b001a12e4826800f08360fdc33d8438801f013c012800f04be02bca3a907d0036009c01095b1040215244478c0524fe4f6c0ae4027809e009400780790016058406282a9009a093401390f28043037c20f805f0c1a01a464b8afd272a16ac52f8bcb0cda22bc4558021118e49fc87995a3053212e43da8c2e80d3107c095882f147e01a200dc04f004a003c12f80af28ea41f40058161083e01d464a8b8919ba0d5403d841b003501ee20f8b1f018a209c154820f04c501d6027802528ea107c1008c9b15fe4e54ab28893118e01d4413804d2a7230c203ac88f24fe51d420f804f0402003c12f8c0327b623e2034d27f083628da02fcc2118020aec569404f80160bfc012800f00f224ac013c11f0975009600780790196002a007c00b004a00343d0868d064e003c3ee810501be0494b684025801605849b58025004e013c10080af28ea41f42a4804d180a16749a8404f801605849b59475020a037c0278c01192e297c026866d00425ae43358610809f02bca3a907d083e04ac0278a3f1841013e20f80af28ea41f40958835116210342ce804d8016041406f96e92e224d4c0104027804a002c0b0936b015e51d483e810501be107c0788f7d21da42cc0138c951712337460f96e907760d5454082610276312c34a8c6a804f009406f80f12166002c0b0936b28ea041420f820119362bfc60196e92c76098409d8c310d2a316a012c00b02c24daca3a80af020a037c20f82ff004e06e40d695f70c260094b568c5b04c242dc7b883b708360bec85c4025883e009464a4027801605849b59475015e009c04c95f7009e01346008ad306223082027cacb17ee0c445fd404da0fa56c444a88b10b4230142d58069016d009e30682ff001602bca3a907d020a037c01395f70c4a266c853859d12ce0a0422240278c1a41f4013804d192e3174853826112cd013630682ff17963134455862518b249fc13085912176083c3f54027a0fa)) (q (ReplayFast.packedGroup 5 0x8e01686970d1a0194011402d804e00043a9402b804e00041e2402780020022012d65b01ea247a00dc09d2e62006a002c0050155008e0029708804300140fc401f800a02b200dc005013d00660028b268023001464e400f800a337a005c005015d00261fa891e8007002c0048f8d20de44cc01482330006112423b801e8007000c89f80091f1a002c899801d00520b2c02e400380123e340059133005208cc83780032276006402c9117119a115c89b400380123e340059133007a448400183b5222d000e0918002801b022c02280852cb500260048101222d0026002806b00160e541dd9471226644ec00e8009227e44ac228906f000a00c400e913f0ad20e5c42287f5005e003c87c400b800a002c0809117001a44ec032857b20de44cc007c37f03190036080800d1275002e8998011203a00347c690f9028e41bc120800f2276111c1dc912107e20fb47f39137001601340be912b227e03bc08a400f800a00347c690f920de0904008901d028e00742b9913f2e121aec007912b08c253347f3804d0069004687c800d1f1a445c49d913b003a15ec837824111990036899800d00320042006c0290466407489d906f007253dc080800c8023003442287f5203a445c8378011003a44fc4758660802341bc80e803b227623ac44c400d800a445c80e9247227e007489d83bb11be3e342248453076a44ac89094e70e3e02ba003c065003a0b4a002c01b000a00a400380c90041001e1f89711004607041fa83e7000e1eac02181f5001a13741f88051000a0044059807480474f74003c00709760394002802109720fc419583f5083244347af84972baa0b1c2434021800e0fc40a980230b1e00840a780e505ad008e1f882e902a5008601084bb01d1008620c83f100f5001600280210036036409440218046006c003800500420fc425d80250f9a280403b828711f9009600d83f10046001412b980b2b023e9a011c4490036001401180250f9a0fc44928233119a011c049402380360fc400282e904ad006e010891e802b019404a4013802a06f2006c02128ad002e1208112801311940bc4003808203ea000c003004200041fb875f0bbe01fa000c021000600042ba8b7301a50006005800907ee0fcc04080010dee0fbc00681490d3a3ad451388cd02d90036005800307ee0f9401083f32dae002404080010dee55c40cc83ef203e00341728497096a03dc2e88361005606944668082801b407c24384d714ba23fc03996ad19023224272853a8017000c1fb83e500420fcc04080010dee1b4c0cc83ef0d760024b6b8029006e539400d94e704664a4425786ab0f16135c039802d0066) (q (ReplayFast.packedGroup 4 0x596c00b800300ca001c00a86cb0b1e035c0a74003923e000c1f88020800b247cb2d80910006003c06e80bb0042247cb2d8091001e0374002800d0012122402582d6801f0014007850f05ed003e002850f003a0014006965b0342003c15a81f5033a153405e400f801e007417f801716063264008809b0f36038a007c01d05fe000c00b800f003e2c8c1c88018801f007417f80170036007417f8017004608040074023800a003448f801d05fe0fc404781750892000c1c8802920c241ac27f88c8803b001416b800d81ca247a002c91f001a008c0138003002e04b40809291011e007400285f3014600a482f906120ce27244644023923e00941f88022804b003448f4023804e247c0018017025a008c00e80050be6028c16a8669097a0fd4014802520c100a6001828721fa2334119806f00523dfa013c00322160a1c8384025a0be41ac0bf84fc804704b4001827b050e4c5a010c939050e05b200fc0a90be6007a00ecb130be6001200bc0170002014c01240178002247c02980b31a0200b4029802b01da02dc0138021002e035400e80f92219008601686970d1a014c01580ed004e000400180050be204b401182330042001c1638939024e27bc07989e880470004029802b01da04b401388d5004624e40bf8b3100a64e1c12e82ff1451) (ReplayFast.packedGroup 0 0x448f965b000600fc03e800b0026189c3c14003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34088 : (runProg 6 (evenMask 217) (s34088,get4 s34088 0) p34088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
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
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h76 h82 h88 h90 h94 h100 h102 h104 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34088 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R (R Z7048 u44 44) u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4548,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R Z5460 u112 112),Z1977,Z1977⟩,⟨(R u102 Z2791 102),Z6244,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3737,(R (R Z7252 u44 44) u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1085 22),Z4836,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2184,Z5733,Z2184,Z2184⟩,⟨(R u90 Z2995 90),Z6448,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z441 65),Z3998,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u65 Z441 65)⟩,⟨Z1399,(R Z5010 u76 76),Z1399,Z1399⟩,⟨(R u102 Z2379 102),(R (R Z5974 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3126 63),Z6615,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z691,Z4212,(R Z7701 u94 94),Z691⟩,⟨(R Z1657 u88 88),Z5182,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2596 49),(R Z6104 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3259 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7119 u94 94),(R u65 Z30 65)⟩,⟨Z950,(R Z4660 u112 112),Z950,Z950⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5504 u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z2847 127),(R (R Z6294 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u22 Z261 22),Z3773,(R (R Z7310 u24 24) u88 88),(R u22 Z261 22)⟩,⟨Z1174,(R Z4908 u76 76),Z1174,Z1174⟩,⟨Z2229,(R Z5819 u112 112),Z2229,Z2229⟩,⟨(R u63 Z3024 63),Z6492,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4050 u76 76),(R (R Z7537 u24 24) u88 88),(R u90 Z495 90)⟩,⟨Z1429,(R (R Z5052 u76 76) u112 112),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6006,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R Z6675 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R Z720 u94 94),Z4340,Z7747,(R Z720 u94 94)⟩,⟨(R u36 Z1771 36),Z5236,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2655 36),Z6148,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨(R u127 Z3291 127),(R Z6836 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,Z7162,(R u65 Z63 65)⟩,⟨Z984,(R Z4709 u112 112),Z984,Z984⟩,⟨Z2131,Z5637,Z2131,Z2131⟩,⟨(R u104 Z2897 104),(R (R Z6366 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3849,(R (R Z7410 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1277,(R (R Z4933 u76 76) u112 112),Z1277,Z1277⟩,⟨Z2303,(R Z5848 u112 112),Z2303,Z2303⟩,⟨Z3082,Z6539,Z3082,Z3082⟩⟩,⟨⟨Z567,(R Z4116 u76 76),(R Z7567 u94 94),Z567⟩,⟨(R Z1495 u94 94),(R Z5098 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),Z6032,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3211,(R Z6714 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z742 79),Z4452,Z7786,(R u79 Z742 79)⟩,⟨Z1871,Z5267,Z1871,Z1871⟩,⟨(R Z2694 u100 100),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3392,(R Z6904 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),(R Z4748 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2164,(R Z5683 u112 112),Z2164,Z2164⟩,⟨(R u113 Z2952 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3881,(R (R Z7489 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1362,(R Z4986 u76 76),Z1362,Z1362⟩,⟨Z2348,(R Z5871 u112 112),Z2348,Z2348⟩,⟨Z3110,Z6580,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z645 79),Z4169,Z7648,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5140,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z6067,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3238 63),(R (R Z6759 u44 44) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4498 u112 112),Z7839,(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5307 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2738 113),(R Z6212 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,(R (R (R Z6954 u24 24) u44 44) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,Z7081,(R u1 Z18 1)⟩,⟨(R u22 Z876 22),Z4628,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R Z1998 u40 40),Z5481,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2806,Z6260,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3745,(R (R Z7260 u44 44) u82 82),(R u1 Z201 1)⟩,⟨(R u22 Z1095 22),(R Z4879 u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2188,Z5737,Z2188,Z2188⟩,⟨Z3002,Z6456,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z4008,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u65 Z450 65)⟩,⟨Z1403,(R Z5034 u76 76),Z1403,Z1403⟩,⟨(R u102 Z2383 102),Z5982,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3138 63),Z6624,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z695,Z4236,(R Z7722 u94 94),Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5187 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3263 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7124 u94 94),Z35⟩,⟨Z964,Z4676,Z964,Z964⟩,⟨Z2102,Z5596,Z2102,Z2102⟩,⟨Z2855,Z6320,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z282 102),Z3823,(R Z7332 u94 94),(R u102 Z282 102)⟩,⟨(R Z1180 u88 88),(R Z4916 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2238,Z5831,Z2238,Z2238⟩,⟨(R u127 Z3045 127),(R Z6503 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4064 u76 76),(R (R Z7553 u24 24) u88 88),(R Z507 u76 76)⟩,⟨Z1438,(R Z5056 u76 76),Z1438,Z1438⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6011 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3194,(R Z6683 u44 44),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z726 15),(R Z4356 u112 112),Z7758,(R u15 Z726 15)⟩,⟨Z1811,Z5244,Z1811,Z1811⟩,⟨(R u36 Z2661 36),Z6156,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R u127 Z3297 127),Z6844,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7173 u82 82),(R u65 Z70 65)⟩,⟨(R Z995 u24 24),(R Z4716 u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2136,(R Z5643 u112 112),Z2136,Z2136⟩,⟨Z2912,(R (R Z6372 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z3861,Z7422,(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),(R Z4953 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2316,(R Z5853 u112 112),Z2316,Z2316⟩,⟨(R Z3094 u44 44),(R Z6551 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4124,(R Z7600 u44 44),(R Z587 u44 44)⟩,⟨(R u22 Z1502 22),Z5122,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2532 113),Z6040,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3220,Z6721,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z746 79),Z4464,(R Z7790 u44 44),(R u79 Z746 79)⟩,⟨(R Z1893 u38 38),Z5290,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2698 u100 100),(R Z6188 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3399,Z6917,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3699,(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),Z139⟩,⟨Z1063,Z4763,Z1063,Z1063⟩,⟨Z2170,Z5701,Z2170,Z2170⟩,⟨(R u113 Z2958 113),(R Z6408 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3915,(R (R Z7498 u24 24) u88 88),(R u104 Z394 104)⟩,⟨Z1369,(R Z4990 u76 76),Z1369,Z1369⟩,⟨Z2354,(R Z5934 u44 44),Z2354,Z2354⟩,⟨Z3114,Z6587,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z656 79),Z4178,(R Z7673 u44 44),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5146,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6079,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3247 63),Z6769,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4506,(R Z7846 u44 44),(R u15 Z764 15)⟩,⟨(R u102 Z1956 102),Z5311,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2745 113),(R Z6219 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3465,(R (R Z6958 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R (R Z7086 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z922,Z4640,Z922,Z922⟩,⟨(R u104 Z2004 104),Z5488,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2821 63),(R Z6275 u44 44),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R (R Z7283 u44 44) u82 82),(R u65 Z226 65)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4888,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z2211 u44 44),Z5744,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u90 Z3006 90),Z6472,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z460,Z4028,(R (R (R Z7526 u24 24) u44 44) u88 88),Z460⟩,⟨Z1413,(R Z5040 u76 76),Z1413,Z1413⟩,⟨Z2393,(R Z5987 u94 94),Z2393,Z2393⟩,⟨(R u127 Z3153 127),Z6659,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,Z4250,(R Z7730 u94 94),Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5191,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6127 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3267 63),Z6809,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7133,(R u1 Z39 1)⟩,⟨Z969,Z4691,Z969,Z969⟩,⟨Z2108,Z5605,Z2108,Z2108⟩,⟨(R Z2881 u24 24),(R (R Z6352 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u102 Z291 102),Z3829,(R Z7389 u44 44),(R u102 Z291 102)⟩,⟨Z1248,(R Z4920 u76 76),Z1248,Z1248⟩,⟨(R (R Z2289 u100 100) u112 112),Z5836,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3056 127),(R Z6519 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4092 u76 76),(R (R (R Z7558 u24 24) u44 44) u88 88),(R u15 Z525 15)⟩,⟨Z1454,Z5066,Z1454,Z1454⟩,⟨(R u49 Z2509 49),Z6019,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,Z6691,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),Z4364,(R Z7762 u44 44),(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),(R Z5254 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2667 36),Z6164,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3318,Z6873,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R Z7185 u82 82),(R u1 Z91 1)⟩,⟨Z1016,Z4728,Z1016,Z1016⟩,⟨Z2144,Z5650,Z2144,Z2144⟩,⟨(R u49 Z2921 49),(R (R (R Z6384 u24 24) u44 44) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3873,(R Z7442 u94 94),(R u79 Z346 79)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z4959 u76 76),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2328,(R Z5863 u112 112),Z2328,Z2328⟩,⟨Z3099,Z6559,Z3099,Z3099⟩⟩,⟨⟨(R Z591 u44 44),Z4140,(R Z7633 u94 94),(R Z591 u44 44)⟩,⟨(R u22 Z1509 22),Z5126,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2536 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3227 u94 94),Z6742,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4472,Z7804,(R u79 Z750 79)⟩,⟨(R u102 Z1899 102),Z5295,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2707 49),(R Z6195 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3420,(R Z6935 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3706,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u36 Z159 36)⟩,⟨(R Z1071 u86 86),Z4773,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2174,Z5705,Z2174,Z2174⟩,⟨Z2976,Z6420,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z411 1),(R Z3974 u76 76),(R (R Z7506 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1381,(R (R Z4998 u76 76) u112 112),Z1381,Z1381⟩,⟨Z2361,Z5958,Z2361,Z2361⟩,⟨Z3118,Z6595,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z660 79),Z4186,(R Z7681 u44 44),(R u79 Z660 79)⟩,⟨Z1629,Z5171,Z1629,Z1629⟩,⟨(R u113 Z2569 113),Z6087,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3251 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4524,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5436,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u22 Z2766 22),(R Z6224 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3493,(R Z6990 u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R (R Z7091 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z940,Z4652,Z940,Z940⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5493,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2837 127),Z6284,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R Z7292 u82 82),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R Z4898 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2218,(R Z5749 u112 112),Z2218,Z2218⟩,⟨(R u90 Z3010 90),Z6484,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4040,(R (R Z7530 u24 24) u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1422 90),(R Z5048 u76 76),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5995,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),Z6667,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,Z4322,Z7739,Z712⟩,⟨(R u102 Z1755 102),(R Z5218 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2636 113),Z6135,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3271 63),Z6826,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7144,(R u1 Z43 1)⟩,⟨Z974,Z4700,Z974,Z974⟩,⟨Z2115,Z5629,Z2115,Z2115⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6360 u24 24) u88 88) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3842,(R (R Z7402 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R u90 Z1264 90),(R Z4929 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z5844,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3068,(R Z6528 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),(R Z4104 u76 76),(R (R Z7563 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1490,Z5071,Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6024,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3202,Z6703,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z737 15),Z4424,Z7768,(R u15 Z737 15)⟩,⟨(R u36 Z1828 36),Z5261,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2684,(R Z6172 u82 82),Z2684,Z2684⟩,⟨Z3325,Z6880,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R Z7200 u82 82),(R u65 Z116 65)⟩,⟨(R Z1020 u82 82),(R Z4738 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2154,(R Z5659 u112 112),Z2154,Z2154⟩,⟨(R u113 Z2940 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3877,Z7458,(R Z375 u40 40)⟩,⟨Z1341,(R Z4965 u76 76),Z1341,Z1341⟩,⟨Z2343,Z5867,Z2343,Z2343⟩,⟨Z3106,Z6568,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z622 15),Z4148,(R Z7642 u94 94),(R u15 Z622 15)⟩,⟨Z1516,(R Z5134 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6056,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3233 63),(R Z6752 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4490,Z7817,(R u79 Z755 79)⟩,⟨(R u102 Z1906 102),(R Z5303 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2727 113),(R Z6200 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3437,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z179,Z3722,(R (R (R Z7243 u44 44) u82 82) u94 94),Z179⟩,⟨(R u22 Z1081 22),Z4782,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2178,Z5729,Z2178,Z2178⟩,⟨(R Z2990 u26 26),Z6435,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z3982,(R (R Z7510 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1390,(R Z5005 u76 76),Z1390,Z1390⟩,⟨(R Z2370 u38 38),(R Z5963 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3122,Z6607,Z3122,Z3122⟩⟩,⟨⟨Z684,Z4204,(R Z7693 u94 94),Z684⟩,⟨(R (R Z1653 u88 88) u94 94),Z5176,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2575 113),Z6096,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3255 127),Z6790,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4538 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1967 102),Z5447,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2781,(R Z6230 u82 82),Z2781,Z2781⟩,⟨Z3505,Z6998,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R Z7071 u94 94),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4550,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,Z5461,Z1989,Z1989⟩,⟨(R u102 Z2793 102),Z6248,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3739,(R Z7254 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1086 22),(R Z4855 u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2185,(R Z5734 u112 112),Z2185,Z2185⟩,⟨Z2997,(R Z6451 u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z446 65),Z4000,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u94 94),(R u65 Z446 65)⟩,⟨Z1400,(R Z5011 u76 76),Z1400,Z1400⟩,⟨Z2380,(R (R Z5975 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u63 Z3127 63),Z6619,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,Z4224,(R Z7702 u94 94),Z692⟩,⟨Z1659,(R Z5183 u112 112),Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6107,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3260 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R Z7120 u94 94),(R u65 Z31 65)⟩,⟨Z951,Z4664,Z951,Z951⟩,⟨Z2083,Z5506,Z2083,Z2083⟩,⟨(R u127 Z2849 127),(R (R Z6295 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z264 22),Z3774,(R (R (R Z7315 u24 24) u44 44) u88 88),(R u22 Z264 22)⟩,⟨(R Z1176 u88 88),(R Z4909 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2230,Z5820,Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R Z6495 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4052 u76 76),(R (R (R Z7541 u24 24) u44 44) u88 88),(R u90 Z502 90)⟩,⟨(R u90 Z1431 90),(R (R Z5053 u76 76) u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6007,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3183,(R Z6676 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R Z721 u94 94),Z4344,(R Z7754 u44 44),(R Z721 u94 94)⟩,⟨Z1791,Z5239,Z1791,Z1791⟩,⟨(R u36 Z2657 36),(R Z6150 u44 44),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨(R u127 Z3292 127),(R Z6837 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z7163 u44 44),(R u65 Z65 65)⟩,⟨Z985,(R Z4710 u112 112),Z985,Z985⟩,⟨Z2133,(R Z5639 u112 112),Z2133,Z2133⟩,⟨(R u104 Z2899 104),(R (R Z6367 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3854,(R Z7412 u94 94),(R u79 Z331 79)⟩,⟨Z1287,(R Z4934 u76 76),Z1287,Z1287⟩,⟨Z2304,(R Z5849 u112 112),Z2304,Z2304⟩,⟨Z3084,Z6540,Z3084,Z3084⟩⟩,⟨⟨Z568,(R Z4118 u76 76),(R Z7573 u44 44),Z568⟩,⟨(R Z1496 u94 94),Z5101,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6034 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3214,Z6716,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z743 79),(R Z4456 u112 112),(R Z7787 u44 44),(R u79 Z743 79)⟩,⟨Z1885,Z5285,Z1885,Z1885⟩,⟨Z2695,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2695,Z2695⟩,⟨Z3394,(R (R Z6906 u82 82) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z128 65)⟩,⟨(R u22 Z1027 22),(R Z4749 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2165,(R Z5689 u112 112),Z2165,Z2165⟩,⟨(R u113 Z2953 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3883,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u104 Z383 104)⟩,⟨Z1363,(R (R Z4987 u76 76) u112 112),Z1363,Z1363⟩,⟨Z2349,Z5872,Z2349,Z2349⟩,⟨Z3111,(R Z6582 u44 44),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z646 79),Z4172,Z7651,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5141,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6068,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3239 63),(R Z6761 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4500 u112 112),Z7841,(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5308 u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2739 113),(R (R Z6214 u44 44) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,(R (R Z6955 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R (R Z7083 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u22 Z877 22),Z4632,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R Z1999 u40 40),(R Z5484 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2814 63),Z6264,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3746,(R Z7262 u82 82),(R u1 Z206 1)⟩,⟨(R u22 Z1096 22),Z4884,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2189,(R Z5739 u112 112),Z2189,Z2189⟩,⟨Z3003,Z6458,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z452 65),Z4020,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u65 Z452 65)⟩,⟨Z1404,(R Z5037 u76 76),Z1404,Z1404⟩,⟨Z2384,Z5983,Z2384,Z2384⟩,⟨(R u63 Z3140 63),Z6628,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z696,(R Z4240 u112 112),(R (R Z7723 u44 44) u94 94),Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5188 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6120,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3264,(R (R Z6803 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7127 u94 94),(R u1 Z36 1)⟩,⟨Z965,(R Z4680 u112 112),Z965,Z965⟩,⟨Z2104,Z5600,Z2104,Z2104⟩,⟨Z2859,Z6340,Z2859,Z2859⟩⟩,⟨⟨Z284,Z3826,Z7333,Z284⟩,⟨Z1181,(R (R Z4917 u76 76) u112 112),Z1181,Z1181⟩,⟨Z2240,(R Z5832 u112 112),Z2240,Z2240⟩,⟨(R u127 Z3049 127),(R Z6504 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,(R Z4072 u76 76),(R (R Z7555 u24 24) u88 88),Z512⟩,⟨(R Z1445 u76 76),Z5058,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2477 u44 44),(R Z6012 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3195,(R Z6684 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z727 15),Z4358,(R Z7759 u44 44),(R u15 Z727 15)⟩,⟨(R Z1812 u100 100),Z5245,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2664 36),Z6159,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u127 Z3299 127),Z6847,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3645,(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z87 u82 82)⟩,⟨Z1004,(R Z4718 u112 112),Z1004,Z1004⟩,⟨Z2141,(R Z5647 u112 112),Z2141,Z2141⟩,⟨(R u49 Z2914 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R Z7423 u94 94),(R u79 Z341 79)⟩,⟨(R u90 Z1330 90),(R Z4954 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2318,Z5856,Z2318,Z2318⟩,⟨(R Z3095 u44 44),(R Z6552 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4130,(R Z7623 u44 44),(R Z588 u44 44)⟩,⟨Z1503,(R Z5123 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6042,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3224,Z6722,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z747 79),Z4466,Z7792,(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),Z5292,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2699 u100 100),(R (R Z6191 u82 82) u94 94),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3412,(R (R Z6918 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3701,(R (R (R Z7211 u24 24) u82 82) u88 88),Z141⟩,⟨Z1064,(R Z4764 u112 112),Z1064,Z1064⟩,⟨Z2171,(R Z5702 u112 112),Z2171,Z2171⟩,⟨Z2961,Z6411,Z2961,Z2961⟩⟩,⟨⟨(R u104 Z397 104),Z3922,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u104 Z397 104)⟩,⟨Z1370,(R Z4991 u76 76),Z1370,Z1370⟩,⟨Z2355,Z5942,Z2355,Z2355⟩,⟨Z3115,Z6591,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z657 79),Z4180,Z7677,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5147,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6080,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3248 127),Z6770,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4508,(R Z7847 u44 44),(R u15 Z765 15)⟩,⟨(R u102 Z1957 102),Z5312,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2750,(R Z6220 u82 82),Z2750,Z2750⟩,⟨Z3467,(R Z6960 u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R (R Z7087 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z925,Z4644,Z925,Z925⟩,⟨(R u104 Z2009 104),(R Z5490 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2823 63),(R Z6276 u44 44),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R (R Z7284 u44 44) u82 82),(R u65 Z227 65)⟩,⟨Z1129,(R Z4890 u112 112),Z1129,Z1129⟩,⟨(R Z2212 u44 44),Z5745,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3007 90),(R Z6474 u44 44),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z472,Z4032,(R (R Z7527 u24 24) u88 88),Z472⟩,⟨Z1414,(R Z5041 u76 76),Z1414,Z1414⟩,⟨(R u102 Z2394 102),Z5990,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3154 127),Z6660,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z706,Z4252,Z7735,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6131,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3268 63),(R Z6818 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7136,(R u1 Z40 1)⟩,⟨Z970,Z4692,Z970,Z970⟩,⟨Z2109,Z5606,Z2109,Z2109⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6354 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,(R (R Z7399 u24 24) u88 88),(R Z294 u86 86)⟩,⟨(R Z1259 u26 26),(R Z4924 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z5839 u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3057 127),(R Z6520 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4096 u76 76),(R (R (R Z7559 u24 24) u44 44) u88 88),(R u15 Z531 15)⟩,⟨Z1456,Z5068,Z1456,Z1456⟩,⟨(R u49 Z2511 49),Z6020,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3199,Z6692,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z732 15),Z4366,Z7764,(R u15 Z732 15)⟩,⟨Z1817,Z5255,Z1817,Z1817⟩,⟨Z2678,Z6166,Z2678,Z2678⟩,⟨Z3320,(R Z6874 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z100 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4730,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2145,Z5651,Z2145,Z2145⟩,⟨(R u49 Z2926 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z349,Z3874,Z7444,Z349⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z4962 u76 76) u112 112),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2338,(R Z5864 u112 112),Z2338,Z2338⟩,⟨Z3100,Z6560,Z3100,Z3100⟩⟩,⟨⟨Z618,Z4142,(R Z7635 u94 94),Z618⟩,⟨Z1510,Z5127,Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3228 u94 94),Z6744,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),Z4482,Z7807,(R u79 Z751 79)⟩,⟨(R u102 Z1900 102),Z5296,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2712 49),(R Z6196 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3432,(R Z6941 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3716,(R (R Z7227 u82 82) u94 94),(R u36 Z160 36)⟩,⟨(R Z1072 u86 86),Z4777,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2175,Z5706,Z2175,Z2175⟩,⟨Z2977,Z6426,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),(R Z3976 u76 76),(R (R (R Z7507 u24 24) u44 44) u88 88),(R u1 Z414 1)⟩,⟨Z1382,(R Z5000 u76 76),Z1382,Z1382⟩,⟨Z2364,Z5959,Z2364,Z2364⟩,⟨Z3119,Z6596,Z3119,Z3119⟩⟩,⟨⟨Z669,Z4188,(R Z7688 u94 94),Z669⟩,⟨(R Z1630 u24 24),Z5173,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),Z6091,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3252 127),(R Z6782 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4528,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5440,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u22 Z2768 22),(R Z6226 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3495,Z6992,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R (R Z7092 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z941,Z4656,Z941,Z941⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5495 u112 112),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2840 127),Z6287,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z3764,(R Z7296 u94 94),Z244⟩,⟨(R Z1153 u24 24),(R Z4900 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2219,Z5750,Z2219,Z2219⟩,⟨(R u90 Z3011 90),Z6487,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4044,(R (R (R Z7534 u24 24) u44 44) u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1424 90),(R Z5049 u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5996,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),Z6668,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,Z4324,Z7740,Z715⟩,⟨(R Z1762 u100 100),Z5219,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2645,Z6136,Z2645,Z2645⟩,⟨(R u63 Z3272 63),(R Z6829 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7147 u44 44),(R u1 Z44 1)⟩,⟨Z978,Z4701,Z978,Z978⟩,⟨Z2121,(R Z5634 u112 112),Z2121,Z2121⟩,⟨Z2886,(R (R Z6362 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z315 15),Z3845,(R (R (R Z7406 u24 24) u44 44) u88 88),(R u15 Z315 15)⟩,⟨(R u90 Z1265 90),(R Z4930 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z5845,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3071,(R Z6532 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4108 u76 76) u112 112),(R (R Z7564 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1491,Z5072,Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6026,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3203,Z6704,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z738 15),Z4428,Z7772,(R u15 Z738 15)⟩,⟨(R u36 Z1834 36),(R Z5264 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2686,(R Z6174 u82 82),Z2686,Z2686⟩,⟨Z3326,(R (R Z6887 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),(R Z4740 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2155,Z5660,Z2155,Z2155⟩,⟨(R u113 Z2943 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3878,Z7478,(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,(R Z4979 u76 76),Z1343,Z1343⟩,⟨Z2344,Z5868,Z2344,Z2344⟩,⟨Z3107,Z6571,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z632 15),Z4160,Z7643,(R u15 Z632 15)⟩,⟨(R u22 Z1520 22),Z5135,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2541,(R Z6059 u94 94),Z2541,Z2541⟩,⟨(R u63 Z3234 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4492,(R Z7833 u44 44),(R u79 Z757 79)⟩,⟨Z1911,Z5304,Z1911,Z1911⟩,⟨(R u113 Z2731 113),(R Z6203 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,(R (R Z6949 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3724,(R (R Z7245 u82 82) u94 94),(R Z188 u76 76)⟩,⟨(R u22 Z1082 22),Z4783,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2181,Z5730,Z2181,Z2181⟩,⟨(R Z2991 u26 26),Z6439,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z3984,(R (R Z7511 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1392,(R Z5007 u76 76),Z1392,Z1392⟩,⟨(R Z2372 u38 38),(R Z5964 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3123,Z6608,Z3123,Z3123⟩⟩,⟨⟨Z688,Z4206,(R Z7694 u94 94),Z688⟩,⟨(R (R Z1654 u88 88) u94 94),Z5177,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2593 u82 82),Z6100,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3256 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z811,(R Z4540 u112 112),Z811,Z811⟩,⟨(R u102 Z1969 102),Z5452,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2782 102),(R Z6232 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3506,Z7005,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3536,(R Z7077 u44 44),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4552,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1990,Z5462,Z1990,Z1990⟩,⟨(R u102 Z2796 102),Z6255,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3741,(R Z7255 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1093 22),Z4857,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2186,Z5735,Z2186,Z2186⟩,⟨(R u90 Z2998 90),Z6454,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u65 Z447 65)⟩,⟨Z1401,(R Z5029 u76 76),Z1401,Z1401⟩,⟨Z2381,(R (R Z5976 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u63 Z3128 63),Z6620,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z693,Z4228,(R Z7708 u94 94),Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5184,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6108,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3261 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R Z7122 u94 94),(R u65 Z32 65)⟩,⟨Z952,Z4668,Z952,Z952⟩,⟨Z2084,Z5507,Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6312,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,Z3813,(R (R Z7316 u24 24) u88 88),Z275⟩,⟨(R Z1177 u88 88),(R Z4910 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2236,(R Z5824 u112 112),Z2236,Z2236⟩,⟨(R u63 Z3036 63),(R Z6496 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4056 u76 76),(R (R Z7543 u24 24) u88 88),(R u90 Z504 90)⟩,⟨(R u90 Z1433 90),(R Z5054 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6008,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3186,(R Z6679 u44 44),Z3186,Z3186⟩⟩,⟨⟨(R Z722 u94 94),Z4348,Z7755,(R Z722 u94 94)⟩,⟨Z1808,Z5241,Z1808,Z1808⟩,⟨Z2658,(R Z6152 u44 44),Z2658,Z2658⟩,⟨(R u127 Z3294 127),Z6842,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7166 u44 44),(R u65 Z66 65)⟩,⟨Z986,(R Z4711 u112 112),Z986,Z986⟩,⟨Z2134,Z5640,Z2134,Z2134⟩,⟨(R u104 Z2902 104),(R (R Z6368 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3858,Z7413,(R u79 Z334 79)⟩,⟨(R u90 Z1317 90),(R Z4935 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2312,Z5850,Z2312,Z2312⟩,⟨Z3086,Z6547,Z3086,Z3086⟩⟩,⟨⟨Z577,(R Z4120 u76 76),(R (R Z7583 u44 44) u94 94),Z577⟩,⟨(R Z1497 u94 94),Z5116,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6035 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3215,(R (R Z6717 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z744 79),Z4458,(R Z7788 u44 44),(R u79 Z744 79)⟩,⟨Z1886,(R Z5288 u112 112),Z1886,Z1886⟩,⟨(R Z2696 u100 100),(R Z6184 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3395,(R (R Z6912 u44 44) u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z129 65)⟩,⟨(R u22 Z1031 22),(R Z4750 u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2166,Z5690,Z2166,Z2166⟩,⟨(R u113 Z2955 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3885,(R (R Z7491 u24 24) u88 88),(R u104 Z386 104)⟩,⟨Z1364,(R Z4988 u76 76),Z1364,Z1364⟩,⟨Z2351,Z5890,Z2351,Z2351⟩,⟨Z3112,(R Z6583 u44 44),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z647 79),(R Z4174 u112 112),(R Z7655 u44 44),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5144 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),Z6071,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3241 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4502,(R Z7843 u44 44),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5309 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2743 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3463,(R (R Z6956 u24 24) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R (R (R Z7084 u24 24) u88 88) u94 94),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R Z4634 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2001 u40 40),Z5486,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),Z6271,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R (R Z7267 u44 44) u82 82),(R u1 Z213 1)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4885 u112 112),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2203,Z5740,Z2203,Z2203⟩,⟨(R u90 Z3004 90),Z6459,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z455,Z4024,(R (R Z7522 u24 24) u88 88),Z455⟩,⟨Z1411,(R (R Z5038 u76 76) u112 112),Z1411,Z1411⟩,⟨(R u102 Z2391 102),Z5984,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3151 127),(R Z6654 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z697,Z4244,(R (R Z7724 u44 44) u94 94),Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5189 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6124,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3265 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7131,(R u1 Z37 1)⟩,⟨Z966,Z4684,Z966,Z966⟩,⟨Z2105,Z5601,Z2105,Z2105⟩,⟨Z2860,Z6344,Z2860,Z2860⟩⟩,⟨⟨(R u102 Z286 102),Z3827,Z7340,(R u102 Z286 102)⟩,⟨Z1235,(R Z4918 u76 76),Z1235,Z1235⟩,⟨Z2241,(R Z5833 u112 112),Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R Z6512 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4076 u76 76),(R (R Z7556 u24 24) u88 88),(R u15 Z518 15)⟩,⟨Z1447,Z5061,Z1447,Z1447⟩,⟨(R Z2478 u40 40),Z6014,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3196,(R Z6686 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z728 15),Z4360,(R Z7760 u44 44),(R u15 Z728 15)⟩,⟨(R Z1813 u100 100),Z5246,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z6160,Z2665,Z2665⟩,⟨(R Z3316 u112 112),(R Z6851 u44 44),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R Z7176 u82 82),Z88⟩,⟨Z1005,(R Z4720 u112 112),Z1005,Z1005⟩,⟨Z2142,(R Z5648 u112 112),Z2142,Z2142⟩,⟨(R u49 Z2917 49),(R (R (R Z6382 u24 24) u44 44) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,Z7424,(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z4955 u76 76),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2319,(R Z5857 u112 112),Z2319,Z2319⟩,⟨(R Z3096 u44 44),Z6553,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),Z4132,(R Z7624 u44 44),(R Z589 u44 44)⟩,⟨Z1504,Z5124,Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6043,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3225 u94 94),Z6728,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4468,Z7793,(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),Z5293,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2700,(R (R Z6192 u82 82) u94 94),Z2700,Z2700⟩,⟨Z3417,(R Z6921 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3703,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u36 Z150 36)⟩,⟨Z1065,Z4767,Z1065,Z1065⟩,⟨Z2172,(R Z5703 u112 112),Z2172,Z2172⟩,⟨Z2965,Z6412,Z2965,Z2965⟩⟩,⟨⟨(R Z400 u88 88),Z3930,(R (R Z7502 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1375,(R Z4995 u76 76),Z1375,Z1375⟩,⟨Z2358,Z5955,Z2358,Z2358⟩,⟨Z3116,Z6592,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z658 79),Z4182,(R Z7678 u44 44),(R u79 Z658 79)⟩,⟨Z1606,Z5167,Z1606,Z1606⟩,⟨(R u49 Z2551 49),(R Z6083 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3249 127),Z6773,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4510,Z7850,(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5432,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2753,(R Z6222 u82 82),Z2753,Z2753⟩,⟨Z3488,(R Z6971 u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R (R Z7089 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z926,Z4646,Z926,Z926⟩,⟨(R u104 Z2010 104),Z5491,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2826 63),Z6280,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R (R Z7286 u44 44) u82 82),(R u65 Z232 65)⟩,⟨Z1141,(R Z4894 u112 112),Z1141,Z1141⟩,⟨(R Z2214 u44 44),(R Z5747 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3008,(R Z6476 u44 44),Z3008,Z3008⟩⟩,⟨⟨(R Z480 u26 26),(R Z4036 u112 112),(R (R Z7528 u24 24) u88 88),(R Z480 u26 26)⟩,⟨(R Z1418 u26 26),(R (R Z5043 u76 76) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2397 u112 112),Z5991,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3162 127),Z6663,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,Z4318,(R Z7736 u44 44),Z708⟩,⟨Z1712,Z5214,Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z6132,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3269 63),Z6819,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,Z7139,(R u1 Z41 1)⟩,⟨Z972,(R Z4694 u112 112),Z972,Z972⟩,⟨Z2110,Z5607,Z2110,Z2110⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6356 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3831,(R (R (R Z7400 u24 24) u88 88) u94 94),Z300⟩,⟨(R Z1260 u26 26),(R Z4925 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2291 u76 76) u112 112),Z5840,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3061 127),(R Z6524 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4098 u76 76),(R (R Z7561 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1470,(R Z5069 u112 112),Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6022,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3200,Z6695,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z734 15),Z4368,Z7765,(R u15 Z734 15)⟩,⟨(R u36 Z1821 36),Z5256,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2680,Z6168,Z2680,Z2680⟩,⟨Z3323,(R Z6875 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,(R (R Z7197 u44 44) u82 82),(R u1 Z104 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4732,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2146,Z5655,Z2146,Z2146⟩,⟨(R u49 Z2930 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z353,Z3875,Z7450,Z353⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z4963 u76 76),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2340,(R Z5865 u112 112),Z2340,Z2340⟩,⟨Z3101,Z6563,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z620 15),Z4144,(R Z7637 u94 94),(R u15 Z620 15)⟩,⟨(R u22 Z1514 22),Z5130,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2538 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3229 u94 94),(R Z6748 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z752 79),Z4484,Z7812,(R u79 Z752 79)⟩,⟨(R u102 Z1901 102),Z5297,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2717 49),(R Z6198 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3434,Z6944,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3718,(R (R Z7233 u44 44) u82 82),(R u36 Z161 36)⟩,⟨(R Z1074 u86 86),(R Z4780 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2176,Z5725,Z2176,Z2176⟩,⟨Z2986,(R Z6430 u44 44),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z415 1),Z3978,(R (R Z7508 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1388,(R Z5001 u76 76),Z1388,Z1388⟩,⟨Z2367,Z5960,Z2367,Z2367⟩,⟨Z3120,Z6598,Z3120,Z3120⟩⟩,⟨⟨Z671,Z4194,(R Z7689 u94 94),Z671⟩,⟨(R Z1631 u24 24),(R Z5174 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2572 113),Z6092,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),Z6783,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4532,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5441,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u22 Z2771 22),(R Z6227 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3496,Z6995,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z7093 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z948,(R Z4657 u112 112),Z948,Z948⟩,⟨(R u104 Z2066 104),(R Z5499 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2841 127),Z6288,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,Z3765,(R (R Z7308 u24 24) u88 88),Z247⟩,⟨(R Z1154 u24 24),Z4902,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2223,Z5751,Z2223,Z2223⟩,⟨Z3012,Z6488,Z3012,Z3012⟩⟩,⟨⟨(R Z485 u26 26),Z4046,(R (R Z7535 u24 24) u88 88),(R Z485 u26 26)⟩,⟨Z1425,(R Z5050 u76 76),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5999,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),Z6670,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4326,Z7744,(R Z718 u94 94)⟩,⟨Z1765,Z5220,Z1765,Z1765⟩,⟨Z2647,Z6139,Z2647,Z2647⟩,⟨(R u63 Z3273 63),(R Z6830 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7158 u44 44),(R u1 Z45 1)⟩,⟨Z979,Z4704,Z979,Z979⟩,⟨Z2122,Z5635,Z2122,Z2122⟩,⟨(R u104 Z2888 104),(R (R Z6363 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3847,(R (R Z7408 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R u90 Z1267 90),(R Z4931 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,Z5846,Z2295,Z2295⟩,⟨Z3075,Z6535,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z557 79),(R Z4110 u76 76),(R (R Z7565 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1493,Z5094,Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6028,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3208,Z6708,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z739 15),Z4440,(R Z7782 u44 44),(R u15 Z739 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5265,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2688,(R Z6176 u82 82),Z2688,Z2688⟩,⟨Z3327,(R Z6901 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z118 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4744 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2156,Z5661,Z2156,Z2156⟩,⟨(R u113 Z2946 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3879,Z7484,(R (R Z377 u24 24) u40 40)⟩,⟨Z1350,(R Z4980 u76 76),Z1350,Z1350⟩,⟨Z2345,(R Z5869 u112 112),Z2345,Z2345⟩,⟨Z3108,Z6572,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z633 15),Z4164,Z7646,(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5136,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6063,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3235 63),(R Z6754 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z758,Z4494,(R Z7834 u44 44),Z758⟩,⟨Z1912,Z5305,Z1912,Z1912⟩,⟨(R u113 Z2732 113),(R Z6204 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3455,(R (R Z6950 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3733,(R (R Z7246 u82 82) u94 94),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1083 22),Z4806,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2182,Z5731,Z2182,Z2182⟩,⟨Z2992,Z6440,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),Z3990,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u65 Z437 65)⟩,⟨Z1393,(R (R Z5008 u76 76) u112 112),Z1393,Z1393⟩,⟨(R Z2373 u38 38),Z5967,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3124,(R Z6611 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z689,Z4208,(R Z7696 u94 94),Z689⟩,⟨(R Z1655 u94 94),Z5178,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2594,(R Z6102 u82 82),Z2594,Z2594⟩,⟨(R u127 Z3257 127),(R (R Z6794 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4542,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1970 102),Z5456,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2787 102),(R (R Z6238 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3510,Z7006,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3538,Z7078,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4624,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1993,Z5463,Z1993,Z1993⟩,⟨(R Z2801 u86 86),Z6256,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z194,Z3742,(R Z7256 u82 82),Z194⟩,⟨(R u22 Z1094 22),Z4858,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2187,Z5736,Z2187,Z2187⟩,⟨(R u90 Z3001 90),Z6455,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4004,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u65 Z449 65)⟩,⟨Z1402,(R (R Z5032 u76 76) u112 112),Z1402,Z1402⟩,⟨(R u102 Z2382 102),Z5980,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3136 63),Z6623,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z694,Z4232,(R Z7719 u94 94),Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5185,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3262 127),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R (R Z7123 u44 44) u94 94),(R u65 Z34 65)⟩,⟨Z960,Z4672,Z960,Z960⟩,⟨Z2095,(R Z5594 u112 112),Z2095,Z2095⟩,⟨(R u127 Z2852 127),Z6316,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3814,(R (R Z7317 u24 24) u88 88),(R u102 Z277 102)⟩,⟨(R Z1179 u88 88),(R Z4914 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2237,(R Z5828 u112 112),Z2237,Z2237⟩,⟨(R u63 Z3037 63),(R Z6498 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4062 u76 76),(R (R (R Z7552 u24 24) u44 44) u88 88),(R u90 Z505 90)⟩,⟨(R u90 Z1435 90),(R Z5055 u76 76),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6010 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3189,(R Z6680 u44 44),Z3189,Z3189⟩⟩,⟨⟨(R Z723 u94 94),Z4352,Z7756,(R Z723 u94 94)⟩,⟨Z1809,(R Z5243 u112 112),Z1809,Z1809⟩,⟨(R u36 Z2659 36),Z6155,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨(R u127 Z3295 127),(R Z6843 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,Z7169,(R u65 Z68 65)⟩,⟨Z990,(R Z4712 u112 112),Z990,Z990⟩,⟨Z2135,Z5641,Z2135,Z2135⟩,⟨(R Z2907 u88 88),(R (R Z6371 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,Z7417,(R u79 Z335 79)⟩,⟨(R u90 Z1318 90),(R Z4936 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2313,Z5851,Z2313,Z2313⟩,⟨(R Z3092 u44 44),Z6548,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z579,Z4122,(R Z7592 u44 44),Z579⟩,⟨Z1499,Z5120,Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6036 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3217,(R Z6720 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z745 79),Z4460,(R Z7789 u44 44),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),Z5289,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2697 u100 100),(R Z6186 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3397,(R Z6913 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z130 65)⟩,⟨(R u22 Z1032 22),Z4751,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2169,(R Z5694 u112 112),Z2169,Z2169⟩,⟨(R u113 Z2956 113),Z6404,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3902,(R (R Z7497 u24 24) u88 88),(R u104 Z392 104)⟩,⟨Z1366,(R Z4989 u76 76),Z1366,Z1366⟩,⟨Z2352,Z5918,Z2352,Z2352⟩,⟨Z3113,(R Z6584 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z648 79),(R Z4176 u112 112),(R Z7662 u44 44),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5145,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6072,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3244 63),Z6767,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4504,(R Z7845 u44 44),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5310,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2744 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3464,(R (R Z6957 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R (R Z7085 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z917,(R Z4636 u112 112),Z917,Z917⟩,⟨(R Z2002 u40 40),Z5487,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),Z6272,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R (R Z7278 u44 44) u82 82),(R u65 Z221 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4886,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2204,(R Z5743 u112 112),Z2204,Z2204⟩,⟨Z3005,Z6460,Z3005,Z3005⟩⟩,⟨⟨Z459,Z4026,(R (R Z7525 u24 24) u88 88),Z459⟩,⟨Z1412,(R Z5039 u76 76),Z1412,Z1412⟩,⟨(R u102 Z2392 102),(R Z5986 u94 94),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3152 127),(R Z6656 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z702,Z4248,(R Z7727 u94 94),Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5190,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6125 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3266 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7132 u44 44),(R u1 Z38 1)⟩,⟨Z967,Z4688,Z967,Z967⟩,⟨Z2107,(R Z5604 u112 112),Z2107,Z2107⟩,⟨(R Z2880 u40 40),Z6348,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u102 Z288 102),Z3828,(R (R Z7348 u44 44) u94 94),(R u102 Z288 102)⟩,⟨Z1247,(R Z4919 u76 76),Z1247,Z1247⟩,⟨Z2271,(R Z5834 u112 112),Z2271,Z2271⟩,⟨(R u127 Z3051 127),(R (R Z6516 u44 44) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4080 u76 76),(R (R (R Z7557 u24 24) u44 44) u88 88),(R u15 Z519 15)⟩,⟨Z1452,Z5062,Z1452,Z1452⟩,⟨(R (R Z2479 u40 40) u44 44),Z6015,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3197,(R Z6688 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z730 15),Z4362,(R Z7761 u44 44),(R u15 Z730 15)⟩,⟨(R Z1814 u100 100),Z5251,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2666 36),Z6163,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3317,Z6870,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R (R Z7183 u44 44) u82 82),(R u1 Z89 1)⟩,⟨Z1006,Z4724,Z1006,Z1006⟩,⟨Z2143,(R Z5649 u112 112),Z2143,Z2143⟩,⟨(R u49 Z2920 49),(R (R (R Z6383 u24 24) u44 44) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R (R Z7439 u44 44) u94 94),(R u79 Z344 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z4958 u76 76),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2327,(R Z5859 u112 112),Z2327,Z2327⟩,⟨(R Z3097 u44 44),Z6555,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),Z4138,Z7629,(R Z590 u44 44)⟩,⟨(R u22 Z1508 22),Z5125,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2535 113),Z6044,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3226 u94 94),Z6738,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4470,Z7796,(R u79 Z749 79)⟩,⟨Z1897,(R Z5294 u112 112),Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R Z6194 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3418,(R (R Z6932 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z158,Z3704,(R (R (R Z7213 u24 24) u82 82) u88 88),Z158⟩,⟨(R Z1070 u86 86),Z4771,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2173,(R Z5704 u112 112),Z2173,Z2173⟩,⟨Z2966,Z6416,Z2966,Z2966⟩⟩,⟨⟨Z406,Z3946,(R (R Z7503 u24 24) u88 88),Z406⟩,⟨Z1376,(R Z4997 u76 76),Z1376,Z1376⟩,⟨Z2360,Z5956,Z2360,Z2360⟩,⟨Z3117,Z6594,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z659 79),Z4184,(R Z7679 u44 44),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R Z5168 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2568 113),(R Z6084 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),Z6776,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4512,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5435,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u22 Z2757 22),(R Z6223 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3491,(R (R Z6987 u44 44) u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R (R Z7090 u24 24) u44 44) u88 88),(R u65 Z25 65)⟩,⟨Z935,Z4648,Z935,Z935⟩,⟨Z2029,Z5492,Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z6283,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R Z7288 u82 82),(R u65 Z237 65)⟩,⟨Z1148,Z4897,Z1148,Z1148⟩,⟨Z2217,(R Z5748 u112 112),Z2217,Z2217⟩,⟨(R u90 Z3009 90),Z6483,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z482 u26 26),Z4038,(R (R Z7529 u24 24) u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1421 90),(R (R Z5047 u76 76) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2401,Z5992,Z2401,Z2401⟩,⟨(R u127 Z3163 127),Z6664,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4320,Z7737,Z710⟩,⟨(R Z1737 u38 38),Z5215,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),Z6134,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3270 63),Z6820,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7141,(R u1 Z42 1)⟩,⟨Z973,(R Z4696 u112 112),Z973,Z973⟩,⟨Z2112,(R Z5628 u112 112),Z2112,Z2112⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6358 u24 24) u88 88) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3832,(R (R Z7401 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R u90 Z1262 90),(R Z4926 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5843 u112 112),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3063 127),(R Z6527 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4100 u76 76),(R (R Z7562 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1471,Z5070,Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6023,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3201,Z6700,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z735 15),Z4422,Z7767,(R u15 Z735 15)⟩,⟨(R u36 Z1822 36),Z5260,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2682,(R Z6171 u82 82),Z2682,Z2682⟩,⟨Z3324,(R Z6876 u44 44),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R Z7198 u82 82),(R u65 Z115 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4734 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2153,Z5656,Z2153,Z2153⟩,⟨(R u49 Z2932 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3876,Z7452,(R Z374 u24 24)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z4964 u76 76),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2342,Z5866,Z2342,Z2342⟩,⟨Z3105,Z6564,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z621 15),Z4146,(R Z7641 u94 94),(R u15 Z621 15)⟩,⟨(R u22 Z1515 22),Z5131,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2539 113),Z6052,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3232 63),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4488,Z7814,(R u79 Z753 79)⟩,⟨(R u102 Z1905 102),Z5300,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2719 49),(R Z6199 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3436,(R (R Z6947 u24 24) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z173,Z3719,(R Z7235 u82 82),Z173⟩,⟨Z1075,Z4781,Z1075,Z1075⟩,⟨Z2177,(R Z5728 u112 112),Z2177,Z2177⟩,⟨(R Z2989 u26 26),(R Z6432 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),Z3980,(R (R Z7509 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1389,(R Z5004 u76 76),Z1389,Z1389⟩,⟨(R Z2369 u38 38),(R Z5962 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3121,Z6600,Z3121,Z3121⟩⟩,⟨⟨Z678,Z4196,(R (R Z7692 u44 44) u94 94),Z678⟩,⟨Z1651,Z5175,Z1651,Z1651⟩,⟨(R u113 Z2573 113),Z6095,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3254 127),Z6784,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4536,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5443,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2774 u38 38),(R Z6228 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3498,(R Z6996 u44 44),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3585,(R (R Z7094 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z949,(R Z4659 u112 112),Z949,Z949⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5503 u112 112),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2846 127),Z6292,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u22 Z255 22),Z3771,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u22 Z255 22)⟩,⟨Z1168,(R Z4904 u76 76),Z1168,Z1168⟩,⟨Z2224,Z5752,Z2224,Z2224⟩,⟨Z3018,Z6490,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z491 90),Z4048,(R (R Z7536 u24 24) u88 88),(R u90 Z491 90)⟩,⟨Z1427,(R (R Z5051 u76 76) u112 112),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6000,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,Z6672,Z3175,Z3175⟩⟩,⟨⟨Z719,Z4328,Z7746,Z719⟩,⟨(R u36 Z1770 36),Z5221,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2653 36),Z6140,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨(R u63 Z3274 63),(R Z6835 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z7159,(R u65 Z62 65)⟩,⟨Z980,Z4708,Z980,Z980⟩,⟨Z2130,Z5636,Z2130,Z2130⟩,⟨(R u104 Z2891 104),(R (R Z6364 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3848,(R (R Z7409 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R u90 Z1268 90),(R Z4932 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,(R Z5847 u112 112),Z2300,Z2300⟩,⟨Z3080,Z6536,Z3080,Z3080⟩⟩,⟨⟨(R Z562 u76 76),(R Z4112 u76 76),(R (R Z7566 u24 24) u88 88),(R Z562 u76 76)⟩,⟨(R Z1494 u94 94),Z5095,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),Z6031,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3209,Z6712,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z741 15),Z4444,Z7783,(R u15 Z741 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5266,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2691,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2691,Z2691⟩,⟨Z3328,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z4747 u76 76) u112 112),Z1023,Z1023⟩,⟨Z2163,Z5662,Z2163,Z2163⟩,⟨(R u113 Z2947 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3880,Z7485,(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,(R Z4984 u76 76),Z1356,Z1356⟩,⟨Z2347,(R Z5870 u112 112),Z2347,Z2347⟩,⟨Z3109,Z6578,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z634 15),Z4168,(R Z7647 u44 44),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5137,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6064,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3237 63),(R Z6755 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4496,(R Z7836 u44 44),(R u15 Z759 15)⟩,⟨Z1923,Z5306,Z1923,Z1923⟩,⟨(R u113 Z2733 113),(R Z6211 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,(R (R Z6953 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3735,(R Z7248 u82 82),(R Z190 u100 100)⟩,⟨(R u22 Z1084 22),Z4827,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2183,Z5732,Z2183,Z2183⟩,⟨Z2994,Z6444,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z440 65),Z3992,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u65 Z440 65)⟩,⟨Z1394,(R Z5009 u76 76),Z1394,Z1394⟩,⟨(R Z2374 u38 38),Z5968,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3125 63),(R Z6612 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z690,Z4210,(R (R Z7700 u44 44) u94 94),Z690⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5179 u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2595 49),(R Z6103 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4544,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1975 102),Z5457,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2790,(R (R Z6240 u24 24) u88 88),Z2790,Z2790⟩,⟨Z3527,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34088 ok34088)
