import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s16468 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 6567707497755597504520) (lf 90119) (lf 90119)) (lf 7852204053) (lf 1925227) (lf 3195235)) (node (node (lf 5301739535) (lf 120960372588556) (lf 5301739535) (lf 5301739535)) (lf 125907840311429) (lf 138555110105330) (lf 1687630)) (node (node (lf 14429905047) (lf 1098959680724369428) (lf 14429905047) (lf 14429905047)) (lf 119861130453138) (lf 2072701) (lf 14966161420)) (node (node (lf 1564823) (lf 990910677626060856) (lf 1564823) (lf 1564823)) (lf 121510666272924) (lf 3391773) (lf 972878680487878712))) (node (node (node (lf 106501) (lf 7748461248061741924360) (lf 106501) (lf 106501)) (lf 8120639543) (lf 7584211023) (lf 3449251)) (node (node (lf 1224996691971784712) (lf 1044916484390076436) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 1035945575865442438) (lf 16577650871) (lf 7896125303430559924288)) (node (node (lf 119307280490633) (lf 7231952437086679138354) (lf 119307280490633) (lf 119307280490633)) (lf 1761367) (lf 2105595) (lf 1004418175557320724)) (node (node (lf 864779649611399312) (lf 945863681135755332) (lf 864779649611399312) (lf 864779649611399312)) (lf 1594336947366314084) (lf 3195179) (lf 1044957722250641476))) (node (node (node (lf 11208351879) (lf 1098953083654602760) (lf 11208351879) (lf 11208351879)) (lf 11585104751532957909018) (lf 1657395039200723052) (lf 112159850332176)) (node (node (lf 12013723795) (lf 990893083023835156) (lf 12013723795) (lf 12013723795)) (lf 59928551710789) (lf 136905775456473) (lf 860288693024784392)) (node (node (lf 6107389979) (lf 9002902918560800620594) (lf 6107389979) (lf 6107389979)) (lf 8120901719) (lf 8658034801) (lf 1004421475300212774)) (node (node (lf 25841409253391) (lf 990907380299087946) (lf 25841409253391) (lf 25841409253391)) (lf 827461) (lf 3178821) (lf 1098989372571549770))) (node (node (node (lf 83572548509828) (lf 882806686598234124) (lf 83572548509828) (lf 83572548509828)) (lf 1564735) (lf 16443662515) (lf 7896125281440327368728)) (node (node (lf 702645114753925252) (lf 7969903248337021779988) (lf 702645114753925252) (lf 702645114753925252)) (lf 13893165199) (lf 9187586568371679461560) (lf 122605478772748)) (node (node (lf 121506840682645) (lf 7969876246530466807864) (lf 121506840682645) (lf 121506840682645)) (lf 121510733439179) (lf 3318163) (lf 1004411580500721714)) (node (node (lf 1466419) (lf 1098997064119713880) (lf 1466419) (lf 1466419)) (lf 16577781927) (lf 3162451) (lf 134155184103540)))) (node (node (node (node (lf 1106053) (lf 990873291008933896) (lf 1106053) (lf 1106053)) (lf 93696104730989123407855638) (lf 7315742763) (lf 3211625)) (node (node (lf 11745239183) (lf 1098997064119549964) (lf 11745239183) (lf 11745239183)) (lf 15302434948) (lf 2023543) (lf 2064508)) (node (node (lf 48930482233353) (lf 7969822193439333613606) (lf 48930482233353) (lf 48930482233353)) (lf 5973368901) (lf 139105067245789) (lf 1004393986301149204)) (node (node (lf 2214830097) (lf 120958627971128) (lf 2214830097) (lf 2214830097)) (lf 138553297830044) (lf 3490079) (lf 1044940129259290680))) (node (node (node (lf 10000343173) (lf 9002839845076273135624) (lf 10000343173) (lf 10000343173)) (lf 4362543129) (lf 16175194343) (lf 3219847)) (node (node (lf 1319057) (lf 7305712375291212873748) (lf 1319057) (lf 1319057)) (lf 12175328519691929477130) (lf 70926621122665) (lf 119860458373196)) (node (node (lf 119309428072601) (lf 8560118010396182773810) (lf 119309428072601) (lf 119309428072601)) (lf 119311441748119) (lf 2105535) (lf 122610311659540)) (node (node (lf 1324114369164197927) (lf 972885278900027460) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1925351) (lf 3424565) (lf 1099000917779185732))) (node (node (node (lf 13356032135) (lf 882786895388639244) (lf 13356032135) (lf 13356032135)) (lf 138001260109979) (lf 1974505) (lf 100065759117336)) (node (node (lf 14161436819) (lf 7453367392674450538516) (lf 14161436819) (lf 14161436819)) (lf 13758980293) (lf 141303956283609) (lf 1004411577682149384)) (node (node (lf 14698127515) (lf 9002920932959310135346) (lf 14698127515) (lf 14698127515)) (lf 729113) (lf 8657969217) (lf 1099000915765919782)) (node (node (lf 11745419407) (lf 120959835930698) (lf 11745419407) (lf 11745419407)) (lf 134155989721284) (lf 3342661) (lf 1044957723190165586))) (node (node (node (lf 5033271307) (lf 120958627545100) (lf 5033271307) (lf 5033271307)) (lf 516143) (lf 16846315699) (lf 117658213859356)) (node (node (lf 85771907383428) (lf 7969939277134040809492) (lf 85771907383428) (lf 85771907383428)) (lf 16107815116) (lf 8389615731) (lf 105015708942348)) (node (node (lf 221207) (lf 9002893914660080746552) (lf 221207) (lf 221207)) (lf 121510733373595) (lf 3211529) (lf 120959098306610)) (node (lf 102266796662930) (lf 66528037642343) (lf 3490135) (lf 1099005867393450088)))) (node (node (node (node (lf 1204359) (lf 1098953083654062088) (lf 1204359) (lf 1204359)) (lf 135801968418967) (lf 16846250187) (lf 3244397)) (node (node (lf 11745222791) (lf 1099005860212703244) (lf 11745222791) (lf 11745222791)) (lf 1468229558850871302) (lf 7986667575) (lf 138552156323916)) (node (node (lf 101715094462613) (lf 9002956955159259398182) (lf 101715094462613) (lf 101715094462613)) (lf 5570600981) (lf 17249050869) (lf 882810540257738772)) (node (node (lf 4362346513) (lf 1098979471933669432) (lf 4362346513) (lf 4362346513)) (lf 23623368792) (lf 3227941) (lf 891820491177246788))) (node (node (node (lf 2617319431) (lf 8560199052099731406856) (lf 2617319431) (lf 2617319431)) (lf 106115288719513) (lf 16040911055) (lf 3359103)) (node (node (lf 5570224147) (lf 8560090972305744085012) (lf 5570224147) (lf 5570224147)) (lf 113813212455051) (lf 66527500640313) (lf 138555109113976)) (node (node (lf 7969822190145161576596) (lf 7748515314347014651954) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 135804116066455) (lf 2023663) (lf 122605479493652)) (node (node (lf 100067236438150) (lf 1098999268511744068) (lf 100067236438150) (lf 100067236438150)) (lf 1876069) (lf 3359035) (lf 122610312069190))) (node (node (node (lf 9739988966106397196292) (lf 972858889278226444) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532061) (lf 7852679219) (lf 117657945423896)) (node (node (lf 172051) (lf 8560172037099036901396) (lf 172051) (lf 172051)) (lf 120960038027460) (lf 136905641107641) (lf 1004421473286946824)) (node (node (lf 1286173) (lf 9002983983354093436978) (lf 1286173) (lf 1286173)) (lf 14564376728) (lf 17249018049) (lf 14967078954)) (node (node (lf 1071961176664227982) (lf 972892975481421906) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6912794663) (lf 3293511) (lf 122610312216664))) (node (node (node (lf 13624369291) (lf 945863679390810124) (lf 13624369291) (lf 13624369291)) (lf 1564847) (lf 68727597867123) (lf 117658213859356)) (node (node (lf 5838675991) (lf 9002956945263654748180) (lf 5838675991) (lf 5838675991)) (lf 16107798672) (lf 8255135803) (lf 108864469516300)) (node (node (lf 1319055) (lf 9002902921859335503928) (lf 1319055) (lf 1319055)) (lf 8191345281055680184474) (lf 3244301) (lf 122607492759602)) (node (lf 1089973376620322962) (lf 1621361843598311524) (lf 3490139) (lf 801715503818178568)))) (node (node (node (node (lf 872488965) (lf 990889783683596296) (lf 872488965) (lf 872488965)) (lf 9076653868811560468630) (lf 110016824881924623630630988) (lf 3506545)) (node (node (lf 1187857) (lf 7748380189865518874644) (lf 1187857) (lf 1187857)) (lf 126458200178887) (lf 16712130743) (lf 112163071557696)) (node (node (lf 88520954912905) (lf 882803388063301674) (lf 88520954912905) (lf 88520954912905)) (lf 7852466197) (lf 1056891) (lf 1004411578487455764)) (node (node (lf 10805813393) (lf 9002920942854914785348) (lf 10805813393) (lf 10805813393)) (lf 843877) (lf 3211559) (lf 1004421477313478724))) (node (node (node (lf 9597689991) (lf 120955406745608) (lf 9597689991) (lf 9597689991)) (lf 136352328261814) (lf 1974385) (lf 83572547584016)) (node (node (lf 10134659219) (lf 7305739396888977145876) (lf 10134659219) (lf 10134659219)) (lf 1053955576194228362) (lf 113643749955257345633878072) (lf 1004384089891045384)) (node (node (lf 1269787) (lf 9002893911361545863218) (lf 1269787) (lf 1269787)) (lf 9076798002144061472918) (lf 2105473) (lf 1004403883113906214)) (node (node (lf 1035927981531652230) (lf 9002920943954426413126) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 7852630117) (lf 3473729) (lf 1099000917913403462))) (node (node (node (lf 684626317392527492) (lf 1098959680723648524) (lf 684626317392527492) (lf 684626317392527492)) (lf 2072769) (lf 7718199347) (lf 9150449835259330035736)) (node (node (lf 237589) (lf 7969885233938512265236) (lf 237589) (lf 237589)) (lf 13893198023) (lf 136904835801273) (lf 105012488142856)) (node (node (lf 10537361557) (lf 1098976173398786098) (lf 10537361557) (lf 10537361557)) (lf 16644776088) (lf 3219847) (lf 882803388063408178)) (node (node (lf 1974465) (lf 9003056058540317540434) (lf 1974465) (lf 1974465)) (lf 15638257831) (lf 3359055) (lf 1099000919121363032))) (node (node (node (lf 9887580933094851559428) (lf 1098987168514752524) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 1581217) (lf 139104933028083) (lf 1523770)) (node (node (lf 12282175639) (lf 120956212051988) (lf 12282175639) (lf 12282175639)) (lf 63227757748243) (lf 16980598971) (lf 122610042732556)) (node (node (lf 1269903) (lf 9002920936257845018680) (lf 1269903) (lf 1269903)) (lf 139103053766861) (lf 3490065) (lf 1004410481391730744)) (node (lf 958515) (lf 131957033582820) (lf 3440993) (lf 1044909887320064008))))) (node (node (node (node (node (lf 155655) (lf 6789068426640514777096) (lf 155655) (lf 155655)) (lf 958485) (lf 7449976939) (lf 3309923)) (node (node (lf 5301723147) (lf 1098993765584617484) (lf 5301723147) (lf 5301723147)) (lf 15302492357) (lf 136355885498596) (lf 1753174)) (node (node (lf 1253401) (lf 1098969576328478758) (lf 1253401) (lf 1253401)) (lf 133055269986450) (lf 68727732084845) (lf 134153237331980)) (node (node (lf 1826967) (lf 8560262128882793775160) (lf 1826967) (lf 1826967)) (lf 138553297944732) (lf 3473693) (lf 972882535221231672))) (node (node (node (lf 4630618117) (lf 7969822176946659196936) (lf 4630618117) (lf 4630618117)) (lf 35737953558553) (lf 7584210991) (lf 3506553)) (node (node (lf 1187983) (lf 81371108556820) (lf 1187983) (lf 1187983)) (lf 50033081294923) (lf 2039929) (lf 8043699256020504772672)) (node (node (lf 119309428007061) (lf 7453313365971596410930) (lf 119309428007061) (lf 119309428007061)) (lf 48934106587207) (lf 2105591) (lf 972882532805312532)) (node (node (lf 19596607492) (lf 9002956971651933814852) (lf 19596607492) (lf 19596607492)) (lf 1892581) (lf 3309867) (lf 107764958199876))) (node (node (node (lf 13355835527) (lf 747678904554258444) (lf 13355835527) (lf 13355835527)) (lf 12550824091) (lf 1657395039200723048) (lf 136349106503696)) (node (node (lf 14161207443) (lf 8560117993903508357140) (lf 14161207443) (lf 14161207443)) (lf 42336231399437) (lf 136905775456441) (lf 882810539452432392)) (node (node (lf 10537361555) (lf 7748542335944778924082) (lf 10537361555) (lf 10537361555)) (lf 8120901719) (lf 1056889) (lf 122610311807014)) (node (node (lf 61026049810471) (lf 9002956974950468698186) (lf 61026049810471) (lf 61026049810471)) (lf 16443580645) (lf 3195205) (lf 1099000918181838922))) (node (node (node (lf 1006739467) (lf 891813885987192844) (lf 1006739467) (lf 1006739467)) (lf 532543) (lf 16577880275) (lf 9150548914451132366872)) (node (node (lf 702645114753925252) (lf 990902978628632596) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040714383) (lf 9445854497302006923448) (lf 122606686879756)) (node (node (lf 14832378013) (lf 990899682509619256) (lf 14832378013) (lf 14832378013)) (lf 138003542139091) (lf 3326211) (lf 1004418177570586674)) (node (node (lf 3959873587) (lf 127558113656936) (lf 3959873587) (lf 3959873587)) (lf 15503777959) (lf 3424597) (lf 134155385667700)))) (node (node (node (node (lf 1138821) (lf 8559955857719852957704) (lf 1138821) (lf 1138821)) (lf 101717107957927) (lf 7449960491) (lf 3309929)) (node (node (lf 13892722831) (lf 127558113624076) (lf 13892722831) (lf 13892722831)) (lf 125358017388676) (lf 8121147507) (lf 117661435084876)) (node (node (lf 48932092846089) (lf 7748515307749944885286) (lf 48932092846089) (lf 48932092846089)) (lf 7852466259) (lf 16980599029) (lf 122605478952980)) (node (node (lf 270365) (lf 1098999267706437688) (lf 270365) (lf 270365)) (lf 1827035) (lf 3522847) (lf 105015709368376))) (node (node (node (lf 13221568645) (lf 7748515291257270468616) (lf 13221568645) (lf 13221568645)) (lf 8120705081) (lf 16175194319) (lf 3375485)) (node (node (lf 1204243) (lf 7453286327881157722132) (lf 1204243) (lf 1204243)) (lf 12175328519692063694858) (lf 66528306077785) (lf 136353133035596)) (node (node (lf 119309428007049) (lf 828760195219259442) (lf 119309428007049) (lf 119309428007049)) (lf 135804250415303) (lf 2056439) (lf 1044940126843371540)) (node (node (lf 1324114368627269638) (lf 9002983993249698086980) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1990887) (lf 3359031) (lf 1004413780866187334))) (node (node (node (lf 1122313) (lf 891794094777597964) (lf 1122313) (lf 1122313)) (lf 1126004372998078618) (lf 2105585) (lf 105563317338136)) (node (node (lf 7748434236364146507923) (lf 7748515297854340235284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14832738507) (lf 141303956283577) (lf 909832137216704520)) (node (node (lf 14698111123) (lf 8560235103986494619698) (lf 14698111123) (lf 14698111123)) (lf 8120901657) (lf 1056833) (lf 105015708942378)) (node (node (lf 16040452263) (lf 1098999268914397258) (lf 16040452263) (lf 16040452263)) (lf 1892455) (lf 3162439) (lf 122609640243282))) (node (node (node (lf 2885902347) (lf 1044936275599491084) (lf 2885902347) (lf 2885902347)) (lf 1581247) (lf 16309182643) (lf 119857237147676)) (node (node (lf 85772108734596) (lf 990907376675209236) (lf 85772108734596) (lf 85772108734596)) (lf 13826097296) (lf 8389615707) (lf 122607894986764)) (node (node (lf 10551816850932691550222) (lf 7748524324844804292664) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 138003542139035) (lf 3293449) (lf 122610311905330)) (node (lf 133053390700723) (lf 13282196226605860044900) (lf 3539287) (lf 134153237332076)))) (node (node (node (node (lf 1204363) (lf 7231925392399170682888) (lf 1204363) (lf 1204363)) (lf 7010591510958326464662) (lf 137454927306954) (lf 3342701)) (node (node (lf 13892706439) (lf 134148204101644) (lf 13892706439) (lf 13892706439)) (lf 1468229559387742214) (lf 16712130803) (lf 7527109351664846848054)) (node (node (lf 119307280507029) (lf 9003056034351061729318) (lf 119307280507029) (lf 119307280507029)) (lf 7852417045) (lf 17249050845) (lf 1004410478975811604)) (node (node (lf 270353) (lf 9002902928456405270596) (lf 270353) (lf 270353)) (lf 193522637144096) (lf 3309861) (lf 1004411581708681284))) (node (node (node (lf 4764803079) (lf 8560235080896750436360) (lf 4764803079) (lf 4764803079)) (lf 136901614297241) (lf 16040911023) (lf 3383707)) (node (node (lf 3422773267) (lf 801722104780570644) (lf 3422773267) (lf 3422773267)) (lf 129207314800843) (lf 113643749955258445950812216) (lf 9298276037806919712880)) (node (node (lf 7969822186296669536392) (lf 7969876243231931924530) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076798002144061571270) (lf 2023647) (lf 1099000914557960212)) (node (node (lf 126456052433063) (lf 1044942872938086468) (lf 126456052433063) (lf 126456052433063)) (lf 7315726437) (lf 3350935) (lf 108864469827654))) (node (node (node (lf 1188959098322862084) (lf 120956211331084) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 2072763) (lf 7986896979) (lf 7084369463003828371480)) (node (node (lf 1946361877) (lf 882786898073387028) (lf 1946361877) (lf 1946361877)) (lf 1695823) (lf 141303956185305) (lf 120959097962504)) (node (node (lf 15944730714125) (lf 1044956071775240242) (lf 15944730714125) (lf 15944730714125)) (lf 136354006220952) (lf 3162371) (lf 127556167467050)) (node (node (lf 1581231) (lf 9002984000946279481426) (lf 1581231) (lf 1581231)) (lf 16040927463) (lf 3342663) (lf 1044953873624399960))) (node (node (node (lf 111061010333835) (lf 972885277557686284) (lf 111061010333835) (lf 111061010333835)) (lf 11806492703664705568800) (lf 8389599349) (lf 105565330604086)) (node (node (lf 5838921751) (lf 990910675210141716) (lf 5838921751) (lf 5838921751)) (lf 1728595) (lf 16980599027) (lf 122608834625548)) (node (node (lf 1564833) (lf 7969903268128231079992) (lf 1564833) (lf 1564833)) (lf 9224371956933029675162) (lf 3293453) (lf 1098976173398417458)) (node (lf 466995) (lf 1621361844068098148) (lf 3318163) (lf 828737101985054728)))) (node (node (node (node (lf 73733) (lf 9002812823478508863496) (lf 73733) (lf 73733)) (lf 1515577) (lf 13429788193594314408036) (lf 3252619)) (node (node (lf 9346855575561) (lf 8560036929110215540756) (lf 9346855575561) (lf 9346855575561)) (lf 117661570228358) (lf 16577880247) (lf 117660629778496)) (node (node (lf 101715631349909) (lf 882806686598234154) (lf 101715631349909) (lf 101715631349909)) (lf 7852302357) (lf 1056887) (lf 909808493555867668)) (node (node (lf 10805780625) (lf 7969939303522319876164) (lf 10805780625) (lf 10805780625)) (lf 876645) (lf 3309863) (lf 120959433957444))) (node (node (node (lf 10134560903) (lf 1098999264485212168) (lf 10134560903) (lf 10134560903)) (lf 1116998273120780440) (lf 62129856946281) (lf 100065222246416)) (node (node (lf 10403094675) (lf 7453313349478921994260) (lf 10403094675) (lf 10403094675)) (lf 1053962173263995018) (lf 136905775554793) (lf 1004393985495842824)) (node (node (lf 3959660571) (lf 7453376416366379712562) (lf 3959660571) (lf 3959660571)) (lf 9076798001593970114710) (lf 8658067577) (lf 1004410480183771174)) (node (node (lf 1342130966160039946) (lf 9002956972751445442630) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 7315693637) (lf 3506497) (lf 1004418179181199434))) (node (node (node (lf 684626317392527492) (lf 1098969576328445964) (lf 684626317392527492) (lf 684626317392527492)) (lf 16980123805) (lf 16577896691) (lf 112160387203096)) (node (node (lf 172037) (lf 990900779605344276) (lf 172037) (lf 172037)) (lf 16040714443) (lf 9445854497302812360920) (lf 122604674187272)) (node (node (lf 121506572230805) (lf 7305793459875714990136) (lf 121506572230805) (lf 121506572230805)) (lf 1794139) (lf 3227907) (lf 882810542271004722)) (node (node (lf 1974417) (lf 1098993765584830546) (lf 1974417) (lf 1974417)) (lf 16040911047) (lf 3440975) (lf 127558114336872))) (node (node (node (lf 81000833945388945089052676) (lf 972888576092618764) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 2105537) (lf 139104933028069) (lf 1572928)) (node (node (lf 14429659287) (lf 1098999265290518548) (lf 14429659287) (lf 14429659287)) (lf 12470512453668972421138) (lf 16846315739) (lf 14765514764)) (node (node (lf 1564827) (lf 7969939296925250109496) (lf 1564827) (lf 1564827)) (lf 121510733389981) (lf 3424537) (lf 1004411580903374904)) (node (lf 7852154901) (lf 136355080093924) (lf 3490145) (lf 1098953083653816328))))) (node (node (node (node (node (lf 155659) (lf 7231790284410349322248) (lf 155659) (lf 155659)) (lf 1387172460663029780) (lf 8255283307) (lf 3342691)) (node (node (lf 5301723143) (lf 1044953867785797644) (lf 5301723143) (lf 5301723143)) (lf 13691822212) (lf 138554908754148) (lf 1966192)) (node (node (lf 31337759285257) (lf 7231925408891845099558) (lf 31337759285257) (lf 31337759285257)) (lf 133055538421906) (lf 1711438235534573684) (lf 134155384815628)) (node (node (lf 1564815) (lf 972878681830260792) (lf 1564815) (lf 1564815)) (lf 1135028616763637916) (lf 3359007) (lf 1004421476508172344))) (node (node (node (lf 172037) (lf 990893082218528776) (lf 172037) (lf 172037)) (lf 66524816023607) (lf 7449731119) (lf 3539321)) (node (node (lf 10805715081) (lf 6789203541226405904404) (lf 10805715081) (lf 10805715081)) (lf 58829174300683) (lf 66528440393833) (lf 9298077853035035983936)) (node (node (lf 101715631349897) (lf 7969822200036403380274) (lf 101715631349897) (lf 101715631349897)) (lf 12618104419557713788950) (lf 2105583) (lf 1004421474092253204)) (node (node (lf 1368103) (lf 990910678431367236) (lf 1368103) (lf 1368103)) (lf 1925349) (lf 3326251) (lf 122608700719172))) (node (node (node (lf 11208417415) (lf 801722100888010764) (lf 11208417415) (lf 11208417415)) (lf 16845856947) (lf 16175194345) (lf 112159850332176)) (node (node (lf 12013756563) (lf 828743702544842772) (lf 12013756563) (lf 12013756563)) (lf 59928551710733) (lf 136905775325369) (lf 1004410478170505224)) (node (node (lf 10537361547) (lf 7969903264829696196658) (lf 10537361547) (lf 10537361547)) (lf 66526426882073) (lf 8658034753) (lf 122606687453222)) (node (node (lf 11142328850567594852366) (lf 972888577434910794) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 15638241477) (lf 3227973) (lf 1004421478253002834))) (node (node (node (lf 1812045835) (lf 909828284765110284) (lf 1812045835) (lf 1812045835)) (lf 516155) (lf 16577880243) (lf 1277980)) (node (node (lf 85772108734610) (lf 909808495837659156) (lf 85772108734610) (lf 85772108734610)) (lf 8781650092016033906830) (lf 9445854496202495295672) (lf 105015306240012)) (node (node (lf 14832345237) (lf 8560172056890246201400) (lf 14832345237) (lf 14832345237)) (lf 121510733439131) (lf 3350935) (lf 972882534818578482)) (node (node (lf 7717969971) (lf 134155183489132) (lf 7717969971) (lf 7717969971)) (lf 9076870068535266164902) (lf 3490133) (lf 127556167499880)))) (node (node (node (node (lf 1204357) (lf 666607518889443336) (lf 1204357) (lf 1204357)) (lf 135802102669491) (lf 7181262891) (lf 3342697)) (node (node (lf 11745222795) (lf 14764834828) (lf 11745222795) (lf 11745222795)) (lf 1630279) (lf 8121147479) (lf 119860458373196)) (node (node (lf 84628054252200188107210772) (lf 9002893904764476096550) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 5973368853) (lf 16980599005) (lf 1004400583371014164)) (node (node (lf 2214797329) (lf 1044936275868319800) (lf 2214797329) (lf 2214797329)) (lf 1827031) (lf 3178789) (lf 122607895412792))) (node (node (node (lf 13221666949) (lf 990899679288393736) (lf 13221666949) (lf 13221666949)) (lf 8120639513) (lf 16040943823) (lf 3391869)) (node (node (lf 3422724115) (lf 7748434233061047418900) (lf 3422724115) (lf 3422724115)) (lf 120410416455883) (lf 66528306077753) (lf 119861129461846)) (node (node (lf 6789122479188201341064) (lf 7305793456577180106802) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 119311441649815) (lf 2056431) (lf 1044957719029415956)) (node (node (lf 1324114369164140550) (lf 1044956072983199812) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 1990891) (lf 3424567) (lf 1004418178912763974))) (node (node (node (lf 13745036271623) (lf 909808493555515404) (lf 13745036271623) (lf 13745036271623)) (lf 1581243) (lf 1990771) (lf 1245208)) (node (node (lf 1220629) (lf 7969876226739257507860) (lf 1220629) (lf 1220629)) (lf 121509793849541) (lf 136905641238745) (lf 945860934235734024)) (node (node (lf 14698373275) (lf 9002956961756329164850) (lf 14698373275) (lf 14698373275)) (lf 136903762043033) (lf 17249050873) (lf 107764957872170)) (node (node (lf 16040452239) (lf 1098989367538319434) (lf 16040452239) (lf 16040452239)) (lf 7047274567) (lf 3211591) (lf 1099000918718709842))) (node (node (node (lf 5033517067) (lf 101162317971468) (lf 5033517067) (lf 5033517067)) (lf 1564859) (lf 9224480056519836713138) (lf 7527136358968959959068)) (node (node (lf 1237015) (lf 8560235087493820203028) (lf 1237015) (lf 1237015)) (lf 131955221430416) (lf 8389615675) (lf 107764957872140)) (node (node (lf 1319067) (lf 7969885253729721565240) (lf 1319067) (lf 1319067)) (lf 138003407790235) (lf 3326217) (lf 1044940128856637490)) (node (lf 133053122240658) (lf 13282196226605860044900) (lf 3359067) (lf 134155384815724)))) (node (node (node (node (lf 80273610948740) (lf 7453286321284087955464) (lf 80273610948740) (lf 80273610948740)) (lf 9076653869361651925142) (lf 68727060930667) (lf 3457393)) (node (node (lf 13892968591) (lf 747678904822841364) (lf 13892968591) (lf 13892968591)) (lf 12027736550504854511622) (lf 16712130791) (lf 9150449851752004452406)) (node (node (lf 119307280507017) (lf 1098969576329019430) (lf 119307280507017) (lf 119307280507017)) (lf 7852466245) (lf 16980549853) (lf 891794094777950228)) (node (node (lf 532513) (lf 7969903274725300846660) (lf 532513) (lf 532513)) (lf 23623368736) (lf 3326245) (lf 1004413780731969604))) (node (node (node (lf 4764917767) (lf 9002956938666584981512) (lf 4764917767) (lf 4764917767)) (lf 136902151184537) (lf 16040714415) (lf 3441023)) (node (node (lf 5570256915) (lf 9002812830075578630164) (lf 5570256915) (lf 5570256915)) (lf 1053962173398221003) (lf 113643491687329514818043960) (lf 105012487356424)) (node (node (lf 7969822190145161576584) (lf 990899682106966066) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8191327264458147414166) (lf 2023615) (lf 860285396503117862)) (node (node (lf 126455515504774) (lf 9003056050843736145988) (lf 126455515504774) (lf 126455515504774)) (lf 7047258181) (lf 3408193) (lf 122608834936902))) (node (node (node (lf 1188963496369373188) (lf 1044916484389896204) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 16980074653) (lf 7986896947) (lf 9150404799263056248856)) (node (node (lf 1946361877) (lf 9002893894868871446548) (lf 1946361877) (lf 1946361877)) (lf 1504262753983479822) (lf 141303956185273) (lf 122610311561224)) (node (node (lf 18143888187405) (lf 1098999267303784498) (lf 18143888187405) (lf 18143888187405)) (lf 136354006220952) (lf 3187075) (lf 134155384815658)) (node (node (lf 1974447) (lf 120960372801618) (lf 1974447) (lf 1974447)) (lf 16577798375) (lf 3162443) (lf 118760074477656))) (node (node (node (lf 42332338626571) (lf 120959432949772) (lf 42332338626571) (lf 42332338626571)) (lf 1441222253865320480) (lf 991349) (lf 1490998)) (node (node (lf 10268893331) (lf 972858890620960788) (lf 10268893331) (lf 10268893331)) (lf 6107619411) (lf 16980599019) (lf 122609640030220)) (node (node (lf 1826977) (lf 8560199078488010473528) (lf 1826977) (lf 1826977)) (lf 9224371956933029609626) (lf 3326221) (lf 1099000916571226162)) (node (lf 7852204083) (lf 136905372803303) (lf 3375457) (lf 882780298318807048)))) (node (node (node (node (lf 4630585349) (lf 7231952413996934955016) (lf 4630585349) (lf 4630585349)) (lf 4362543159) (lf 13429734148749317144652) (lf 3375481)) (node (node (lf 18143082815497) (lf 747678909252026388) (lf 18143082815497) (lf 18143082815497)) (lf 126457663250566) (lf 16577781975) (lf 136352327729216)) (node (node (lf 119307817394325) (lf 972878680487821354) (lf 119307817394325) (lf 119307817394325)) (lf 1531287650886631492) (lf 1007727) (lf 909832138022010900)) (node (node (lf 12953329817) (lf 990907379896434756) (lf 12953329817) (lf 12953329817)) (lf 876647) (lf 3326247) (lf 122610312052804))) (node (node (node (lf 11208302727) (lf 1044909887589253128) (lf 11208302727) (lf 11208302727)) (lf 136352328261784) (lf 70926084186217) (lf 105562780467216)) (node (node (lf 12013707411) (lf 7748461254658811691028) (lf 12013707411) (lf 12013707411)) (lf 1053962173398212746) (lf 136905775554777) (lf 105012487602184)) (node (node (lf 6107144219) (lf 7748524321546269409330) (lf 6107144219) (lf 6107144219)) (lf 1777753) (lf 8658067569) (lf 1004411579695415334)) (node (node (lf 1342130966965346314) (lf 1098999268645961798) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 893029) (lf 3522881) (lf 122610312101962))) (node (node (node (lf 79174032212100) (lf 828760191729549324) (lf 79174032212100) (lf 79174032212100)) (lf 2072733) (lf 16846332147) (lf 117657945423896)) (node (node (lf 86321931657363) (lf 891794097328144404) (lf 86321931657363) (lf 86321931657363)) (lf 13893197967) (lf 9445854497302812360888) (lf 1099000913752653832)) (node (node (lf 14832345243) (lf 7453367412465659838520) (lf 14832345243) (lf 14832345243)) (lf 1558312547387064346) (lf 3252619) (lf 1004410480989077554)) (node (node (lf 16174817425) (lf 1098999269853921368) (lf 16174817425) (lf 16174817425)) (lf 16040911015) (lf 3490127) (lf 127558315901032))) (node (node (node (lf 9887797105876965343236) (lf 120959835652108) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1613893) (lf 1135043461982863588) (lf 112163071557696)) (node (node (lf 14429642899) (lf 1044916484659019796) (lf 14429642899) (lf 14429642899)) (lf 133605361344659) (lf 16846250203) (lf 14967078924)) (node (node (lf 1826971) (lf 990907379091128376) (lf 1826971) (lf 1826971)) (lf 139103053652125) (lf 3490073) (lf 1004413779926663224)) (node (lf 466965) (lf 136355549880550) (lf 3514795) (lf 6124985639985762959368))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7748299118475156291592) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 1499191) (lf 7315742795) (lf 3178857)) (node (node (lf 5301985295) (lf 118754504278028) (lf 5301985295) (lf 5301985295)) (lf 125358017388676) (lf 138555110105316) (lf 2031736)) (node (node (lf 48929945329673) (lf 7231952430489609371686) (lf 48929945329673) (lf 48929945329673)) (lf 1089990970954113170) (lf 1711438235534573676) (lf 860278798225293332)) (node (node (lf 8191210140627507527822) (lf 9002983986652628320312) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1135028616763637916) (lf 3440927) (lf 120959098355768))) (node (node (node (lf 565253) (lf 828737105475076104) (lf 565253) (lf 565253)) (lf 66524279136281) (lf 16175194347) (lf 3187075)) (node (node (lf 1187977) (lf 7231925398996240449556) (lf 1187977) (lf 1187977)) (lf 12175328513094859710474) (lf 66528440295513) (lf 117661435084876)) (node (node (lf 119307817394313) (lf 990893085037101106) (lf 119307817394313) (lf 119307817394313)) (lf 119311441748167) (lf 2105567) (lf 120959098060820)) (node (node (lf 1324087980348203014) (lf 8560262135479863541828) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1990885) (lf 3506479) (lf 1098986074036666436))) (node (node (node (lf 13355901063) (lf 828743699054886924) (lf 13355901063) (lf 13355901063)) (lf 16845856923) (lf 1974511) (lf 7895909108658213191704)) (node (node (lf 14161240211) (lf 9002839851673342902292) (lf 14161240211) (lf 14161240211)) (lf 59928551661581) (lf 141303956283625) (lf 891817738707189768)) (node (node (lf 12550643867) (lf 8560199075189475590194) (lf 12550643867) (lf 12550643867)) (lf 991321) (lf 1056881) (lf 1098983323579875366)) (node (node (lf 11142328850567594819598) (lf 9002983996548232970314) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16443547845) (lf 3293509) (lf 122610312167506))) (node (node (node (lf 2885787659) (lf 972878680487821324) (lf 2885787659) (lf 2885787659)) (lf 516151) (lf 16846315731) (lf 112160655638556)) (node (node (lf 83572884127876) (lf 9002920916466635718676) (lf 83572884127876) (lf 83572884127876)) (lf 16174932173) (lf 2056315) (lf 122607492284428)) (node (node (lf 990879889489084564) (lf 882806689282687032) (lf 990879889489084564) (lf 990879889489084564)) (lf 138003542139083) (lf 3178761) (lf 1004421476105519154)) (node (node (lf 7718002739) (lf 1099005860212736104) (lf 7718002739) (lf 7718002739)) (lf 1908841) (lf 3424599) (lf 1099005865245966440)))) (node (node (node (node (lf 1138823) (lf 9002677715489687502856) (lf 1138823) (lf 1138823)) (lf 135802102669479) (lf 16040943819) (lf 3178861)) (node (node (lf 13892706443) (lf 134155183489036) (lf 13892706443) (lf 13892706443)) (lf 1468220762757849094) (lf 8121147447) (lf 136353133035596)) (node (node (lf 84122774184073) (lf 8560235097389424853030) (lf 84122774184073) (lf 84122774184073)) (lf 7852417093) (lf 141304224719069) (lf 1004403881905946644)) (node (node (lf 4362346521) (lf 9003056044246666379320) (lf 4362346521) (lf 4362346521)) (lf 1827023) (lf 3195173) (lf 1099000916973879352))) (node (node (node (lf 1105927) (lf 9002893888271801679880) (lf 1105927) (lf 1105927)) (lf 66524816023577) (lf 16040943791) (lf 3416479)) (node (node (lf 5570207763) (lf 7969795161945964691476) (lf 5570207763) (lf 5570207763)) (lf 129206509478091) (lf 66528305946681) (lf 136353804124246)) (node (node (lf 7969714099905612644488) (lf 7453367409167124955186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 135804116164807) (lf 2056383) (lf 105013293449236)) (node (node (lf 127005875364007) (lf 120959433277508) (lf 127005875364007) (lf 127005875364007)) (lf 133056612319460) (lf 3506487) (lf 1004421477447696454))) (node (node (node (lf 9739988966106397196292) (lf 945837291111350284) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16980123835) (lf 7852679251) (lf 112160387203096)) (node (node (lf 1946329107) (lf 990899680093700116) (lf 1946329107) (lf 1946329107)) (lf 14832738501) (lf 136905641238713) (lf 1004418174752014344)) (node (node (lf 8043618171440365453450) (lf 990910677223407666) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 16644776150) (lf 17249018097) (lf 118760074313770)) (node (node (lf 131403384938639) (lf 990910679370891346) (lf 131403384938639) (lf 131403384938639)) (lf 7047274535) (lf 3227975) (lf 120960776134744))) (node (node (node (lf 13624270987) (lf 1098979471933243404) (lf 13624270987) (lf 13624270987)) (lf 1564855) (lf 2007157) (lf 112160655638556)) (node (node (lf 3691192343) (lf 945837292856688660) (lf 3691192343) (lf 3691192343)) (lf 16107815056) (lf 8255332411) (lf 122608700391436)) (node (node (lf 1319063) (lf 8560181064089500958776) (lf 1319063) (lf 1319063)) (lf 9224371956933029675210) (lf 3178765) (lf 105015306715186)) (node (lf 133053390676114) (lf 1621357445551800420) (lf 3391835) (lf 666607512983797768)))) (node (node (node (node (lf 1089541) (lf 7748434226463977652232) (lf 1089541) (lf 1089541)) (lf 9076653869361651826838) (lf 68727060930637) (lf 3482023)) (node (node (lf 7600842263877932630150) (lf 7231871355800711905300) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 127008023109831) (lf 16712130775) (lf 112162668904506)) (node (node (lf 119309428007063) (lf 828760191729549354) (lf 119309428007063) (lf 119309428007063)) (lf 5973254165) (lf 1153060609606975708) (lf 891817739512496148)) (node (node (lf 10805813401) (lf 990902981849858116) (lf 10805813401) (lf 10805813401)) (lf 193522637144096) (lf 3162407) (lf 1004418178778546244))) (node (node (node (lf 4765048839) (lf 1044956068956667912) (lf 4765048839) (lf 4765048839)) (lf 105565532897432) (lf 8855513644349823500462) (lf 3506559)) (node (node (lf 5570453523) (lf 7231952420594004721684) (lf 5570453523) (lf 5570453523)) (lf 981897982156300426) (lf 113643749955258445145505848) (lf 122604673400840)) (node (node (lf 7969822190145161560200) (lf 8560172053591711318066) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076798002144061571222) (lf 9445859000902036996286) (lf 1004400584578973734)) (node (node (lf 126456052375686) (lf 1098986069003436100) (lf 126456052375686) (lf 126456052375686)) (lf 860261) (lf 3440961) (lf 1098987173548294214))) (node (node (node (lf 1188963496839159812) (lf 81371108376588) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1581213) (lf 8255332403) (lf 105563317338136)) (node (node (lf 204821) (lf 7453376399873705295892) (lf 204821) (lf 204821)) (lf 1504262753983447054) (lf 141303956054201) (lf 1044940126038065160)) (node (node (lf 1279039888305635348) (lf 9003056040948131495986) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 136354006220952) (lf 3195139) (lf 1004403883919212594)) (node (node (lf 1581201) (lf 1098999269451268178) (lf 1581201) (lf 1581201)) (lf 15638257863) (lf 3293515) (lf 1098997069152944216))) (node (node (node (lf 42333143965709) (lf 1098986069003108364) (lf 42333143965709) (lf 42333143965709)) (lf 1581241) (lf 1024117) (lf 105565599039546)) (node (node (lf 10268893319) (lf 9002983966861419020308) (lf 10268893319) (lf 10268893319)) (lf 7718232147) (lf 16980599003) (lf 118760074313740)) (node (node (lf 1269911) (lf 909828287046959160) (lf 1269911) (lf 1269911)) (lf 9224371956382669815962) (lf 3375377) (lf 882806686598291512)) (node (lf 417813) (lf 136905372803301) (lf 3408225) (lf 120955405959176)))) (node (node (node (node (lf 1409392645) (lf 7453313342881852227592) (lf 1409392645) (lf 1409392645)) (lf 3825655833) (lf 13429788191944845590604) (lf 3424633)) (node (node (lf 1224996691971784716) (lf 9002758786880050085908) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 126458200121478) (lf 16577781943) (lf 138551351017536)) (node (node (lf 101715094446217) (lf 1099005860212703274) (lf 101715094446217) (lf 101715094446217)) (lf 1531287650886516756) (lf 14093889000144529899582) (lf 1004413777510744084)) (node (node (lf 12953329809) (lf 8560235113882099269700) (lf 12953329809) (lf 12953329809)) (lf 942187) (lf 3162411) (lf 1044942878508122180))) (node (node (node (lf 13355786375) (lf 9003056017858387312648) (lf 13355786375) (lf 13355786375)) (lf 1531963) (lf 13577380161132323242088) (lf 1179664)) (node (node (lf 14161191059) (lf 7969822183543728963604) (lf 14161191059) (lf 14161191059)) (lf 1679437) (lf 136905775554745) (lf 860285394489851912)) (node (node (lf 3959644179) (lf 990900781618610226) (lf 3959644179) (lf 3959644179)) (lf 729175) (lf 1056893) (lf 1004418176765280294)) (node (node (lf 1433647) (lf 1098987168515063878) (lf 1433647) (lf 1433647)) (lf 958565) (lf 3547567) (lf 122609103372362))) (node (node (node (lf 83572548509830) (lf 1098976173398310924) (lf 83572548509830) (lf 83572548509830)) (lf 138551351525532) (lf 16443662547) (lf 136349643374616)) (node (node (lf 86321931657349) (lf 9002902902068126203924) (lf 86321931657349) (lf 86321931657349)) (lf 16040714439) (lf 9445854497302812229816) (lf 105013292728332)) (node (node (lf 10805813397) (lf 7748515317645549535288) (lf 10805813397) (lf 10805813397)) (lf 1558312547386998810) (lf 3293443) (lf 891817741525762098)) (node (node (lf 131954281660560) (lf 1044953868054364248) (lf 131954281660560) (lf 131954281660560)) (lf 16577781959) (lf 3539279) (lf 14967079020))) (node (node (node (lf 9887797112474035109892) (lf 1098989367538040844) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1459221259950268420) (lf 1135043461982863588) (lf 1671244)) (node (node (lf 14429642887) (lf 9003056024455457079316) (lf 14429642887) (lf 14429642887)) (lf 133055538446547) (lf 16846119099) (lf 127556167467020)) (node (node (lf 1237135) (lf 9002956965054864048184) (lf 1237135) (lf 1237135)) (lf 138553297944780) (lf 3375389) (lf 1004418177973239864)) (node (lf 958521) (lf 136355549880548) (lf 3162467) (lf 666607514460258312))))))
set_option maxRecDepth 524288 in
private def p16468 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16cc2ca45758b6615d22b6c5b30ad9155e2f985568ae717cc2b946018c2e18522f1c6210bc516a631085a88bcf18842f345ff8c5e18b22f7c62f0bdd162631985888ab718cc2ad45ed8c6617b22ecc6330bb116c631985b08b5718cc2d545718c3615c22c3c6270b0d055e31381568bc3189c2f0451f8c6e147a2c5c6350a3d1626318851e874318041d045878bfe0e822c2c6050741160630183a082d716240b545638b1605aa2afc58702d5156e2c2816a800f158c00345578abe001a2a9c55b000d07ee2ab800682af154c003413b83160e542fb862f0b0204ec0ab862d09da14142fa86330b6207ec120c265048127b618b89ec872706541c940e587160392133c46b04cd29861e28288942f00b414241d184e20742172c38f05c90dbe1c5836e842f09bc10b424b84da092a19dc38d06750ce61c68338866f0e3419b421384de084a10ac26f04290cce1c68332866b0e3419a437787160dda1b9c38b06e50dc61c5837086eb0e2c1ba48cd84662332505c38d141527ce1378a16933700b44f9489f82ca01822bdc6210af517a62fe85e88b5b18842d648999132227a485c041011a06d2474c3e107b213720e7c537039e061a048c04907c60a82046c091011a0052466c26f093203e410a43938a960e4a465c8cd06160c6418a88ca919b23a4189830f119923a6474831b1335088e33d864d044619d244cca6111320c6c4854a6186260c3c44b4a5f8276055a52cc3131339267e18d8313133d13c60ca8a5882830504278835d85ea0d72339c02b051110a61c6834e884f10a421383ae8c9709bc07c82128c3f17e4310861e8c9319cc32582250c9119ce11782270ce521fe16082c710fd268e46a89ab061a268a52dc8fb13620c444eb491188d6296a44fc89f12220c444864a5d8e661f3418887a894b703241814a598a960e4c2fd827494af05b40bb812c8b4b16cc2d24a5582ea060c0964a53817e0c12528c38d06a5293e01e81b6949b0e2c1c682fe94970f841ee8536949302fc1814a47879a00cc522c3f100aa290e305856b8be615aa520c3d7053928fe1ec81b2911b28ec43e4433876a0fc2217c433085e0eba43ec067037921d643e887505822232036c067058a01b251ec2db057928ee4ff856e93ef14ac29084e280db10344fb806c935f0b0c4d7406d80da06f22e3c5f30b8d28e60b681770269096e268812300c2120412d823c946f1454240465387c6194a10cc0d902ad06be297852d0a5606bc10c817f03a128d61a38392946727fc2c64a3189e6153429b4a2d871e0e341504137877e0ef44db4133826605bc09b426781920c1a104c2670411114622885c293d3098c4f44a1d803a09fa27ac0fb026913ce27a84f3075d108e2118442942306544f48629872a17ee2dd85fd0bf5184607c819d046204d2143c02d050d183e23580c903d9175622d83af092a120a2e5c3a10c1e107a2cfc3d1006e0a4a2b4c1a30abb014c2aac58f08a318a42b44387870e260c1e28961078626142cf8866870f1144411801b0b9625cc1d88985080e068c2c8855d0c220e1c20f84e5858a219a1c3c4511046006c1d88a2d130a068c2c8855d0ae216342aa85d50b9625cc43389810a02101c03482c5055201fc1ad8151070d1386272852309c1172e508845110460ec41d28a3112c20b2415c81a30b1a15542e58a1c9447165c2c84a1188a2208c4338019123a004c0078a23130e0ec41d189850812068c2c685550bfe2604519897b089e0e841e68a1094670e9c5094a3184fa28b651183e70791283e1d1829c88a3114451183e7141e0f22307c60f0c4e17fa228ca23130e11445164387859e0e1a517c407083928b610181f9117e249401480bd002928ae204841c9453065c098445188a20084433445188a22892513c27f083e17142cbc61b0c211146008802f007e25b44c2858d0aaa17fc2cb803d12120f34511898707620e9c0d68207123a10241d0845103da2492512c3b10345288e1e38961004e26141d88a1f04fe0f1c4b08027076215862e385611443164c0d14a1f858e219a50ec2d305b225b450cc3cd00660a422cfc98707620e9c13e82c7079228641018925117e02f40f7823f123a019c20481bd0b3e15543078477083d286e0348407055128661e181f9130d285e250810104292856053805c94270d841824a1192da0b6414e4a0f80160a14506c2cf13010466007800b00b9043e08c810f030d282e2508101066d28262ea86270add15f625d84c70a6d03ae2be85fd0c45039627b837280c303ac00680e480bf0184004805e898313042698536940f01140db40bb817602e40c34a019402165a2cec38f086a0b922b2c5650b3917462f985d0940b189c2ea4a038aaa172a500c6270c0d27fe313859e93fb09dc11e49fb881206ea4fcc0fb030d18261e682908ab3156430445cd8ab217324fbc2a70bae168a4fac41f0baa189c30745998c5216624f9c3c7051527c622483f88d2b02f407445d78ac2175a2d0c5990c52168232cc6270b2d195605f80e881eb03dc07a80148ca701240db427584c609d2243c0bd03d9120624383a70901087e32a821f045a0884329421f8caa1a5410f86588cab08ac10e82290ca9198e1a48347067e198a4f7c46103d925de4f78977058e25724f7c2c50586259a4f6c30911d527ae00d802500421fba4f4c19504e5) (ReplayFast.packedGroup 6 0x1d7c3b785610eb5079605981e5059e115c3b445638e0e02cc2c0845788ae1c1a1a5ca23083902ce38380b304de09c43d9426194060a42059cac10f3e0edc3838abd04c20d2c02581a30b1a164c2c78a030ad6171c2ac87db0f221bb451f83cd0d961bc4149805307e206340788157013602cc05b85630bd627121a5cac10f3e0edc0f282bf0e0e0d2c5468abf0d8609fc35e85c90b8a102403385750b2e2a5a1a5c34b0e0d2b063838a8d0036008435a4abf951a1ad23cfc707151a2b3c3cf87e48fb7006c0f282bf04fd1e7e56786d70036079415f83bd157e164c2e387db059e09fc3cf4abf877a006c0d14aa1879a0fba51fc6c300661e423d9c1b3074606c43d1c00905111d3622f83028da7101c36941e58e0e28fc0f246f180ce1d32369c4390839079656081e50abf0edc1e0879e83cb2b040f2870684d316b42af40eb81e209a4075810c8d9b10e41f746cb80660152363c3ad08fd1afe0338abe8d27040c5504581951a1afa0f2c1e508ae1a4c2c081f90ed9160622b8abd04de09c40fc85808d2707e43ad41e78bb20fb20f2c26d04de09c40f281e70d261b1c00881f1075606ca363c26f04e206c2349cabd04de09c43ad85818ebe1dbc0d88027007a1afc2b0c23b0345115e136826f04e207ac0f483ab002206e21d0c26d04de1e9c553875a83cf09b413787e7154e1db20f2c26f04e2079c3cf87e5151a1b5c37f82c7143a17040f281b30796161c2048752845b019c03e41e7845a079c54686c283cf079c1a5ca8d0db1079e0f384090695079e0f385610742116422b4561951a1b2a22bc26f04e206c40d98a8d001e0ea436682bb06c21b4a1d0c1e708ae0e842e68abd04de09c40d881b3151a00bc00783a90d8e1b2c15c82d30c11079e01384570582101c0f281e70b01115e55e826f04e20f2c1e681b9007a1b1a0f3c5c704fd0796136826f03ce0794349434b951a1af2116cabd045a1e441a587b288ab158413f434b804e2af40d185930b8e287416386f0847700742c985c7143a0b1c160809e845b098400d822d0f4611543a6422d847608b450e423b80361582116c01b045a0b1c16081a3013f0f34019858d0b26163c501856b0ab2182402a805307de0634040843b013d08b600d83cd006608b450182930642068c2c9858f0ad6156402a83f102060d2c25183530fa908b600d83cd006609bc13585670c0e01541f88103045a128c11d878a88ab0f340198409034616342c9858f1406161c2b585590c120a4c22c845708aa01541f783f1084227142a085e90a3d2b06383826f04e22b041d181b295a310242c34acf947e1c1a566c26f04d6087a565c3a905712b065608706959315540d14ac785a62b1604c843905d92b0e5018608958309bc138828b001206c255fc5570b252af6137827115770f8c02481b8947f09bc1388a3e957311241744ab7878a0a1a55ac0690b2615cc03f405b814e016a559c03f053d2ac61e3847d859e0a0a1fdc3c3099a11f41d583fa955f0f141414aad878a2aae015828a955300b4530474784e209ac3a34aa788c207aa552ca6b00fd2a8e033807e9543128c11d4a9f883a0e741f64a9d879a00cc1494a9b879a10ca54cc0bf01cd1c1e383826f0ce92a5e136826b083e01fc280815104bd2a561e3867295270b3c1434a91878a19ca547c27104d6029c3a3c44903bd1cd622f8a528e0f1c1c13686788e0f09b413781e30e6a07ac54084610e0e080c3a34a8d84de09c4545c03d036127161a289c495130994276858894cf11a4533450789da141a534c08714d129f60a684ff06e5272629f8a7c8c5b18b413949c581e212341924441884211022c1c6010b0512be4e2898d095e279a4e2c4ab096226424cbc3470cbd21d6080833a84d3123425940c790ea09a44cb82c71391030e06380c3030d221e4e28887058626a20a3c26d028e061a53dc0f314f50ffe01680e684331184241413d827a08621fec3fd07460ffa2d7c0f3092205ac2d78208950b2a140a581e8950f00c40d64a858c1e2a140f5439583160e52542c46906e52a0e109849b03dd2a0605e81e894ff040419c4a7d872e185630a850494f7124410445df8ac6177a53cc12300c129de2ac85c294eb00a401d801494e700ac142457b8af616dc139463189ee18c2538c0f9026117be1d283ad0905027e04f82d4828b17bc2fb41438286051400a4a6f88be2922536c3c7090529ae2ba861294d3109416a4a6788ca14da0e2c425038929961f885d98ab2163a04fc5d9013d0e5629f839494c70f1c14449f9871a27e2527c0df01ba0052302c1950c0928d60bf812c942313fc1bb45ed81f208522bfc5ed0afd26be0b8817f025d268e07c82168c6f00f40da463587b206d2319c3e3053d18c615683748c5f288c20f462d8af216ea302c54b0c0918a61e183fa8c4f180422144eb807601721aec13d09d60d722ecc5d90aed1886053805e8c370f64527461782fe04d230ac5ff0bed181631482748b0b16942c2403b807200ec0c34059801e0162301c081014117f6064846b03dd17ce004801101d1073e13881ce8ad3006c2b445f19196268a2dfc5431469098e1318a1084d30b144d741c584d207120e3c269038d09ce13182728ac716fc2b145bd8b7e16f20b5c5fd02d517962fe85e48bbb17f42ee45b38bfa17c22bcc5fd0af1001e2d980068b2b)) (q (ReplayFast.packedGroup 6 0x1b8e2308484838b021c0e245e1842e07aa04fc7dd013e0b3c3d085e10e5a10343e4830f0fd218ce1c581650a2a0e0a04fc38b013d189e0b283808bc30c6c18887e908061f222d9c38f05d1098e2a582628a73152421081910a7209ca2c2c54913d114e631385b889530264177448986121bd4206c38d07160fca201c45f14990fce05f830086ab1bcc04886e285f700fc14d42ab809218ca108c54f09c5066653b83ee8273030c18140d5806e06aa05ac3d9147d02c60fc8203100101d60158075009a0b3c41d407586260134167802d00562022026c283000700ac0168017001a002c00483b1074e0f1c14083c500060c4c00088410fb61fea000c0090016003400b8003062601d405783b10746000444781a30b1a164c50185e10ad602c443c829f0642013417d835b013f0dfc12e8380809b0c4c1d883a708b2013442f405785e2140421c841a809b07f44e240018012002c006801700060c4c03a83a507620e8c000804d139a0ae416981a30b1a280c50c82d9137d0136034831313ca0c344f080af002e00240d1858d0b26163c50281570ad615cc2ac8033137e0a7414f832b009a0b4c03487eb0fda015c04c82df05e210e422583ef0a6e0e74155835b0a1a0dfa026c0d5009a01e2000c0090016003400b8003061a0c4c03a80af07620e8c0d1858d0b26163c501856b0ab2000404f83cd0066288c365829302ae128c081832100d20d544e3409f802e068c2c885970b2615cc2c68a05001201943e187c1138e272c4dc829d053e0b84196809f02ba084204fc009013d019620382c5054e0664032409f8f861f044e389cb13720a7414f82df07020e24195851309ee14da000c0170762068c2c985730ad616345018313074e0e94006800b05760ae41c582d31432000404c879105b61edc4de836705e2112c29b81f703fa25044b8820d03d9000600b80d701b2013c000807880eb02bc1d383b111221ecc41f406580d20b1403e4003874e0ec400188fd11fe1fd442a4005816a01940ab40038006203440787ef089e1612001c3a7074a0ec41d1809f081a1ff400188e70572068c169858d1406286416c88de80070e9c1d283b10746068c2c685930b22163c2b585730b2e156403a88e30616238438e871f0bc2280c22780b111ae0a7414f82df05c20c84196832b091204e421c82f10152061c1af80030702054403c800100a5000e1ad84f705f614dc002800310890d7e1bf8149071104e6471871d0e3e0bcc1af85370a7204e420d850106fe0e240a4837682731c7438f871b089e0e74201840507da128c256813886bf238c38e871f0e36113c27383f308360e7420183ed094612b42548139894a0d6445d851f020604a42d9804f030e000c09c835f05f51226471871d0e3e02641788439089614dc1f9841b073a0fba1f9c71d0e3e14041bf838906d608460b18186816300cc50c805305a6026417540758346163c2ac85930ae616342f08a030616113c15d82b906b60e2c1698a1900ea0004001803105f602cc190829f11b2236c1b382db069e128c058838902a201e404c82f108720fca058c54d0a6e07fc26288b880eb068c2c68a0305a628641ad85e10616113c058815705f60c8414f88d90346163c2ac85910b2e164c2b5834f06a2128c081804f013201d41788439153d02c60d1858d14060b4c50c838b0b1e15642c885970b2615cc2b5830b000a02dc05880b505b222a446c88db0e2e0da41b382dd05b6084402788450206212c29b421191b6236438a87170132026c04e82f102d610e422585370912212c10883890a02106c1ce8403080a0fb4254851e8423065c0c3821103d9212e1ac849706a1211603c804f02a2040c1c4854d06b11ff647281a3057216341698a0314320b6446e440d908a24043fe840d11451ff60d1858d140a23e422780690b0e0f3446e829d05a60aac1ad81f90ffa22ca422c2c5080e01a40d1858d0b26164450285730b2e0a9c03e8199958e107204fc3a707620e8c42b8859089e0c2c51288510b1a164442985970332212c1e68587080e027a0ccc29d053e0c84196819905b221320ccc2d30bc22814227840703320d6c155800505f5066637082e106fe0e04280841b08720bc40cc81f9028e07bc42247ff8b1a068a3fec37f070209540f742918b9a0a42153c069080e0a9a2c2c3a7076207e40ff8801100607b40f7820b047e1ff43ff83cf08121614543c40910f928fe10581b694670f3c5434a23879a0fc24e2c9c510dd27d60548186938b07b4103820b10b60f3c01881ad0b32068a3edc1f7103607bc11f87db10210a9e16282a69143082c0f647b3802e00340fb81fd0f66255c4c7820b122600c448f86bf034521d6081832109460d523fac1f9116207bc11f88a10fb710240d18a3310f91ece0fb81ed12ad1e7e25088748f230e941d182d9053a003c15c476f80d2101c16289f5054d1d7e010801b0fe91bee1e0802703451bc637886fa8b3316642c746f184da09ac0b286f08dbf115c37281f70dbd1c1e2688a368de3145412f46ed8582101c20f462589a212022dec5bd0c491b1e1d286c68d8719640d546bd84da09bc55345eb84da09bc540458183b60fe222bc26d04de2a0422b86de8ac70034008805a88af09b4137820303d6118438141e584e209ac0ef40b383ca158c00d80b30f3e0edc3838abd08ae) (ReplayFast.packedGroup 6 0x1461ab840300a21fd43e34051860e0d5c17b83cb07ce0c8c0288293019a01ec16786fc85270f9c1a04051878e060c1c6817502fa21e44cd840102ce0a4c0288aab025e1b540838646852710040c1838d02ea2aac09786d5020e1982028c6fd003e01dc0288aab0da90146019810705261074028435785ee0f9c042807b0df20f9c042840100f612241ab45c5867e1aba23fc231026110ce201879686ab118423f42f785ee0d541abc08507ce01ec377435586aa0f1c1f387c908010d5606687dc85ef0bdc1f3835706aa0214400840086af0c1c1da83e7003a021403d85610e010d561f386b703fa01ea17bc3e706aa0bdc375435587ce10cc1a0c08508010bde042807a81af09dc11c4085860e021417b840303fa035c1ab87970ef20d5418683410f310d5e201831706221f143e387070efd0d5601283b70d8a291c3ce84a3146d0d061c684d106ad0bde04282f704061ea217bc085019a0e341c5831b14ba099c068c1f70ee9021618380d1074e29341e386bb08320212152c2cf050903463398307071a0e2c1aa8085060200343f54085819a02143678313061a1b743ee86d0810b03344f5808504fa00cc1e583b701ae1b2c52385670ada128c501860d14320a4c1f78341091a150410181fd01a212cc0ab86230bca0c7417b8587054a28dc3e14355819a0d542e287dd0d771f8c18987c68b8b0e341c5883b060116ce2e8859286ab0d5420187e306321f421aac7c7061a1f42183c3e70b660c1c35d801b076e0e341c786e10e160c4c188874306aa024439d83c7080f1e8c14d43558f261ec443c8085057e0d543d587b5034601a420385c48dc30e341c5826708061b840fc87428af7082c11c4307814e1f0439e803d0af60eac1c6838b07ce0174006802900560c1c20087170f2515ee3f4873d07ce16cc0fb81fd0dc21cdc2bd43cb8e620f341e783e70b660f341e783cb04061d0a370c38d071e1c6a1e5c3cd079e1d04370843307962112370c6e1079a0f3c2bd83cd079e07fc3a1874107970f2c3d784030e2f0c4438543cb879a0f3c1e5857b03fa1b821e5c3e70e2e0f2c36483cd079e080c3a184d1078e120c230873983ee1d8238bc40108661c5a39bc03d147d1cc61e683cf0e621cdc3a14731879a0f3c1f3830b06321cc43854737879a0f3c1f384030e160c342d94731881a100238dc76101221cda385c38d071e1cfc04887ac8dc30f3c1e683e70b651b261c6838f05311aee1c6838f0d92024435d45b380f60d522bdc38d071e1dec048873886ab0e341c7835488671344404441d8ada174a200c07b0dc10fae1d98ad0821b15ec086439394ee10ca03dc07b013e0e4c20e873107d6100420687ca87d70e341c783cf079a0faa200c38b071e0edc38585b308020ad415f80210346164c2e3827f05921e92385c021076e1ffa2d9c9ff0b0e21f422c844f047e1dc43d087ec883b01ec20e838f0e520b2c2d981db05d512a60188568883b0e4c03d8021013e0edc1c5838f09521ecc15a83a50e16068c204838f0b2616442b98597045a2b1420e470b858e0a1c01083b70f5e1e5c3ff840913fe161c5438459089e08fc3ae87a10f51184e2b98a2089530e4c15f84090042027c1db838f0c26107421c870b0b2615cc254822c8e1700842e1461380420edc30986ed8b2a068a36dc27703bd0e4e03d870b07261d44165838b07010e4e0b2875081c3047c07042a9817a03820eec151070101ee154807b07260774162840700d2008404f83b30b8a068a2fdca05054d17161c585930b2215cc2e241dd8c6610341c5816510a207722e4c165023e01822e2c59700fe107c0a8871a8aeb0f3c01881aa88330b3c53943938042027c1c985c90b2a170a1c9c5750db61efc04f83b70ffe106403483b702ae068c05585930ae6171401683930f4917161c780e902a201e403f8099057e0baa2e1c3b7034515d6014854b00220594074454b8052285220cc38d071e00cc01883eb8f6a02443a24393858609fa0eec7bb0f2a0c3c3e14195832a152c13985fb072501ee154871f03ba1c4c011809f076a0b0c13f873100d2101c2e28597071601ec0a883830a021bb203dc7310e26008c04f83b504fe17142cb85c30ab217242ba8845071a01ec04c888f08720fac20c84a30a020d3c39284ab09021cca447c38f05dd0d5e095835683bb0b3c0ee82c50e6121e61c5851506fd07761c782e905d60774302869890a30b3c1c042a985521ca2422c38d071e0f3c1e6870901221c6241dc00d051120260918a508bbf048431042d58bbe0b523d7c38d071e0f3c1e6873b01221e4a3a0c38d071e1d0404887ae8e870e341c7874901221ee2154c2a90e851ede05382ee8e871f8c20687c70e2e0c2c3e847178a4e14cc3db87168b831d0c04887b085531ca43ed87bd0f3a0b441618023013e100c3e38069071a1f7c15482f50d150aa620383b5055228142e0827e90030e3409083508fbb0f1c33987dd0e2d1ff605e81ee8feb0e2c28a82cf06fd1fae167828a8fd300fc51647dd94aa134421447db878e1f2601682888f830e341c782fa8f6f048c26e84288f670e341c5838f056e0ad400983ad060d1e8605e872d88c207ba042c2cd01091c7616480848e3714041c14717871a0d42042c38b071e0adc15a800b074a0a2a041c083010a055a38ac38d0716099a379c0bd01cd))) (q (q (ReplayFast.packedGroup 6 0xe861d0826d04d607dc0fc87110f4e11cc12f85150f3511ce0b2879a874309b4137875b07422a04101871086970ef41a585c4883f0f3c1f7439b899a18a2161c2c311ea26a418889d08587146c18b830d13410a1e204841e816f29ac55140ad80ce055a042c38d071e289a03ec0b70daa0e2c1c782870f3a01f43de8085056a0e945554085850e1e7403e82c90f7901f603e83bd0fbd01f637e8069016e1b54143879d0f821ec401081a30b2616442b9859700fa02b42ab8037010a2a4404f407d80d20e3c03d8aad057e01f404c82ef0da61f7a143c0b70daa1bf4299838f050e1f8c20187c706220c2403d87d10e821334459428786360c3c1cd8728816f1bf4010838d0716154c05b87e3077e0a1c3de875100ce068c2c6871d0f3a055c18780ab06021f1a143c0b70fc60efc37e80690aa600841c781a3058616342c9879d02ae15cc056872900f60f14143809908e50a1e03e82bf050d02de2a980b685870f041614553871a0e3c01880330b8102de37e80b70aa61ef416287de8aa71f7c163871d0f3909561918a9c816f1bf43a8806704821e741e384030f8e154c05580ad016e1ca43b5802d0f42118407482550909154e010838f0aae154c2c985710b8601f404c809f08e71124177439b881a1f1a056c0af015a1dac38a87c687330e6445a830f11590e6618d83111299035649680d5126106ae033847307360e640d581ba88e7068c0f1858d073a27fc0dd4431876e170c2ec8a2283c71b0c0d141698442078c276853b08e610c42d585b102d105060c589c8827b04f42bf81408fe31fc40fc87fa944f0f5c14c42ad81f6065c097414d84be053453e82ad071128961e38282944308d40ef4a1f88561faa071c02901c528460bc8376829b053450844fb89f613f41d74a1d8a9e125c26d476f88ee1dba500ca03153901ae4ff806b037a04fc0ab49fb8032014a4e6c58d0b85272e2e988fd8b2a170a0e3c34d11f9021e04381c6938f11e423d8368938b09bc24c8536893b012424e49bd892e13724dcc20303f2229a24ec3e305390ce624e83389367299c0f540d586460352358c4770d61118e23384630a6d269e1ec81b6932f117422d85368f0b133c51b4615878a11f21c8c53f08ee13b430a83908f071e143c1818692ef125424983ae81430644050462d8466268a050c62d014123f624b833891d70f7c29b45a784ae077a0e3c42514d2169c0e347bf81f204b22eec8eb13690fde01f805c87eb0fdc1fa84f2838b071453485a78bba169a028c051013d1e5605780ad1261089e11387be8b8b0ef4398410189420402041c3e30f29018e0318082868f0d1c2e2466185be198207ec33306c203f247cc3d3078a0fe2478c5f111960c5c18488f0917300f445c4871862621c2475c9d9062223fa1eec3dd0365089633d8687044a19d222ac67b0d0e08bc32642c385861152471c2630cf5238618689d691bb0c6418588ea91b722dc463830f117923661db89e691af0edc1de83c1136522e61ee81b4905720ac18d831112fd20ae4b4831312bd201e4158805100e0c3c407482b90560c6c1888834905720bc189882a809f00c402748b386b20d3c07d833a9147065433d488f868e1a1a442c3b30776269a422c46b108921e61e0861290db030c180486591d60c3c467424187821152039c17702fe01cc07a4209881e0b6c15a4169841205a412048518bfa1e7a086c345021921160648304907b010c19d483195920152139c54904e5038e05f80e290130b0c469410d81e20432228c3bb08a1200620782b88fff031412181e88087010c14e47f98bba16ea3f5c3d307f110de1d583ad086d18ae54484ed086318ac282436988620da228dc8ef0612234a0c7c985143e2582086c18f01a60432247c225091d12e622f8482896b12e428d84b4829305240b340fd867203f419946b188ea1ac23eec0f30649166e0198a9d083a014a06ac59b01a903f607e83048f7f03bc104436f86ea0dbc0a583028f77151c1c847b592ee21b443082c110c9140e28185888f6720f441882c50ff1157600d85c300661572080c101042d1b0e361858c88ab009c22a40d587a203523a2c0c50e891ebe4ef8885058e269a309c0210c2608b23d6c4d907f902c6058880f03ee206a3d5c025034504ee29f813a8f4705341254795809206d23bdc3cf0aea28041f7475f808e0cb414f4745848607ba2e8c349132d16861608a1c835716840d5459b8b3617442cf4059801601623a1ca4300a512de25689e0891f123c25b4451803a11423a0c03f14811146029845114391cfe4db89cd0586224a30ec0c103d909fe01f829c8333066413f44b38c3a12ca027c01b009d04e6201813881d70d14075473d881e28f239bc3bb144d08ee1dd823a8e6300840d145c38036170a38dc0270ebd18c61bc86308e2f0ed450e470b80ce27ea380c36105751b8605d80e88da3128453f46cf87a60f5429b4209891e082235dc04705351ade0bb816f02cd1abe20782bc8cc30f6c14e46478086061a311c62303f207dc46f46239152080c4a045e58bca255c10188b08bcb07e40fb88fe809f2b24027448994ce07ba219c2f511d50da621683ae85af020421082d686af0b2c1a0c07106d20aea183c54d09b50bde07a812c85270c3418c831708661ea2041c081010615bc03e405185ee0d5c02887f50fa1) (ReplayFast.packedGroup 6 0x5a434442698fca0b1c37f4261850a0e0406341fb80e20af20e1c3df092e2aca0e0c2c90ded055e22f8484827f23dc0fc88ae8213153427140fd8a62149427140ef88f211ec1d740ed896e277a06ac0d511ea0c5448040d5862e0c6c4f040ab804602961da83cf033101360268284810f0c1c4e3847b146101e61c9871680b30d844224037833a1efa00fc0c306c221b45098329075a0a42003c0331406055c17c8a9c80030b1c00082c5125e0afc03c8007006e24b405482eb05a6007c36a8812803f001c0548119003d00de16c80a905d5001e00082c7058a24bc00f806f00e2003c1d0875d126a0afc0c38007125a0b643308059053a0cc41d482b506ce0352003c001058e021c48280a510260b14497801f00e201bc1d0875d030e03b401b89331232004c03c8759126a0a3405584ab12721b444988323000d02ae018801908120ecc5238a230212181c4ff8a0300d61c2c50c81c103860b52043c001058e01e40528813058a24bc0d281dd125a272c4e68a1913fe021a052c001058e0b14497801f00e20e843ae800b014e13aa02cc2d90d7500de1638001058a24bc03c80ab003e01bc038800f00160e843ae8037102601640c3811500b50166052812700b102ae1e783cd120a0774496403780320b1c00082c5125e007c0078079076600dc1a8834f0206128c523892d05b20a6a01bc2c7000201e41d98019057e0c8407e82c700020b14497801f00de01c41d0875d057e0b6419689f505d5007e03c83b3058e00041d0875d126a0b1449782bf04d224141e7801f10260064018803701560c8407780fd925a2a742cd8a030132181c36682f081df098416c832b10020356174844b0a6d02ae1a8834f0206128c522403780f200041638269120a007c4098031003224641e783b30eb224cc01b80ab07de0fc421e843b0962129c1a280550ace27fc32c8a87146629ec2d6858b09de0faa055c03700020b1c00f881300f224cc13489050062006448c84090eb2181c30589ff0cb215ac3858a3300aa0704085810900d616ba01bc001058e007c4098079126609a448283cf076600dc49c84ab07e223f4306403780020b1c00f881300f224cc1348905058a24bc49a8919057e00dc00382d900af0bac0ed82e8806f0d8439a845f056e0bfc1c082d901fa0ab424b85d0800f0b1c00080310032019c1d98759125a035454e859b0382174c501809d0b4a15942b680070c0e2a1c51986cb027e03bc511401f857e029c17582c70002029c162892f126a01e413489051232019c1e782bf05a60b644968037003e07ec30482c7000224d403c891908120ecc15f85cf0b2e015c1af401f86c21c041d68a53114e007c14a85d30156001a14ac29506420bfa0fdc001058e09a448282c5125e0b64496803705ba0b4c05380791232019c02f83a10eba043c453801f0f2a07ec2e6860884d3000416382c5125e077449682bf126a098403c83a10eba09a41d48a4b0572112c16982f10132029c40980331432174c2b689fa84d311cc134429186ae061a134c1a5058e000414886371026021c00082c7058a24bc0ee892d0daa01e2043c2c5058e0004043826885230004163829084d31c2c48c4079858e000449b8627114e01e448283d908920fe41018268852324640df870a84c310441b382ba83bb0b6424e407980020b1c48c82c7000224dc22482bf058e000449a8627114e007c388892d0e2a0b4c03382c5125e01e401b83d1052207ea03cc79506c20bc4169803707a2007c04c81dd00f209842b7471580020b1c15f8ab9126d1c4600082c7126e0b1449782d90e21189e16380010c4e24da37ec06f05ba0ada313c001058e0e843ae8935058a24bc15f862706c20d9c49886fd0c5a15f449c84c1061624ca388c2bf15711bf622282db05d1189e1638001126a0afc313462d88920ff2000c2bf142e0afc000862d155e22c2316c2c5057e18b415f86fd0aba272c04c8a1905a60baa37ec001058a0afc37e86f7142e22a237eca1711551bde3c882d9051600240058acb0539000615f8001001a0a12369c3c70909000637e86d3058a1c4438a86d3057e03341628aaf00020a0c1d282bf0f220a1400580030572252c16986f68003012c4a18283144a00041424715857e0c0c38e83270e2a1c8c5098aaf128d1c8e55789528e3b2514509894e8e2b0c0c190871514261c72388c6fd057e0b1418c830d0e221c8c5098a2512911c5638a893a8e470afc51289548e3b24fc38ac9cb15391c4615f8a2512991bf615f83a705051bde49e86d593962862369c2bf058a18b2368c45f142518b61418a73050a0e9440c88150016000c380881684d30f0c1e28938844f126431640ef81de09a4113462990a227ca20dc3a5075a121210fc6f70faa1d3c033862900421b4c2c985730f9e01e404c858f0ab216442cb83bd0da202cc0c0826d030a05cc0bd826f04e209ac0ef84390892106c3e98501079e0fb412f84a302ca08e43c18131043d1b4e2e287d48c5318a43e746d188121d3a314c26b04da054412f85150c521f5a361c2cf142d18a6136826f0c5102ae05583048c53080c0fc872315021d920f8ca6703e117660e481b48b830e8c1d584848b6320ac46d45ab8a6222e410b457f937224e40fb88d48ae30f041db89648aa725844bd8311117d146e3688083020111ce4ff858d0b89)) (q (ReplayFast.packedGroup 6 0x4d603e8165019a0f4401680e9017a1b9c3b0808500f501561c5807d030605d4070812f02ca0e041498267059e014409a8055061701441e8877506161d8a02ac07d030605d409781650206024405e80e9001202d402883d100aa13bc18487a480ab0cc402a86f506121bba198c749062a1cea02ac3cb0d8a1e5c02a841d0ad90a4e1e8807d07161d9c149872502ca02f41c080e9057e00b42b542c3913e01f2070c09107a201f416183310ece1c9405e816500520382198c2c300a20cc427d830b0e650cc604885c900f90b0e161829285e7080c3dc42c380a2099c1868490826b149c29984db02690a4e02882030fb10146179829308520144206807d0c660244383840306620b0c18b86f885870b0c1e5c2c704810cc636286ef0f321e9408385c50aaa0152149c42900a2024403e870708060a4c1e586ef0f2e1e6419883a30fd21e943c985c50b6615b2198c29307a20f2c198875c8797024403e87070852027c02883b707961454319840307a228dc1e387c1094612141f884610c0e1d8c3b3856f140615b2149c40d00fa0244383840305260c443e2429384fa0a4c206442980fa1e14048440d80fa1454319809107a21004239870c85e71fd403e4055803600c402a426785e6100c20684fa812302441e8875708521e3c101870f089a0e2c1c682670efe2aa41878778889b0244214878f040601ec375442981220f443ab807d030614cc1c5838f08c210a402881a5042e07b400985150dc60e941e382bd0ef21e343be82c1048110a604883d10eae0f0c198c461066201f21e8c1f703c2024403e83d10e1e10043c280d087a30f440fc807d0c660594048878f14f21f640f0840d094e01f43198429156e0c243d4442980fa0c2416787a887a301ec03e863303c212da09ac38d068d024604883d1026a02f40ff807d02ca0e2c1c080e9057e00b412087a8826b07cc0ff8774812304d402884cf043614cc0c18091042a1184214851500f9024609a80510806086c0c1838d02ea0e3c2cd8131089a024430d81fd0e4a1c8438c86b90646042c328444d83fa1c2209ac07d026a0f4428a81fd03e6100438683c30dc510a629385330902102c27143d183fa07fc3994135843614cc0c181a5042e01f4293838b0b3607cc09a84dd010a2aa40ff87750f721ea405e83d1078205940f6838307021fb422687550a020afc27941358852086c299859b0a4e162c26f859b03e604d22cec02901d104d610d807d03060e340ba81ff0eea02f40b2866301d200a409a459b8c6601f22c5c1ff0fb10a861c6838f07ae0a82114c64d045219ea2b7c7390e3115b6191859e8ad709043cc4565823e017a27dc38b071a034413384910e4113ce20485ca89df0e341c5877104ce1f2a268c4df0cc5133e2668428896f1c140fc86e6894f1f340fc87628923080c3e640d181a21ccc0fc870c81a3080c068448f850a0a0c0048a0e890f12443ee44738786133c1aa44678406229222fc49709bd10562e1801b0b1a164c2c786590ad615645198207082910fe47989ed119d10561f8869300a9071e21c81c688170f0c2424047808e191a1f2ca7502cd0e4e0498014870b14c429284dc86ef00b454c435787b20fe217cc3db11d50a4623b8504845f09dc11b417d82f605f2086c545021900de1188036821b08bc086413988be04e2139c31911c1098e2a2848e838f06fc0ef402380462a8a050c0fb038d020604080a08497092c12f4191832209ca130c40b082a10fa0c5c4bd099214da0c2c31112f90516298852509b5022e24a83e4810f232c2f882eb05f1000e001808707560e3c0c2854f0856265c2318a67092611b41d384f30126023c527808b09f6062a045c17102f2059a043c0030126022c047808705ce0b8416e8233046a086c2518145149e098409582630d321a6c19f835684c308d410d817f02e204bc19e88a2828b05145578a17050a289400681ed08cd0516015805c810f05fc043400382fe000c043c2e1038d000e215854f0126022c0c2817f02e20e3c1bb82e705ba112404381450726094c1c28473025e131429b8291070a098406382830006275444082c5138111ce02e802b018d0e4e129811f0a9e0e14239852b072511ce091854f09b6266c0634145810e0b9c1bb82350436094c131814486ff0cf41bf4393846606140bf817102f214dc24984c5025e121c125408785ce0ddc215854f046a06141c780870a6e12fc1c0851704bd021e1c781850466153c21589b308920b8404a80930362128c29583e50726021c09584d10246119e05885e50862188a043c185071e021a0a2c6a30d4a19b40a286a087df007439b43bb862a0c2c4ce437785ba0ddc1dd823509fe097a1ddc2dd06ee05e41ba839785ce0e221bbc42b0a9e022c049818502fe05c40bc838f09ee0ddc29b8463098a125c1818a49001a01740974393846a097a1bfc1950cf90cee19d835086cf1e7c1a7435d8e7e21fc4cc82c510ed05de0bb813082fb05f429b4357910e0d5c4ca82c510e50d5e16082c710f50cc628a848486530eec2d043078a56148426f42f991ee0c444e942eb867a23c20c5c2e706fd05160c5853f067e0d740a2839685730d44425833a856b273c4d2830f13b90ab604a859c852b1cb42fe80c501c90a4623382fe829f08cc5384149832e0522005c00d001605740a741698cf2) (ReplayFast.packedGroup 6 0x79a187c5dd133e23b418788d080df01bc527416789120c44438887681070764286808281a3065c52b8166802b162c1cd400f801e0384068808f002917c600880970aa9168616e80e08ac3142c0c5416382c60e2227dc4950b41118e163882c8717118c46040ff89f61fca055c96310d20b1c4c44083815611240ea81d9071608ac05581d50106112407f8983104626144b0896d003a22142b040ff889202ac0ea838b01fe0d1a1c5c54f01fa27dc145838a8b9f075404140ab889207642e7854f01fa27dc145821d0155174e19f85008157173c2a7844909c6125c21c833f0155173e0ec822b089210e444780aa8b9b20a410188028b9724840fc89688b93002414f422b8cf608ac34345b3848225820c4c975095625e209ec18902790a6624e82988b5f00b413345ad911e14022d2c5150711168629584930635088634382210ce9167e0b886168b370f5c27743df86d60f0c3f54315862a22dc18c89688533040414c86bb07be085a28dc4350a3502ae0c789091306219c05589608a3702540e84315862a0c5c463433582b20112199c2ab1416194c199833507c2281a19cc497042103fe28d81b1010606cc07f833889e715540f744df84be13cc1c1444d89be11320b1c16302ba03822c5c50b04a910de0f78437053915560608554817702ec073457d931e07e449441698cea05a4343456f8a6a14a426e42c183fa0b02235c8c303ee24a2160c2c108d60b1416388c88a4b0edc53281a2818b27bc23080c5018214940f544118a9a1372207c40f08210d261a486af051508b6204822c8a43142c29044a78516129a2b6c6e9058e1e2a29bc0270a6d09fe16c8acb04fd13ae13784ea8ad70c0c043449f893e18da023c6890cf2011c332456587520e941fc45378042009442445218a56148426d446d8a6214b4236836884c314f413042918a7e0a42227c319089d10b62348536864710b419142cd86c20b341d282bb00260e9c1824183834a060a226c9a5089a233a186c565116e0c344af44df862a137a2b2c309062e22f2086c64f0cfa1a3c345810d0ccd155606280e089f7207416388268637109c27d414194b60c6c52c81408213125c084454586b2087a29bc24503d514ce2a289e8871706940d981838166060a0bdc17b0715149e37886de86871a9c1a186aa85fb0bf4072452584da038207ac0f5002a02ec098421d8cf6087433a433f867e1a0a289c4f10d3d143619e850189e219ea27ec4f10cf910a621485ec89f7104c1d744df889a23ea1b5c5310a4a137a123c24706d6002a0dcc8e909ba12640dc44f389fe1e8a149c293060513be007829e88e701140d8436f8a1a11ca17fc36f05fd13ae2148134899f01040db44c1847a085a20ec41d118912de2a6828a894f060c0db431b82820c6c52d449186b226f41a840ed895e03b2188c3110636220a244c84910b20c3c42744738a2604d2235c80911c90b06424885705822132231c9630636262a227c31b1349113618b8319136110a624f849b075d10462088134883b07dc495440d81aa26a2203c4bf099604d2201c4c509ae04d2200c32b02690f96089811d01c10f46295852109b906661e683b503310e3e08a812701c1050e0a180e082af0f1c0ab422d911a08b21c6c0f514510e2e2978374839f073c0f6436386da0d2620882bc827f04fc10181f712a10cc60fb81fd12490cbe0b88a3486470acc27e8a1105c90c2e197836306ca04d40078660808b011402080e08193032423588a085f3125c1a684de8283219447d404789da0502007c00f008d0bce00782f88587003c1f2418b801e062a15bc00f13650a8e00784c083e3003c0f8401f801e007a150c00f10d90a7600784888527003c231428f801e265a146c00f09d50a2e00789c484cf003c370410f801e043a12ac00f0d9d073e0078a66828f003c0a340c3801e030a01dc00f0075061e00781ce8307003c5254175801e15f205dc00f017504d6007853681c3003c0c340d7832e1adc09840d392ee137a068c00f008e0a7205ac0a70ac9027e1d583a707f102462c785591541021619f83490cb901f622783ea80a30eac241400f812201f4007805102ca29e203dc2cf0099015610380d680a30144048800f040601ec200405180aa0a34007826700a202441c685330e66009403d809f076e22cc1a884a3020604ac523813480f70e3426c834e80ab099c02880b5010a10041018a5d071a0e3c36483a3080d003e03d800f00aa021405ac05105e61c6202ac05501a60a4a03dc0550585003e02a805100fa003c44f84fa801f0384149805500f60c24069832300a201f41c6838b0ada02d40b280d102ea003c09a8033051e0b3c35382a30d5904d602886dd04061ae2069c0510a4e0e3429984db0cc502d602a807d113e01ec149856d00aa0c24191805101a2034c0ba400f812201f41c5838f026a080c384871f001e02d209ac05100fa0e2c1c781350f86003e00782cd056d05d602887a904061c4a069c07d059e0f14048838d0cba19c414580d3001202d4384413580a202441e887750dba1d2412a80b5013d01ee02a807d113e0a4c070805100f60c34399407b84060efc35c801b0dda174a02ac07d030605d4070812f02ca0334149805100aa04d418580bd01d2002415083150f7201ec38242a18dde1e4c03dc2a100f50c2e14982670615)))) (q (q (q (ReplayFast.packedGroup 6 0x12056c01d0336049c146409988920d5a042c1cb0c6901fe01682a8803b007404282db00fe02b416d80cf030202cc0b98098819f007420c807e816701fc361801c815b2ac42b74099825a17442a2407f81660b6c00e818102e61e1c0568099019e2a5403f409981661c9c16d808504da09bc2b7809908f207aa056c0b30e4e021416d80ad0ade1af404c40ad803a033c1e383550159033e059872705b61e1c10087e08167007416d80850fb615bc137826b044a1e1a056c01d0fb61c9c04cc1f70ed102163a3819b066a02b404c87470336060429a80b3043e0cdc04240b3899a02ca056c0ad003a0f142c08746815b02b404c87470336060429a83d7067502ce1ac8746815b02643a3819b030214a429a821f066e134204cc0990e8e076c00e83c505121144006817b013e0c1204cc615003901fe0968acc803b04bc00e807f0dae026439585eb016a1db40f98788813301fc09782030fce1af40fb876c80ff0e8403f8099015a02cc107821f07960c5c39740b3813200741d083cb0db102b603f801d016a1b64211809980fe007436f80b50d6901fe03f86e900fe0e841e5878a80ff01fc0cd83a103ca026430685950df5026621c80b3079e0e841da826f04d60fb4251822480ff09bc1358222803b007422b84a8803b02b40cd8099074204bc2af801d00fe07d2056c3a1025e157c00e804b04c601fe05983cf006209ac20a401d816600c400e8271013a1cc43a982690fca16342c9859100ce27fc05685730b2e01fc067828684e31d4c134861283eb012c05983a104de09ac0fa86490689098e138826b0c9907d6018801d076a0f3c1f8412f825e11241e0826303ea108e1e583a083eb17ac29387030dca07d43744287858e28ac3858a8700460a1c29e8a5f0b06108a254c5270e0607e437243c184de08bc0cd81e484c70e8422483c1151e02cc0f2809909521b62097ca8f0aa604bc04c8746825f0f9c0c0817304de09ac10d8335033604bc31e863b067a136432185330b7a098a2a9c26b04e211240ef819b013209bc11183a10ada17b2297c5090a1e060a271c25509c5113e22782fd13b909fe16580a7023209fa291c011001a2852166c2cd08f911a622382f0849314bc1244041808217621a0c2cb068100562888014849311a4124451f849a05a2246c02d0ca910c611488e282630d3c0984421840626d2139c2730625104e4fb80fd08250636480818d11aa0f2c42c418d891a2abc42c818d101e108447382c914e5108648085c50b22165c2c985730b1a281401088ff076e147a0c6c90111fe0ecc42c80190096170c2c685930b22280c50285730b2e063429188df084210c443a8a9c831b23fc2e185910b2e164c2b9858d140a21640c688c70766006402588f70216148c210418d876600642e1858d0b26164450285730b2e063429188de831b0ecc10d80eb8066006c2a981a30ad210c4048818d0b1a15040758a008a470704473851f80ca123616788fa88db07cc000445185922aba220c46d05c91086407865111bd10160cd8a20861307f40f988a7061222b2034ca2f00d22a921fbc05d03dd0d1605986c10abe12a20d9c52b0a46060c0d9417182e205fc0984325858e11420b5c03d01e300ac50a4005814e0fda000c001127225641e5885e8003217c002800114e6206a002c2cf12a90006002858d140a00842c985730b22165c4ac83bd00ca25240e089410ee60004557895680030004048400590be17144ac40018b861634501801b076e0f34019855d0862194450c8a9d013a026c2a08421091a0d1407880050c32147c22084050002161c274836c800b17a40b58005064902461db80910b85194e1db80910f5519461db80330aa5193e24c84108bab04d40c585ef0ba906560ca86768c9b020c0ef4647917607dc4914353847a0d4a2e4c0310aa50d4e22a866306a60e1a200c283050a0e8c2e44357878a0d5a156c2ad0a3610d420082aa8c670b2450b451787a2145a14cc2990f3d18be0108ab50e61189e0148130856b0c0c15a461b8a360bba30bc60f14fa2a12305c19b05e118260ed805e837b10240de45ed87421ba443c874a8bbb064c4e440c381861b422e9c135041a0ada2a9c01b1061083e095862080bb0034008805c812f00e404b40cb82f2032a0d9c20f03650d660cd8358835b0f3c0d643f18e860fc224fc11102b20382186c30d0aa5084e109849f0bd90db61de862f0b890b6e10d826b11c5066e053819b0bba0b6c0eb84f50ba50bce179829e85b7075c0bec21b11c501c616d807106da05f22eec1d70a1904de1e08136830b258c0c288c086db0db415d42278202089c1a74051874601422d0c88b13c60b1c4d64503907e080c405444d8876140a065c17f0196023a1ddc447039f0eec0e7433584d60cd2214c9f308520d4a20ac3b708290bf619e844c8297052c17e458b88921eb21b1c07106c503b610d80ec8377019c5518a3b037506260c489728a8f02340ef45438aaa07a229fc7ef04061fea189c8f313ba0c4c4e7448982be056401d43bb84da07a219ac26f046d06960d281b101660cd42f943938a8614fc2a386b2811f023c1c941f18aaa07c21a0c3410b410ea60b0815b01c1078e1e781e28493038412484f287370e6c0ef42b5856a0eec4d8830913ad0e6e28d865305590c461d183a907561ff421441e7879e) (ReplayFast.packedGroup 6 0x1a42079c19f076d00fe53084e0807300fc01c40a5833603d4051c2ef05e20ac4172409b88c20044242407981f21872035c19d020a05c4062405382460822003c0071046029c48e806b10ce001c4118387130a01e415f805280f310241a5406b88720bc415f8a0d0b65014e0298aab12c1014e13e818e806701742ce40198be6152a003c007130608640c785b2800f261400389090b86164c2e3803300a6258411d83290031014e4c283e70096219c16280a312e500ce1f3804b049e261200cc96d03ba25ca003c00700f22612003c98510ce001c04d809d0065001e00c8031000e014c0358566806700cc4e6806b92e60f3c50186590aea0f2c4b081c112da28641f581c4806700643c0839f00d625840c780a5087600ca035c973076600c40e0896d00d610ec20f877b0c0e1094561406b92e607044b68781139a0e7c00c80311406196450c8a9d035a15d40e280f300d60b52003c01912e600c402983250ace25845018659038215d44b68a19038a29a403385db0bce001a03cc4e507ce012c1274033879e01e401983ee849f093c2d94033891613a4238853b0b1212ca003c033140619640038a9d090e06b2127c867141a093c4b982c50cfd093e43380a39306208c0e0896d006600641c3898115260b340bb897b0146194210cca0d155d08360ac8330841302f41ff41cd826a0914134415b839a28940ad804d13b6285c10188ee839b0c9c200415b94e628940268aaf091e0b4c14183a3050a002414f832704120cac3af8a1703820b8416f8163039a056c4e04163856e058a104c9d9110620d42e181c10b1a17ec4e141cd9106080c427419f83fe11b20c4c34d060502de05b8a2a83072a5403dc07b0303080c0bb417b877a18ba03dc98b059e01ec539882880f718544c782cf00f6261c142847d009a00341d385c312fe0c0c2c68321064e280c54e897080f70b3c30a804b132205dc19e81070266138432d865f00f625fc1668189058a21ba0bbc8c502f6211c46183b3118205dc45b82cf14e6008440185c30b1a164c2c88a050ae6165c03288bb059a013445e417b918205dc30a88b682ef23141e58846829702242e6413d8a12143c09a410d82da05da080c9110202183a082c19d01f211fa072c52b092e0bca060ca9509c102a61678056807300e417240a3820a02bc4c2891d0d7e1712044c1fd0301004e02b83230701004623085150a22142c008847b07720a2c213836904a607bc0a5800d05120b44174401187721184054821900220c4c10680a304a609643d081ef0026022402e81328113198c22a83868027066c331819b08aa228a008c0a900220f0412e84610e8a145448880e504a611840f780130e7a0b4406386970c8a1a9c337813d0d510046054851103361184285808904a614c40f780110182060c10b8277098102260cd8461011210bc1a9819f049e0cd2054c0a31416094c2fe40a38152028c129872c8153118412981ef06ce145414a8259078209741dc85110a1602a40d0830b0dfa031c0bd828b06261284086417b888e0b8c0e6817a8153118412981ef001a0d9c0098515052a09641e087450a22142c05682090152077c15682ec8153111c1ac8082814702a4051830a84130aec10483a506dd0d9e1b383b984a62a9a1b3c3b908f60f0428a82d108c21d141f2863105b221141b343e587821454168825302971454288846103de0a540a543b98782145416885110a1611841f283b904320a2c21382ee87cb0f0428a82d108c2144428581ed0c2e004c39e836e8783118412981ef001a298a1a4c3c304460fe20c1c1830369052e00982bd06920e940a543b986d20abc27543138a220c4a067c0df019d0ede4c581f9124d0bf617e844f11e50b0e1e882c281870b2c1b086fd0185005600a83fa8663057c070430d85e60cac09a42498a160a720b0c121113d056e1dc876e80b700a40b0815b0076016a10ac52b0492085216bc241103906460c887f905ad0c26186830903e60cc445743b58976102c1e184c708ba287c09a43a981f6065c067862709e90c4e285813484e70c4c13988dd03190e561ca818d074307dc000439583f2119a1c9c20b0859007600e84e28177007405d438f803a12221b7c01d0ba90ab600e82ac86b300742e942f3803a0bca061c01d01850d5e00e849e86ab00742d74345803a150a0b1c01d02c50d0600e83a883e300740f8433b803a0d0219bc01d0ac1005600e8014801f00740074293803a0a4a19ac01d09e50c5e00e859a861700742aa42db803a103a161c01d094d03d600e80f4856f00741b742a9803a13ba151c01d07c90a8600e838e853b0074203428f803a100a146c01d08e50a1e00e830a808b00740224271803a0b0a0c5c01d031509be00e82b684db0074151401f803a007a135c01d054109a600e829c84cf00741474265803a0a32131c01d04cd095600e89f8821f00740874223803a095209cc01d027100ee00e803a82eb00740ba4135803a04d2070c01d01c1087e12686788403080412b81f4840307d434386850d120e4c33283950bea17dc2ff824d0cf2099427685070a0a129422641f58c0a19ea0f5c1f303fa22c20f2c1fd114d078e0fe88d08297004c2f7848302960af20c0c1ff031905ee00e8437002617c20b9c17f1079050e0148694825f0edc0f140cf803a065c0a140b38056)) (q (ReplayFast.packedGroup 6 0x23340cd82f101260bba01cc009000600e43ed80f2807f1f6c016803e8073024401c819b05de0b7c00480e70992062c285809a807300240cd800305de0bc41648055069a0cf413e82e50a5a00e42378a95027204b452b83730d6e1a1402685e30bf21eea026c31f009a0364334404d863e0c7406c82f50cd500e6001819b05e20b24177800900aa0b94296834d009a00e42208a5706ea09aa02ac34d00060cbc0158673152a2a4406583a700a9026e13386d2801303b4004409385920e6a004c0030012024c0a7809b0c1e09ca04dc14f0189024e04983c70135024e30582c903360bbc049823504660e6a049c0090c16066c177803905920d340968a5701260c5c11d82e48127066c17780f7070a0b9414f83ab00f10136305819b05de00e452b834d07460f1414082a9070a028c17b403985920d34095867315220e141d182e500720a7a004c19b05de024c04a817f080a03c40964003813a000c00682a48007153c001801704660eea001c017009a02741678009022e13140b1800300ad00260268615002e02a404e82cf0a9e002450b80b080130a1400480e48163005c02680a90c2a041423e83b10832040c25185e50c46291c05840a9897e132c1e3813d04ce106c2e083ae811f0efc047409d859e182a026c19b059e11a200bc017009a13843ed83c70ce604ca026c017078a1f2404840178c2a066c08184a30152005c20c82a5059e2ac423e8009001a043c178846902b601341d883a70312153c161809d02b21724487409d813a25ac0ff89ba813b291c41081ff106902460998a91018101561e882fe809f0d1c1a780068003021c04485b104ee00040278091013a226402a80a7838a077a02ac1370a6e068c2c68659010e06fc1078807006215d40d3819500a9027613b820b0af608dc21687ff09ae13140948117030e1012048c3990afd013e0fc81c6800302242d8808703aa00040d985cf012222ca000c899087204dc29b80010346128c0f3819480031a1c13b8239040e08f423a818d01b6071c000820b1132040c043820f100e086c175813702ce068c027858d013a196451980a6838f07dc0c64091810e13642e7830f04ee021c107880703aa10e40488623041615ec1ee842d051d07160cd81d7086106961d583d90bc1065604384d9061d037606e86f281db00b406e405f800e1ebc07684ad00bd05d6224856482b31ecc41b82cd009a20ca0a3c62d0892131c1e183f90692142c2e0412f89e21a72088c2cf104903a61fa817481bf146428e844281bb003c34a40d786ee003c24640d3842a0a2a05ec55101a502d6007859c8167003c06b40a7896a187c2df40a5806216640d34033801e066c0194077839e2a2a02fc889058e26aa017c4b112d1009e01780270c4204ac0448990805f177c013c027152202944498021004e2a444f3802b0c4202cc50a819b023e26fc017803d0c7e063448a805f0cfe01dc3328653025e095c0e3405f804e0b3c4f24027803602f44db802713ce029c4f2827f137e0f3402f80ed0a49017e02f811f016902f64db835d0481006e224801a814b03b42708686811f0ef446c408d83962aea039c0bd07fe003c074406f8fee118c41c4049879e084a022c1470689003e12b819701be0374128800f008a01240bc808d12160c4414640498092003c0ea8197041a03e40d24049801e012402280dd01be065c0cd854703be072c106811301ee0292022c00f01ba037c02282890746242c0e240458222003c0b2819700e60b44047804500de0382047c179041901ce0e280dd01be023a007c24f0246086c10b807302fe112406f80dd042e09740ac8251032e0654447833f014228742e0800e832b144c1c88194849f066c06e80df042e01cc0bf819702b2099412880830b3e03ec3ed833d1502067c45140738336065c06f815904ca08340e280730c66020a10bc19b0c36077a047c08f00ad006e00d83fc81f72a0c4d140d581aa085a067c2d905a1012615580fb01ba037c024849d011e033a076c4af01da001a04fc3d9013d05ee162817a815b02b4310401d892a007211dc44511f108661e384b8842700c420a4209833e172a0eec54d0a2d01c616d8070839f03e410941c582360d5a045c08b069a0a6a0e0c2dd054105be0b7817f0669041e0838176835b07540da418f92de12ac4b8410f955e29cc0878a25142e04140ad8283050a0ec400683d1070a0cf4251814b031e0a2c24881cf020617945238622831f154427e410f955e289427040e581ca136a06ac64b09361ff204fc4950a5e104200dc01b09a6135404f84c71522022418a8006816b103406a88d3063226da00dc449014e0bbc00d83490a160ed204fc0a700ba00a450a838f01d1006e053844905e2043c04f805f00ba2a440c780b50036117c16582b4831f15ac04382fd01420be41828125050d043e224809f014e017c02e8a910242133426c811503120bbc0c784350b5607b4087418f814e017402f8449013e06242668121152209b40c784ff09f209441c18140831f029c02f844900ba027c26c84cd024207bc073410f833e16c2073c0890729006e05a8029142a177c3db83df0071005e00d8021020a005c38d86c30fed0386088811b01c1005e2918105002e023c073810f02b203a2082c9eb0a6e10640824025804a05da082c0250042214a07ac6410bba) (ReplayFast.packedGroup 6 0x94c1a78629044a028c23a812e814f011c01d81230d6208ac051403b801e17cc0e9803b0361021602084d30be6269c04280d2808f01c4007833d005e0964126868908ee011a021c2e10085028e4378991079625a204bc00f023a0d5201dc0f90462074c126803a804f009c101880c80f7022403d407d806a033c0064075811206044c840718a3600d2036c2bf001901ae0ce8235025901a628d802880cf146c01740638842234202fc52313dd0096012805e80bb0094051405b804a01c201cc025007100fe012803e801300940044059804a1a1202bc02500b901560128200806b009402a402f804a029a014c02500d100861f08636803f09dc0be401392ca26341e5886a801b009400f400580ca006c00c800502ee00340fb8920801b00644b38861001a257c002817712361024009887d047e17f2009c95f12c6168c2eb81f71242211402c835b00ad003600c806512ce004c0a88861000a05dc48d806712c6054c0aa80210eee02bc01482bf05962574017803d03ee1454490800d047e06f4036822d0b460b4c03186030aae12742bb895b006a156a006c4610e8a097c396800d0ac602b4035402f881215c44b28907079e1cc41b6834b0b1a10f421d89ff00fa161c43e84530c5500a60a881770152258a002c01900ca004c0a88861123600144af80bf016a038a002c9670812259401480050ae21cc42c6858708b21a544904005879a00144ad40138032218400c806512c6259c009809702ca0584010896500b619bc13f895b079a14942518a37005d016e3da805b0cdd004e2b881770042246c03a801f002602a62d2803c80eb259c15f82cb016e01d421c82d300a9025e165817b12b901d64b3895d0f6a0a9c5048aa280af02c44ae401980ca060c2ef8065030618840158057012e0062032c8270fe602cc41280a9103a17142c885970b2615cc2c68a05018200841de80c300ea019441040c381522ac440e40c18152044440e40b381522074152882480cb0b34032881e81630b1450d40a984fa03fc16b40a18c0614e43288190813b0074270408383ba00760a3801d00aa271c19b89c7003a11ec2a6850b053a04d44bb8413055e007a00ec47908f6109c04e80a101d215342908083053a0074164831a813b11ec1418083814211e423d842701d20274290829d0105028623c847b084e0cda04ec09d066e11ec23c8369084e015204ec0a1013a028423c847b084e10bc20286208147049400440a1828e092412e810900222a5400c85230e9a0c2204ec14701f9026e07c80fa812f003c1c6405b801e016a013c0271081024e13d81cc809f047413c815f009d01de22e83d0807700ec06a405f82520022017c05f095600ba038c1cb014d01a60e286da80bb07142d34057838a046202ac1c505dd013e0e281a0809b071431f4045838a18e201ec20312d100ee2f98311036900960ec81f4803f07141784017864e0fcc1a883650545004e1288017057e015c215801303b6017400f8609001e060c2258269015628dc073401f802e0afc00982510c12076c00f81d500ee18dc1d583f6803f18240ed801f01f2017407d401f83b2089200bc1db00ba005c1288024802f005c00f81db04ba004c02e81190c12065c138805505ce00ec54a841b03f60b4201dc609001e039a00fc01f0c12076411281d5039d005e00f8609032e003c00b803b03b2089407c89f3026100ee12881db00ba009630481e903de03e407d83ab007a06b200bc01306f6076c02e8609089201c405083010a9e0b9c00b82510232003c027872d02ba075404b82a10611007e304800f02a2076c21c801f00ba00ec049837d06f60b9c022854f0892094403880170596013c396802511ae10743238069009a2182027c05d01ce0e1413440458c1204540ed805d032e003c240804f01ce211414c81ed008a0eac23281728127007c01d81db00ba0464304800f03060b9c3048197001e094412e827100aa0b441b1873d057a0eb40f780e703161b1a01dc609001e065c0868171000e00ec1d4833e803f18240cb800f0026024c0868171003d024e0ec837e80e318240e182e704220d3417d401f854209541a180068027112453980570c12007c0388115024e004c1c0809305660cea049c1db0a9e11a4038801f00260e041c484f70316024c09a40138c1201c400f854f00ae09741af82a105ba004c26e8093879213ea009c1db00e20974009833d08d2062c273846f03b603d2038c01f0c12153c0ed846900ae08442708499038601c40b882e5013a09440cb81f101860c22038c4e10672003c537809a803f007c30481db00ba02d200fc0130c12007c059866f0422124c19c81db00ba0c0c06c843e803f004c304834d0242153c0ed846900ae01741498093028212f400f807102f20b9455983370b8101c609083710d161a340fe8432803f0b7403882a0802718242a781db08d2015c02e8013018e0b6416e80a1003e0484150829300e212f40a0401f802602ac0ec821109320872009c1d90026084424c821d11c5004e30480570242045409380a30382015c16e82d9003e0cec009825d06bd028e16087b4813b0e041b0809b93ee153c00e84e107020c8c077839681270e2c3a6818480e700b40394091801e034202ac00f02910136435819910c500fe004811b023a00fa01cc8f90289002601c82350012))) (q (q (ReplayFast.packedGroup 5 0x1a02011c0050096006454a8088803709640e9824d004205a2002c6210066007c03680050046006c0fa809d04ae00e2011c06d0046188409580058c42012c1208005044200dc115402380da1884095801b0a1a074c014853711ae068c2c985730c4204ac1138043008a017c0114045869a00742e08ab30a6e235c0d1858f0ab2128c09581f303fa017c02288a7153622a2011c04b000a05dc0fb80d910ba008c48b404583d611aa021c0e7011204042d8403b812a00d201bc1d3004100b601b8431005a00e634486650276087a01bc257086100b612c843080532a2c0108620800f001c0058176804303e40148037039e16ac291802d0042024a016c24d013500a60058611039e095c0a14017828e005c316803b0986135401683c50072011a00bc62d0076135400b802d01322aa41e28a91005227c401c81d1044626bc0d78236807718b40168aa901ce0c1c1b5803b0d12153412984b704dd00ee02c8017155200b454881330086013c01d86570a9201140c982750b7218042da85ff07ce037c148404f95522a440a540438c5a2aa4016804309aa0f1401c84c3027e011e41d81cc80870224003403b8216041a00bc02d078a051c00b402d878a27c42c58aa9002a039c1d583d3005a0914136862c805b0f540b781a4802f09dc31681750179002e016800b00c200ec1a8832d06820b8401a400b8016003c2f9803b00860f6c1f183d7002e0b840454017869e0a5c01a400b801a00d400785f300761984016803b002e0a8c007811d04c617cc123800b0706053413d830c805b00b403e803a805b00ec016803505c2025c02780ba8083023c0d1403b8076018401d804101ae0ffc05c82b8808300ec31081510082011c028858b00b21c6c09b821b019a095c12e89fd00ae19ec34484a3037e16142db85b90b52180423b820503c201bc051809f0fe2021440840a38e362244042891e813f03ac120899280df1684037841701d626fa042c1bb073a1494130405180760974023868900a211dc051405184ae08a2023c041007611bc0a3825b04ae08a43108065019a02ac46b8013048203ac4ad40418076227a005c25306f2002a01dc12300761f24039803f012e0e8c020864b0a1a096428f40418246133c4f9834e807704740898123001e011c01d83d9010a18b201dc0470246003c2f9803b008201440538083013e193c0db40a7814e074c12f40a78be606e42a8802e80a3048c023803b0082003c126825300a2090c15181c9005d014626f80f28083003c2f9801d0b8206dc46687a104860104151403b8246011c00785f300761204028834f036e094c314403b808e048c19e803b014e) (ReplayFast.packedGroup 4 0x8dc01f800304e5005601781bf0002005c008808f000a014c01489eb006e081c00a8503006a080c4488913123e00c40d54015800a27ac00b802b040600b402c8041004a163434389ff0cb20fa40138015035200ca015c00513d6005c0168059008200942c6868713fe19641f4802b035222743858894806f08e40128236806b215444d80a50e61009e00280270aea2452019c70b120500ae002853f1466210a00ac0050a7e28cc42d4011800201cc03d40018002004413b802f002a1ffc117803b01c10056008801384ee00bc1058070802300040fa824d03a62a04010802c8003004413b80010af601a401a4001802209dc0178001002610b414e84350069004e0088233005900460028011026600b2008c001002218940158001002a004c19e84610022001401680790a0201ac02a401383c6004a000c001005701b4120402984ee00da000c02904ee00ac01e800100c6012401980c9010d0006316802d0466000201ec02904ee00ac2c58063009200cc01bc05b0af60e4c1474033921a080c44b402b800a2014101882e805302240bb8075040600f41e5886e8047086400e81568033080c1d040018c1e0002002c0050056188402580230fb6047c00c80dd033d008e002816b0c42008c02e80590d0e1504026821b009609dc033867b0102)) (q (ReplayFast.packedGroup 3 0x2c0078a39000e00744fb80390495001e016801f003616b2001c01f005a000c016801b005a040c3438059000a19ec017822b0b0a16ec2bc80230a36001c3ed80110265001e0028065002e000407380210032002c06b8651000e0ccc0c74003802e00040028003001200fc041809102da09e4073824b00ee004a011c0590cf600b402686810206064c0504015802a00040f28920804300040cf857c802b07cc0fb817680230004073801308b60eb401183c709020c4c214808d1165000600a8011000209dc03d825703a6093403f802115010046008801588c20004009c6d3003a29b2008c011002a004c000860f0472) (ReplayFast.packedGroup 0 0x68003003e0afc0008005005a09041048015028e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16468 : (runProg 6 (evenMask 217) (s16468,get4 s16468 0) p16468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h46 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4213 u20 20) u36 36) u84 84) u100 100)
  have u81 := (R (R (R (R Z4214 u20 20) u36 36) u84 84) u100 100)
  have u33 := (R (R (R (R Z4215 u20 20) u36 36) u84 84) u100 100)
  have u97 := (R (R (R (R Z4216 u20 20) u36 36) u84 84) u100 100)
  have u26 := (R (R (R (R (R Z5225 u20 20) u36 36) u84 84) u90 90) u100 100)
  have u42 := (R (R (R (R (R Z5270 u20 20) u36 36) u84 84) u100 100) u106 106)
  have u48 := (R (R (R (R (R Z5273 u20 20) u36 36) u84 84) u100 100) u112 112)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s16468 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6735,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u26 Z1304 26),Z2700,Z3767⟩,⟨⟨(R u15 Z309 15),(R (R Z7023 u46 46) u70 70),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1757,(R (R Z3014 u90 90) u106 106),(R (R (R (R Z5269 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z557 79),(R Z7172 u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z2131 u97 97) u106 106),Z3177,(R (R Z6096 u70 70) u118 118)⟩,⟨⟨(R u79 Z752 79),(R Z7678 u46 46),(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R Z2396 u106 106) u112 112),Z3452,Z6473⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z6823,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,(R u26 Z1398 26),(R u63 Z2814 63),Z3861⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z7079 u85 85),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R Z1817 u97 97),(R u127 Z3063 127),Z5719⟩,⟨⟨Z606,Z7568,Z606,Z606⟩,Z2189,(R u127 Z3248 127),Z6148⟩,⟨⟨(R Z810 u112 112),(R Z7757 u118 118),(R Z810 u112 112),(R Z810 u112 112)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3519,Z6560⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6883 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1470 u30 30),(R (R Z2883 u24 24) u40 40),(R (R Z4775 u20 20) u84 84)⟩,⟨⟨(R u65 Z446 65),(R Z7114 u46 46),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1930,Z3105,Z5982⟩,⟨⟨(R u15 Z634 15),Z7604,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u42 Z2245 42),(R u63 Z3269 63),Z6276⟩,⟨⟨Z1141,(R Z7804 u46 46),Z1141,Z1141⟩,(R u49 (R u18 Z2551 18) 49),Z3632,Z6626⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z6972 u70 70),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,Z1553,(R u113 Z2947 113),Z5023⟩,⟨⟨(R Z506 u90 90),Z7147,(R Z506 u90 90),(R Z506 u90 90)⟩,(R u104 Z2010 104),Z3121,(R Z6032 u70 70)⟩,⟨⟨Z710,Z7647,Z710,Z710⟩,Z2326,Z3326,Z6416⟩,⟨⟨Z1235,(R Z7848 u118 118),Z1235,Z1235⟩,(R u113 Z2635 113),Z3697,(R Z6698 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6744 u46 46),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1364,(R u49 Z2707 49),Z3794⟩,⟨⟨(R u79 Z334 79),(R Z7030 u70 70),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1762 u97 97) u100 100) u106 106),Z3018,(R (R (R (R Z5276 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z583,Z7338,Z583,Z583⟩,(R u42 Z2138 42),Z3209,Z6108⟩,⟨⟨(R u15 Z760 15),(R (R Z7683 u46 46) u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R Z2400 u106 106) u112 112),Z3465,Z6482⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6828,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z1406 26),(R u127 Z2837 127),Z3868⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z7098,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,(R Z1896 u33 33),Z3082,(R (R Z5756 u36 36) u100 100)⟩,⟨⟨Z610,Z7575,Z610,Z610⟩,Z2219,(R u127 Z3252 127),(R Z6156 u46 46)⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R Z7761 u118 118),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,(R u113 Z2530 113),Z3566,Z6568⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6891 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1492,(R u104 (R u88 Z2904 88) 104),(R (R Z4924 u20 20) u84 84)⟩,⟨⟨(R u65 Z452 65),Z7129,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u104 Z1951 104),Z3109,Z5996⟩,⟨⟨(R u79 Z648 79),Z7611,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u48 (R u42 Z2255 42) 48),(R u63 Z3273 63),Z6292⟩,⟨⟨(R u88 Z1161 88),(R (R Z7813 u46 46) u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R (R Z2593 u82 82) u118 118),Z3641,Z6664⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6978 u46 46) u70 70),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u63 (R u15 Z1573 15) 63),(R u113 Z2956 113),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z7158,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R u63 Z3125 63),(R Z6054 u70 70)⟩,⟨⟨(R u15 Z731 15),Z7651,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2330,Z3352,(R Z6434 u46 46)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2652,Z3722,Z6708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6792 u85 85),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1383,(R u113 Z2743 113),Z3813⟩,⟨⟨(R u79 Z343 79),(R Z7035 u70 70),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1788 u33 33) u36 36),(R u63 Z3037 63),(R (R Z5284 u20 20) u84 84)⟩,⟨⟨Z594,Z7387,Z594,Z594⟩,(R u42 Z2145 42),(R u94 Z3216 94),Z6130⟩,⟨⟨(R u15 Z766 15),(R Z7687 u118 118),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u48 (R (R (R Z2475 u40 40) u46 46) u47 47) 48),Z3491,Z6534⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6860,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1426,(R u127 Z2849 127),Z3880⟩,⟨⟨(R u1 Z421 1),Z7104,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1901,Z3091,(R (R Z5788 u36 36) u100 100)⟩,⟨⟨Z614,Z7591,Z614,Z614⟩,Z2235,(R u127 Z3257 127),(R Z6164 u118 118)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z7765 u46 46),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,Z2541,Z3589,(R Z6588 u46 46)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z6896 u70 70),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u94 (R u86 Z1534 86) 94),(R u49 Z2921 49),(R (R Z4931 u20 20) u84 84)⟩,⟨⟨(R u42 (R u26 Z469 26) 42),Z7134,(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,(R (R Z1975 u70 70) u118 118),Z3113,Z6012⟩,⟨⟨Z671,Z7626,Z671,Z671⟩,(R (R (R Z2290 u100 100) u106 106) u112 112),(R u127 Z3297 127),(R (R Z6336 u46 46) u85 85)⟩,⟨⟨(R Z1181 u85 85),(R Z7835 u118 118),(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R u49 Z2610 49),Z3649,(R Z6676 u46 46)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6995 u70 70),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u127 (R u79 Z1599 79) 127),Z2966,(R (R Z5151 u36 36) u100 100)⟩,⟨⟨(R u15 Z519 15),Z7162,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R u63 Z3140 63),(R Z6066 u70 70)⟩,⟨⟨(R u79 Z744 79),Z7659,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2343,Z3375,(R Z6444 u118 118)⟩,⟨(R Z1287 u81 81),(R (R Z2671 u20 20) u36 36),Z3739,(R Z6718 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6814 u46 46),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1393,Z2774,Z3831⟩,⟨⟨Z353,Z7062,Z353,Z353⟩,(R (R Z1812 u97 97) u100 100),(R u127 Z3051 127),(R (R Z5708 u36 36) u100 100)⟩,⟨⟨Z602,(R Z7413 u85 85),Z602,Z602⟩,(R u42 Z2152 42),(R u63 Z3232 63),Z6136⟩,⟨⟨(R u79 Z786 79),Z7747,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u49 Z2509 49),Z3500,Z6552⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6879 u46 46) u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1442 u84 84) u90 90),Z2859,(R (R Z4741 u36 36) u100 100)⟩,⟨⟨(R u65 Z434 65),Z7109,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1920 u97 97),Z3097,Z5960⟩,⟨⟨Z618,Z7596,Z618,Z618⟩,Z2240,Z3264,Z6248⟩,⟨⟨(R Z969 u81 81),Z7775,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u49 Z2546 49),Z3617,Z6600⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z6900 u70 70),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u94 (R u86 Z1541 86) 94),(R u49 Z2932 49),Z5010⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z7140,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,(R u104 Z2004 104),Z3117,(R Z6022 u118 118)⟩,⟨⟨(R u94 Z703 94),(R Z7632 u118 118),(R u94 Z703 94),(R u94 Z703 94)⟩,(R (R (R Z2294 u100 100) u106 106) u112 112),Z3320,Z6409⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z7841,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,(R u113 Z2624 113),Z3680,Z6688⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z7008 u70 70),(R Z268 u22 22),(R Z268 u22 22)⟩,(R u94 (R u88 Z1646 88) 94),Z2992,(R (R (R (R Z5248 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z544 79),(R (R Z7168 u46 46) u118 118),(R u79 Z544 79),(R u79 Z544 79)⟩,Z2099,(R u127 Z3154 127),(R Z6084 u70 70)⟩,⟨⟨(R u79 Z748 79),Z7666,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2382,Z3397,Z6456⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z2696 u84 84) u100 100),Z3760,(R Z6728 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6736,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u26 (R u18 Z1308 18) 26),(R u49 Z2701 49),Z3773⟩,⟨⟨(R u15 Z315 15),(R Z7026 u70 70),(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R (R Z1759 u97 97) u100 100) u106 106),(R (R Z3015 u90 90) u106 106),(R (R (R (R Z5271 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z565,(R Z7306 u85 85),Z565,Z565⟩,(R (R Z2133 u97 97) u106 106),Z3182,(R Z6098 u70 70)⟩,⟨⟨(R u79 Z753 79),Z7679,(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R Z2397 u106 106) u112 112),Z3455,Z6474⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6824,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1400,(R u63 Z2815 63),Z3863⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z7080 u85 85) u118 118),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,Z1873,Z3071,Z5720⟩,⟨⟨Z607,Z7570,Z607,Z607⟩,Z2191,(R u127 Z3249 127),Z6150⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z7758,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,(R u113 Z2525 113),Z3524,(R Z6562 u118 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6885 u70 70),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 Z1479 94),(R (R Z2884 u24 24) u40 40),(R (R Z4782 u20 20) u84 84)⟩,⟨⟨(R u65 Z447 65),Z7115,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1931,Z3106,Z5990⟩,⟨⟨(R u79 Z645 79),Z7606,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u48 Z2248 48),(R u63 (R u48 Z3270 48) 63),(R Z6280 u46 46)⟩,⟨⟨Z1142,Z7807,Z1142,Z1142⟩,(R u113 Z2569 113),Z3633,Z6628⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6973 u70 70),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u63 (R u15 Z1563 15) 63),(R u113 Z2952 113),Z5045⟩,⟨⟨(R Z507 u106 106),(R Z7148 u46 46),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u104 Z2013 104),Z3122,(R Z6040 u70 70)⟩,⟨⟨(R u94 Z713 94),(R Z7648 u46 46),(R u94 Z713 94),(R u94 Z713 94)⟩,Z2327,Z3327,Z6428⟩,⟨⟨(R u26 Z1236 26),(R (R Z7849 u46 46) u118 118),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2636 113),Z3710,(R Z6700 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6745,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1369,(R u49 Z2713 49),Z3799⟩,⟨⟨(R u79 Z335 79),(R (R Z7031 u46 46) u70 70),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1763 u97 97) u106 106),(R u63 Z3019 63),(R (R Z5279 u20 20) u84 84)⟩,⟨⟨Z585,Z7356,Z585,Z585⟩,(R u42 Z2139 42),(R u94 Z3210 94),(R Z6112 u85 85)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z7684 u46 46),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u127 (R u79 Z2443 79) 127),Z3467,(R Z6486 u118 118)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6842,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z1407 26),(R u127 Z2840 127),Z3873⟩,⟨⟨Z406,Z7099,Z406,Z406⟩,(R Z1897 u33 33),Z3085,(R (R Z5759 u36 36) u100 100)⟩,⟨⟨Z611,(R Z7576 u118 118),Z611,Z611⟩,Z2223,(R u127 Z3253 127),Z6158⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z7762,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,(R u113 Z2531 113),Z3572,Z6572⟩⟩,⟨⟨⟨Z141,(R Z6892 u70 70),Z141,Z141⟩,(R Z1499 u85 85),(R u104 (R u88 Z2905 88) 104),(R (R Z4926 u20 20) u84 84)⟩,⟨⟨Z455,Z7131,Z455,Z455⟩,(R u104 Z1952 104),Z3110,Z5998⟩,⟨⟨(R u79 Z657 79),Z7620,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u42 Z2258 42),(R u63 (R u48 Z3274 48) 63),(R Z6302 u85 85)⟩,⟨⟨(R u88 Z1162 88),(R Z7814 u46 46),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2594,Z3642,(R Z6668 u118 118)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z6979 u70 70),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u127 (R u79 Z1589 79) 127),(R u113 Z2958 113),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z7159 u46 46),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R u63 Z3127 63),(R Z6056 u70 70)⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z7654,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,Z2331,Z3357,(R Z6436 u46 46)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z2668 u36 36),Z3724,(R Z6710 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6808,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1388,(R (R Z2750 u85 85) u118 118),Z3817⟩,⟨⟨(R u79 Z344 79),(R (R Z7036 u70 70) u118 118),(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1789 u33 33) u36 36),(R u127 Z3045 127),Z5589⟩,⟨⟨Z595,Z7396,Z595,Z595⟩,(R u42 Z2146 42),(R u94 Z3219 94),Z6132⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z7740,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R u48 (R (R Z2477 u46 46) u47 47) 48),Z3495,Z6536⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6871,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1430,(R u127 Z2850 127),Z3881⟩,⟨⟨(R u1 Z423 1),(R Z7105 u118 118),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1911,Z3094,Z5872⟩,⟨⟨Z615,Z7592,Z615,Z615⟩,Z2236,(R u127 Z3258 127),Z6168⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z7766 u118 118),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R u49 Z2542 49),Z3613,(R Z6594 u118 118)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z6897 u46 46) u70 70),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u94 (R u86 Z1535 86) 94),(R u49 Z2926 49),Z4980⟩,⟨⟨(R u26 Z471 26),(R Z7135 u118 118),(R u26 Z471 26),(R u26 Z471 26)⟩,Z1977,Z3114,(R Z6014 u46 46)⟩,⟨⟨Z676,(R Z7627 u46 46),Z676,Z676⟩,(R (R Z2291 u106 106) u112 112),Z3317,(R Z6338 u85 85)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z7836,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R u113 Z2621 113),Z3651,Z6678⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z6996 u70 70),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,(R Z1629 u30 30),(R u26 Z2978 26),(R (R Z5236 u20 20) u84 84)⟩,⟨⟨(R u15 Z531 15),(R Z7163 u46 46),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2083,(R u127 Z3151 127),(R Z6068 u70 70)⟩,⟨⟨(R u79 Z745 79),Z7662,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2344,Z3378,Z6445⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z2673 u20 20) u36 36),Z3756,(R Z6719 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z6817,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,Z1394,(R Z2775 u22 22),Z3854⟩,⟨⟨Z354,Z7065,Z354,Z354⟩,(R (R Z1813 u97 97) u100 100),(R u127 Z3057 127),(R (R Z5711 u36 36) u100 100)⟩,⟨⟨Z603,(R Z7424 u85 85),Z603,Z603⟩,(R u42 Z2156 42),(R u63 Z3233 63),Z6137⟩,⟨⟨(R u79 Z789 79),Z7754,(R u79 Z789 79),(R u79 Z789 79)⟩,(R u49 Z2510 49),Z3505,(R Z6554 u46 46)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6880 u46 46),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1443 u90 90),Z2860,(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R u65 Z437 65),Z7110,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1922 u97 97),Z3099,Z5968⟩,⟨⟨(R u15 Z621 15),Z7597,(R u15 Z621 15),(R u15 Z621 15)⟩,Z2241,(R u63 Z3265 63),Z6256⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z7786,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u49 Z2547 49),Z3618,Z6608⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z6931 u70 70),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u94 Z1542 94),(R u113 Z2940 113),(R (R Z5012 u36 36) u100 100)⟩,⟨⟨(R u42 (R u26 Z479 26) 42),(R Z7141 u46 46),(R u42 (R u26 Z479 26) 42),(R u42 (R u26 Z479 26) 42)⟩,(R u104 Z2006 104),Z3118,(R Z6024 u118 118)⟩,⟨⟨Z704,Z7643,Z704,Z704⟩,Z2295,Z3321,Z6410⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z7842 u118 118),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,(R u113 Z2632 113),Z3683,(R Z6690 u46 46)⟩⟩,⟨⟨⟨Z269,(R Z7011 u70 70),Z269,Z269⟩,(R u94 (R u88 Z1647 88) 94),Z3002,(R (R (R (R Z5258 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z545 79),(R Z7169 u46 46),(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z2109 u33 33),(R u127 Z3162 127),(R (R Z6086 u46 46) u70 70)⟩,⟨⟨(R u79 Z749 79),Z7673,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2383,Z3434,Z6460⟩,⟨(R u26 Z1298 26),(R (R Z2697 u84 84) u100 100),Z3762,(R Z6730 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6738,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R u26 Z1311 26) u30 30),(R u49 Z2705 49),Z3774⟩,⟨⟨(R u15 Z318 15),(R Z7028 u70 70),(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R Z3016 u90 90) u106 106),(R (R (R (R Z5274 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z579,Z7322,Z579,Z579⟩,(R (R Z2134 u97 97) u106 106),(R (R Z3200 u30 30) u46 46),(R Z6100 u70 70)⟩,⟨⟨(R u79 Z754 79),(R Z7680 u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z2398 u112 112),Z3460,Z6476⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z6825 u46 46),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,Z1401,(R u63 Z2826 63),Z3864⟩,⟨⟨(R u104 Z397 104),Z7095,(R u104 Z397 104),(R u104 Z397 104)⟩,Z1887,Z3073,Z5724⟩,⟨⟨Z608,Z7573,Z608,Z608⟩,(R Z2212 u47 47),(R u127 Z3250 127),Z6152⟩,⟨⟨Z917,(R Z7759 u46 46),Z917,Z917⟩,(R u113 Z2526 113),Z3525,(R Z6564 u118 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6888 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 Z1480 94),(R u104 Z2891 104),(R (R Z4859 u36 36) u100 100)⟩,⟨⟨(R u65 Z449 65),(R Z7116 u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1934,Z3107,Z5992⟩,⟨⟨(R u79 Z646 79),Z7607,(R u79 Z646 79),(R u79 Z646 79)⟩,Z2252,(R u63 Z3271 63),(R Z6288 u118 118)⟩,⟨⟨(R Z1153 u24 24),(R Z7810 u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2570 113),Z3635,Z6656⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6974 u70 70),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u63 (R u15 Z1569 15) 63),(R u113 Z2953 113),(R (R (R (R Z5063 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z7150 u118 118),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,Z2029,Z3123,(R Z6050 u70 70)⟩,⟨⟨(R u94 Z716 94),Z7649,(R u94 Z716 94),(R u94 Z716 94)⟩,Z2328,Z3328,Z6430⟩,⟨⟨(R u26 Z1239 26),(R (R Z7851 u46 46) u118 118),(R u26 Z1239 26),(R u26 Z1239 26)⟩,Z2645,Z3713,(R Z6702 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6746 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1371,(R u49 Z2719 49),Z3800⟩,⟨⟨(R u79 Z340 79),(R (R (R Z7032 u46 46) u70 70) u118 118),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1765,(R u63 Z3024 63),(R (R Z5280 u20 20) u84 84)⟩,⟨⟨Z588,Z7361,Z588,Z588⟩,(R u42 Z2140 42),(R u94 Z3213 94),Z6120⟩,⟨⟨(R u15 Z763 15),(R Z7685 u118 118),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u127 (R u79 Z2446 79) 127),Z3488,(R Z6488 u118 118)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6844 u46 46),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z1410 26),(R u127 Z2846 127),Z3874⟩,⟨⟨(R u1 Z414 1),Z7101,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1899,Z3086,(R (R Z5774 u36 36) u100 100)⟩,⟨⟨Z612,Z7588,Z612,Z612⟩,Z2224,(R u127 Z3254 127),Z6160⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z7763 u46 46),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,(R u113 Z2534 113),Z3575,Z6580⟩⟩,⟨⟨⟨Z146,(R Z6893 u70 70),Z146,Z146⟩,(R u94 (R u86 Z1528 86) 94),Z2912,(R (R (R (R Z4927 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z459,Z7132,Z459,Z459⟩,Z1955,Z3111,Z6006⟩,⟨⟨(R u79 Z660 79),Z7622,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2278,(R u127 Z3291 127),(R Z6310 u85 85)⟩,⟨⟨(R u88 Z1165 88),(R Z7817 u118 118),(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u49 Z2597 49),Z3644,Z6672⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6980 u70 70) u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u127 (R u79 Z1595 79) 127),Z2961,Z5139⟩,⟨⟨Z512,Z7160,Z512,Z512⟩,(R u104 (R Z2079 u100 100) 104),(R u63 Z3128 63),(R Z6062 u70 70)⟩,⟨⟨(R u79 Z742 79),Z7655,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2341,Z3359,Z6438⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2669 u20 20),Z3733,(R Z6712 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6810,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1390,Z2755,Z3829⟩,⟨⟨(R u79 Z346 79),(R Z7053 u85 85),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1791 u33 33),(R u127 Z3049 127),Z5606⟩,⟨⟨Z600,(R Z7397 u118 118),Z600,Z600⟩,(R u42 Z2150 42),(R u94 Z3222 94),Z6133⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z7743,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),Z3496,Z6540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6873,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1439,(R u127 Z2852 127),Z3883⟩,⟨⟨(R u1 Z424 1),Z7106,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1918 u97 97),Z3095,(R Z5954 u70 70)⟩,⟨⟨Z616,(R Z7593 u46 46),Z616,Z616⟩,Z2237,(R u127 Z3259 127),Z6242⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z7767,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R u49 Z2544 49),Z3615,(R Z6596 u118 118)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6898 u70 70),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R u94 Z1536 94),(R u49 Z2927 49),Z4989⟩,⟨⟨(R u42 Z472 42),Z7136,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R Z2001 u40 40) u47 47),Z3115,(R Z6016 u46 46)⟩,⟨⟨Z682,(R Z7629 u46 46),Z682,Z682⟩,(R (R Z2292 u100 100) u106 106),Z3318,(R Z6348 u85 85)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R Z7838 u46 46) u118 118),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,(R u113 Z2622 113),Z3661,(R Z6682 u118 118)⟩⟩,⟨⟨⟨Z251,(R (R Z6997 u46 46) u70 70),Z251,Z251⟩,(R (R Z1630 u24 24) u30 30),(R u42 (R u26 Z2981 26) 42),(R (R (R (R Z5237 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z539 79),(R Z7165 u118 118),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u42 Z2084 42),(R u127 Z3152 127),(R Z6080 u70 70)⟩,⟨⟨(R u79 Z746 79),Z7664,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2345,Z3380,Z6448⟩,⟨(R u26 Z1292 26),Z2678,Z3758,(R Z6721 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6819,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z1395 26),(R Z2776 u22 22),Z3858⟩,⟨⟨Z364,(R Z7066 u118 118),Z364,Z364⟩,(R (R Z1814 u97 97) u100 100),(R u127 Z3061 127),(R (R Z5715 u36 36) u100 100)⟩,⟨⟨Z604,(R Z7429 u85 85),Z604,Z604⟩,(R (R u42 Z2157 42) u46 46),(R u63 Z3238 63),Z6138⟩,⟨⟨(R u79 Z790 79),(R Z7755 u46 46),(R u79 Z790 79),(R u79 Z790 79)⟩,(R u49 Z2514 49),Z3506,(R Z6556 u46 46)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6881 u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1446 u84 84) u90 90),Z2870,(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R u65 Z440 65),Z7112,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1923 u97 97),Z3100,(R Z5970 u85 85)⟩,⟨⟨(R u15 Z622 15),Z7599,(R u15 Z622 15),(R u15 Z622 15)⟩,Z2242,(R u63 Z3266 63),Z6260⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z7793 u46 46),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R u49 (R u18 Z2548 18) 49),Z3619,(R Z6616 u46 46)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6959 u70 70),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u94 (R u86 Z1546 86) 94),(R u113 Z2943 113),(R (R Z5015 u36 36) u100 100)⟩,⟨⟨Z486,(R Z7143 u118 118),Z486,Z486⟩,(R u104 Z2007 104),Z3119,Z6028⟩,⟨⟨(R u94 Z707 94),Z7644,(R u94 Z707 94),(R u94 Z707 94)⟩,(R (R Z2318 u46 46) u47 47),Z3322,Z6412⟩,⟨⟨(R u88 Z1228 88),(R Z7845 u46 46),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u113 Z2633 113),Z3686,(R Z6692 u46 46)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z7012 u46 46) u70 70),(R Z270 u22 22),(R Z270 u22 22)⟩,Z1712,(R Z3012 u106 106),(R (R Z5259 u20 20) u84 84)⟩,⟨⟨(R u79 Z551 79),(R Z7170 u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2128,(R u127 Z3164 127),(R (R Z6088 u46 46) u70 70)⟩,⟨⟨(R u79 Z750 79),(R Z7674 u46 46),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2394,Z3437,Z6464⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z2698 u84 84) u100 100),Z3763,Z6732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6742,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1341,(R u49 Z2706 49),Z3793⟩,⟨⟨(R u15 Z320 15),(R (R Z7029 u70 70) u118 118),(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1761 u97 97) u100 100),(R (R Z3017 u90 90) u106 106),(R (R (R (R Z5275 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z580,Z7333,Z580,Z580⟩,(R Z2135 u97 97),(R (R Z3201 u30 30) u46 46),Z6106⟩,⟨⟨(R u79 Z757 79),Z7681,(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z2399 u106 106),Z3463,(R Z6478 u46 46)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z6827 u118 118),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,Z1404,(R u127 Z2834 127),Z3866⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z7097,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,(R Z1894 u33 33),Z3079,(R (R Z5755 u36 36) u100 100)⟩,⟨⟨Z609,(R Z7574 u46 46),Z609,Z609⟩,Z2217,(R u127 Z3251 127),(R Z6154 u46 46)⟩,⟨⟨(R (R Z938 u17 17) u20 20),Z7760,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,(R u113 Z2527 113),Z3542,Z6566⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6889 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 Z1483 94),(R u104 (R u88 Z2895 88) 104),Z4915⟩,⟨⟨(R u65 Z450 65),Z7117,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1943,Z3108,Z5994⟩,⟨⟨(R u79 Z647 79),Z7609,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u48 (R u42 Z2254 42) 48),(R u63 (R u48 Z3272 48) 63),Z6290⟩,⟨⟨(R Z1154 u24 24),Z7811,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2575 113),Z3639,(R Z6660 u46 46)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6977 u70 70),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u63 (R u15 Z1572 15) 63),(R u113 Z2955 113),(R (R Z5064 u20 20) u84 84)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z7151,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,(R u104 Z2059 104),Z3124,(R Z6052 u70 70)⟩,⟨⟨(R Z719 u70 70),(R Z7650 u118 118),(R Z719 u70 70),(R Z719 u70 70)⟩,Z2329,Z3351,Z6432⟩,⟨⟨(R u26 Z1242 26),(R Z7852 u118 118),(R u26 Z1242 26),(R u26 Z1242 26)⟩,Z2647,Z3719,Z6706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6747,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1376,(R u113 Z2738 113),Z3810⟩,⟨⟨(R u79 Z341 79),(R (R Z7033 u46 46) u70 70),(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1787 u33 33) u36 36),(R u63 Z3025 63),(R (R Z5283 u20 20) u84 84)⟩,⟨⟨Z593,Z7385,Z593,Z593⟩,(R u42 Z2144 42),Z3215,Z6124⟩,⟨⟨(R u15 Z764 15),Z7686,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u127 (R u79 Z2447 79) 127),Z3489,Z6492⟩⟩,⟨⟨⟨Z88,Z6847,Z88,Z88⟩,Z1413,(R u127 Z2847 127),Z3875⟩,⟨⟨(R u1 Z415 1),Z7102,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1900,Z3087,(R (R Z5777 u36 36) u100 100)⟩,⟨⟨Z613,Z7589,Z613,Z613⟩,Z2229,(R u127 Z3256 127),(R Z6162 u118 118)⟩,⟨⟨Z961,(R (R Z7764 u46 46) u118 118),Z961,Z961⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3578,Z6584⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6895 u70 70),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u94 Z1530 94),(R u49 Z2920 49),(R (R Z4928 u20 20) u84 84)⟩,⟨⟨(R u42 Z466 42),(R Z7133 u46 46),(R u42 Z466 42),(R u42 Z466 42)⟩,(R u104 Z1961 104),Z3112,Z6008⟩,⟨⟨Z669,(R Z7623 u46 46),Z669,Z669⟩,(R (R (R Z2289 u100 100) u106 106) u112 112),(R u127 Z3295 127),(R Z6330 u85 85)⟩,⟨⟨Z1174,(R Z7833 u46 46),Z1174,Z1174⟩,(R u49 Z2598 49),Z3645,(R Z6674 u46 46)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6981 u70 70),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u127 (R u79 Z1598 79) 127),Z2965,(R (R Z5148 u36 36) u100 100)⟩,⟨⟨(R u15 Z518 15),(R Z7161 u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R u63 Z3137 63),(R Z6064 u70 70)⟩,⟨⟨(R u79 Z743 79),Z7657,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2342,Z3372,(R Z6442 u118 118)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2670 u20 20) u36 36),Z3735,(R Z6713 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6812,Z35,Z35⟩,Z1392,Z2767,Z3830⟩,⟨⟨Z349,Z7058,Z349,Z349⟩,Z1808,(R u127 Z3050 127),(R (R Z5663 u36 36) u100 100)⟩,⟨⟨Z601,(R Z7411 u85 85),Z601,Z601⟩,(R u42 Z2151 42),(R Z3224 u118 118),Z6134⟩,⟨⟨(R u79 Z785 79),(R Z7744 u46 46),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u48 (R (R Z2479 u40 40) u47 47) 48),Z3498,Z6548⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6878 u46 46),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1441 u84 84) u90 90),Z2855,Z3885⟩,⟨⟨(R u1 Z426 1),Z7108,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1919 u97 97),Z3096,(R Z5956 u70 70)⟩,⟨⟨Z617,Z7594,Z617,Z617⟩,Z2238,(R u127 Z3263 127),Z6244⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z7768 u118 118),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u49 (R u18 Z2545 18) 49),Z3616,Z6598⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z6899 u70 70) u118 118),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,(R u94 (R u86 Z1540 86) 94),(R u49 Z2930 49),(R (R Z5002 u36 36) u100 100)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z7137,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,(R (R Z2002 u40 40) u47 47),Z3116,Z6018⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z7631,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,(R (R Z2293 u100 100) u112 112),Z3319,Z6404⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z7839 u46 46),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,(R u113 Z2623 113),Z3668,Z6686⟩⟩,⟨⟨⟨Z262,(R Z7000 u70 70),Z262,Z262⟩,(R u94 (R u88 Z1643 88) 94),(R u42 (R u26 Z2984 26) 42),(R (R Z5247 u20 20) u84 84)⟩,⟨⟨(R u79 Z543 79),Z7166,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u42 Z2086 42),(R u127 Z3153 127),(R Z6082 u70 70)⟩,⟨⟨(R u79 Z747 79),(R Z7665 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2347,Z3392,Z6453⟩,⟨(R u26 (R u18 Z1296 18) 26),Z2684,Z3759,(R (R Z6727 u46 46) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6821,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u26 Z1397 26),(R Z2778 u22 22),Z3860⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z7067,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R (R Z1815 u97 97) u100 100),(R u127 Z3062 127),(R (R Z5716 u36 36) u100 100)⟩,⟨⟨Z605,(R Z7487 u85 85),Z605,Z605⟩,(R (R u42 Z2162 42) u46 46),(R u63 (R Z3247 u47 47) 63),Z6140⟩,⟨⟨(R u79 Z792 79),Z7756,(R u79 Z792 79),(R u79 Z792 79)⟩,(R u49 Z2518 49),Z3517,Z6558⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6882,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1447,(R Z2881 u24 24),(R (R (R (R Z4774 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u65 Z441 65),Z7113,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1924,Z3101,Z5978⟩,⟨⟨(R u15 Z630 15),(R Z7601 u46 46),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u48 (R u42 Z2243 42) 48),(R u63 (R u48 Z3267 48) 63),Z6272⟩,⟨⟨Z1129,(R Z7796 u118 118),Z1129,Z1129⟩,(R u49 (R u18 Z2550 18) 49),Z3620,(R Z6624 u118 118)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z6970 u70 70),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u94 (R Z1549 u90 90) 94),(R u113 Z2946 113),(R (R Z5019 u36 36) u100 100)⟩,⟨⟨Z496,Z7144,Z496,Z496⟩,(R u104 Z2009 104),Z3120,(R Z6030 u70 70)⟩,⟨⟨(R u94 Z709 94),Z7646,(R u94 Z709 94),(R u94 Z709 94)⟩,(R (R Z2319 u46 46) u47 47),Z3325,Z6414⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z7846 u118 118),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u113 Z2634 113),Z3688,(R (R Z6696 u46 46) u118 118)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z7015 u70 70),(R Z272 u22 22),(R Z272 u22 22)⟩,(R (R Z1735 u33 33) u36 36),(R Z3013 u90 90),(R (R (R (R Z5268 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z556 79),Z7171,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z2130 u97 97) u106 106),(R u127 Z3166 127),(R Z6090 u70 70)⟩,⟨⟨(R u79 Z751 79),Z7677,(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z2395 u106 106) u112 112),Z3451,Z6472⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z2699 u84 84) u100 100),Z3765,(R Z6733 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16468 ok16468)
