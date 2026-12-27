import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s33930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 129753513033766) (lf 57349)) (node (lf 8486285992611741450374) (lf 123151744991256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315529797) (lf 8265096210403906191418) (lf 7315529797) (lf 7315529797)) (node (lf 138554371817700) (lf 1004413780731969604) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11342585993) (lf 107214866432028) (lf 8117414167024857743410) (lf 11342585993)) (node (lf 837769598262853778) (lf 1135024762163740696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 9298167936022699835476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 7674674271766769500168) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 963877535526600768) (lf 909834884653596740) (lf 5570453523)) (node (lf 66524816023577) (lf 1135030259721961500) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733373595) (lf 891789698409218060) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657969249) (lf 7453376395475658784780) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 1008885487810871312) (lf 270351) (lf 270351)) (node (lf 9445602264933595545760) (lf 7822257252446690033710) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 1062954526426628132) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1062930883705405460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3506559) (lf 114361155321906) (lf 1597587)) (node (lf 12416524425) (lf 819750793317302296) (lf 12416524425) (lf 12416524425)) (node (lf 100949364644900102929432590) (lf 8265096213702441074752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200706640) (lf 936859779543466058) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1155085) (lf 92369916395560) (lf 7453331383668640809016) (lf 1155085)) (node (lf 4094107669) (lf 1116985074618007580) (lf 4094107669) (lf 4094107669)) (node (lf 64327672045637) (lf 9298276025712291807322) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792886373586534460) (lf 7748299120674179547148) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5704491029) (lf 963886881576763476) (lf 1062960570519355466) (lf 5704491029)) (node (lf 67623924883483) (lf 7822257249148155150376) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369947) (lf 860285395295158292) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 7674584206371291693076) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 783705507516235792) (lf 1826971) (lf 1826971)) (node (lf 1026937276495052932) (lf 9150512897748741242926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 1004406082405629994) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 6789203550022498926628) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 1008913528579162128) (lf 115461338054716) (lf 10000375941)) (node (lf 15906349227) (lf 1116992771199516696) (lf 15906349227) (lf 15906349227)) (node (lf 62128917192783) (lf 1116998268758130752) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329300565) (lf 122609640308818) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9731956875) (lf 95668451278894) (lf 8707773031077955321912) (lf 9731956875)) (node (lf 101717107957927) (lf 954865381221548060) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151127) (lf 14966390792) (lf 5839151127) (lf 5839151127)) (node (lf 1056879) (lf 101164465455116) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 1008926174237950042) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 8265069178910537269288) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218709) (lf 945860935041040404) (lf 139103322218709) (lf 139103322218709)) (node (lf 3391773) (lf 6789203541226405904404) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 9150449830861283524624) (lf 6509830161) (lf 6509830161)) (node (lf 13356277897) (lf 9150593962542034059310) (lf 13356277897) (lf 13356277897)) (node (lf 1892551) (lf 14967079004) (lf 1892551) (lf 1892551)) (node (lf 3178841) (lf 7231970443788607258660) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208417415) (lf 117660831105048) (lf 120960238452816) (lf 11208417415)) (node (lf 96218744414351) (lf 963883575726948376) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 9150566958536455831630) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 6789140484234552836104) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512728584) (lf 1135014320695902262) (lf 882808888842813500) (lf 10035389081661512728584)) (node (lf 3825655833) (lf 1008919572671741980) (lf 3825655833) (lf 3825655833)) (node (lf 8120868889) (lf 1062924286098661384) (lf 8120868889) (lf 8120868889)) (node (lf 2056415) (lf 7748461250260765179916) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 819734300642705424) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 981877085260431400) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 860288694903832612) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 7453367392674450538516) (lf 3424553) (lf 3424553))) (node (node (lf 11342749829) (lf 963849492611383312) (lf 11342749829) (lf 11342749829)) (node (lf 1053962173398212802) (lf 8265096208204882935862) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 936849883938816056) (lf 7181262891) (lf 7181262891)) (node (lf 3162467) (lf 8707773020082839044132) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 846767997195878438) (lf 1138821)) (node (lf 31338833174565) (lf 783718697226534936) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529741) (lf 8265105217603160948794) (lf 7315529741) (lf 7315529741)) (node (lf 7449731119) (lf 990899676537126980) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 116561319460892) (lf 882803391284674610) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 136347495825432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433491) (lf 8265123247394833252438) (lf 7852433491) (lf 7852433491)) (node (lf 16846119099) (lf 846751504521461768) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 105564055928896) (lf 8117513256112264724548) (lf 14161191059)) (node (lf 136901614297257) (lf 7822203205952626606120) (lf 136901614297257) (lf 136901614297257)) (node (lf 8191345281055680184474) (lf 1004417075508805644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050849) (lf 8117477196528920117260) (lf 17249050849) (lf 17249050849))) (node (node (lf 778267) (lf 7084306408210998558736) (lf 778267) (lf 778267)) (node (lf 565315) (lf 9150422825756193669166) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 122606553301028) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 93469494558756) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 783715955024183312) (lf 103366441533496) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 954858784151683096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967695) (lf 8043744292016778559552) (lf 131405666967695) (lf 131405666967695)) (node (lf 8255332435) (lf 990902975072010314) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140957189) (lf 878301994572759086) (lf 8707709980683172020280) (lf 1140957189)) (node (lf 7852204053) (lf 864786790262095900) (lf 7852204053) (lf 7852204053)) (node (lf 121510330785989) (lf 1135043453861691504) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224653533) (lf 6567779557548658819084) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14228299922) (lf 116559172206676) (lf 990907374527807570) (lf 14228299922)) (node (lf 103916399648939) (lf 9150422822457658785832) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 860290892853379092) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326217) (lf 91269397528596) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 7822239221555506102288) (lf 1564815) (lf 1564815)) (node (lf 12027736550504384708614) (lf 8265096203806836424750) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941733) (lf 14966784056) (lf 1941733) (lf 1941733)) (node (lf 3391821) (lf 7453286336677250744356) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 1135014318145765392) (lf 111063828348996) (lf 13221666949)) (node (lf 15906152589) (lf 963872580610506776) (lf 15906152589) (lf 15906152589)) (node (lf 6510223377) (lf 8043735292514105196622) (lf 6510223377) (lf 6510223377)) (node (lf 8121147479) (lf 6789032397843495747592) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 1135014320159031342) (lf 936849885348102200) (lf 11745222795)) (node (lf 135802102669479) (lf 1135009369000722460) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 860290892048072712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007711) (lf 114358605185036) (lf 1007711) (lf 1007711))) (node (node (lf 3825410069) (lf 1135026965952036954) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860061) (lf 7896161319033439420456) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553499295962) (lf 1062930883168428052) (lf 138553499295962) (lf 138553499295962)) (node (lf 3522845) (lf 7674647256766074994708) (lf 3522845) (lf 3522845))) (node (node (lf 15101075617) (lf 8043708236831480463376) (lf 15101075617) (lf 15101075617)) (node (lf 1712325) (lf 9298276001523035996206) (lf 1712325) (lf 1712325)) (node (lf 16577781927) (lf 1826932) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 846766897684250660) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 7516479512) (lf 14093811794) (lf 1122313)) (node (lf 855780147877691534) (lf 1117005965339246616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211795902611) (lf 9298167932724164952142) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515448) (lf 97865662087176) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88520417976457) (lf 954870335869190202) (lf 8707773033276978577468) (lf 88520417976457)) (node (lf 66524816023607) (lf 981901273039798300) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248285167640) (lf 666609717040283660) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2023615) (lf 7231970430594467725324) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569883) (lf 954842291477086224) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564855) (lf 9150593959243499175976) (lf 1564855) (lf 1564855)) (node (lf 123709890896033) (lf 882795693293994020) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359023) (lf 8707745989688981749780) (lf 3359023) (lf 3359023))) (node (node (lf 30239724216359) (lf 1008885488885170192) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 8265123229802647207990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 882808887433527356) (lf 15906726059) (lf 15906726059)) (node (lf 3375473) (lf 945846089486581796) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 103365502009386) (lf 1138823)) (node (lf 1333096278779019300) (lf 927833887449874456) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 7315628045) (lf 7822347334334842257472) (lf 7315628045) (lf 7315628045)) (node (lf 16040911023) (lf 107764958265412) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 123158389325852) (lf 7748569357542543196210) (lf 11476770955)) (node (lf 7852204083) (lf 837761893560287260) (lf 7852204083) (lf 7852204083)) (node (lf 46734814781461) (lf 9150593984532266614870) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366109) (lf 8117504215927661133832) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 954876383787122766) (lf 990899677946413124) (lf 14161240211)) (node (lf 136352328261814) (lf 9297942731852075089960) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 1062972117002059788) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 936825696092291084) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 8264898028930557345808) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 7896071250339426730030) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 882796792805621798) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 107763145932836) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 878307490117713936) (lf 114361557975096) (lf 4630618117)) (node (lf 12550758539) (lf 95665028186136) (lf 12550758539) (lf 12550758539)) (node (lf 8191291231262545068174) (lf 9298122889031309770816) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 945870277333106768) (lf 16846315731) (lf 16846315731))) (node (node (lf 79174300680324) (lf 927848737299611694) (lf 7748515317645549535288) (lf 79174300680324)) (node (lf 7852040213) (lf 1008901980485435420) (lf 7852040213) (lf 7852040213)) (node (lf 120960574963908) (lf 860268901815189512) (lf 120960574963908) (lf 120960574963908)) (node (lf 1153060609606910172) (lf 7305649320498383061004) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237015) (lf 981902379597906006) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 7896071247040891846696) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 1004410478975811604) (lf 68725987057693) (lf 68725987057693)) (node (lf 3457297) (lf 103364025614356) (lf 3457297) (lf 3457297))) (node (node (lf 2214830105) (lf 7822257235954015617040) (lf 2214830105) (lf 2214830105)) (node (lf 13893165191) (lf 8265105211006091182126) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 13154902084) (lf 15906676901) (lf 15906676901)) (node (lf 3457359) (lf 8707664933691781955620) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617319431) (lf 107214866432024) (lf 13154287684) (lf 2617319431)) (node (lf 129753781928076) (lf 954868679756480536) (lf 129753781928076) (lf 129753781928076)) (node (lf 14027448465) (lf 9298113889528636407886) (lf 14027448465) (lf 14027448465)) (node (lf 16712130791) (lf 6051198663690790535176) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 927848737836482614) (lf 990893080876646456) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 981890277923356700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 891787499385962504) (lf 6510272597) (lf 6510272597)) (node (lf 115457138689183988937637950) (lf 9396191244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 1117015865977405536) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 9150539916047970631720) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 860278799299035172) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 6936804515414115024916) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 9298086833846011674640) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 8043645207327418089526) (lf 1663051) (lf 1663051)) (node (lf 1892521) (lf 1004411580500721714) (lf 1892521) (lf 1892521)) (node (lf 3318163) (lf 8117450188125295378468) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 136352529055768) (lf 6936804531906789441586) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 1008922871206674456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 8043744303011894837332) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 114358336749576) (lf 2056315) (lf 2056315))) (node (node (lf 7674566190327676371080) (lf 1008913531397734458) (lf 936852084371357756) (lf 7674566190327676371080)) (node (lf 4362543145) (lf 1135023662652096540) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608357357961290) (lf 1004393985764278284) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105473) (lf 7748479264659274694668) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569869) (lf 79172353589264) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 9298275998224501112872) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564941984) (lf 909832139095752740) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359031) (lf 8707773011286746021908) (lf 3359031) (lf 3359031))) (node (node (lf 88859811084653856798556166) (lf 1134986279256981520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432397) (lf 7600923351756606799930) (lf 5436432397) (lf 5436432397)) (node (lf 16846250155) (lf 945859282216828988) (lf 16846250155) (lf 16846250155)) (node (lf 3482023) (lf 93469628776486) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 101167015591986) (lf 1204363)) (node (lf 11342766217) (lf 1008898681950502936) (lf 11342766217) (lf 11342766217)) (node (lf 44535523139655) (lf 9150512907644345892928) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200723052) (lf 945864779774967878) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476885643) (lf 138551552344092) (lf 990889782341763122) (lf 11476885643)) (node (lf 3422855189) (lf 963862685005709340) (lf 3422855189) (lf 3422855189)) (node (lf 6241820693) (lf 9298276023513268551766) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672658419804) (lf 6936642381429482881036) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946329107) (lf 113260637323342) (lf 8707800062571324244042) (lf 1946329107)) (node (lf 1531963) (lf 819747498674798632) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 1004392886789505044) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195139) (lf 6567779561946705330196) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 6715398548333900709904) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 9150449847353957941294) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1062972118746890278) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 115459727441956) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 954870333050617872) (lf 107764756545596) (lf 9463472261)) (node (lf 12684976293) (lf 927841584031383576) (lf 12684976293) (lf 12684976293)) (node (lf 1712209) (lf 9298140903429819285568) (lf 1712209) (lf 1712209)) (node (lf 8389566579) (lf 122609506091088) (lf 8389566579) (lf 8389566579))) (node (node (lf 5301739535) (lf 981880387217866798) (lf 7674737348549831868472) (lf 5301739535)) (node (lf 65424633258023) (lf 864791188308672540) (lf 65424633258023) (lf 65424633258023)) (node (lf 990909030104334484) (lf 1004392885984198664) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1139548160517701820) (lf 8707601870102859120652) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12282159251) (lf 117660831318102) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 9150449844055423057960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369885) (lf 909808494965243924) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 115458653700116) (lf 3408153) (lf 3408153))) (node (node (lf 2214797329) (lf 7896071233846752313360) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 8265123225404600696878) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798663) (lf 13960208464) (lf 7986798663) (lf 7986798663)) (node (lf 3195219) (lf 7305739405685070168100) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10134560903) (lf 116559171977240) (lf 120959835799626) (lf 10134560903)) (node (lf 25841409253391) (lf 105560632983576) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 9150548944137946316878) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 6936642379230459625480) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 1008913531129298998) (lf 7674728343549600366652) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 1135012667535654940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272537) (lf 936823495659749384) (lf 6510272537) (lf 6510272537)) (node (lf 2105567) (lf 7231952416195958210572) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 1135043458626453624) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 963862686750916648) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 12819136548) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 7453331363877431509012) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 9150539902853831098384) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 8043708257722201391158) (lf 129207314800843) (lf 129207314800843)) (node (lf 2039977) (lf 122607492825138) (lf 2039977) (lf 2039977)) (node (lf 3473761) (lf 891802893958037540) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11342520455) (lf 95668450738204) (lf 8707691962986127622194) (lf 11342520455)) (node (lf 102816619585683) (lf 981902372551442456) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056162730178) (lf 9298122900026426048596) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599027) (lf 7674647250169005228040) (lf 16980599027) (lf 16980599027))) (node (node (lf 936836693155217544) (lf 927848738507571264) (lf 7674755369545411149892) (lf 936836693155217544)) (node (lf 8120639529) (lf 1008926169741606940) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439179) (lf 1004406080392364044) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 7674728317161321299980) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280076) (lf 783705503086903312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557171361) (lf 8043600166933097791534) (lf 106115557171361) (lf 106115557171361)) (node (lf 942115) (lf 1004417077119418404) (lf 942115) (lf 942115)) (node (lf 3359035) (lf 8117513229723985657876) (lf 3359035) (lf 3359035))) (node (node (lf 127005875314855) (lf 105557411463192) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315628107) (lf 864793390553235514) (lf 7315628107) (lf 7315628107)) (node (lf 68727060930667) (lf 122608163913788) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277173) (lf 107763280150566) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 11141021734) (lf 155655)) (node (lf 8486322021408760414342) (lf 7516422168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436383245) (lf 954865383100809274) (lf 5436383245) (lf 5436383245)) (node (lf 1957999) (lf 936856481008582724) (lf 1957999) (lf 1957999))) (node (node (lf 756683911430455428) (lf 105564055535644) (lf 846774594265645106) (lf 756683911430455428)) (node (lf 1089973376620322978) (lf 123152819290136) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 1117009263874408532) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 8707691939896383438856) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 981891934036115520) (lf 8117504248913009967172) (lf 10134659219)) (node (lf 66524279021593) (lf 138546787516444) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407855819) (lf 909804095509356556) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969217) (lf 7674737324360576057356) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 79172353622032) (lf 778273) (lf 778273)) (node (lf 1153027620231151776) (lf 7896044228741662457902) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 1062939679261450276) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 91270471270436) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 120958225186866) (lf 7158066364012550996100)) (node (lf 828755251310133384) (lf 837765192095219736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858300615) (lf 954868681635692608) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 1004417079669555274) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 1116999921246863400) (lf 7674692312553558081592) (lf 15944059559947)) (node (lf 7852236857) (lf 1134999473395925020) (lf 7852236857) (lf 7852236857)) (node (lf 51132995510293) (lf 1117015860944175200) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067180253) (lf 8117234002149041668108) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83418980732527781374738436) (lf 981901280086278228) (lf 945870278742392912) (lf 83418980732527781374738436)) (node (lf 94902964506261946789871642) (lf 8043618178033072422952) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241869853) (lf 1004400583371014164) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 8117306064141126238228) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 9150368766067990708240) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 9298086850338686091310) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 12819251250) (lf 7852564549) (lf 7852564549)) (node (lf 3342663) (lf 6936777502612443775012) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 89619862257680) (lf 120958896275516) (lf 11074117765)) (node (lf 15906201741) (lf 1135007169977434136) (lf 15906201741) (lf 15906201741)) (node (lf 53331750412305) (lf 1135012667536048192) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566549) (lf 1062970465587028060) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956871) (lf 1116988376039227438) (lf 7748569360841078079544) (lf 9731956871)) (node (lf 101717107957911) (lf 1008908577555300380) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 1004400582565707784) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056863) (lf 103363488743436) (lf 1056863) (lf 1056863))) (node (node (lf 963870385950048390) (lf 1008926176385433690) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 927833889731887144) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520916) (lf 945837291984273428) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3440925) (lf 6936777493816350752788) (lf 3440925) (lf 3440925))) (node (node (lf 6510092321) (lf 9298023783451228373008) (lf 6510092321) (lf 6510092321)) (node (lf 1712327) (lf 9298167915131978907694) (lf 1712327) (lf 1712327)) (node (lf 1892519) (lf 15838576735) (lf 1892519) (lf 1892519)) (node (lf 3211609) (lf 7453331372673524531236) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355901063) (lf 119859854393368) (lf 129756331606096) (lf 13355901063)) (node (lf 131403384971431) (lf 981897974504865816) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 9298140911126400680014) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 7674584199774221926408) (lf 2039929) (lf 2039929))) (node (node (lf 10035389081661512712200) (lf 864793393975787578) (lf 7453376421863937851452) (lf 10035389081661512712200)) (node (lf 8120639543) (lf 113257214492700) (lf 8120639543) (lf 8120639543)) (node (lf 8120967193) (lf 105012488208392) (lf 8120967193) (lf 8120967193)) (node (lf 2056383) (lf 8117396131735627300876) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 837748699420622864) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 9150566937645734903848) (lf 516143) (lf 516143)) (node (lf 6510321745) (lf 860290893927120932) (lf 6510321745) (lf 6510321745)) (node (lf 3162411) (lf 7674728321559367811092) (lf 3162411) (lf 3162411))) (node (node (lf 15369314469) (lf 9150548910053085855760) (lf 15369314469) (lf 15369314469)) (node (lf 981897982089117834) (lf 954863184077553718) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 1062950674377728056) (lf 16040960235) (lf 16040960235)) (node (lf 3309923) (lf 909817292467552292) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 7453367402570055188518) (lf 1204357)) (node (lf 22542605918217) (lf 819747494782369816) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628101) (lf 9150593969139103825978) (lf 7315628101) (lf 7315628101)) (node (lf 16040943823) (lf 1062957277017636932) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 117660831105052) (lf 7674737345251296985138) (lf 5033517067)) (node (lf 4094107699) (lf 138546787516440) (lf 4094107699) (lf 4094107699)) (node (lf 5704933397) (lf 981902374027870294) (lf 5704933397) (lf 5704933397)) (node (lf 2072701) (lf 7453367386077380771848) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 107215269527616) (lf 8707809066472044118084) (lf 12013723795)) (node (lf 136902151184553) (lf 8043564134837543878696) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029675162) (lf 945832893937762316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050817) (lf 8707773006888699510796) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 7600815242275805528080) (lf 188431) (lf 188431)) (node (lf 581699) (lf 9297996778346138517550) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 860285396503117862) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 97867541135396) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 878297594512916496) (lf 107764488110136) (lf 4630585349)) (node (lf 12550791339) (lf 963865983540641816) (lf 12550791339) (lf 12550791339)) (node (lf 131405532717255) (lf 8265105220901695832128) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 1062960569982378058) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946296333) (lf 837765199141748782) (lf 846777892800528440) (lf 1946296333)) (node (lf 4093943829) (lf 927837185984806940) (lf 4093943829) (lf 4093943829)) (node (lf 121510330785941) (lf 122606687084582) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224653501) (lf 6789140486433576091660) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 116558232961156) (lf 116561319690324) (lf 1062970466124005468) (lf 116558232961156)) (node (lf 103916399648923) (lf 9297996775047603634216) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 1004406080929234964) (lf 53332555767837) (lf 53332555767837)) (node (lf 3375377) (lf 6567788569145960087572) (lf 3375377) (lf 3375377))) (node (node (lf 1826959) (lf 819734304535265296) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768159698950) (lf 954858786031042606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876165) (lf 12819333180) (lf 1876165) (lf 1876165)) (node (lf 3457357) (lf 7674647265562168016932) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 13086457880) (lf 114362363281476) (lf 13221798021)) (node (lf 15906349197) (lf 102262098051096) (lf 15906349197) (lf 15906349197)) (node (lf 7583965201) (lf 8265096221399022469198) (lf 7583965201) (lf 7583965201)) (node (lf 8121147447) (lf 7231754255613330292744) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 878304194132918326) (lf 8707809059874974351416) (lf 13892706443)) (node (lf 100617327796375) (lf 927847081589604380) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 1004406080123928584) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007679) (lf 115458116829196) (lf 1007679) (lf 1007679))) (node (node (lf 2214797321) (lf 123156241973344) (lf 2214797321) (lf 2214797321)) (node (lf 4362575901) (lf 8043735271623384268840) (lf 4362575901) (lf 4362575901)) (node (lf 138553297944788) (lf 1062972117538930708) (lf 138553297944788) (lf 138553297944788)) (node (lf 3359007) (lf 7748434233061047418900) (lf 3359007) (lf 3359007))) (node (node (lf 123158188531856) (lf 8265069165716397735952) (lf 123158188531856) (lf 123158188531856)) (node (lf 1613961) (lf 7822257256844736544822) (lf 1613961) (lf 1613961)) (node (lf 15503777959) (lf 1004406082942500914) (lf 15503777959) (lf 15503777959)) (node (lf 3473755) (lf 7305793448880598712356) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541129293831) (lf 7516741656) (lf 129757136912476) (lf 22541129293831)) (node (lf 1071961176664260774) (lf 1135020364117164056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361361107) (lf 1117005965339525198) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130745) (lf 101164197019656) (lf 16712130745) (lf 16712130745))) (node (node (lf 114908697043081) (lf 963877535123947578) (lf 909830486607085628) (lf 114908697043081)) (node (lf 31339772715033) (lf 1008922871206674460) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549304248956256280) (lf 1004384090159480844) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1958111) (lf 7305757406889440149516) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 963849490866044944) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 9298167911833444024360) (lf 1564847) (lf 1564847)) (node (lf 141302345375905) (lf 1004410480049553444) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506479) (lf 882786898610257940) (lf 3506479) (lf 3506479))) (node (node (lf 56628003282983) (lf 9150593946049359642640) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436432453) (lf 9150593966940080570422) (lf 5436432453) (lf 5436432453)) (node (lf 16040943819) (lf 1004410481660166204) (lf 16040943819) (lf 16040943819)) (node (lf 3408241) (lf 8707854084876131860516) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 107763548586026) (lf 1204359)) (node (lf 101716168335525) (lf 954855485616750616) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285802479684) (lf 8043708263219759530048) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040714415) (lf 122608700784708) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 10939662364) (lf 8117504239017405317170) (lf 13624254603)) (node (lf 4094058533) (lf 864783491727163420) (lf 4094058533) (lf 4094058533)) (node (lf 64327135158293) (lf 9298167937122211463254) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366077) (lf 936823497069035528) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 963883583041880142) (lf 1062957271984472132) (lf 14161436819)) (node (lf 136351858475176) (lf 7084369471799921393704) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555817045) (lf 105012756643852) (lf 53332555817045) (lf 53332555817045)) (node (lf 1157563659344150720) (lf 8707854071681992327180) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1319063) (lf 756683909751963664) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 8043645202929371578414) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1004410480183771174) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 108862657576996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 927831143100301328) (lf 120958627840056) (lf 2483200005)) (node (lf 15772115115) (lf 1116988373152940056) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297806) (lf 8265123235300205346880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 990906273606893648) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 954870335063883822) (lf 8117450199120411656248) (lf 1171471)) (node (lf 11363464596172407341076) (lf 95665028186140) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 990909030104334484) (lf 666607518017028104) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153060609606910140) (lf 7453223273088327909388) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3691192343) (lf 1008923975214694486) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 8043645199630836695080) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 891817739512496148) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 107762072190996) (lf 3490065) (lf 3490065))) (node (node (lf 2214830097) (lf 837748703044780048) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 963865985285799982) (lf 15503909063) (lf 15503909063)) (node (lf 15369543845) (lf 13154115652) (lf 15369543845) (lf 15369543845)) (node (lf 3490127) (lf 801730901410463780) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4764803079) (lf 105564055535640) (lf 114362497499206) (lf 4764803079)) (node (lf 129754989936780) (lf 963875879145439256) (lf 129754989936780) (lf 129754989936780)) (node (lf 123709085573265) (lf 8043744299713359953998) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712130775) (lf 81372987424776) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 954870335600754742) (lf 1062950674914705464) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 1008911876090232860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885333) (lf 1004411577682149384) (lf 8120885333) (lf 8120885333)) (node (lf 2105595) (lf 6789203536828359393292) (lf 2105595) (lf 2105595))) (node (node (lf 1946378259) (lf 1135030264486920288) (lf 1946378259) (lf 1946378259)) (node (lf 12953559227) (lf 9298113868637915480104) (lf 12953559227) (lf 12953559227)) (node (lf 778331) (lf 1004393987374891044) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 8707691946493453205524) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 7896161305839299887120) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 8265006136212335362102) (lf 6107553867) (lf 6107553867)) (node (lf 2040037) (lf 1004418177570586674) (lf 2040037) (lf 2040037)) (node (lf 3375457) (lf 8707745998485074772004) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061028098481635332) (lf 138551552344088) (lf 7231952437086679138354) (lf 9740061028098481635332)) (node (lf 1466419) (lf 116555749425176) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 8265105231896812109908) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615707) (lf 120955406614536) (lf 8389615707) (lf 8389615707))) (node (node (lf 936828446616682632) (lf 102265521045562) (lf 8707854098070271393852) (lf 936828446616682632)) (node (lf 4362543129) (lf 981902372551442460) (lf 4362543129) (lf 4362543129)) (node (lf 104575551798932480008470554) (lf 9396019212) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067577) (lf 8707709956493916209164) (lf 8658067577) (lf 8658067577))) (node (node (lf 85835946946058649289785356) (lf 1116971880478343184) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 7084369475098456277038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005126304) (lf 1004413778584485924) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424567) (lf 909808496374530068) (lf 3424567) (lf 3424567))) (node (node (lf 100617059377319) (lf 92361661317144) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241738821) (lf 7822284280641524072506) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 1004418178241675324) (lf 15772246187) (lf 15772246187)) (node (lf 3506545) (lf 97867675353126) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 103366038880306) (lf 1335435)) (node (lf 101716168319113) (lf 92366493253656) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556295) (lf 9298086860234290741312) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657386792662171728) (lf 990900776048754758) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13624369291) (lf 878304193193394216) (lf 1062947376379822130) (lf 13624369291)) (node (lf 7852154917) (lf 981877083783626780) (lf 7852154917) (lf 7852154917)) (node (lf 7852433477) (lf 1008926170815397978) (lf 7852433477) (lf 7852433477)) (node (lf 114852675792889672658419772) (lf 7231790286609372577804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946361877) (lf 113262784806990) (lf 936859780952752202) (lf 1946361877)) (node (lf 33539064487979) (lf 9150404808059149271080) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869909) (lf 860278798225293332) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 6936714443421567451156) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 7084333429808762830864) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 9298023799943902789678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 105014501474342) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 120957285662756) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 963877532305375248) (lf 108864268189756) (lf 10000343173)) (node (lf 11476967565) (lf 954863182198259736) (lf 11476967565) (lf 11476967565)) (node (lf 6510223439) (lf 1008911877164236864) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 990907373118521426) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723147) (lf 981891932828155950) (lf 8707755016679445807160) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 954863182198259740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960574849172) (lf 747672311309844488) (lf 120960574849172) (lf 120960574849172)) (node (lf 1153060608667254972) (lf 738667312487628812) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14429642899) (lf 1117010366271782998) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 9298023796645367906344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890978005) (lf 1004413777510744084) (lf 123709890978005) (lf 123709890978005)) (node (lf 3424537) (lf 120956211920916) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 8043645186436697161744) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 981880383795314734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 13959422032) (lf 6912794663) (lf 6912794663)) (node (lf 3277139) (lf 7674674287159932289060) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208302727) (lf 116553870237720) (lf 129755928952906) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 1116998268757737496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 9298122896727891165262) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 666607519426314248) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907356971112272592904) (lf 100066497790006) (lf 7748515319844572790844) (lf 82209907356971112272592904)) (node (lf 1515577) (lf 954876376337989660) (lf 1515577) (lf 1515577)) (node (lf 8120885273) (lf 945830694914506760) (lf 8120885273) (lf 8120885273)) (node (lf 2105535) (lf 7305739392490930634764) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 79166716444688) (lf 6107389979) (lf 6107389979)) (node (lf 138551351550138) (lf 9150548923247225389096) (lf 138551351550138) (lf 138551351550138)) (node (lf 1827035) (lf 11006631972) (lf 1827035) (lf 1827035)) (node (lf 3309861) (lf 7674692292762348781588) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 9298113855443775946768) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 8265069186607118663734) (lf 120410416439435) (lf 120410416439435)) (node (lf 136354878750888) (lf 860290895269298232) (lf 136354878750888) (lf 136354878750888)) (node (lf 3490145) (lf 7674755351953225105444) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92918464454789) (lf 100066497314844) (lf 828760195756130354) (lf 92918464454789)) (node (lf 133603213631667) (lf 1008923970718318616) (lf 133603213631667) (lf 133603213631667)) (node (lf 8043744303020015894674) (lf 8265123246295321624660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599019) (lf 801715508247674888) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 954870336271843392) (lf 7748542345840383574084) (lf 1204243)) (node (lf 8120639513) (lf 1135026961187029020) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139091) (lf 882810539720867852) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034801) (lf 8117450174931155845132) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663780156267462668) (lf 864770297587531792) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197728441) (lf 8264961095818015064110) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 945860936114782244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440955) (lf 8707809040083765051412) (lf 3440955) (lf 3440955))) (node (node (lf 100617059360903) (lf 113254932381720) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241738765) (lf 9150449853951027707962) (lf 6241738765) (lf 6241738765)) (node (lf 8389533805) (lf 891820484734795844) (lf 8389533805) (lf 8389533805)) (node (lf 3309941) (lf 114360350015526) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 6936804525309719674918) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 136347495137304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628113) (lf 9150539925943575281722) (lf 7315628113) (lf 7315628113)) (node (lf 7584211023) (lf 945863680263340100) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 107215269134364) (lf 7674728338052042227762) (lf 1138699)) (node (lf 1089971177395601554) (lf 1117015860944044056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 1135023662652325972) (lf 6241820755) (lf 6241820755)) (node (lf 16846250203) (lf 828737106011947016) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 1008911880586788928) (lf 8707800059272789360708) (lf 10403094675)) (node (lf 106115288719529) (lf 1135043453861691420) (lf 106115288719529) (lf 106115288719529)) (node (lf 120410684874907) (lf 909804096918732812) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657838145) (lf 7674755338759085572108) (lf 8657838145) (lf 8657838145))) (node (node (lf 221207) (lf 6420223621556246741008) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 8043618181331607306286) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 1062972118612672548) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 7453232293481722200100) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 107212047581200) (lf 129754318340146) (lf 1089541)) (node (lf 1400875) (lf 864786790262095896) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 9150539929242110165056) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679251) (lf 945866978798223434) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946263563) (lf 1135014319756378152) (lf 7748479288848530505784) (lf 1946263563)) (node (lf 3825508373) (lf 819750793317302300) (lf 3825508373) (lf 3825508373)) (node (lf 64327672045589) (lf 1135030259722092640) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067180221) (lf 8707529812508821061644) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10000416900) (lf 1008922875703066708) (lf 8707854109065387671632) (lf 10000416900)) (node (lf 94905178124558541550665754) (lf 8264979106917989695528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 860288693830090772) (lf 68725718605853) (lf 68725718605853)) (node (lf 3211529) (lf 8707601874500905631764) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 9297942718657935556624) (lf 1564823) (lf 1564823)) (node (lf 56630687948871) (lf 7896161322331974303790) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564517) (lf 14966734898) (lf 7852564517) (lf 7852564517)) (node (lf 3195211) (lf 7231925407792333471780) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 107212048302096) (lf 129754989428796) (lf 13221601413)) (node (lf 12684927117) (lf 864793387331960856) (lf 12684927117) (lf 12684927117)) (node (lf 62127843434513) (lf 9298276011418640646208) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389332) (lf 129755190820972) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745239183) (lf 1116999921649516590) (lf 8117504242315940200504) (lf 11745239183)) (node (lf 135802102669491) (lf 102262098051100) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 860288693024784392) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007735) (lf 107761535320076) (lf 1007735) (lf 1007735))) (node (node (lf 1677910037) (lf 119859854573658) (lf 1677910037) (lf 1677910037)) (node (lf 4094124061) (lf 9150512894450206359592) (lf 4094124061) (lf 4094124061)) (node (lf 123160135155924) (lf 1004418175557320724) (lf 123160135155924) (lf 123160135155924)) (node (lf 3473693) (lf 7231925398996240449556) (lf 3473693) (lf 3473693))) (node (node (lf 12953329809) (lf 7822347307946563190800) (lf 12953329809) (lf 12953329809)) (node (lf 14027382921) (lf 1116988373153480750) (lf 14027382921) (lf 14027382921)) (node (lf 16040911047) (lf 1564788) (lf 16040911047) (lf 16040911047)) (node (lf 3277145) (lf 7674692301558441803812) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13356032135) (lf 123156241842200) (lf 13959594064) (lf 13356032135)) (node (lf 131403384971407) (lf 1008919572671741976) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953392339) (lf 1008919573745631310) (lf 120410953392339) (lf 120410953392339)) (node (lf 8658034805) (lf 738665113464373256) (lf 8658034805) (lf 8658034805))) (node (node (lf 79724190736521) (lf 878307492936286266) (lf 7748542341442337062972) (lf 79724190736521)) (node (lf 35737953558569) (lf 1117005965339246620) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248956272724) (lf 122604674252808) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2023663) (lf 8707691942095406694412) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 864770297587499024) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 9298140890235679752232) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095471648) (lf 1004406082002976804) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309867) (lf 7748515297854340235284) (lf 3309867) (lf 3309867))) (node (node (lf 1026913085091496068) (lf 9298122862643030704144) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1053955576127045770) (lf 9150539923744552026166) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 105015709433912) (lf 16846266603) (lf 16846266603)) (node (lf 3342691) (lf 8117504231320823922724) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 8707745999584586399782) (lf 1335429)) (node (lf 31338833174537) (lf 837761893560287256) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241689613) (lf 9298167921729048674362) (lf 6241689613) (lf 6241689613)) (node (lf 16040943791) (lf 1062957271447494724) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 119859854393372) (lf 891810590539431986) (lf 9597722763)) (node (lf 3825623077) (lf 1135043453861691416) (lf 3825623077) (lf 3825623077)) (node (lf 51132995624981) (lf 9298140915524447191126) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727732084845) (lf 8707745983091911983112) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161207443) (lf 1116999922857476160) (lf 945863681672626244) (lf 14161207443)) (node (lf 105565532897448) (lf 8264925063722461151272) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018081) (lf 909804098328018956) (lf 17249018081) (lf 17249018081))) (node (node (lf 778255) (lf 7822176171160722800656) (lf 778255) (lf 778255)) (node (lf 614467) (lf 7600923345159537033262) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1004400584578973734) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 101166076067876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 878301992559493136) (lf 108863999754296) (lf 1409392645)) (node (lf 11745452171) (lf 981880382318559256) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 963875880890449984) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 1062972121162809418) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 864786796906020910) (lf 7453367412465659838520) (lf 9731940491)) (node (lf 7852236837) (lf 954858784151683100) (lf 7852236837) (lf 7852236837)) (node (lf 117112149942421) (lf 122607492390962) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224522429) (lf 6936714439023520940044) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 116558232961156) (lf 1117009268907638868) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393267) (lf 7600923341861002149928) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389402717) (lf 882810540257738772) (lf 8389402717) (lf 8389402717)) (node (lf 3408145) (lf 97866467393556) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627507527822) (lf 9150404794865009737744) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 9150539919346505515054) (lf 14430101703) (lf 14430101703)) (node (lf 1876133) (lf 12617244732) (lf 1876133) (lf 1876133)) (node (lf 3359055) (lf 7748434241857140441124) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7231862348606289805445) (lf 95668450738200) (lf 120959433146436) (lf 7231862348606289805445)) (node (lf 103365502861452) (lf 1135009369000722456) (lf 103365502861452) (lf 103365502861452)) (node (lf 62128917192721) (lf 954876378217087054) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 7453115184498247565320) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 864791194952532022) (lf 945857084602859576) (lf 11745222791)) (node (lf 135801968418983) (lf 954868679756480540) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 882780300131205128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974959) (lf 120955675049996) (lf 974959) (lf 974959))) (node (node (lf 3825410057) (lf 123158389456992) (lf 3825410057) (lf 3825410057)) (node (lf 8389140541) (lf 8265096200508301541416) (lf 8389140541) (lf 8389140541)) (node (lf 138553499295956) (lf 105013293514772) (lf 138553499295956) (lf 138553499295956)) (node (lf 3408159) (lf 8707664924895688933396) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 927820695592353808) (lf 303139) (lf 303139)) (node (lf 1712265) (lf 7600923349557583544374) (lf 1712265) (lf 1712265)) (node (lf 2040039) (lf 882803389875388466) (lf 2040039) (lf 2040039)) (node (lf 3490139) (lf 7453367401470543560740) (lf 3490139) (lf 3490139)))) (node (node (node (lf 22541666230281) (lf 13087146008) (lf 14764900444) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 963886874261880856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410819158163) (lf 1135020364117442638) (lf 120410819158163) (lf 120410819158163)) (node (lf 17249018041) (lf 103363220307976) (lf 17249018041) (lf 17249018041))) (node (node (lf 114909770817677) (lf 981891933633462330) (lf 8117504244514963456060) (lf 114909770817677)) (node (lf 66524279136297) (lf 116555749425180) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 860277698176778252) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 7453331359479384997900) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 981863889643962384) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 1116985074618597416) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 891817740586237988) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162419) (lf 891794097865015316) (lf 3162419) (lf 3162419))) (node (node (lf 30239321546759) (lf 9298167898639304491024) (lf 30239321546759) (lf 30239321546759)) (node (lf 6241787979) (lf 1116992771199991862) (lf 6241787979) (lf 6241787979)) (node (lf 16040943787) (lf 1004411581171810364) (lf 16040943787) (lf 16040943787)) (node (lf 3441009) (lf 990882085760368676) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 114360618450986) (lf 1335431)) (node (lf 11342766245) (lf 963862685005709336) (lf 11342766245) (lf 11342766245)) (node (lf 12249124504285802479628) (lf 8265069192104676802624) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1076488969238724782) (lf 909835982755938374) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11476787339) (lf 13087146012) (lf 936846586813218866) (lf 11476787339)) (node (lf 4094058517) (lf 927833887449874460) (lf 4094058517) (lf 4094058517)) (node (lf 6241820741) (lf 1117010363386036310) (lf 6241820741) (lf 6241820741)) (node (lf 68727329235005) (lf 6051198665889813790732) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7748434236364146507923) (lf 1008919577168183374) (lf 8707773038774536716358) (lf 7748434236364146507923)) (node (lf 1116998273120780456) (lf 7822239234749645635624) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321755) (lf 122604942688268) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 1062926485658894348) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 9150341744470226436112) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 8265006131814288850990) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1004411579695415334) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 111061680865316) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 927848735286345744) (lf 129754720993336) (lf 4630683653)) (node (lf 102816082649227) (lf 1135002771930857496) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125265038) (lf 981890279399964736) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 1062963868517261392) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973575) (lf 963865988708352046) (lf 8707746009480191049784) (lf 1140973575)) (node (lf 1499191) (lf 1116988373152940060) (lf 1499191) (lf 1499191)) (node (lf 120960574963860) (lf 1004384089891045384) (lf 120960574963860) (lf 120960574963860)) (node (lf 1153060609606779068) (lf 7674584201973245181964) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838675991) (lf 1008923977362178134) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 8265006128515753967656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820701) (lf 891794096455729172) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 111060607123476) (lf 3522833) (lf 3522833))) (node (node (lf 4362346525) (lf 7600923328666862616592) (lf 4362346525) (lf 4362346525)) (node (lf 14430036103) (lf 9150548926545760272430) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 13288333382) (lf 1892455) (lf 1892455)) (node (lf 3539279) (lf 6936804524210208047140) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 107215269134360) (lf 129755660517446) (lf 4765048839)) (node (lf 129754989887628) (lf 981890277923356696) (lf 129754989887628) (lf 129754989887628)) (node (lf 15101206673) (lf 8265105228598277226574) (lf 15101206673) (lf 15101206673)) (node (lf 16712130743) (lf 6567707497755597504520) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 963877534855512118) (lf 7305793462074738245692) (lf 1187857)) (node (lf 9076653869361651925142) (lf 105560632983580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167513) (lf 909801897895477256) (lf 5839167513) (lf 5839167513)) (node (lf 2105591) (lf 6936777489418304241676) (lf 2105591) (lf 2105591))) (node (node (lf 1946378251) (lf 136352529055856) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472891) (lf 8043744278822639026216) (lf 139101174472891) (lf 139101174472891)) (node (lf 778327) (lf 860280998322323492) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 828743703081713684) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 8265096187314162008080) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 864791191529979958) (lf 50033081278475) (lf 50033081278475)) (node (lf 16711983273) (lf 1062972119552196658) (lf 16711983273) (lf 16711983273)) (node (lf 3408225) (lf 882795694703280164) (lf 3408225) (lf 3408225)))) (node (node (node (lf 92918464454791) (lf 92369915805724) (lf 7674674294856513683506) (lf 92918464454791)) (node (lf 3959873587) (lf 1117009263874179096) (lf 3959873587) (lf 3959873587)) (node (lf 133605092909203) (lf 963886876006727764) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615675) (lf 129751499767816) (lf 8389615675) (lf 8389615675))) (node (node (lf 936836693155233932) (lf 1116999922454822970) (lf 990895279899902012) (lf 936836693155233932)) (node (lf 8120705081) (lf 1008923970718318620) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608357357961242) (lf 1004400582834143244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067569) (lf 846753703544717324) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127537679366701088780) (lf 1134986279256260624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 7822239238048180518958) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564843680) (lf 936853736860024868) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506487) (lf 8117504222524730900500) (lf 3506487) (lf 3506487))) (node (node (lf 96218610196615) (lf 95660598853656) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315480645) (lf 8043645209526441345082) (lf 7315480645) (lf 7315480645)) (node (lf 9224444023324234301610) (lf 1062972120223285308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539313) (lf 101166210285606) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 107764085456946) (lf 1597579)) (node (lf 12416524453) (lf 1116985074618007576) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 7896161332227578953792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380161132323242064) (lf 1062958370959122502) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624500363) (lf 963877533915988008) (lf 7231970454783723536440) (lf 13624500363)) (node (lf 7852154901) (lf 1008898681950502940) (lf 7852154901) (lf 7852154901)) (node (lf 5704818709) (lf 9150593986731289870426) (lf 5704818709) (lf 5704818709)) (node (lf 114852675792889672658288700) (lf 7305577262904345001996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46731190542357) (lf 1117005970372755534) (lf 8707809069770579001418) (lf 46731190542357)) (node (lf 32439015923739) (lf 7084387486198430908456) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605909) (lf 1004393986301149204) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260675) (lf 7231862348601457147924) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 7822203192758487072784) (lf 1269903) (lf 1269903)) (node (lf 15369674949) (lf 7822347324439237607470) (lf 15369674949) (lf 15369674949)) (node (lf 7852630117) (lf 122606687518758) (lf 7852630117) (lf 7852630117)) (node (lf 3211591) (lf 129753378816036) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 981891930814890000) (lf 111063291478076) (lf 11074084997)) (node (lf 15906201765) (lf 1008906378532012056) (lf 15906201765) (lf 15906201765)) (node (lf 7583965263) (lf 9150593972437638709312) (lf 7583965263) (lf 7583965263)) (node (lf 8389599349) (lf 1062964968028889170) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301723143) (lf 1008901984982138926) (lf 7674755362948341383224) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 1008906378532012060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1004393985495842824) (lf 1761367) (lf 1761367)) (node (lf 1056891) (lf 7231871351402665394188) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 1117010368419266646) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 7822347321140702724136) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 936830092729516052) (lf 139103322218715) (lf 139103322218715)) (node (lf 3490073) (lf 129752305074196) (lf 3490073) (lf 3490073))) (node (node (lf 6509830169) (lf 8265006115321614434320) (lf 6509830169) (lf 6509830169)) (node (lf 14027382981) (lf 9150566940944269787182) (lf 14027382981) (lf 14027382981)) (node (lf 1958119) (lf 14966980688) (lf 1958119) (lf 1958119)) (node (lf 3293523) (lf 8117396144929766834212) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208351879) (lf 116561319460888) (lf 13556940874) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 1135012667535654936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 8265123242996786741326) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 90169080578056) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389073414974177288) (lf 107214598438966) (lf 8117450201319434911804) (lf 10035389073414974177288)) (node (lf 4362543159) (lf 963883575726948380) (lf 4362543159) (lf 4362543159)) (node (lf 8120967253) (lf 1004418174752014344) (lf 8120967253) (lf 8120967253)) (node (lf 2056439) (lf 7453313345080875483148) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 756683904919994384) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 9298122875837170237480) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 860285396368900132) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 7748479269057321205780) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 8043744265628499492880) (lf 1351717) (lf 1351717)) (node (lf 129206509461643) (lf 9150512902146787754038) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925227) (lf 1004406083345154104) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 7748542328248197529636) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9731907717) (lf 107214597963804) (lf 7231970451485188653106) (lf 9731907717)) (node (lf 133602945163411) (lf 117655261069336) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929188018558074372242) (lf 1008922872280514644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599003) (lf 7231952413996934955016) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 963875879145439267) (lf 8117477227315245695044) (lf 5570207763)) (node (lf 35737953443865) (lf 123152819290140) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439131) (lf 882782499154460684) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034785) (lf 8707745985290935238668) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736230924) (lf 954842291477118992) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 869299194305118368) (lf 9150404811357684154414) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 945846088077295652) (lf 1892581) (lf 1892581)) (node (lf 3506491) (lf 945837293393559572) (lf 3506491) (lf 3506491))) (node (node (lf 6715398561535624495238) (lf 116553869918232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315480589) (lf 9298023806540972556346) (lf 7315480589) (lf 7315480589)) (node (lf 16980484331) (lf 1004411581708681284) (lf 16980484331) (lf 16980484331)) (node (lf 3375481) (lf 115459861659686) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 7231970444888118886438) (lf 1106053)) (node (lf 1384489) (lf 138546786828312) (lf 1384489) (lf 1384489)) (node (lf 6241787917) (lf 9298113878533520130106) (lf 6241787917) (lf 6241787917)) (node (lf 7584210991) (lf 1004418178778546244) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 113262784528412) (lf 8117450195821876772914) (lf 1812045835)) (node (lf 1089973376418857106) (lf 1135030259721961496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704933445) (lf 9298276022413756923988) (lf 5704933445) (lf 5704933445)) (node (lf 16846250171) (lf 7231970428395444469768) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 936856482417868868) (lf 12013707411)) (node (lf 136902151184567) (lf 7084333443002902364200) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 1004413776973873164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050873) (lf 7748542315054057996300) (lf 17249050873) (lf 17249050873))) (node (node (lf 221199) (lf 6862945479326081286160) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 8264979110216524578862) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 105014367256612) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 7674593222366639472676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 107212047613968) (lf 11946328114) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 927837185984806936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300559) (lf 9298113881832055013440) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 1004418179181199434) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 819750800632234030) (lf 8117414170323392626744) (lf 15944059559941)) (node (lf 7852204069) (lf 837765192095219740) (lf 7852204069) (lf 7852204069)) (node (lf 64327135043605) (lf 9298276029010826690656) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067049149) (lf 90169349013516) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 116558232961156) (lf 1008922877850550356) (lf 990906275016179792) (lf 116558232961156)) (node (lf 94905178124558541550600218) (lf 837761897184313384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321749) (lf 828743701672427540) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 738671710534139924) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 7084369458605781860368) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 8043735274921919152174) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6778560549) (lf 12819300408) (lf 6778560549) (lf 6778560549)) (node (lf 3342667) (lf 7305712384087305895972) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 1116999919636250640) (lf 12617416764) (lf 11074183301)) (node (lf 15906349221) (lf 954865381221548056) (lf 15906349221) (lf 15906349221)) (node (lf 7584096337) (lf 7896161339924160348238) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 129757338304620) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 1135002774548742190) (lf 8707800052675719594040) (lf 13892722831)) (node (lf 101717107859607) (lf 1116994970222805020) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 828737104602660872) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007727) (lf 111060070252556) (lf 1007727) (lf 1007727))) (node (node (lf 1677893641) (lf 1117012567442522202) (lf 1677893641) (lf 1677893641)) (node (lf 8389107771) (lf 9298086847040151207976) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266232520916) (lf 990873288258060308) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3490077) (lf 7305712375291212873748) (lf 3490077) (lf 3490077))) (node (node (lf 15100813457) (lf 7896134284241535614992) (lf 15100813457) (lf 15100813457)) (node (lf 1630345) (lf 1135002771931398190) (lf 1630345) (lf 1630345)) (node (lf 16040911015) (lf 950367) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 8117414159328276348964) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 123158389325848) (lf 129756465823826) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 113257214492696) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092925651) (lf 9150593980134220103758) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131065) (lf 91268592222216) (lf 8121131065) (lf 8121131065))) (node (node (lf 114908697059469) (lf 927848738104918074) (lf 8117477222917199183932) (lf 114908697059469)) (node (lf 35737953558553) (lf 963886874261880860) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054145634328) (lf 860268902083624972) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023647) (lf 828739305035202572) (lf 2023647) (lf 2023647))) (node (node (lf 981886983751221386) (lf 927820693310210064) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564859) (lf 1008898683024703528) (lf 1564859) (lf 1564859)) (node (lf 141302345474257) (lf 882810541331480612) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326251) (lf 8117450179329202356244) (lf 3326251) (lf 3326251))) (node (node (lf 1368103) (lf 8265123208911926280208) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 8265105215404137693238) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 122607895478328) (lf 15906726091) (lf 15906726091)) (node (lf 3285391) (lf 936838890231824420) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 7674737338654227218470) (lf 1597573)) (node (lf 31338833158153) (lf 864783491727163416) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315431437) (lf 9298276008120105762874) (lf 7315431437) (lf 7315431437)) (node (lf 16040911055) (lf 1062972120760156228) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 123156241842204) (lf 8707773027779420438578) (lf 10403029131)) (node (lf 3825623061) (lf 783718697226534940) (lf 3825623061) (lf 3825623061)) (node (lf 64327135158341) (lf 1008923971792142422) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926889558125) (lf 8707773004689676255240) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013756563) (lf 1135014321366990912) (lf 8707854102468317904964) (lf 12013756563)) (node (lf 1116998273120780456) (lf 9150368779262130241576) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956382669815962) (lf 1062926485121916940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018049) (lf 8707800028486463782924) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 8043537100045640073232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 7822284274044454305838) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 860288695038050342) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 103365099356196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 878304191582781456) (lf 111063023042616) (lf 2483134469)) (node (lf 15772016811) (lf 1008901980485435416) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092566125297862) (lf 9150548936441364922432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 122609103437898) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940485) (lf 878307492130979886) (lf 7674728341350577111096) (lf 9731940485)) (node (lf 7852236821) (lf 963865983540641820) (lf 7852236821) (lf 7852236821)) (node (lf 121510330671253) (lf 630578720997998600) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104127525053) (lf 7231862344203410636812) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14228299908) (lf 1135023667417153620) (lf 14228299908) (lf 14228299908)) (node (lf 138001394393259) (lf 7822284270745919422504) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321693) (lf 882786897200971796) (lf 6510321693) (lf 6510321693)) (node (lf 3440913) (lf 101165002326036) (lf 3440913) (lf 3440913))) (node (node (lf 1318945) (lf 7084387473004291375120) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 9298113871936450363438) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 14966816828) (lf 15906676933) (lf 15906676933)) (node (lf 3408207) (lf 8117369123332002562084) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 107214597963800) (lf 129755526299716) (lf 1105927)) (node (lf 129754989936804) (lf 927847081589604376) (lf 129754989936804) (lf 129754989936804)) (node (lf 15101206735) (lf 9150539936938691559502) (lf 15101206735) (lf 15101206735)) (node (lf 16712130803) (lf 8707493781512778776584) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 878307492667850806) (lf 8707854095871248138296) (lf 13892706439)) (node (lf 135801968320663) (lf 963875879145439260) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1004410478170505224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909407) (lf 129751768203276) (lf 909407) (lf 909407))) (node (node (lf 84626873552489231146975240) (lf 1117015863829921888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 954855487496159272) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 122605479559188) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 801722105317441556) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 9150512881256066826256) (lf 319523) (lf 319523)) (node (lf 114362498449544) (lf 7822284278442500816950) (lf 114362498449544) (lf 114362498449544)) (node (lf 16711999657) (lf 1004410480989077554) (lf 16711999657) (lf 16711999657)) (node (lf 3539291) (lf 7674728330355460833316) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9739988966106397196292) (lf 136350381572120) (lf 15838642284) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 981901273039798296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133604958691475) (lf 9298276019115222040654) (lf 133604958691475) (lf 133604958691475)) (node (lf 140754200477880) (lf 107761266884616) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 720655664502898824) (lf 1008908582051905594) (lf 8707800054874742849596) (lf 720655664502898824)) (node (lf 66524279136281) (lf 1117009263874179100) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 1004392886252634124) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 7674692288364302270476) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569877) (lf 1008885487810838544) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 1134999473396514856) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1013431976714698912) (lf 1004411579561197604) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 7748542319452104507412) (lf 3424565) (lf 3424565))) (node (node (lf 56628540153895) (lf 1116971880479064080) (lf 56628540153895) (lf 56628540153895)) (node (lf 7315529803) (lf 1135007169977909302) (lf 7315529803) (lf 7315529803)) (node (lf 16846250187) (lf 1004413780195098684) (lf 16846250187) (lf 16846250187)) (node (lf 3457393) (lf 1062939679798427684) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 7674647268860702900266) (lf 1597575)) (node (lf 12416524455) (lf 981877083783626776) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 927847083871420480) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 1004413780866187334) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624270987) (lf 136352529055772) (lf 945853786067976242) (lf 13624270987)) (node (lf 7852236851) (lf 954855485616750620) (lf 7852236851) (lf 7852236851)) (node (lf 7852499029) (lf 1135024762163953750) (lf 7852499029) (lf 7852499029)) (node (lf 68726792364093) (lf 81373255860236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 1008919579315667022) (lf 8117504252211544850506) (lf 1220629)) (node (lf 136352328261800) (lf 8264961092519480180776) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725987057755) (lf 860277698713649172) (lf 68725987057755) (lf 68725987057755)) (node (lf 3187075) (lf 90169885884436) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 9297915697060171284496) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 864786793483468846) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1004418176765280294) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 114360215797796) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 954852740864573456) (lf 12348981304) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 864791188308672536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 9150566950839874437184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1126035163082014898) (lf 1062972121565462608) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3154255887) (lf 963877534318641198) (lf 882806689819557944) (lf 3154255887)) (node (lf 30239992635415) (lf 1135002771930857500) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112082825364) (lf 860277697908342792) (lf 117112082825364) (lf 117112082825364)) (node (lf 9445872513899808129212) (lf 8117306059743079727116) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5838921751) (lf 117658683834454) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 864783494948585512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 1004411578487455764) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326229) (lf 114359142055956) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 7822284257551779889168) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 9298122879135705120814) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927751) (lf 13556768842) (lf 7449927751) (lf 7449927751)) (node (lf 3162451) (lf 7231952429390097743908) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597689991) (lf 113262784528408) (lf 114362765934666) (lf 9597689991)) (node (lf 1433647) (lf 1008911876090232856) (lf 1433647) (lf 1433647)) (node (lf 123159329751184) (lf 963883577471844430) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880279) (lf 6789068426640514777096) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361882121) (lf 1008906383028650038) (lf 7453367414664683094076) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 1116998268757737500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967255) (lf 1004413776705437704) (lf 8120967255) (lf 8120967255)) (node (lf 2105583) (lf 6936804511016068513804) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 138551552344176) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 8265105207707556298792) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 11006369828) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 7231970434992514236436) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 954842293356625936) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 9150449851752004452406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876137) (lf 105015306780722) (lf 1876137) (lf 1876137)) (node (lf 3440993) (lf 7453376408669798318116) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9731907719) (lf 107213658325020) (lf 8117396152626348228658) (lf 9731907719)) (node (lf 92487031319406406267060242) (lf 1135023662652096536) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 133605361344659) (lf 9150548947436481200212) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255135803) (lf 9127755784) (lf 8255135803) (lf 8255135803))) (node (node (lf 936836693155233928) (lf 1135014320964337722) (lf 7453376426261984362564) (lf 936836693155233928)) (node (lf 3825541145) (lf 117655261069340) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357895706) (lf 860288693293219852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067553) (lf 7453367388276404027404) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 756683904920027152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 7896026214343152943150) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942183) (lf 936838888822538276) (lf 942183) (lf 942183)) (node (lf 3522871) (lf 936830094138802196) (lf 3522871) (lf 3522871))) (node (node (lf 100616656707719) (lf 102258473926680) (lf 100616656707719) (lf 100616656707719)) (node (lf 5033730061) (lf 8265006138411358617658) (lf 5033730061) (lf 5033730061)) (node (lf 1941613) (lf 105015977869372) (lf 1941613) (lf 1941613)) (node (lf 3178869) (lf 103365233573926) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 111062620389426) (lf 1335443)) (node (lf 11342749833) (lf 1134999473395925016) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929465358) (lf 8043735284817523802176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657395039200723024) (lf 122608835002438) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 7453250302387237781643) (lf 1008898686447255592) (lf 7305757431078695960632) (lf 7453250302387237781643)) (node (lf 4094107685) (lf 92366493253660) (lf 4094107685) (lf 4094107685)) (node (lf 7852433429) (lf 9298167939321234718810) (lf 7852433429) (lf 7852433429)) (node (lf 114852675792889672121417788) (lf 7453151215494289850380) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5704458261) (lf 1135020368882270286) (lf 8707854105766852788298) (lf 5704458261)) (node (lf 67623924949035) (lf 7600896320263237877800) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 14966489108) (lf 51133398294557) (lf 51133398294557)) (node (lf 3285391) (lf 7305649324896429572116) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 8264925050528321617936) (lf 1564827) (lf 1564827)) (node (lf 14295801989) (lf 8265069182209072152622) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 11409285162) (lf 7315693637) (lf 7315693637)) (node (lf 3260743) (lf 11006804004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 1008895936393117712) (lf 114361826410556) (lf 13221568645)) (node (lf 12684976269) (lf 100063074762776) (lf 12684976269) (lf 12684976269)) (node (lf 5436465169) (lf 9298167925027583557696) (lf 5436465169) (lf 5436465169)) (node (lf 8121131093) (lf 115461539659858) (lf 8121131093) (lf 8121131093))) (node (node (lf 5301985295) (lf 1008913530592428078) (lf 8117477220718175928376) (lf 5301985295)) (node (lf 93696104730988573316399126) (lf 864793387331960860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839151175) (lf 12818907144) (lf 5839151175) (lf 5839151175)) (node (lf 1056887) (lf 97865930522636) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 1135024766928781398) (lf 14429642887) (lf 14429642887)) (node (lf 4362575931) (lf 8043708250025619996712) (lf 4362575931) (lf 4362575931)) (node (lf 139103053766869) (lf 1004417076045676564) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375389) (lf 9933062164) (lf 3375389) (lf 3375389))) (node (node (lf 4362346513) (lf 864770300809052176) (lf 4362346513) (lf 4362346513)) (node (lf 1630405) (lf 1008901981559586862) (lf 1630405) (lf 1630405)) (node (lf 2023655) (lf 14764728412) (lf 2023655) (lf 2023655)) (node (lf 3342675) (lf 828752499174735908) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 117658683621400) (lf 115462680232016) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 954876376337989656) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102157552558725185994768402) (lf 981897975981359182) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 6567779555349635563528) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512728588) (lf 1116999922186387510) (lf 8707746011679214305340) (lf 10035389081661512728588)) (node (lf 3825655849) (lf 981897974504865820) (lf 3825655849) (lf 3825655849)) (node (lf 6510256153) (lf 990866691188293640) (lf 6510256153) (lf 6510256153)) (node (lf 2056431) (lf 7674674273965792755724) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 783705503086870544) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 8265123222106065813544) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 1004400584444756004) (lf 1827023) (lf 1827023)) (node (lf 3309863) (lf 846758101591228436) (lf 3309863) (lf 3309863))) (node (node (lf 10773348921001831055364) (lf 8265105194513416765456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314768011) (lf 7896161326730020814902) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742763) (lf 882806688410271800) (lf 7315742763) (lf 7315742763)) (node (lf 3539297) (lf 8117477209723059650596) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11342520453) (lf 102265520603164) (lf 7453331380370105925682) (lf 11342520453)) (node (lf 133603213598867) (lf 1117010363385823256) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206032956583854226) (lf 9150593983432754987092) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980598971) (lf 7453313342881852227592) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 963875884313002048) (lf 8707773037675025088580) (lf 5570256915)) (node (lf 66524816023593) (lf 1117015860944044060) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139083) (lf 1004410478438940684) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034753) (lf 882782500563746828) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 963849490866077712) (lf 270363) (lf 270363)) (node (lf 1153027620231151800) (lf 9297978763947629002798) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1004418176631062564) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 990873289667346452) (lf 3522875) (lf 3522875))) (node (node (lf 8486322024707362447522) (lf 117653515763736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241787973) (lf 8265069188806141919290) (lf 6241787973) (lf 6241787973)) (node (lf 16980484325) (lf 909834883244310596) (lf 16980484325) (lf 16980484325)) (node (lf 3408249) (lf 120957419880486) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p33930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f60eb81fc899f157426744cd8aba1332265c55d09950b461b482d085ab0da416a428983b60a22141c1db05050a1e0ed8286846f076411b43bb87260eea1f2c39507c90f9e1ca83e688ff0e5c23f44c78aba131a264c55d09910dfe1b2837e87030d941c0437d86ca0df22b8c5590ae1143e2ad850e8a17156c28545098ab61422286c55b0a1915be2ac856e8adb15642b645738ab215ca91dc393247507960ea81e4a2db15748b6518183b646028b7c36922dd0b1e0eb82c6a4ab00ec9088124a4a703dc02e82008e77200c39d5251830e05ca927c5c3040549367cf86911f35492e084812ca49309a406680c501051d363a6818ea48f170c1005245806a0e6a3b0c8030ec11dce4018772a4871e5c3fd524180ba48e4100523f8b5e0e8291ec163025d099e3778267035948ee03285cb077548e606680c900450e6e1c4839aa46f15042b852359e76410c0b58ecca27f058489f52338912127c24d8f6488fb0e5c23e5231836a0d04917c15702ed48b62499108a457058c06081aca45306dc3ef81770e931e3c3a452278cfe0cd2912c4e109ba134c53d480190062002911d223244a283c1748a0aa44b0c041778b12a4470c0c17682ff146d48862e185da9e1b0fd42078f0c9eff3dfc88884912251485e36a86dd0d6111f631a847c97af2f5c90b521f872e0e4425b521d8aba196c1d984cca0d3414479f849120d111f6089847c9147228c438806d108d486e1ca85f30b310cde1b383368ecf1e043b34bd797ae0bf41738b1a97af2ce41758bd6a433012c1d05217948228741728a5aa42b042423f5213801e005c04152118026020a907c5c90b8e1bba906c22b066930165778c0506823092905c67f066d48261cb847c8e4f1f44393520783ae170c0ff479b8c3e1da63cd8768a40b02dc12e433986ce0ce2901c3670cfe0ce2789c6f30c7a1a72137c36b04dd1846135860d8c2218342cc4f09897e13a2114c1d1011208a21c2c71107093bee78492031df60fd478952039e12480c1f98efca4070fe4784cf0b1e12102c77b52019cd6035c76051ff9e5e051c73551fd808e0492887c3fb07ee443a3cbc7d10f2d07962d9804b03c947ee3cc87378f021cda8a6c5cb229947e60908176a3ef16a42e191ae8867156422980c7086547d61b2871103920e028f9c70b0d6d47c6226870123df181c8f6c7d923d71fc43f7861ea3d31c448f3c1c9070547963038363016e096a8f1c80d101e1faa8f0c0c501e9477e3858382a3bb1be41b951db8aa21c042268564a3b307141c151d7a35e1c1c37751d5838e46aa2bac7110ae9474e335866d0ddd1db6045822681f3201c3b640f381f2065407951d1828e3cca8e7c1d5008e07922bac559039215d28e6d1cd0b4a168488951cd9fa616747ea51cb9f22082c7fc51c98226120215dc3610575471e3928792a38b0e4c02f80d10775470e160914ca383008c8a8827d05a946fe04983e2a37b20643b451bb828e46e678b820b1e5146de2a8856502ea46d63ea91b3901e1d028d8c79b0f5946be33d86790b3146b60e291ab818a03da8d4cf971ff6082c73851a78bd61852100c1d70401469604983e4a29b075c8a651a3a0c60fd482b4f0f86ca1c3c18383849df33c3c8828ef921f13c3e8d183f707ea3c3a8d1d119081e3c128d0c5ef07ca0f8400d86810b31467e1b28384a33b061c06f519b8726071407b805f018e0eea8ccc1c501f1465e0ac84f69df30ff41fa8ef8a32b181c30f51938c0e07a412e515f8abe03448af519181260f9a8c7c68108d6142a8c6c0c501e5461e2a881c3230e15948c5c78b0fb71f743ed5189838a03da8c3c1c306ed461633b815b0649460e0f2804b008e12ea8c0c63502260a128bfc0c522fb0714077517b8b7601541d45179841645de0ef80710eb21c964048724a2eb041c8b85173838e1c4422a9168a2e30104092516f8cbe050416a516d8cbe0504265516b832a064c13786e505ad04be33e850a825304bc0058128a2d315642ba5165872a4592163c5c3042e0b1c0308202a2cf458409251658be602741f251638d0e0cd28b0c105020606b28afc613086509b61b5826c8d77157c30984368d731ae436986ba8fd3157c21947a18fa21e823cdc8190fd11c5e38b879a8f7707540f247ab8fe21eaa3b1c8070ec51e761fc904c8e3f1c7c3dd471b8e361e728aec3bf20a5456e76182471d9d09a61b58268a2b306f42a8844900da15948abc0e322ab1f64398c7f10e61454e09d813f0045454609e81390045453e2ad80c70186008c236850b0a1217bc1f2438386ca0e0a8a6c0650405452e3bc881910150dd61ae8374a293041c142407580ea01ec0115147a28e452417d82e3146d45268a38bd705c2296a8a3c2f505ba0bcc520514589be13742688a7ea287450c85983f7217d450e1fd840d215945068a090c1081e42b28a0c3fd07ee42d289ec40f21ad077e0e681de9f6b075c2c4827b04093e867d0913d1f693b5676a8ead05363bd289ed13d1f920a34841513f8db61b4c11883389f433e84151828b053e3eca89cd13905460a7c7cf513d85220a9c7d1513b9f1e0a6c80d4fb59f6a3e8689d8297055a3e8289dcfbf052641ea89ccf8d055a40da7dacfb520e20a6c855513780ba01840d651358db21b4c0b2850aa26701141d05131808204b2897c487092a3de2896c1c306e5) (ReplayFast.packedGroup 6 0x70c93f533d810247528d1d1a320954cee0e3870922d14c9e1189326a67304740ba53378f921f5299ac06d01c14cce1ba933182f24cbe3a3878aa65b02e406f52d9a5b20e6a995c19522d14bb6976822b070606440ca92eaa6531b7c95b532784f2008a974c15725d14c963809323a3da1592974c34925d1477e0e291dea6430b2c142531f8e621d4298ec7c90f5d4c6e36a82d68d6f1b5436e86b6a6331c2433f86b6a62f3b3476283f31d8d4c561fb904ea627195c377531187a64c3e304841ea61b1a0c19b930b8c5e1bba984c60904b54c1e8ed87d9260b1fbc30d53038dae09ba980d301081a0fec8245301a09a0fdc82c52ff8d0e0ce297ec5fb25ed4bee30387d30fb246f43f791e50c3a08942fb8252a5f319f429e86b6a5ef02dc303924ea5eb0d3c37c8374a5e702dc06f52f18a624bbe37b8564a5db08ac36986d70672067495b52eba56e1b7c19c52e98cea0c9a973d181066d4b9637c92e386ea4b8634f92df8ff21e12930c70124c2476a96ec2d7228d4ad638192b4a5b7061c95f52d98eba1e6296bd1bd0e554b5629e8570a5a719dc1e984f6a5a308bc2fa52cf8e1249ca03dc07b015e03ca966d15105ad4b2e05f8420a5931a24287415382a605da963c24b01e54b1605780ad00454b0e287850d08ca153293ec60524f94b0602080b0a57f0dd494280dea57b030c07b52bb8c0e4ad295cc0c5256f08ac13652b5a5164ace3fa861ca52b17ec37a853902b219cc1e9869f252a13da958d1b30e994abe34f88158e922052956c08101e54aae06380f6a553056c33b8326a54f056c27b52a5844a0942951c3af0b314a8602d8200a53f49842b2519da33a05e294ec4390ae94a6e302841ea533056429292978ce613da94ac78110254a4e0b286890a194a461d68430a51f0eb421a86218dca133230dc6210d82186a946c1b70ac94a2e0da92898e060dd2943c69f0d8e1872942c7330f154a0e062826ca5031c141ba403d807a1eea93fc70506ea462e8c58564a4fb02e420f527ba09a100c766527988023b1293bc179236a15923fac78d0fe949d60e385708e7346cc39c527388aa49c60e391688e7b1cf43c5526f8c0a187a936c7ad0e5548ce309826ca0d348cc834526b81c21cd430f526982f2038c3988744a4cf1c7c3ca52658ce613d2931c3f71f9d498634f925f8ff21f521c2c36507091d563b38754a4bb011c8db4059a06a40ac2078ec080af015c02c81ac8e431c843a9525b8b52176a8abc44d22ae476a92cc18f0fc9493e06f861d0e6b1cd43fa52418022020a91bc5a9244148ae1d684cca41b19cc3ee5205817203828fbcf910b463e7a8eec0c904d1470601e91b78b5a1eea8d0c77f0fbd465e0898635050d461e00380130259460e3fc86a0a2f31a742ce869ea29f03048a7426786d6099a8b5c369238144b60eb924e8c230dac308510f836e46da5ebc02922f1208e0ea91829043075c920481f86ba461a40ec559246d20662ad922a901f0ff4887480d86c64812404c36b2419201e9118bd69007075c8fb47f186ba47723b6c5e10ed91f762a991968fa3065c8b547cd872a46821ebc7070d690dde1ae837684b70d8c12d422783a2089a1c6c38d07ad15962a8856487530e2c1d442bd86c20af20f8c1cf03e109761b1825c857f0d8415f425f86c6097a13bc1d304ed1e3e1ae912c86e70d741b9437186ba0dc21b7c35d06dd11861c78460874f0e2c1d343ab87160eaa22ec38f08b9117e1c7845e89e7154c27944f78aa613da20fc557083d13c62a984f08e9f1e3c3a7478d8f1e1e323bfc78f0efd1dde3c787768e6b1e3c39a418f8fba063a3a3c7dd0e8d1ece3ee87b28f031f743e647338fba1cca39ec7dd0e7900163c080048ebb1e043ae47298f021ca2390c7d10e411ef63e887bc8fdf1fc43f747b18fe21ec23b7c8030edd1fe6407880c8f93203c3e447a9901e1ea23f0c8190fc11c8e40c87228f8f20643e347ad90321eb23bcc8190ef11dc640c87708fcf1f9c3fc47c58fce1f123e1c8090f8515ee403857a8e2b201c38a47b7900e1eda368c81f0da1206e41186d0902f206c36847e590421b423f1c81d0da11f8640b86d08af71f842bd47558fca15ea3a9c7e30af5063e3a9818e8ea31d440c7474f8eaa063a3a5c74f031d1c8e3a5818e800b1c8c00247218e42001238ec71d00091c6638c80048e2b1c540024741836e15442b287d5101e1d040ab8177101a19d434e87d310321de414e8324a4af012425783a086470d7c191432586be0c92193c35f064d13d62a984f4883b155c20e44218aae1082231c38f08c544be24e912ea47f0e4491f523d8ab648f2913c367244d04be2ad812e870b07241c25133872244ca90cc3912431486e0ec921aa4170d9c9055215872e48528e1c5cb2385476e0e091daa3c307148f051bf872a46fa8e4c635239146461ca9190a30b0d7c8c251a5872a46928bdc38b22f5463e2ad918ea2c70d9c8b1426b86d609aa138c36b04e110de2af84368a0f156c28343a187220e821f4c39507d10f8e1ca83e287c30e541f0514983b64522218c55f086110be2af842e886b157c21a42d386d20b4a16bc36905ad0b661b482d888f30e5c23c433b86ce0cea19ac36706690cce1b383328407075c10141ff83ae07fa102c1d704090a060ed8280850b076c1424481872e120223dc39708f5)) (q (ReplayFast.packedGroup 6 0xd245224d7b8df219cc9714d75a6024c5a6b8ce971e6a0fdc7994d6da81a502a0f8c05503e1359e2e18d249abb1abc25a4d559aaa0a6c14e8e509aab39541588e5e9a9b19f42834d418bce0f92694c5f307cd021e1c780ff010e1c52692c2c10405348633f86b29a2f0b041424cfb8cbe447a67bc037276907be658846319ee33ea0f6c1cf03da07bc3904d13836a4cca67dcd210562375a67bc29b05323532658c46319623584676c36906ca4fac1864ce78846024c27c83e2996335741488d8688c732c467d8ce719da4fd46bd8d6706ce0da41b5828126de0a0c07d80191a2e188c2c782371aaa33dc1258d810bbe118c1c48d1b039e1d4c2dd84011ada0f0c6ba446389221ef423184ed07ea46446b84cf79b0e345c1578d6299cf50bc6c58ce71a9a344c1228df7054208746f24ce7a85e33dc1548ce7048a0a8c6944cf79b1650bc67b821d1a4933de6c58cf7048a350267bc21d19ed3506157821d1bb533ee6588d410b4616746b38cfb0492382a6a0ccb11c22167c6c38d1304923912658ccb10b4e16947084cb199623504689942f196235041588ce69a830d9c1b48d33850234b600580190161338e1cd926708c132c6a178cb105b6338ca0c8d4c99c70a94658cd2d285e50cc6588ce70562344a658ccb11a660ac406a93f51a3638fc6718491286934ce65880eb1a660ac46f24d33a7ea069436d81970dd2088426584b722d212745a48b4d09b2284a658d3f5034a1ba46a08d251a9a123ca1b8cb10442132c25b8b49078e34caa1bd3f51a82353424780d51a3650d60288070a867081c1b4836528630c346d34d2da85e34b41588e10a85f0d9c1b4936ea85b0ba41808a20a49f17ec9275419854e0ac46924d1b9a3650641b4836b0b860814a14c013000e0492a0cd42128520a94a0c542b829a506aa0cc28d28323482a14c36906d6481c10a8d17051e50646ae5427a38e0e6aa12c24b0d694b6601b92d903bd01c6015839b238e01c2a11c255049a17a411b542186d20dac90382171b4d1d2e3b9874aa83f161c30053e3a7c61da4406541d8bce4692a0dc05300e550661b3836906d60a0c140858900260812a0bc091046d50562f9809d046d504e00383a09a67350425f8d32a8230ea42bb8460a81f1c7c3cf540d89b6138c4ef540b93c625cc26c89eaa81312fc53f54078aae02fc0c7540592c20ba44b2475980e61c943ac81dea807051c03954018bce46429ffc01101614ff60a68072a7f716ac92b53f989f246429fbc36706d617a491f8009046d2dce5b982ef14494fd61b38369022618d414453f38bce18029f8c5ab22654fbe62082ef17a94fb600c812a9b1f0da41b283109a37363c68d836906ca4fae2ec83109aa316bc6a853e98c5604042304d8f9b1e346c9f3c36906ca4f962ec91469b371b6c374866e9b170d9c1b482830502160400587ba9aa300fc1d04d1ba7ca362c9f38d511b360a7492e8d1aa7cf4f946c5836906ca0a341868d8ea7cb0d9c1b4828305024dbc2c0800b1a361eec6cd82b11aa14f8e303861ca7c30d7c33a87e0a7bf1dc43c152bf8e0606fc95f53dd83b2075c13553db88ea133a985c63326154f6633a869ea69f008c91c934ea7af02ac0d98178a7ab1b5426653d3a2d206543f4530f817e4c3a9e8c1650d12142a9e7c7070cdd4f36386866ea7970304061802282ab4a141bb40a5814a05540bc53c982ae19d419253c786ae480a9aec1c926b94f1637b85170ac94f0e28a83d30876445a9e0c1c108864cb29dfc1c5277b0c2c9d853bb8a6205e29dcc7730ef54ede29c92aea76b169c1cd53b3a4be1a829d8c70f233d4abe1a492aea75f138c26c8c98a75b454c2664c9d85de04cc32582bc9817302c6538aff069232729d5c4db09c231ca88fc141099d43f677d880f21fa103c88f410d822204340d653a989ae27fa9d3c52d0a5e145457d53a588ca131a9d1c52d0a5e149c5784c9d98ce328c6538c9d252a2bfa9d0c1bb069a1be49cfc2f306e54c867da9320a7334e64651539d8c26034421a5243a48619129b1c13726c54e6e9b78fa0a503070c94052a78cee4a9a9ccc43b18d54e5e9cb89eb088e27ba9cbc4490896328a9cac1bf23ca1c0c8de878306ed4e4e0d986f501564bf28cec1b30e661d1c8ce5391815606cc22492f1271f455406f538d84560ce289ac6d322694c7e98f80dea71711942655375a6ea057c14053658c264d929c4c26903460b629bad18126ea0a0a9c3c7110ae14e163f78616a70706140a75381823606c40bb537f836e111c978537d8ce61a7a9a8d35102ed4dee296853915fd4de62fd929ea6ef0d4c8f453758c66142a9b9c13905a1461613a9184a6e309d4192536f820e0a029b6c14109994a7e37b929ea6d709bc0fa81fb06254da691c826ea6cf0e5c1ca8508a6cb034413753638c9a0aea9b0c7d30ac94d7e3a787b4a6bb1c442b9535ba4da03829acc6d30dae14349abc19d0fd14d56182919f26971b5436b934aa6a720540bc53518e8e1df2957c1570cea4abc0bc47418a621d029a7c22d04d94d360ce850ca5cf07cc13582690dca4b9a9a5c1f304de4b9e0d182d6a26b05949739134a69311948b652ed86a64bb2919c22b02a7034491941198232054a9a3c07700454d16022923ea61b0d9c98640578076015c011534380ae020a9a0c19d01ed4cfe8d98178a4ff) (q (ReplayFast.packedGroup 6 0xdcaa9bc3970726131aa9ac14105b245b4a99c1db072e18d42cc5531832618829aac30526aa1f460f987d0aa5f19dc0ad84f4aa5b07640eb94acaa5709cc31b552986520a02a93c467098d5496233916c8f1f070c1a5878eaa4718fc31e8b52aa430f4c9af54fb899a53ec263551fa5a64c74988551d823e2a5a795c1e91e55546e34e9519902a05daa8bc63d0c862eb2950c7730575494e9509252aa2b465c25b51b5823646d2a89c0190026034aa88c1b9023602ac8da550f82820b628dac3512369543622a935caa17046c08f8aeca45348a42b25509837a06e44c8550789c631f2a66c6fd16d942368468fe71e420a747d54d5589b22d6a3afcd55299907c63af81f0aa0b046ca36550389c62d9aa80c1910a1553fe18082e717d953f62a084baa9f704ec23f518b83360b62392c13329051c6639287188f1f14bc3c74f6d8e0a1e3e8c5878e8fff1fe43ff4f1f9eda3c7aa7cc53d0a1953de26c8c7486630cc40d654f588a649c2a79c10f0359460e8c18784a28345047728ed907ea3b721d5c5bb075553c60b2815d08fd53be2278574a9db050416b5155a2aa036a0f8c5bb03e153ae0c99168a993043ca6447f1836a0d3c3f854e98f921e12877c15926a64df272dc11b029d35560ee8d551cb60a6473d417f88aa43ba0bdc17b02fe05f2a73c6c50cd153962889386a36b14c497891b502f9538e31e811b1ebd538637b8740a9bf48ec8e282689947328c54484d919295376a6e82fb05c62582a6ec9ad05c225caa6dd4db05f60b8c51f54db97da0b8454454d9968610ec5b354d7860629627ecc06104053c7e7ec8f1f053a3e9a7e9d19705b13ae67e98eb907ee3f82a6aca1b169e137c5b354cba9962a2464184df1945534e61d843b182d534652d8c3d09be3092a57c16506753faea578fe11fa60fcc7f554cf80ca0802a66cd551cc9327637f81bb193927364e6843b13d1532ea658a8309ba29caa65c4e309c231f2a21c63d288553261958286a98f138c5df54c587a63c2aa61d36d0625530640e81288ebf1d7c3d0917aa97f0ff420f53df80a601c264ecc9d27be0dcaa5ec7910e2e0ea29c2c45523a94776212916523b920169c28804a977068c07754b9838a467aa5bc61308ad52d622880f6a967043424054b1884a4592a57d4af1fa20fe47e654af87ea102c7ef54ad818a09a2a55d3850fb152a6a5482f505e62a22a54cc4105f62962a53cb3716da0c0450d54a584c61852776ceed07ea3ba2a51d4a31f9a0ff475754a3881e0fd47594ef387ee3bcaa50c4510c29527e0c8819d01dd3c56889912107ee3c528eec61523ba0f92a4ec42523494dae2c0857d058234940098288a29f06748a7534fa7ba4d3a066c0cd26d545ae2ca916aa917195ca4554458b3a51129f1c60727c54c860309320a77706dc9dd539388964e4a95dc70325751d061a38740a937126ca48547d8b7a51f2893d225224d519e0e09466a8c71464a315499805e077aa03c363280d4c4605f9310a5a7056c9695497837e4bca8c9c363232551ee09e947aa7b7195c9ed53c986924f2297ac1b525e94bc60db92f0903b1c2440e476d83a21db23c7c7050f1d52560c8819d01e9524e24e839aa923168c1cd548f89f20f9aa46c047024d522e2cb859522a6008c1da84cca91345840965487819610c29b6c65f26d952162de85bf0ddd520e32582baa90308ac6c353b38e0217ec9d9937ea8ff0a941548e64a8fb178c2d4859880bf017c0d6547b83ee0b5a846d08d053242561589094a11b3ddc14d8f489edb423414d82991ed942367a382b1211951e610f91c0a8ef346c1058cbea8eb4c2c14348618abe031c0d6485f90be21842cc5473836a06fc0dd895a927724ec26c894ea8e351c420583f521cd51c686e83f921ad51be2a88555192151b6502811f15dd45168a28121023629428a2c9f9023e2b32893d145150a451426a8c909eeb3dd47f282b1224d51ae1ac91dea8d3182c2cc5467816e11349c791da903f1c1440f4421817211143028420a70f07249c354658dae1b7c3584af78c0a47aa56ecadd08822bdaa31c15928bd51860db8176a8bf06dc0bc545d85d20b9c542545b85620a746af5459a89201baa2bc5590aba156c579851515e9338e01b8ce2a8ab12fc9f454538ab2157c59e8b4d08822d3aa28c23904d9513e11593c6a89b0ca4136544b887a2d02a1dc55d0abe50eaa24c7290f45511e2448c76a2af07048ab4ca18a2a3282a22c6910c89510e31f8c8497af01445eb5441820e049290cc5b3243150fe3578548a87b00ec908812a9c2312ac708543b9aa648ec6b7535fa6be107aa1cc55d0abe367491d8e1e9cab15742ad8e54a47f012491f5437820e0a1aa1ac009003204929d5c4e3275550ce2718c58989f313c26d8c468e3b1c7c38e542f8b5e495aa0cc58f090150362ad855f013a17cc1f4540b888e299a9fac5590abe29c452f844114e54cce2ae855b1c154c5e16c8310a613467c8a3530185aa451a971c0bf261147ee8fd81228f271f0c3c952db8e0618140df844523db447c1bb51eb8e0211348f691daa3931c0c1b8511fa3d61e2272ac109090139162d891ce9c2315742ad8e109c7f041c8fe4e11821211ea705c397239137962d8803c9bb7156c2af8dd78bce0f826c5c539089602ac0d986f5069e4b6c9994d878d12059419c4d81869e) (ReplayFast.packedGroup 6 0x512ea6c844728951286b278f3f09423ccab27c4a509464142b26c2ff1509592e22a80f2ac93031407745c78b8e07fab23c341149558eeb1d9622a9ef53dc539964589a229f2a7bc4df29ed1d562f087550ed9587eb0f8c3cac870d045ff4d559aaa287426b8a149aab138c6aa5637ac6e588ab20c4d516ad52ae38094ab0ac9589eb138b36a94b171ca52563f8b5a54fab1ec43d18cd58ee3fa8618ac734a24b1bc7f52c4158d6245849922513de624f849709123de27e1cfc107ee3f0a91ed23d1a811c8602a8720ac6707640ea824e9ccf083c73356318b4a41bab17c5c7040158b61fa8f94a3ef47dc2d285a720a13fa62488fe8ac57414424f8f32ac530104925c4ab2495589e5938341153d58661f58f94ab5b0d04ad6560d966a2a741a08b249473182c8c895b68ae715042b942e985d228e2af0c42b234d53ce0ed94f2ab9b18d4af0459f8b3e4732807c05300a2403aae4c3ef08024122acdd6192b35447e381911f251556b60ab8d12979b0bbc5e655739dca0fc486054d1a9a255ccae6559bab5a566aa2ed45d2c1a0c0451e5565aaca5722a30c1590a325182b12c8d9122e224447889430c96148caa056238e060ddab0fcc2b09b6295aae6d61f14ad5596ae683012ac95886381861cac3f137452846198e06186263bcc7709b229d2b0ec7030c32586e3fa9288a44b4eac9129585ab0a29c2078c193034603c286ed0dd07fe0fb486b50dda1ce0fac86e5619ab5a06ec0da8a00ac2f19d40ab869eac2b08ac1ab824eaa330284126469faa321a7ab09c125096558463d487d4a3434bc48d092e8ac1f4e2c2a4560da8ba2faa7d8c15f1f61582e2239398ab935724438560988d615328c1c34d2306557ab03c1570a224f5a9bdc52d0ac949de2f5842507c11dfe37686eb0bda08dc9bd809503591dde1af864b05c609d440d87770efe0616a418185064943f629f86b09df7070493b480f9df643f44078411081a43fa92fd25f1e2549de055852f24ed460e29c9182ac0b136c618560383b2075412656018bf64f62abbd57725d157fe1a2834715b157f601c80b0aab30d44aac4c0d86a23032afdc193070505f608d817cabf30564ac955f7887e31927bbc2ab1eed57d62a086b4abe706ec0d8897aabe306c4af7c11b2b9557b62f18600abd717fc2cc55e98ff21a62af3c447137d53cea7980228f1f1c143c75155a2aa1592af2cd2d22e1578e1d6936caa73182c1d69538abc3044c23f55df8a7a1ac2a02d40513820bec4b2540585e60bd44b949ada65e56fa1d5c0550755269e4d6940506020bbc4d349ad938225cc17389acabbb0d648f943b98772019aaedc5fb1735576624084b6aa7b1b94a9e9468abaf57545e084d91769575627184db1761574e08484b0aba3003400d80b0ab9f0ec403353ff800e4ffaa90c5572a415736ab282e9109d572e13a9350ab93243417388deab8f0d145fd54f38dda1bac08594f2ab8b08c404f55c38e060dcaae0c53f14a94dee04c95aa994332849bd55bf8dfe0dcaadecad317ee0d2461f537ba6f6329a650d37b194155ae2de861499470f0c2664a4999462924ab58a82ab77138c26d8c5515ea324c94a8c889493138c26d8c8e8e83135c5408a490e8227faadcc5c5077556ce1fb8f689f6356cc2874f259e4a0a747d855b7818e10c2562cac517f20d1456a55a58dfa1bfc61d546dab4a51b27a6c29b1e9956d621e8ae0ab671434236854cab63030c03355af8dbe1b942378636a2ef00a48bb54ff947e0ba452c53efa9fe4fbaac3c0612b0d42ae56290aaab5b070c0db81bd13f156ae2f68236a977064ca5d55a9818604f403355a7802a004400381f722a2019a83dc29520f542ae6218ad506922fe2838d0ab1ea20a748384a43948609d452655a5aa0a048453a55a38c7e18f453b55a18dbe1b5c359516ba8f645aa9d6d5372759567e0ed859904fa4b12564c33f06960d34564555183265542acec33f181a0d44561559b94ae06c4569559983b207541285597849203ca0bec34b2abe4cbc0be54d3a9a6111c21e8c14ab2b06d41a5955f265e05caac9c1b506964cc2562c34b067e2b12581c34b069a2c0aac3c6ed0dbe1bac36b9586ab230cec1ad558f8bd60f92ac6c08f011a06b2ac5c10f06560a02ac4c1092261561e9078204ab0b135c536558389ae217aac0c12114014d060c89340aaff066c16a557d872e0e44258557baa6612daabcc907087623e2ab9c4e32ae5553e0c9954eaaef452c9ec54b5818e0204a5a55598ce614940ac9558aaeb138c5d4557389c23082ab8c4e1184d2aee08d811f157555be2a09386aadb136c5ab556b89ae29f2ab4c52f221d559e16d8222aacb215417788ceaac720b41778824aac3144425c538983b2075c0ed9388aabf06d41a58372aabb075c0ea8222aab716242c78614aa83155c96986772a8155660bb8815902a3c4aaabc1930995555629f918eaaa70b54169813d040155460d180f6aa9f068c07a446788ce132aaa6c1910705546e29b951a900b1bec31e85fb100a19a2aa5c19b025d47e60ab834523f155261d684c6aa8f075c0ed82d2aa8b465c8b65543a7c219d41a4880b0d3955063e48816aa7f16f42ed5351a7920d240ab9350aa7b0eb4a9354698c1e51a2779d0e91de6437a7bdcf7b090e3da2a9dc1c927794cf622a933caa7354cc67d5331a662)))) (q (q (ReplayFast.packedGroup 6 0x5a24384927122d2064c4ee8c530996194c1d685570aa6378a4eec5530aaa27742258c8a935b154c2aa843917d226b4a9e8c8d2d121c24638847b15e649c400580190212277453c80b1023a02ac674553d88722fa42ba85550aa626b46148dc70d9e060c6458af3069e54f4348961caa7b15544d6855317d210e42ba8c29189315542a98af3069e322c36481830bf64b925ecc34f17b246cc3c292f497b306249eb49ad8872166c5f48bd91b8e155c2a989ad075a54f462495870c86318aac3c5530aae10e46e3859b17d22f644d683ad0e1249c4ac356898e125a32a9ec5570872371c2cd8be917b226b41d685532a7a071cac3c9c90896317aa9ec557075a154c56f857518261b240c1856f103a144462f8c630bf60d3c97249ad8aea155c2a98c53135a15bc9599169103a12a436a86d7079e13342ed81a3010210d46098adf1392317c6c58c62935b15d42ab85530312060c0c98195038e1334b3f86d50dca15b4b4684350a22318c6098c6114c62b7c4e4834f060226b49eb4c538aae154c6298193032a1334b3f86e5086a378e6248c6109c2298a629d2b322d21b5436b8709099a5a24a9e4bd98b12561c8b486d517b211e41d994fa97b3561c8b486d72566161c2ba85570aa620743008c53243a0ecc0d18141086a2f642e88c1318c6298c62f82e7062a17ec6f14c538b12161c2ab85530aaa314c24083af00320f9c21755878aae154c2aa8193032a487462983af0c1e10d2a9ec5570aa65b246244be98aa2154c4a0855718ba155464483970b3610e4b5e8be918f654f421a80c713ce112c64d4be98aa2154c2ab8c5d08725af49ce8bb90aaa32249b68be90b36371c2418c9b0896279cadb80c7086a1b942f58a39099a0f9c0789587001202041d08b5f03d2126c6c856dbadb638142538d42adb7123cb6d56dd8cfa143ab6dc4931a5d4d3621784310dbe4d329abc5070a121b7c9ab52c982ca4b22b6cc5510aae2b842418a651a0a04746ff8d2f07e2049c0208cfcadaf143c0ce8430adab274c2258c74ad93155c2a996c8ac530fbc7064d0587fe123c20183eb094e38a46828d391c4b58a471246858d021a142cc56d38896323ab68c0c70869499e2d19266ad9f279431d89e2ad9b1e443db84a72d7238f46858249056235f29f6c00927d95b2e2df86570b315b26630863b18c55b1e022809301615b1624f848924ae350ab61c0430f755b060678022ad7f1c342b6438d893e351a045c5570aa6022c2f0838cad7b155c2a985550aa232241d68c5c8b3716ac2cd56bb9c7a58a46a4459b8b3636cab59c7950f8a5aca2cdc59b1b8d499e24796bc9b07499c1cd459b8936166c20183ff08020fac6c196bb2d7b0e6c93396b8ad7715fc2d48e431a1e38ac9fc8e3cad73154c2aa862508b9360e01b85a90b5a360ab5bc09300455ac62aa8551028e122c27396b10f6e1f02b5ac08d01261fa2b59c14709cd5ac62a9855501fa117ab57c5ab07415ab602983a6ad571c2c1bf56a98e0215923aac1d10ea93db60e18f6ca96b0714a5a56a786d219543774d29813a34a289bd13704095a8eb5182b105363d1206dc1b9023602ac0bd87430e8a1cec398814f0316036ab52c65b09995a8e78e829d1f495a869858282ad3f5a7c497863f12b15a7e321863d12595a76036875ead3714e42908af2ad3318c431686eead2f195c3778631099d5a56064826c8fff1ffc789514b8de619d4974914b0d39194633a92e922963c4a327c6510c9e1662af5c5fd2bd5187630284450c395a4e19e91e8ad23197c7e9568f838e1c448cf568d8a8215b2b45c3ad24565a260d1843482ab06fc036815501c15a1e38794b8ad071734b41568583d23ca2b41c5d3235d5a0638386b0a3271bec05b91950ed2464a74ace95053a3aa2b3fc653099911de23b850eacfb1c34b3cc44f0ad90dc63028370aa47548cb3c421b84360792b3dc70d0ae159e65a8864316e159de0eb8270aceb06fcb1c425d8c0e18743b4825cace7055406f56718ffe1a6a250c4a1209a41b42538f3aacdf111495f566d8bde0f82b35c4cd1ad959a6aa2916e9fa705049b6916d299e3f4ab33d417049d5996971930f0f661daa959c70d22d10dc638192b306e1598e2d485870bca474c2ed53238e0206dc991566187a6181437a85fb0a4219cc30b87f30f021ecc27b8171830e107a0b6c16d02e23cc2b2fc5af0c012fc65658bf10692306aadeca9316760d2458e559dab3a56f2b2ec7010dee310ab2dcc9b194a149457e5493804e524a990c10b264152962f694a48ae71c242b9459f8bee167aaf9c1b92be5119e32b8466ab4b1becad254f98cfa53e2392c2ef0e49549e32b9526a5971824965549b8056526aac2c70d24e553b632f94eca99f172ca67549d8bd652729edc13b27b54d7e2ab935ea5fb112c97e4efd88120fbc76e4ef99df23bf4200840907de3bdaac1d5830802102476c55839dbe103c8574c7787de42b249dcc7718fd21beac1893b10dd560eac1886509b624caac1c4e32b054eae9d59584acb30ffc1f69048ac5758acb2bc49b093a3cfa87fc5eb07c13bf677e83f1080643fa77ecefd07d63c2a5abcb6916ae136c50c5655890e3df2a7bd4f718f91cf639e836eaca7066c28556518a4614bc63d564f813614140b34fc39d6a0fac7594ead9f863ab27f4cfe91e4d5366203840d2095) (ReplayFast.packedGroup 6 0xe341df8430831300fc4d6859b1b8e155c2aa84390782062431d83af0ada45a429e819518b614143f443af9b8e062431d83c1007e26b42cd85570aaa1c2462d83af086614161c68be8831310e401f89ad0aae15540c48c470a7615bc0e383db98ae112c4e34189878200fc4d6859b0872062429d96892afa15b42b79359032206540e383d927e6463c21a855507b6112c49b92a287b715544f289e112fe17ec29c8e42831326b401f83c1087215d42cd8dc70d9206240c186c30aaa30741ed870918ea31e422585fb13a6031c0e38433086a15bc27c93f30a222b9c1df83c7069e3834670869f2936100cb6643db8aaa15d460e818903061b0c2b692710a2214f44e98ae718f202ac536834f06024cc21e0c03f135a371c2aa84390dae15b4938853d0a765b541d7c6630c765b3c2258c96807f0f0401f8057ac56120c094403f878200fc4d6859b1b8e15542a8843900ae14141c983ad07620ebc4998c730d0a12c425b89c90a2214fc08b8c9315ea24941ec83db085616644ee86370c9e18f464849dd8aa215544998a7b022e1b242a7818903061b0c139810726a2008c604804106ce09ec5f3863d06a20b84a37869f23a6560a492c5550aa224cc0c192c90fd2302437294692a564d42282c057007e26b42aa855108722774639850507b6521a282c9ad0872166c01f83c1079e15442aa89dd126a24cc25b85050d0212c457a853f192600ec9ce8bb1124a10d43728c8f0c6e112c083934713bd24962aa8551018e304c4ef4505807651a4217843507b2031c06785990ba2020a02bc3c1007e26b42cd854f0aaa154421c839715e60f3c492893318e611b42359469085e10d41ed850509f206540d4805709752bce1cb803f135a166c2aa855108720eb41d7893318e61a1423594690b320f648af87e917620674063850d15e614fc6498af518274e4c64743c1807e26b42cd85550aa210e41c883c1182631241d683b1126631cc236846b073e008ca3483db01961fa2624c3910aaa1544492893318e611b4235839f095251a49a6843507b65b02492c47108ca249456f4c138aaa154421c803f0782371c1e583bf13ba31cc2ab8c130f725ae466d8e1900a60e9c3cf87c509ce051c6a184af1c7610142038e3d1a1609241258d7d055a37c2609c5550aa210e401f859b135a0f046e383bf13ba31cc38d87c309ca139c3318c130c1e16fc21a8c8f0346031c225966a982715542a88933077e0e4434296d7073e15542a88933077e0e442ab83d907b61664609804f074e36d2609c5550aa224cc1c8802302be555431e8c9287830f046e3859b135a00fc1c6839108720efc21795b708621b9457981a3245615542a896d295e715542a8883f13be0eb42388ade8783371c2cd89ad007e0e3421c83c124ae4d5a1c6c4830742012424b838d09f20f0624f84891a8500fe2ab85510b3626b42aa8c55122a245c01f8af31896371c24f849707820e345edc04907410f062ab8551122e24542cd855518aa26b401f83c115e644cc92b8ce907e234e21e0c03f0aae154448b89150aaa31544d6859b0782312c579c39f077e2bca1efc15f00450f062cd803f0906155c2a88917122a155462a89ad1b8e2f6c1ef941307810f7e2a885570b9a0f7a5edc03f077e155c2a8855518aa131c32983df98be29921e0c47308e213e42cc83df0046012424b838c807f00fc2a88557135a166c6e38439079e17045ed8c4b07822fa624d84970912382427c8e048783371c2ab85510b3626b401f8439079e17042aa8c5517b6312c1e0847318910f062ab85511b8e166c4d6803f08720f3c2e0855518aa2f6c6258915122e1a14287819b0996194c1e04bdb8aa2155c2aa8c5503064d2423284b1096e2f6c288853f022e2b846348be92592304a5f4c5570aa214fc6348915122e1a142aa8c5515c2045c288934917b611940c191650a0250d41f2858f17d2002c142833b1827572c5ff4be98aae154448b89150aaa31548a984cb0ca618f4633403f8aae154448b89150aaa31544d6859b007e2fa423284b700760f1c5794be99b8e166c4d6803f0aae154448b89150aaa31542a78c4b078e2fa460984c9098e5b6c0cd8193034a04ecb65850f07be015a609c5550aa2155c62a89ad08e6312c6e3859b007e304c01d8497071a13e46244c139b8e166c4d685570aa2312c5f4855518aa11c448b89151826066c8a98a6518a614341ef85990b9a317e2708c6697d3155c2a88917122a19f43428c690b9a2fa2629c5550aa2155c62a859b135a00fc23984f90aae15446258c49adb2371a609cdc70aaa15442ab8c552cfe0f0631f8c66807f155c2a88917122a155462a83c1007e2bcc1d04be98c76319a579c4652a4e4e9426486dd0cb6066c8a9859907be143a56fd469085e10d41ec81a32d4a16624e4c19d085a143a4d6c5570aa615542a88439135a27246448c5d2d7a277626484c703461b9421a49c993ba27242aa8553191a10e42ba8c292d363122531d2b30ca6555a4e4c9dd087215d44d686c90aae154c0c186c31392132c0c9856f256614445798c1315be298c6308c6318be0c041a785fb25c20dca579c9c9135a55224e4c9ad08721b548b48193099215b428892710ca627742ba83ad0aae154c0c481830d86304c56f89c914c631846318301069e4f5c53cd32f06e5277621c89ad1b8e)) (q (ReplayFast.packedGroup 6 0x523c25b479d8282197c8b782d903e60c5a071d3ef1511037606e818101c5126624c84971e7d1a7e34f8a83087a299234fc43b28151a7637c81590a4a344a328c0b92cdd18e628a83d3064d13de05c935b08410c9e2b2933709ed07b61fa879c814f29cc0c28a750e1e27f432889690366216c1938a7103924a7434f8a4702ae4ef450991e9070a3c3c19e835905b628ec53b82750dea19d49e4877b0efa1de43b08747101615c4288919d02ee04649ec91790d3a028c05385f9056218e40f68210864b1b14192469f864e4ddc538432793fa19444b481b3089a1c0434f8c8b064e5aa405092fb14524bb452389fd0ca225a422683450d3e1c04682469f93fa0d641a98a7729c2291a193c65112d211344fe81b319165aa4a3387d5145246cc9768a4702ae0d14a2f418594e61a7c0c289fd0ca225a40d986fb23d229c42268a6d25da291c0ab852f15ee4c8c2b28a5f0d8e1f4c0a98779044a0d141934a6d8ca225a4538844d0df628a48ca93ab18e21fcc32f814126da1ecc91583a30842297a34fc9fd06b20d4c53b8a470c7a055c33a833d0de627f432889690366325c34f418594da0c1451d8e19067a0d641a98a77030a291a70cce19148e4bb43288969145247a453889fd015614bca338a729c3347a453886fd0ca225a44fe81571be30d146f1c4491df534164fe815723d229c43288969089a3bea536ca6f14ee0e144fe95a306a229b45238353208d29be1ac96aa94db27f4538865112d2216622494e08ca327f40e28d0514ea51ac53b8c970ca20df4b47833d14e229cc31e93b28ca31944a358a771a0a29d44fe830514760d440c28a4714de29ca328ca730ca229c442c83848ca31944514860728d629dc64b89fd088e4c8a42cc6511452341453a860728d629dc3798c9713fa568c1a88313208e371c1a98a472a86191c3248fd314d919466828a7528d629dc3798c970ca208940e289fd06ca216442e80c502a652b413692ed0c7a297c30186eb148e0d442ab81852a8628ec32481fb14da45b49b6810d258a45fc1e291e09afb0a747cf4d059a0a1c3c0e289fd192e0d448ec83531e1e291c51d81570cea09d41928779101629cc64cc6f52c0119466be833d28d629dc64b8c99038a27f41a98f0f148e194453a4d7da8d629dc64c81c513fa3c3c53a863d06a2411a64ccc991a0b51ac53b4c99838a27f45398c99067a0d241c18a470e1e29ba64cca731932325c37a8d7d0e1e47641a98d049afb29cc64c8c970dea29bc682d601148d29be1a991e914e229d44fe8a6f0fa64dfa537c35323d229c42a892ed1452181c0e283831476192c37a868b06c21f843398a6f0a9a44d264cc9fd1026202c3ed877925d2291c1a991e926fe29c264bc53913f93256226930699230d1c0c24c8da3624c42645c52f13f931e60f480b70c0e203496b80e098e3138c4b48a3b142628a4226919298cf08241058e6a98c7399c7fa4c618b0e163c143955298bf317c9318fda98bf0fc42018fcc98b7179c1f34c5995be5662629d537099606b408493ca98930774b51908905323daa609c5a91762180217fc2ff29ad2f9e54482fd18812f665ec84d309c22a025eccc7909b629da5d8c5870afe176a579c58b0b06176a572c58d0b0a176a56fc5930b0a18024f2c5910b0618024eec1d92ced27468b6914c93934db4a6794ec938b3dec24e848b221526b60dd81bf12dd1c860f48ff482db05b474b816f1d851c560e880890e29073e0e7872092ff111cb544937926e3d3c2478f4a926f129c2489096924b16bc9f94837808a02c23feca1b02362a7a0c2c2e304ea192c33a86f30c7a06143fe8668830b1dc43bc81848d9f064c8cf46c98ca6131a34fc0ab086518ee384853d0ad9166e29e812e87bf058c1ef450580725ada219d3530d390f6e0e2837c87b3071c2b743af8d3a4b7cadf438d82ca1a2419b417d85e605f20c4c6532455060e4c8844b16cd00fe21c8dc70b3626b401f8189030645a40ca83af071a1414948438d875e00fc21c818322d2065c0ca8193135a15b429d92710312166c2a783db107220dc1c683d90dca51a423884ca87b31a1437787e90cae0f642cc43db807e10e40c189ad0ada14ec29e85110aea112c5768c2317b232121d7c03f135a10e40c1856d0a7649c42ab83af138a112c62643af807e10e40c19169032e064c4d6856d0a7a49c40c4859b1b8e155c2a784330ca659fc53184fb0dde57b41df8dc70b3626b401f8439030615b41ed83ae886710cc225863a87b713e4b628be88783112c4e24183887226b401f81890daa0f6c1e087090aea1b3c2ab81830d9230446288c4d15b617ec34f46c9807e0f04384870d1b8e155c31d86c90bf618fc63746c98aae371c01f870d0e120f04364863b98da18ec63546c9878200fc384870d087215d46e386cf0aae060c3648c1b18de58ec1808a6a8d931b3c2ab81830c7617ec60c8ae50d3f0d3cb0e443393a218ec4e743db8a764e2c0c9856e8783062421c83b78dae1b54b45438d8b1216341db8ade831300fc4d6859b1b8e155c2aa843903120e3436b870d0e12316464c8c95089617ec4f181c7086615bc27c93f30a76511c71e438d887200fc2ab855524e20f6c01f89ad087215b429d92710aaa5b5401f843922d206544d6856d0a7a166c6e3838d17d21fa43058601075f3414b148dfe871b) (q (ReplayFast.packedGroup 6 0x4de32696c9026e02e442b4137a5da193409b884f26aa21cc2ca80210b06003c14381250f765a6c438863d249e3e7a09bd6c90efa4bb409b815710a11df62ab8856826f4bb41b081b310e6214409b818f0efa09d49e441378b2a160c2c8858b07260e5c09881370992217a475d4e111d5106e00e800f01623c2c86e870b06b20e0c0c892ed105e193428896c907220e4c1ca839708ae5b6c0558ef91dde3c0c78285f70d46143c20d834511cd106e0d983d308362514a558942905f0d648f4464d8c9a21048f4833d108a5b2441a92ed06b2209c417884902ae553437a96e91072546c0d88824add314ec94a883c8c9b211441381b72d9220d428886050e0211042b287d50fb646ccb7488470e1e5b2441a855707260e5c976882f104a0d7c0ab954d0fca191cb7596a3070620b40c9864d099e20eab75c33d27015ba63808511104e06dcb648835088215943ed86050aae0e4c1cb92ed105e0d7caa687e50c9619244168cfb107555361ca83970ce219d433b8849107a1c2c1ac954d0a1d5b9eb7389510e022552b73c6fb0dfa2532b72cc91109d445e1fa9116a1bb3c2c00e800f01624372b71c4d910955b867f68faf05223ef2b6fc395072e3532b6dc449087e245a86ed6c907220e54976880f21ba27929e1c275113200840078873024a046c79650dd872a1c2c1ac8e3b23d2064422b93672db6437447688e7278623c286ec391072a0d1486e56db872a221c44893c311195b6638583552a9a482a98ed29b263a1f72b6bc01d001e02c2480c0ab1ef5233e1c983970c9619244678cfb12015b4e41896cd81562212a8dc1210c86546a785c90b2d9223e4785890708ae20c40e08605088a00741c8800f072a2214058852f1df217dca554f0b906223e4485801d001e0e541cb96d31e16221405896cd120619f429e8506ad9b20c40558605088a02e41c98395072e0f4c0ac8d0326be21540988135255f13244804f0b91f2242c48789e50dea17ec418801d001e0e541cb8885016214e405592af1e1623941e996ccadab1ccc06e53d986924f62b69c1b910a95b3e0559156ad93184cb6456cda592240ab64c393072a034421b56c58ca654dab60c1910ae14f061c983950c06181421b8910a5c70e441ca880ea5af4f0496b92e291670e4c1ca80b7017222cab5ec4e309b25af4496865312415ade1c98397026604d4b5b56bd89b254dc49046bb81a21aeab5bc8d319f62482459c9110d7622cab51c30706fd5a6e183865505aa064c787568d888e17eca5554a3a29a4d9275cd4a31d713ece8648fe7053e43c2793cf27055a43ba793cfb31e4e0a5c78c4fb3852a0abc7d945038dde140cb37568b8d521a8c377560fac1e1532abbc3492aed59de0e28f0eacdf5a6423f55c582c25712b35c1b70a3248a2b30c5150a5e149c574529f8a6206dc94f4ef79dee3acc0188fcc9def00bc01b8ef6865f17c41978236a34f5a8c8d35629838e4aca589c2f305c22c4ab00c5e30bca1bba137c26f0705507e2be941ea5b3169c96c5587889610f44c543b3876654d632f9534ab0718342cc85e904d90cc61658330aa1f1374a875557aa1604845015543987e297426c8c30a1db1b4c31b50dda1ba43b486c840d1ddd54f632a93ceaa5728645b484e11699543e50984e316a1535e1318250a7574d94ac793aaa90f498c089916ca8df0fd485e53aba2ca09aa5eacbd505c24eaaa23c4d918f9502e26f8c8ea7fb11a49ebc13b25454eee22694e0a7570b7452c53a585c22df29bfd37f1eae126c7af537f893a127c870535ba6ca45929acc35117f94d5e54e8aa109c627ca9a9c469096d2d5e6aa8b56a69b194c32f83129a431c2c69050b1a162122485b4bd5947e0bcc5ea5347893a126c7c053378caa0b62998c4f90a914c4e2a68549260f13e425b52fb9f6215228bcc58f22f109be0ca826ea5ef031c06083e488eb0e4c1d9813b099611d42cc52e984aa02441274a51814e2942970c0c504dd4a8e32984caa52306dc28c8564a50b10f4b3052638cbe543a927d02705323cfa8d3cc491fa946861d684512da1464e119918f8d0e0cea8bcc22f0c21424e028909293a3274491d40a38916028a2bbc577081e407284ac425234d424e10693fc89ff17bc27f83e6a12334a40a983e2a11700441f14427812e109c1f14fab89fe59b27a4c203240e017413645778aee102420883c921264fec7a44579882e13b41f04577881215dc1e4908a8aef3eac2418409231e12a484891790147051c07e838f005a014c25f90950af215dc1d487a30e6e1ca40028123014601ba84ac14701fa00b402984bf08c2464c3df508b877e422a7d5d21908120f2484a8faaa3271cdc3948123015601ba8c7c40908220f248495091879242428bcc3cb079239e289ac4f908fd442e14d82ad05623d0a877d0ef05320aac84150ef9ebe0a4c7a75097a50a03723a5c1330e961c92844c1b301564bda3cdc60708961e6c8f246a186a218f43504ff586824a2a7edc2e72c6d3dee0ab834902f13bee29290ee9ccf2b24aff8abe9c7b16a43004e3b86b20e0a70cc4af27d9344e2ae93129a0b4ba40ab91a10efa10e43a380f501424eea64bc48302521282645c6f5249d31c629a91f894db16043004a65888a58e20c0c6df0dae1ad20adc3d30cee056c96983270f9606043d8841e8647055c191485b8976) (ReplayFast.packedGroup 6 0xafc988841d05da07c2481c393072e13240d183952a6e1b9421b819b0dba143c0c981310daa5b1467d89031216218c427887110ae0d8426e886722d249cc436884b08722094302815907a606cc05c935e92170e4c1cb84c903460e54a9b86e5086e066c36e850f0daa5b14010800f09c2137c4a3891d12a249cc0938897108e047405583d31d3d240e1c983970992066c1ca95370dba143c0d186d52d8a33ec469892d10ba248c1b096bd0aa6249c9398889107206c40ac88b30e952206288839107260e541cb833d1196220467d953709925b1436e819b110a143c25b88d3125a217449187250eea1d1c4448159270122064658877120624b4490888107260e5c42e96bd124e56144448839023602ac75084bf1d39241e32a866e9207232c43b892109b6217247dc20b1cd123e608d8f2a91eb226449f811b11c923b67e58fd707ee3ac2473c393072e3eb425f8fa691cb0e4c1cb8f4b097e3d1a468c6552799233e26d892c9197120c0108391001e0e5c457c12720d1229632a82d291470e04ab2489b8e1e4762442c021001e0492440c021001e049a418c70f06fd202e2d180708e871b74369866e874b1b7435941778a2a547a0adc17702b605fe1c9839502fd056e405890302b6243c3a1819b2dbe14fc47d83a5120e0e4c1cb84d1255d202e1d2957911f2241c09b88af0a2a0f4c98887af0f5a1f243e988850eab1f7435e9290874b05dc0ad92cf121d05deb6b88312d9a056c48783a5120e0ad44818395072e05dc76384ef1d9505de1d289071d9a056c48782b5120604dc48588af106202dc2888541110a23ec22581b302b2037c39691b302ed0e964858831026e22bc1d285112da6519a1d2c90b02b6243c1c883972dbe4b8c48185f7074a144c25888fa8e870e541cb96dc82b7056c442462b87a61ebc3d48414874b04dc45786071062070422694aa830b113430f415b82b60e940c2890a874b241c0db86f70a7204dc4578395072e23e4abc85650fa61f543d691b30ff24c449878903259223947bd83fd27b1061609b88af07260e549c9883102ff1144adb415b826e22bc1c98395072e056c1a488e52592061447c890b272605fc4184185920614e409b88af07a648343e587b1262210f4485415b921604dc4578393072a4e4c418815b11f205fe22995b682b704dc45793931062181c37a8539072a0e5c2ab929512064b244728c9910164f844679585121904de09b815b030a0e5c1ca817f2592240c442890f06a25b2447c9295121505fe09b815b030a2214487835106b60e940ad8137030a243cb6488f913ca242c2fd843d02fd0e9609b815b030a239448788852d92241cabc94e0830b00840078393072e07149768125074a47a41c1870f030a225c448874319f6135c4454185838a0e0c36b9283044a1c3c37891e925da18ac0c2895312a2538c433462b86a20d1447b4185a5da061447a84e310a106160db81c5018a5b241c8839702ae341448f895910e6255c22081850236558491443a5838a005c2c583a5277a3c3c10194ad047e45fc1e691e0874b003c01081250b2a4bb41438391072e0e9444b895911ea21c40d8811b0eaa237c13a95ef1e8a144425c862a8eab160c1c8800f26aa1eec8d3921f0c570e5cb4f965512590e9619e800f0042049443b8185111213844254185ad3e4bb40c288e909c221420c2c59500424bb41438185074a5b9443943a582ae06c408d8f4f04ea234c47086750de6546a0c2c59500424bb414396c904ae160c0078393072e33ec9aa87bb030a2f640d881570cea1bcca8d84db124106161c891a707263c7c2ca85830b220e1c2c58395072e21cc42b818510be14dc09089371fd20e948a58f7d1ee618ac2d3875490ef003c0108125243d1d0e4408899192221f20adc13728d6242c0ad89032dbe0e541cb853f11f6144496488e5110a1d0c48381b712fe1f5442ad1b318e1056e4428743120e14640db815b0bee5b2447c957912161814a554743a59e04da0adc137259e056a15ac53d2dbd056e0ad890682ef4ce442a415bad9223e421d88850a5e04dc0bb88e5036e242c302870112fe1f548d9815b12065b7c29f91f911f505de06285950042160c007822b06ae585413492270f7607cc14241379e16437409b82b502ed193688590ee856b19342ca82b500420a143a188770b06003c3dd80211096484c092969c8e8700841c8800f072e1d0c18588971096049427084b711111d0e1c288911096138c2ec8896899f06e499a42c98df60b220bbc13702ee3c2a20dc7310fb21592164c0b9088a181493542898592080a0bbc84b0b2a0084976828710fa5a6c44b887d07260e5c67d84db111504de78590dd0c9a1444b6485950042003c1c983970366106c976813705120a1c092874311362344465855701720d1c08d835f02ae19d40bb873f0e8e1c8c4098131026a3c4c46a88df0ca6133a44dc59500420a1c1c9839719f64d54b4d9213113601b445184db1139226e2c1800f0f7600840928595050e1d7a3a1c583001e23849aa9213114a1eecb4e4289826e4bb432696c90042165415a82890e864f0c47b4743826606cc2888395072e3bbc473855701720d4408d82e11e0605440ac88ed0a1e19c43a180ab02f51d0e3a187470e76204c0a78f1300da23d42ec889a9e0704cc1b092b127013bbe0d985112bdd))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7642e800f004221b41c8839710e627942fd81271389154e43683950a8214ec425887313ca218c05585fb29890e1e1c8839509a6136c42e85410a7621cc43189e510da3be42fd844f017e0f4c42b40bd90e2135449685410a76251c4ac8391072a27944aa8ef90bf6113c05f83d3123902eeb5e8926802f0e4c45195370dca0e541cb84c9034610dc0cd86dd0a1e18e41b081312d8a33ec00b8511070e0e4405e96e70aa6224438e81b10e9225444a3891d12aa111c94883d30fa63bdc3e380ba8e9306c41ca83970a1e09cc1c3839109c6250c48b894d02b20f4c21e86051dee02ecb1287cf066e1d24b754553ad8a225a05ec8a3017a1efca9b86d507260e5c264819322d210e43728395034610dc0cd86dd0a1e18e41b0864724e6223444388951132209c2a983d30dea181433980b90fca1ecc94d4835872654dc3728395072e13240d1843703361b742878923122224ac942892e8f7f150442587bf111102f645195370daa0e4c1cb84c9032645a421c86e5072a068c21b819b0dba143c31c83610262005c13984f303621efc05e854112462444495815907a64f049af9273017220e205ec8a3002e09cc27987bf2a6e1b541c983970992064c8b4819b072a1b7428781a302621b9431c96c519f6144441a80bd12922514939883d026f4e4c6c58137117520d61c995370dca0e541cb84c9034610dc36a891b123e49cc415c8352726362c09b88b0817b06c421c836108aa02f23dfc483121513ce1c995370dca0e541cb84c9034610dc0cd86dd0a1e18e41b086472d8a14440108391001e21c4431885710da1bec302954110a20cdc19e929510e61504457885c817b0e441ca83d31dee05642a9838701761f2c3e787b10f1a1d3c98780b91056211cab18840817705640e987dd09e61b1c08093e926be1efc05d80bd00091c760e9838707220e54433887110c6215c3be86fd036e056421d83d325223bdc3e987c70e4613cc05d80bd02021c749f448978906242c43384dd10e12246425889709c6224244bd6c5112d228e44588a3126a21dc49085950b0616442c5885f09c224f4ac2883b097a113c49c88a9922611140d980ab0c0a02e464580df127e1cac15a87ad12620f4c94d48a390ee24842ca85830b22162c454489d87ee43aa440c34f27024cbc9d042bfa59215220f8c70f0705005e0f880171116005c15f96e31121213e30394aa857f0afc3ba884a817f0e4c1ca8397017d1dd626a8888857f0e4c1ca83970a8214ec44688991096136c44b9585097a113c44a89e5110e17ec1e980bfa23a12fc88a4017802e0afc3ba4017909e005c3ba84db09a60d2c1a8813702b615d421c8455089e217428885410a762324424891f129206cc0ac80be909f005c3ba84d709b6219a3bac01703e216542c185910b161dd449a84e310bd1dd62ca85830b22162c3ba893f0a822484270885e8eeb0e441ca868b0eea20ec4f284551df11dd649c93931b1604dc45b401783e2220445f8775127a1c3400b89210a8214ec49f893106a2213c48992951271213eb6494f5116e20ec9c98938802f165401080170b0616442c5800f0906213c1a5813702b622dc8fa830b060e217c093889d0406235414288f8909f120c0108391001e228c46c812d1ead1dd645f8881057e1dd4427834b02b5213e2ca8021001e47d4096884f050a0c1c43884d51259213e47282ab11cd1dd615f88bf03e222042a0834b02b647d41a885950042003c4ac830710e6049414288f4857f220415f884f0ee92366010800f072e120c46c48bf83e221dc46288be91b3228c243812d1eb92316462892711a75af442e48c589a2135443348bf8b2a160c2c8858b124224d4454c4df10bd228e1c883970916127486d487da1f612fc87b484f87ee0e441c9839721b612fc86a482d889642223f1c6070f5f111ca55477587260e5c77584bf1de11dc60558174898302aca3344bd87220e4c1e785d924250afe1c98395072e438c25f90e4817f0f4c1b193110c1202fc3d7935f0f92130427941f1910214441c98395072e33eca9b84c92d8a191c36a86dd0dca04c40cd81930346143c21b84bd0c720aec3ba87710f0607c44388947123a225c0d88159280e231409b87f112b2213c4a883d308760afa0f8c8810fc614440f847e3aa6e191c1c9839719f65b1436a84c9032612f4098863905761dcc1b081a3072a1b9421b819b0dba143c427882d111a221c44c85530ce61bcc3f186051129213e2a08902905b54dc36a8393072e13240c991690872191c67d96c5097a04c431c82bb0ee21e0c3ba87b30f02068c1ca86e5086e066c36e850f0a2220b443188730eaa215a416c393072a10dc1cb850f03622104416884f0fe247a40ad484f923e4c444a44841826e1fc4adf8341256e23da416c8c9116222ec3aac3d3241918e61c983972a6e1b54b628cfb109e237c27084e311a62364939854111ba20b443e88e11b164e4c09b88a8897b0b6c45142bf8fb61e043aa41f183e20e4c1cb84c903460e54a9b86e5086e066c36e850f19f6138c44888d91286245c0d8815906c21c942a9874b0eea02e405f8781108222fc96992b911e107c61c983970992068c1ca95370dca10dc0cd86dd0a1e04c432396c519f612f4431884f10e2215c4258867087606dc0ac86fd07a6159431c87d70fa61b1c3b987ad2906) (ReplayFast.packedGroup 6 0x20cc43bd249235121ce0ab8de290a7214c26c88fe90672134414887110e620cc41f4873909a20a4438844d088a2452419c44110651fd6298927e8c3318643fa91c8824f06fc093415585fa0552438c0d10c262772426c1d903ae20a413493dd032a1b5ca9695d10ae221342a08c5890db112c645484d905254b40eb81d927ba1b5c13481950ae25744426853d18b12136414952d03ae07649ee86d704d206542b895d10a9656640ea81d90d5e0932425c3d3263920a64148878909343d47e3829b210120a64258849108a20a4455484583b607641ab922690532114456834b036a2304381887106e61e2c3a392310a5e22f442288ad11821c0c43881572b2a212438480ab24e620a2424c845115a231c43c834f10da1e2c3c187470ef2213445c874911560d6c9e48873022e0a74424484d908a22b40ac852511022132439c845115a0d3c0da815702e60284b014871908a22b4179884c90db211445693a11099218e29893b290bf111c428c52f24fd2116460884510c61c040e488bc908b2114455887902ae2144463946b1052217c43181c91bc622f2431c851026e231a428c879109a06c443188a7108a22ac42895ee90cf07540ec885d2ba20932431c84d03b6075c93188b510c60c1c26d88c290c7076c0eb86cf85a60b4436a86ce90bf2114455834510f121760ea81d928d6215e56f824e864b06e4036814e85770c9415d48518a2214c49c388bc908b21e4422884b82362132424c1db03aa43bc7e4484583b607641a99227066606440ce81a11092231c422887906a23d7a424c365001a459a423c20b1d11211643c835103b6007c0ea800d109a049408d910b1e351d260b2874890834d6ca56483d84f20cea41dc6132b1d20e60079682906b070c22086050b2120ae04992c0904f122c7cc482589323cea3e7d0651e6e1efe1588f968f6300d407e91fb07351e063c0965920b20fac8264781a0ae41841f9904a8efb44ec82341cf8b76073a3bdc49b0912442229bc497092a1214886451f8a3e14dc2958c9e82db05b491a4775836e06d40d989bc8e93076c0ec868906751c760db852f089202ac8aa4719aba2580a368c50f0a1219f42a64671869a0d2c57846399d8e4124207905a8b2b51cc1b745918e0647b22c5c44b087a259a2c1c30b14dd13ce293881e8967181c6469620893b319c631445b8caa0b5a1d7d1431dc50e5e83581ed20b10e5636e86b487273c54786910107fa3bfa1c8d47121d2437c1f990f2856b1c64039417f8376588a0bbc43b02ed05c608d946081771c2ca5c40218f661e0421e83d302e24a5a00ec349245d005eaf487d4801f00841c8800f072e005c00e88cb2c26234a00ec393072e00742648193002e54dc36a85712d8a00841c8800f10ce254427096130175056e950877a826f1c2c71d41278c0a299200ec01700420e4400783972c26007444585910b16160c2ca885f002e00841c8800f072e2484093811d017f44bc7b384851ec9007600b8021001e0074abe88c5024e4e1c38695852cfa056c2b8856d28e60d740c8819508724d9c05f84d5026a22244958923107224449e088b302b2548205fc86310ba02fc42b401d802e0e441cb801d10e2134c09b885c803b005c1c88397003a04de44284b2803b13544674017802e05fc38e8136802f0ad400b801d001e02c41c8839308aa0ebc1e740bf872a0e5c22d83d3017e12747b744bda05640bc1fa9034875f0204579417faa6e1b5400b801d001e02c493995370dba0e541cb83930992066c2878021072215148b884b6826f04dc0ad817f06b204dc0ad817f0e16005c00e800f23b202c20bfc017003a003c058893f075e24d44458395072e05fc489854908764b2447543af826e056c00b801d001e1c4493980b0826f0ebc09b8934875f222c2c8858b0b06165442f81bb002e0284288870502f904de09b82b5802e00740079585016104de00b80a10a2224f437f82f5026e0ad444595f9126104de49e80170142144449f888b069a18f417a86ff072a0e5c0da9593075e05440ac86710a1e24c205ed0b10936121c8664017817a005c43b84f311a502f643b8137017a12f2279c02107220e5ca469068897b13ccb629585107612f449c844f1152222a279c393072a0e5c279892110ba54dc26486392d6e1b5436e86e50336064c0d1836122d249cc2878437087220e4491892b122206e445993c107a620d49af81590f7d13ce279893d121621c2279c5950b0616442c58393072a0e5c270885f2a6e132431c86470daa1b74372819b0326068c1b0886d22d249cc28784370df610e4412886310ae1df41e980b90c0a4a6c3d886d10ce621cc48187bf04e613ca09bc927118a24d4b62895109c2219a00bc017026e1c7643b88c48aa709541288353046d0e1e381861e826f02f400b40bf87220e4c1ca839710f902f61c380bd2b0a12f421c844f0aa61c742a0853b13ca02fc443891b1056247a05fc137107a211442483d30bf602fa09bc13707a602fc3a480ab112a17ec44c474987260e541cb8f01097e3c1a09bc88d129204dc4a2471d826a13542aa8511072a0e5c4958775107224440d980ab0172181438e892325920ad4474892f06be055c95889008e3b05641e98d0326bd154e1c380bd2b0a12f42278395072e209442b855310ba1c7415a884b10c602ac22d83d31e0d)) (q (ReplayFast.packedGroup 6 0x2982499c4d928651f0625f814701fa139c3e087170f6e504240bc5ad102d24c607e849108c124be2f1892d20063fdc1568f82925b1abc71e492b895a48fa32bc65702761322493c60711b1248e208904e92433aac773829b1da5247e329866e923b4084832829b1f2d246e7538ebf05363b42482c1db003e075400689051f3e3e2c14e81251e2d2416482829b056204947964919a06e3e3414d9018922f070406f49158e02187a489c5fb2c6d244638693d2921f046c74b4901836614e448044c18a5e1302486c4650991242e94087890fde0e1a484cf3f1e5a0a6c78b4905824a493a031d225224e24ea02fc06300bd240e2e985cd0b3123fe380928c91f302ac8ce48f78dea18f417a869b25be472247ac46b096123ce1438fa091e33f2414e8fa291df033c01148eb90720f5a474c4470f1d210e33a884291cf11949c5853f2a9523969e791d3117a5192471c159036e0c9a40bc21d239d195e263936d0cae0a123e4c67307520e9c2db8419102e1f2494b48e1820a049246fc67d0d65008629086050041237637a85fb26f9236e29d857103264e2a46cc52d2d1904ae0248109095a04aa46bc02728052356178878e801f003cac148d3801e57aa467c00f26d1233600791788a0b003c2824685801e1a12465c00f2d950f7e00783de8c9f003c32748c9801e4b32463c00f29e5231600793269187003cad348c1801e567a45fc00f28d122f6007947c9177003c9a748b9801e4f2a306c00f0c1922de00792c49043003c4104611801e1842401c00f100522d600791d69167003c8d748b1801e4542457c00f229d22b6007915280eb003c03a4023801e008a2ccc00f0b311a6629086050bf61bd4339802110261a6215dc7870f061dcc3bc82ba90df459484890ff2d29165e74a8eba8b1b35f47c545858b2e16142c9858d10dd22ae1fe840f20151da63b491949153076c0eb933690cf160443348a78dea4bf23bdc4970ef51d562908754870f181c1c348a5867a3c9a34ec34f0d39228e33e90fc90af165c42b483d82ba20f244cc70f2d45225ea3b8d58912b070c4d64477837e588a0afc15f08ed224e382965c912300fc69e488d807e36ea445c03f1c05222601f8cd8910f00fc7194885807e3782441c03f1aed220601f8e3490ff00fc710487d807e38c243dc00f04ae0c8491c4879868a581a3a0c6fd0e8121de1a4961690eb1be48c14871836e48a2433c5892af5217651c96d082fb06ec0be48578cb245aa307c60f2a71214e0d891b4907f1124a88481b8a6a59423f1c49f2c691c6619f95fe8d83033cae744f385ce327224ec15329bd0e0624e8f831f1a083472e431f84163e7a18ec0c70fd10c6e22484f2856f06fc3958731237a1e2440686c106ed04c638c8857259e04c212cc70925f1063e0c982d88263219c09881db03b2215c913818f11060d14471418f8262076c0ec8857244e063c19f887e831f0d2c098c131031e096443d8867119a217c46d4259831e076c0ec8857244e096443f82b710ce238a15bc1db03b2215c913885f11e5096613a8870831f04c418d81db03b2215c913832106c607540eb88ef111e235c0ab88710e32093c42e85f7120a252c95d81b50e06181c01f8ff704b20ada098c31b03b6076442b9227064207541c08131120a23bc447894b0c0e1c0c7fa878d2a32076c0eb9263126615540ec8857244e23bc19083632b5a144429189410cfa0f5c4a7864910360c7c438413182620c6c0c7831d10e1063e0ed81d910ae489c0c7413186360c840eb813104b23fda0c7c87910fd04c61c081db03ae498c09896330bee214c0c7887703b6075c931885f1491063e0e183211126181c41f41318aa20e040ed81d706420d8cb1985f70fc6070c940878b031e04c416882d90caa0c5a41fc4472c711f8e19087e311050e061c0883f15c90c6e42b831b23be1c6218dc32103aa076412785f70636220c48287e3921206dc3f1431b83aa076412785f7063621f419081d7110a22040e18341112621d430384471f123fc41049636910b21f40ec8884863721f40ec831b120a2216447834120210c6e43e871903aa0764b01824f01420c6c441890902ae06dc297897f0faa46cc1a28178863717dc19081d503ae070c44083411126181c223831b2c6e03acab3488183b2404243ec1db03b2215c913887f11de21e60db81db03b2215c913832103aa093c2fb88f30fc714bc3f145f98f160dba2bdc5f90af521de0ed81d706122292438c1db203521969c78564907f076c0eb883e90af07540ec88568703076c0eb830505a60b4436a81930701213618588309087055ca8d483f860e2292414c20b1cd90c8641481d703b252b419048338bee58da3bbc2690dae06548cf4321864220a4438884d08ad0c864148321107e54b441987770886210a41fc1db003e0754006812521190c6e0ed81d920420c6c80a477790e22462190c84d105221c448a8877113e252c302855703b6075c0ec952d27ba09a441f88330dca1b5c36f80b3033a06549c4833b11ae23bc1b08879120a0e0c9de833d10ca253c0dc86fb0eee09d480b83210e9521e61b081db03ae076438181bf204240547fd831d056f0c7c15b82b924b121de41488712a5a21e443b88331086110c48c4877905207640eb820703aa003443b4879905254b4103884d03aa075c0ec800d1296) (q (ReplayFast.packedGroup 6 0x118407d89551a3a0b0410b8281289a481a4aac0290f461d74498494d8f461d7453f86d9092a37040949429095e384c6678dcf0b4a00a438a8d931263082c0ef45b5871e12546e08d8912b235fc25f8489126235ac2da879f0e3e118407e93fb1a3116d61c98cb900a60e3c6bf84bf0db2357c0d08a7f0dd606ac4ee83a91aa616d416082170e2a07fc009952904d924c61c98cb9071e35fc25f86d91abe36244ac8a7f29361e4438b87b713ba24c46a98d1928521c522ddcc6319a51106a2489dc80e700a403993b4872725342208a7f12aa158c4d68d4f1a3212241e383931a6e347402a85bb079634c401b94bd276925561c786d9092a370401d8129024a510424184af01f637646af8dd31b9e18942d28ce2929b0e3c36c894d007651041e38954929b11044d684bf078e34da220c38f022e25341e383cb096e110425f8e1f056235ba220c38f129a122c2ac855d0abe311c63983cd0dc2110463a46e19c720ac46bc4073a38e01ca249c48725b106860d08dc88727016c38a41a1834236ba039c02900a2082c03941a183420ab42498d6b055e346436c8d5f14fe27143c887170726354c38a80070dc1271636c8d5f2936323465c439383420ab41c986e1000e318c4ee8d6e8e2b085c6b346e1855a06841578d190db251046af4493855a0abc4e28d18872706841c78d7f1c820ab46f9438f892a370422c8e11135906861c786d91bb20e3c53f86e10342156c2af8393067208742d681e50f7600240058043050e163c68a8e1307d20fdc7174393847650341c78a7f043a079411e8392871f29fc40b855d0ab6124c705838e89271b646e582af1a450e3e2d68a7f043a1eec0038c63008651e440b81e518ce31541578df3199637ac67c8ded071e03f424985a300a60e6c3c88c591bea1c546d0940d07fa37ba62cc55b0abe375c1fb8dee98ab16b453f821d0f76010c40b81e50ab6157c6988ceb081e352c6eb83f71a7529fe0cc8da8929f08543dd46d983321b6414b82950526253a4a9c5d900c5253e4a98d4e8db31b6414e8df90db20a740cc8de7129e1b624a8d1c711ad253e14e827312a2087412281e5048e34544a7840f1c25254608b82730ac51b9e4b7896b09ae25ca36cc2730db2347c0cc8da9033212546e0895112a6384440b8d7f09121b9c6778129095e35ac2d180312852318c53f8d6e938b12549fd8dc08dcf205c24a8dc10dce36142ad855f025212bc6b583f5237e35ca4a9cde7102e36224a8c4951b823844139829b12a204a424184af1c26169c01b89c512a645c40098c631c3e29fe6c19454938b12546e084af1c2615642ad85490d5e103c72346e7892a37042ac855b287d1b660cc8ddd1a56271440b8d64833306640d382db0dce29fc0f382d70db2467c337914694ff29fc62a82a905220a8c62c8c711c7e363262cc5ad0dd606ac68e8d2b042a170c11c87bb04da001c1004c5594fe16b437581ab1b3a31c410a85c31a9e1eec15080071bf251441004a7f991631546468a7f18b232e4106943b092a37046458e111afe0be417b82db0db21574373866f28113166153820f19c929fe64584951b8231646c48c89287638446bf8c5505b61b642ae86e70cde12fc3338c8d1972053453f4c599916315424a8dc119120b6c36c86e7054e50e43378c59090612bc70985a7006e0e6c3cc872928563394646c03b288131662ac855d00c5315662a8c591bb1322e6458d8905523462645c2a5054e353a644c2db0dce1b6433782db0dce069c0f382d705b61b640cc930898e316b410a91ce98cf319c01a802b1969319e6988027199d318e2ae855f17b131661538d5e98ab0a441468d8897b317041dd4af3897e2774a0793e894fb0b845e94a65807604924e2c9c51bf20a4c6ec4a399a3a082c65a49e5997a33744eec4bf22f5271614d82ad1b9526b62ad855d0ac6382c4a68d4492b318943138d7f2666357a4aacdd3097e37424a9cd15053633d24a8ce410536374a4a7cdd5053a391a4a6ce41056235fa2b1c5631a9e346414d8d228ac7516c6ec82991b1112562ac855f129e26b42b189531c0238b41ff840d1c46341c22b83c3079a035470b8cd700a600ac24a894d1a76051c03787290f324ed44aa494d929e26b42b18e01081a341c4a98e2d0a221b8436c894d1caa163ca128e3c929b26b44a785631c020ffc71183c31c2e389c25f894d135a253c2ac85631c020ffc71183c31c2e389c25f855d0ab6322429194568ac726b44a785590aba157c1df83cb1c2e335c1e489511c46158c4ac8d3b1256389c25f8c55087a323a4d6c3f307f20fec4d68e0f19fe092c1248deb1ad60ab470949ad87920fb46de494f9bb6253a4acc5590abe255e0a3869e92ab09246b947c180a61f024a9c40b07f238024a8c951080a0fe471149519c5a0fb471b494f8ab6157c8df894f12a2101420883c91a1125464a78d11080e0f2471b494f929e383c2088cfe929f102c2068d10929b14bca2b49499b0227dc1a189f886e310f41b849479e4a0ac47a64945928a110453994cb09a24a8c53e494594be134426e8a61254629a24a1c0092481250601c9342927f1584b05493d837a046c2989383270121d617a863d0bf621d249dc6f90a7202ac0be49398a5a3db249bc9371452138c5d6493789ba137c5194935aa56543c5a884df143924ce4998a6909ae) (ReplayFast.packedGroup 6 0x11d49ed4d85ac1215226c1c6870d06240a6c0c077257935fe51795d5178135f637e86f3194935e608f812113e935de51f8a8b15123244525459f8b46169c2cf8fee99df0cec3418cee9ae728bc2708bc09adf3c7c8d393df0ebd35b62e1855c9ad7013445c4bf582b22fd26b3c55f096d359613182229abf1b9436b866e919717d44654d538d060cea6a5c6dd1a95353e1718a209a9717d432e4d459506046c57e4d3f8d1252ba69ec15d035a042c19d4d3b8236556269bc937175134c62af92089a57065c0d480ee9a47542caab8a729a3f4e9cb2d4d1da74e2ac429c8bc28ac722d40fe41679a2a158c0b34d198dba0cb416c4ce58d4e339268ac0ed01ce06b2689c45507b127fe41e89fe9a2319741f44d0786d609ac136805d1a0d342638385589a0f11841014d05836e06cc4c84657a302195a251c4a3017d340e05f84a71efd29f653e8a5699ff179434185988cb7344c32d859887270e4c67c49df92de275426a89de99f330746108cc189b229421c9c39309be1354615451d8a3a30ca5e9cbd3198230f267ac1bd12c933c694186d7297133be343859899d704349044ce58d5a0fa2671d5b31ee1337674d8ea507ea3a7a32ec65d0cb21662373cd6d0dcd335e2238cd699b317bc1f44cd788922732669d50714e5333e2f485989997542caab80a699871a9435583e899830bbc52b4b7d832e06a407b42e796fa0b9c5194cbd86fa0dfc0ca93029973026c6a042898b920a2265ac6d10a8932b60f38d1b035a22c42ae4cab8e0e1aca64ec70502f9323e2d4866d244109fe13f859894f729ec8784c8d8c9e110a137c70b04dd322e21b84569913117c92d40f5838a03d2639d55b1179315608380228d2f1a4434b90468867056433984328b1b31542c64c6798ce047c090895a98cf25a408d897c98c70a941548f9e98b308cc2fa45078d0a141a071d3ef29fe038a5eecc1905ce2f7262ac2b1249d314e2d085a51f01311e45684c894ff18542684a7b85623d6a53cc4d105092986342850c9473465c9498e0a93ff058401149e585560ab479f49c582c2057401149ad8b524fca4acc56f0ada064c9ea494d9d8a412c1f89048928b468c478d5c920b60fac82742b785ca07a415b464d8c9a23c478d494191964eb211ac23502c24baa472c329232d238e38492d4916b018402e81ac8fcf044c31a8d168f93168c92247378cfe0d5435a4099813206b2377c1b505e6396a375c3e507c617bc2854141900638f202fc65f02823f4ca438023117205840d640038006017a370c00312811b6600188e48ccb000cb50464580065802281c0030a0518a6001966e8b77000cb45433180060cc22dcc00318a516de00196968b6b000ca3a4563800656322afc0032d31157600191368ab7000cb31455980065a9a2a7c0032911151e001948489a3000c985410d8006043224ac0032619099e001826688c3000c907445f8006474a221c00311691066001916087d3000c37741ad800606b21eac1b5068229e491843a980065a64a59439394ae1344529438f871e0e4c5a684d916910e4e26f9640871f284c50a84d114310736327866e8357000c8b341a780b6086492341a1869e3db20ccc93f2c79052e0ac966a82470f3c2e085da81ff16042ed404f8b1e0fa2001c003009e51e4660404f8ab6157436c8da51c1629fc0d0833d0006205c68f8dc9093e12540d385590abe051c02784b714a229c44a2927e809f29fc0018005843a0792001c38f0726000c02789ad000a36246b78cb91a3212240a383c3077e35e425b93f4800b013c0018393071e15642ae855f000a03fc91d83c3077e052c83484b700c617649fa9453028e28e207fcd370562387a027c0032852013c6318d6e809f0e4c00194290b76000c24a8dc1025212bc241942914fe1b646318dd11bfa1c540278d9480070e4c1c78a7f0db212546e085b50006374c4d68cdd025250a425784831c0e1c546cb804f84164b62002cce5056232d2001c00513ba0e3c1c985b5000629fc36c84951b82013c0949429095e373c38a8d92809f00144ee838f072616d400184bf14fe158c0cc83c90296048c20c83a7009e014c07f412394fe156c2af81230562347469d908b0e29048e2ad855f0246422c71741999c260ac4698414b8dc234fa001c4bf0746068419e8199092a37042ac855d0ab6157c1cc8487000612dc6238c73079e53dc21c860523d63db44e98c1d28d6151a001c487006e4ed43c887b713ba12fc53f86d9022e50a4091862508c203ec8b88003198603fe38a89e4800712fc2438037276a1e443db862508c2000c1d380ff08ba1e543e287e70f321ca44ee85a703420cf453f86d90ab215740d5814b039a1c5410b8cad0752198c31e84e3062e0d6464943a9875216e42db84950a9e0f520e6c3a90b7216dc24a854f195633c40e683d589ca191433986f70fc21f249b041cd834212546e085590aba18f42718c930d5e103c6cc41ab897e15642ae8a7b13fe01bc78484430cca59aa091ca7f0db2376438a8d9c800b16d41c987170f220014094894d090633da002c79f0f8a1c7c3d187290e6e12fc2da81cd07160e4c24a85590aba157c2b181ab1a9e339407e848b028e009c0918053000a118422f8a7b14c201bc78483d50c52110c37e88e283571e7c38f84bf034229fc37581ab056216943128489196a)))) (q (q (ReplayFast.packedGroup 6 0x45946a0857f007a0942845c317062615d47d783c726d933662f58cd8a1132bb44be844d15d542068b28d4104a1405e80b84a0a03f09f416c4a7f86d252b453f82d88f9b563c3e6501789f241a2016c02d006a00c474b418383061124223899298c7318c78b9015854e3cfa808cf9505623cd26f5c2af1f3d36f66f58dbd05e60bec59c500d9a120c32805c22b06b53ff6335825106a63fd6ad5832e9fe3110c66181309b5336a47c74fe99f2a407c14d905c9fbf51ac300405f80be076c9314fdb886210bc9ce819503461dfa7ebcd85096d3f4e32a870f060e19ba7e6c329050d3f2e1e5894c9f870bc417b8a5092130da432a86448c43163448445b78c4216da7d7c6e70896292275ed1431db122ae80688ab1d793eb636392e49a230da46884fa7803248227d1c70703993d6e9d58f5a9eff53ec0314f719ee24c5476747cd8f9a0fa27b8c3f51ee13df6a51939c9ef748248344f738a96382c25b4f7187fa3b127a3c0371e8d2f9ea5382ff17cd3dbe34f94d305fa512a7b3cf672c8a2a0a7b3c4d528150cbe1f492e1065d3d96823849f1e613d7614d90209eb734a41c6941481ff162407f4f4f8d76115a7a6c24d0bd238f2413c8271e2d3d2e794848b1ff90d0e5608af106862b32412caeb15ce13644fe44998932209424f906c805b3b140168f329e8f00c47534a6d8b1e29b27a2c00b24213c6e25d84b70a76120275bc5e92cbd172ea6785cb093937f62418dfc9d67414482e83f71da13abe7598eb71fa20fec7574eb787e60fdc75b4eb39d663f342068fde908740bc76083f720551ec61a38842892312443d844b3887a12ca007c905001d384e0dd8f1a828317940a048dd8a42237247ac53f11e9233e9ee88ce919b15fc46648678b1e219a308c9050c2132fe65f8da68c6718cc7094d7d8df635f2647c217191d08d606482348e6f1c2c39b4681888a49f20afc68102bd3cae27c84a90afe0f9c00c858108fd3c9e03f80791e4b2414011446183ce11823a0c4e30e811d2e2f3885a86c30d843a54f1b8c0e3f6a78ac6fb24dd0cc61b4833087670ecc9b646a18de61a822adc5e30ab523160ed88c49c833cbc7c682b1206d2bd657f8af509b628026d2d3a31c822baa4a6cda5129a415c1fb8ec89ddb37ac77643eb87d61004a3743eba1820fac8634f0d812208fca0b8e9f804609fe0ae827e9d133a7c7444f0ba00241544ee90669e0f00e4782d3ff01053c0e8288f9105623cca69dc1b11a753b2e0ab93809d633ac41a68eca9e030ab414b8fae9dfb3bf452b82f716693bfe17882f714b93bf617982f114313be620590609dcf0b54aa388b09ba7374c7734d959b2a075c1684ef78a1e1434254854c8827104cb088564894709441948236891b1234251910c9de33bc476792791d913bc6778904b081e418a778c4090806413a74ece9d20613a7e74f83ff080a42d2777c4b507410ca6128832904a93bb65a88b2f0602284a775c43b1265374e6e982fd060630f2773cb3516d20c0450c4ed39f764b648574ecb86a22b4a758cb01069630fa6f9cc2706a22b32649cdf30a99295626d8c929193551c4644a458a1e12a4530417794aa291452b8a2502ee293a755c3572a293a9617d8c249d430bd41798a749d3f431c857840b21893a7681a840120552f4ea2e8bd294fb29f417982dd14793a6e7208b010a662baa74ac3f5217d3a3e85490a30802427213fc13104fe0ce2744d0cf216610048624e69821e06b265fcd1b041a32fa72ac077116d393e73e840f1d053936818902b08063b02723ce4706960d145fb4e4795a60cfc5614e418a6a14e46404e3b82ba22da71cce0706692af65808abd19222b0a71bc6b911be151271ac6f30c7a19a2719c6850c6d09fe119827f066d1c6638c93589c6336ec1f44e2f915a132a716c0af015a22b468a95b10992044445b4e279c4e39341fa8e4e9c4f103c1fb8e8e9c4739cc7ff820b1f35340e7bf8d03245a02fa710cac92b79387e08686289c2f14b42978ad8802f1bdc00b85648cb7196c1f4458d822e1632414cf8f10523fda709c32d0505026e04d83e294f729ec7e24d61865a16d2664d1392052318c7984cc58cfa0fa2465c6dd1195017e1b4805e996f346c664820b1ac5082668d8cc5041a082465b4cc59a3633141058d609c23079c0ff84619a36118267dd263299e33ea707c20b1fed381e13d830c813f066c04f88b09c0714542978a9a9c0350dc25a4ded8a5a37b26fec47d20d137e619c815d14f20cd26fac3691162008c0d6810f05b1379e0118d4102bd317e62f8de71d5d37ce25b84fd0a91149e2978527152d37be5af8523153937b629c8a9c8b6f16dcb5285989bd70bdc17882f914b5362609d8d889bcf317c7e14de19f22414414d901c9bbb0d9c0d64afba39639ba289c51315f5376e20c810d096d376645883149bab22b44588dba87170ed401141cf8716073a6e9d64d14ad37462c78dba9b9f3bf4ab94dcb9dda0ff489e4dc991be15326e0d0a91dae103c84e4dbd941e0bd450e4dbb8b7e19826d7c949140d36a679882b1208d050e32981429b4b253420183eb1d8d368601a8f169b3b1684b1845779d7e15dc8124d99829205347294d97837226026cac65d05a9364e25d80629b1b09141114beb85c22faa6a7cd4f05f64e926a7cd4f146535b66b682229b1311a42644475a916) (ReplayFast.packedGroup 6 0x361c8cb484995fe2122088c1112c9d037605580dc9eb318144364e999d320fdc7ac4f779eee3f8e141955b0cc93dde19c8df9033a556c8644ae795ce2bba790c3f71fc53c062ad8e3c95872c041a38ac295ff3c047f6829321311ba636e86e50dd2196a087c10f050929ee53d8f771fce0abc79049eb93d602ac57f50ff97320bec5124be58d0a143a171c2e305ea0b745f242e3979e0b8c61250e5952602ac4c450afa1fe429a841cd2d22613d0e84182a905223d0a841cf5f051e420a24ac495215e439272cc03500563962886c8b30d65442e761903f01ae39b2884c8071b4d026604a8098a1cb125487250c1a8e64b9253aca7505ea294285ac53d16751a4682390450d22410a1dcc13f07713d6e04e8f5a8773033c1dc4e4f9c9e392200bc52d002d027e0d1809e950b42d45428a56a16b0bec1798c3c9db33b6485a840d081e433a85acee508163b8a856d2031b0e026a7a0c297055e3d02542c2f515093a5685a90ad08163a5285ad0b5219e0fcc8605101836625ba505c1c1036e256a16fc2df1415438e35784ba951b01444a84a8195022a1c26b8a8c898b12dc26290e2a16726247b68990a15b42cc1fc90ac9db342d485984111db1395e74282b11cad3e965a48a1309b62d4273dc55f08f139967d282911fa9397e73282a70522397a732ce7b051a39927dbd0731f6e0a6c85b50ffa13a102c8544d539aa608fc19b50af846616626d7c043236d34c669f854898ef28dc58946d18a8a34c43684a4d88223b7a1f5c3eb216a31dc8574949929236bc52e8341149943f61fe90bc9b3336648ff505b87e6416a87dc6af0ad943de25b8f1b2a260ea2573c4db15cd43262468284a0eb432483a50d78786322a86ad13921aa435c823420f9f2e39c41079030a1eb480481850f18b564882877c80721d7197416b50e98c26034413850e5a5fe1662871c4b70976130cb074f498b863d2286fd553240d01be015806e9fb34db47ec4ca7a99e0f3a164c06d03720b2251ec2ed1479295652a8ca6a1470f4420a4ebd8c3a46c4210480b80a6202a58dc2ad2145282e58d8a1d05c6282a58dc2fb16352c4e5898ebca193432414d8fbaa1bb22d49234fd9a29a3f64b3f41ff939207f4a6781ff027e5a9286dc2911f15435e1538f8ea1ab44e481442df85ee0be416f4c0f868a0d4460750bf917e10ba6f9cb69089a2652294caeb18420d0460045138a3e14a428946718ce237ca1a1d0bf0686309c1a48bf29eef0ab47bb4f4587822b145398aed02363d12866c44b2bed42fe1a1834f0682301a858c9d312d2136c4ec43c1887a0f027e8c6451c793dbe7b78fd09037206c5754c1d887a312a529ca53183a134c26d8a50983b296c26a8c2494a730bc52984e1183928562708a14a12330b462084db14b1421e8839085853642127b7d1110536421a7a2ce9907e23d62782c6070c0a2aaa3d7cac50f5e391a326c8a50c993ba626d8c829cab435c86c83f11dd11b8630995b88833294c26b8a5a81d312ec7a284b6807b0f341e3803d032e1b6c0d486ed22d210d41b483651b723dbca18403d920a00f401c80e9007a1b847828e550832123401c91b70c413c1e223959c9e0b3c1c01e40e981d23c12370c19d01ca1b827b0c369091a4dca6a5c6e51a9539a60b791569bd73cc4823829d2035340e79b82af20c912966f58f16891b042c734403d879a00f205fcd03017e12942464edd975213645d24ce399c6286275eca0b05ba283a671cce313e50ebe8a183af1d7a0fcc76e4ce3941a538450f4b1385ee2c4a66eccdd19c60ff42078f609ecf3d9ca7b500b84a2402c12a508b99b20f8280fd48f0b1e44d242dc4b70976216c27c94189f974db40314f7188ea018a6eed4c300c5043e087810b1bba0a0a631cc631c813d1627e8480948333641f342df85be290258dc2f705c22c6a662cf2f206e0a7480c4cbd8e6a18725eacf931f3251547c54a7f897615045368f1a924729fc7628923209929fe53f840b081a3b3a53fd06b081e3b3231ccf710c7128de17b82f105be28da532cf8f25b240e201ec3cb007917be2f585ef08be2ec24a1c2391979243e1539064807b470401e8ec91f963e5c77894d90bce418471e90650d5e0ab481f403d87963bc47e5803d1c9a179c2d48e3d14de36f4383890503991d2e6af953e87bb111c5ea40f59f1a3cbc14c901880fb112463e40778e16331201ec3cb007a01dc1b28fcb00fa5254aa781c501ea218406092f72b1e17bc22f407d807a01dc38783651f96250c8e092550cd6336442d85752c56029c78190890806243a03bc3cb14fe3f2c03b809d02a61d2c186803d2a9e0da4063801914ca0f74a4a8861035e578cb1486551de217dc6f283c7034e38f421a962b049a0b64755860319f253dc19e961c80ef1d2c53f80c7061a00f4aa788a900fa01dc32a8fcb00460f1c9ce8435034e17ac80f890294ff0c3401e874b1f963d1400c8a6522ca553c45486551de237942f3866d0b9a240c53f82c10c41420698384ba9e8b3504778474b807a0c3432a83691f96250c3a5870d19b20f9c31d83cb1c7a3bc23a5d1c112860c3401e8fcb21021d2ca1e83cb2bc619541b482db1de217dc2f38393112a174c2e68e3d2c563fc4a7b86032c751d2e1e58fcb1de23d144a18a650e9500f67e5831706ca422ca4a954f038a03d443080c125ee)) (q (ReplayFast.packedGroup 6 0x4b64658415f8a8a057c6f395b10336069436847af8d5214442e8801b049604c42d488b30bb2087410385fd0bee401c30190d92b361eba00dc5d1042e1b8416d8d2b01e6527c21c84511d5a0cf412086af0d4a1aaca568c1f003635046ba4c1f8bfa18542fb88d30abe142c25885370a3631ec7b68c1e9d5b087410b824d181e35d410b821d0ba204c42d488b30dc203cc22885d9040e17f42fb86a91d5a31cc803cd1106213ab6288824d181e04c4a5d949f01aa4b84acd86e50c060c4416c953317ca15142418e878f5e3ab444e92d90b4a401c5eb8e869d6b17f42d485d91d69468e63985ba9e8f0abc6b84e39a48e001c8db4267858e099c86e4095a6ca0934a118c0f012912761e7847509391b867a386e10cfe0d5c48285fd2346240c8e3823d1c71471e3708f47234624142fe890323960d5c2d4824d238e08ac1e794cf2391472e33f8357048638e28e3c6e10cfe0d9c8d1845f08ae184c48285fd12060d5c2d48f47238e472672c830ca38f481c92382c1285219328d1c3171e8f17647a3518ba31640fa75ac5d11d69462e83282ad1f2d3d1e10b86e1120a16a42e885fd06ae3ad646983111cb3197413d918b24151b8637089050bfa1a2c2fb83170cc620e448186231d6a092c1eb8511061a3424acd95e50c061ebcb159039208e39648aa4eb5920a17f437083171206188c41c86630d1617dc8d186e1062e3ad448285fd1206188c41c85f71e8e1abc62e4f47879e198c34583d7049a14448e38d092b36180c3d791372072411c7a39154a38f4534607894c9d6b24142fe86e1062e240c31188390cc61a2c2fb8eb52347205c12391b707ae0094288962b061a3424acd86030f5e40e48aa90469d6b115c48286e1062e20e42fb91a31a1210943098eb50d5e35d275acd090c06072cacd83d7049a14443bf87af05863ad28d1c6e1061935666d8889725b23562652c2db240e5084131845e981f4d6ca0a46e1920a17f42d485d111661b8412586af0d564fac6888c5d08ae10946ba46e1920a1744469821d0dc2579460788670c99303e8e393ea8dc34fac0e5821d238e1b848e491a30c991b869f589050ba2234c8e384830396087410b82070dc206046078ca5196e2992607c24d08ae0f0c60788f5034634a421b46e1a85224142e888d32a4a17f410e824d0b5219741b48217095616ec6b182c3181e1dfc37083cea393087412689050bfa16a432e8369042e16ec32682c3181e1dfc53d93650c61471e2fe85a90ba2176410b953500c5470656294ab1c8d303e126845707864d94a0a94230efe025604a8436981b591c52c4ac794da0a0c310487b90f609a21a3cc0f160a0d1c5634ac395860d1460651b5a5f647f28d8d165049946be0089422a027404c96c8f8888f311e483451a3a32e12e28cec0090f7528ae26b84e31455460e2608b0ea2f32a840558994a2d704a431050e19d8640e41fb903c913b22748705167897612c48b0c10923f944de241812926fd436681c904709362992866c1c72c9141fe22a92c0a01354c48b44fe796122cbc5a7939513193f2621591649eaf500421b4f07808245c4a20810506653c168b88ed5abca040c0828d149d8b0ab496c90509037054ca5684568a37598428d881a95230cfc5484e999d323d5a308cbf3068a2b32217c431085e033cb1745cb8b96184266bca2f00da2c324e5c6790302379c2a2463199ae272a308c6110b12127205fc6710b8e18c405f4e67861a172c16c4d6391a622cc31b4d039d4e4b647624cb7a246391a64dcd03207d317662e927b20c13176a6c8ec507fe3b22535d26300c5049e535897514ba049c545498183360cac16c451d8a3e144c28e89812cea2bf2619c87b04d9025e04b8d4097e30d941b385c6959318143038bf11e0a0d3c5d14719996e358a2e3ce6715921c620fed4cf03fa171c02e843693cf14c42928c9b1866317409389e69d6b3ab476a913707ee227414d907e994b3f9c75a90d8939b032c21b49cba19a272c21e89cc8fcb181c3f249ed9e0e42aa477c9ed08963292065c0cb11dd3f061608636908f211c7e091551f91211e4239155200e082c7434847908e40228abc42b1bad3ad68ab8fcf081a3ad28abd2d9055a441a891c44715893f9e88192d91fc937be7018dee872b1b541ca4f21a47a375a249d1071fce124c89146e98dd2132a77ad2d922aa3c8244ec89d1de94556a4885a324853d166a08f4514f53dae5978b3d131a4b6c5a74aff95fe45b272acc5f1caa4b6415582ad1ed5384e0558e1312d1307e60f8b8f17e6547c6084e13936e275c4d48e131339454e4db897d068226c26b1cdb125b2358a72acc5f25b239528a8cd87068537de24d8df69e433c8475d514f81ae2f5a8a5c54724b5450e055910ea27b04c42ff913991661ad289bcfc120fa0a6c87050d9a1b24b647e2513595da2b344be812715b544be45882d898a3309c6428c51024e276a894caed13fa2b3478295f32c6d447619a83330da65b02214c2810cca0a0c24684292ab52ba60098d2489672ab45668aed15b612cc574477b8a6a14cc55145378a6e1dea40dd661103544468b680628c63361cae686308ef71dec8888487225118c619a83330c6253c228dc51b0a6a2be228ec51d187d31ee63d8c20a22b30841a58aea98f731f45d48c7b0966312a57fcaff2b994266af1845695ff) (q (ReplayFast.packedGroup 6 0x92c2d485d1026222cc00787090d6a17f441788d31a5a57d4898853d0bb2085c2fb82db0622344472c860308e90f061e085bf13ad11d61d9847b20d211d22dfc43f1899130e2258aed18060d04611447594a6059ca39830f2c7611d224ac00f105e176410e8217001e0c444828709092a43ec48284952d1204a438485fd0b52174432e88d3040e093472c8c0f031e130a2dcc8c31be9063e1d991691bfa063a261c1291ca9125638485fd0b5217444598d110cba113c1e18c73092a09043578269032a15c224ac709049a1ad4afa822d04ca15a409488c3009a37d223ac3411805059e57389fc812b3034501401b89a625aa007c00f003602540b383651e020c141258e3d23b21b540e2836514da04c4a0f80af0486092423a93412aa20f3c97f919b050616e43264475849609240738f05219219320b3c00f0036092c1248167001e006c1258e3d0486092410b85d90e260c441b48645058a458c2e3830e84fb1764484830c82cf3c046d88bf11bee1c6204ac0950036003c1b2824b049229b46968f012bca0c14142864c812b006c00780950cda19ac2ec830d06d23f4204ac31106d21c4c12582491fa25794162864c8037025400d91990872527c1b294bb22fe003c2d485f705b60f0c7808e3d27e6081c182830b043a17942f48167049a133426483530c8e4604961854904fa120c23a93a71a3a328468f8abd0c0e35f430b87ed100238d4249c523193d11d67b792d91d5d09f609484a11d5e4b64624401b812a0d94007827d012a0d94007801b043a3c0200dc09506ca003c00d8f0082cf0d9471e84750bd20dec126401b812a0c141b2800f00360dec24983cf0b5238f49f995ed08ea115c2f28437033a4b0c0b3449380360f0c04a837b06a60c14103849509060d9400785a914da4fcc7e884750b7e0a0c261849318be4b6484245bf88ea0eb4318449d9afe575c5158a32868f0d1c3a08ac2892b02541b2800f1e020254007821d060a38f453685e9049a0d4c141916a88eb29b46dd8fd0885708747a643939ab20cde24d8dc4812b0254007830d06d23c0218fcd83066d0c3e7c78e6d1c1e436213ec66d0cd63f4204ac5d9012a090400785a927e61c4c1ad83671fa20c441628d3f02cf15246ba4095843a006e7a6800f801e0d6438583830322006c121920323be34b4124819502ce09f4183809484fb0d942d4925b2a7e17042df83cf00ee3d5c22b416786b21c2c1c181910486480c8ef8d2d04920c1404ad5e50502193200dc00f0036059c3858359227a17041c183650b52060413e839500ee1cdc0ca91df079e115c04a8437233a316a13ec5a9244205041eb41678036003c1ac870b0706064409883650bfa1a8c2a3925b11a619ac1838167102e08f48db92030012002c1408637291e3acc7a38dea82cf16a400d800f06ca1c2c351854724b617f41ac8131191a09340b383cf1f9225340b3c01b001e0d9438586a30a8e496c1838359049a32942d485fd0262323446986230cc60e0c0ca819323be1a2c22b94b126ca1b040b396d92b8a09fca998023259200942a2848304fa24bc57d9155063e39da13ecef521b23b147c84167a846002400c8281024a193200dc00f0616085c10e801b0ba20d64385913c82bf132c031409d8262505404e8e9e80370d6409883650e161a8c2a388d30b5209341c181930322477c2fe85f700360f3c0af8167129a5054215849482cf151c09885a918e6196c24a91af17b1057e1e793650c62057c2338bd9285229ea0afc12914f5006e288824d044a081c098845707864d942db8a490dce449c64a8d031afe27ac37d879a801f003c13e824b0262006c37088eb049604c405780ad246e496c6ec85c10b7e56c41e780ed01ce37d4187400f8d521a8c13e824b02621b84121801b001e0d9c19a85471c0e234a007c24b026202bc05682430bfa16a4007815f0dca16f430a88bd08a211d41869551079e0ec44608e6682bf1aa4351824b026217f42d48d11240e057c5be85471911057e12581310d461aa42d485fd1a2202bc0568249014211441e1941d12820c3c335845f120607bc231815f095618da007c6a90d46092c09880af015a090c2fe85a906d603149418153295a151c00786e5058e1274076839311ea376c0b34393849604c44e581fb061909f637085fd0b5234ac079949f04fa21141ab867f278e08ac1c986a908a245946ba43938a8e528424a427d8dc203cca5d8d2b003617f42d485f705b611441e187af0cda19ac2e68ff12cfe180c30a827d227a0cf440d80090032049425d8f670c320e4a40dc83b1ae909f6370801b0f5e17f407984510b9a34ac33585a91fe2185448289030c4652ec186959b0c060f0c331843901aa1a2c2fb85110d5e470489b889d2b62206c42082d9047a08b413e8023004a211c743489da26e0c3416094a5049a205c8db8009004a20ec74c889d22aa0a7483e47af81e61144a5d8d2b0b5248dc92d953f01fe16fc90e92e1198616ec3d78817097635d46a08fa71e411ebea11824d013a35d200dc01b06ae211410b8eb48da3574c25d401b8f5e174400d824b0262234c10b86e10bb216a43689551183e12c41ca8635262d307e125813111a602bc05685fd072a3dc2368c7af0ba2006c12581310b521b8405780ad0bb217f407680e70786250403184bb227a1b6c0d541a59b62) (ReplayFast.packedGroup 6 0x49c1f8800f120a16bc413839f0a7e173469483bf231618c48af816d019e10c2413c24d001e16bc09389050bfa193c1f880bf074235449fb8007001216ec2ec8903077e211c3e78183112e523c4148827211244541a58449136d209e7a5882704160aac72948978f9e18c4482830d1cb23f6a423c263248d21163e784310c6109f6386827c8b1b24149ff83370a9110be3188a7a87e30f2400743c19eca0f0204ac6e1078213542c58094876724740c192b3032a1fa4ac38b43087e264a0fed14d0d7607f2143d15f299e10ba093c317043a003c05f85af0766180453685e50bd216341cf8127049634b4058808f06720a1c3104127801e16bc1d986010bd224141e48a6d077e249485f821d017e17dc126833d06224db43e783f10dc220ec31e84db024d20ee41d844b087e31aa41dc9ef087a273a370c6e1089610fc62b46e193c210f44e34641824e162c5258a030a72296433a90c08b1b003c2d783b30c0217a448283c914da0efc49290bf043a085c1e580bf0bee0b6c9a283a1049a002c19e883b0c824db479b82850b1919061f883c10dc2127c3208e531d2e3c5c8a78f28907748243e783f10782127c2448f388767174400783c9077e087405f89050bfa234c1d995272d1216bc31087632a6635721d9c00f0b5e24142e888b311a617f41e483bf043a085c05f85f705b60e8400483110766018c384863b0ada45a468883e70d5e06bc0ca86031cb210c452987cf078258ec5628f649037148c29c8c388f5f44fc011479b9e520ac47c143f1a0ba0fc476847639f5e462a3abc757095225623abc4c709921b54a7547418c6236e239bc9ff2325089e2908ad08113089c3b680891d8d1c6638488b32be91b8609384e118de31141b88ca884cf24141de89cd08ad02fe00780bf009250bc37083c90cda19acb5f81cb061a0494a2083690206041416c814104cd1b8618b80bf801e01242d783a10bb2174440b89050dc2090405f8e3d0bbb51042ee40bf8d56234c05f8125288256ba370c6e11c7a17a4af2824c8dc301242d7892b285e2414a2085be8cb707d445d46238c46191e1de8c8a8c471fa4318906120ae0fec76445dd824a0d6c082918e8b7f0e546b1400f801e16de110803c8acf241453693f3217e18c2282d01120b9130e00584b39a2e1624692449586a609fa23ac8ef088e11244f8442b819610d21efc4bb089e159c2b4853b21ed0eee1fb8de08727421c7e7436b86ce0a0219bc3df17c90c7603f8f27058708b443d42658ce243820f7c0cb0a0a10c20b6c24d013a10c47ed827f019502fe2fe85ff0d4a401a040c9051a5a141202bc0810079013678385c6805b0dec389402589621b44240400f801e0094016824b2c9500b6012800f23d204c40e3802d0b5249ccac28455283e4fccaf68c8f182601ec18e80f71b020f3c45c83bb290e0c42012c02d004a176402682471e020e4c6d8404d801e0094335870d005a3f445f88daa804b003c012824b23d2090c0168c13043a085c02695e5097602fc187404d801e00b460982171c7a17940128d2d0b5257b49f9824b0486028410e82072bca07bcb1580570f9e01347814057a3d258ac1e18567061e19c42e38a7f26da37e2026d2d92c310096007802d1826087410b8207004a0c148f48575270e0d4c1e189ad14da0a0c5638129090612ac6818de125b20fdc4768fa91fba2bcc7c24025805a16a49f98d75001e00b42d493f3004a159c4a64025805a16a49f9894d001e00b402682411826085c4828e3d119a015c2d495ed14da087421c844f078615a40b6853b004a0d6c188836726da43da114d1d11cdd009671e85e50bba087410384ab06b60d9c322831906220b1441e8125004a47dc8098d0304521d943b187bd0eae077c5ea416d840e17dc16d8d031ab219148948e13058a45aa026c02d0856304a016c00f0e1249cc01693ff1a5a092c12182490142003c23a8905105e1c242fe868b0b52125433585cd120620e41eb91cb2bea14f40269247061e44c40f7962b07d2454c30a844f09861f3a026c9030c46173433182db02a601347b5816d10f62bec0129155031f3e7c801820b1ced05b669291310c9901362e6804d06d621ec1348041032a068c834916908f60f0c2db404d9a4a44dc89888a4805b0134123823d102e003c23a8905105e1c242fe868b02da198c335890310720f5c311853d031e58ac016826518e6117c6d891551b8909962279169079e065c1f491571299063e0078475120a17f4417804d047a091c0b6883907ae14f440b815310de3acc6b882af21c105b640b94fd120a1c242d485f72c7e496c91b826b0b820f3cb15844f031e12cc0b686a31a220c520c7c70911c619f40cb8546809b003c23a8905105e1c242fe8495120620e402682410d5e0c342b8967d0ab206440ca8c7304d20b048b595551bae35d2026c00f08ea241424a88390b9a19ac41787090bfa0b6c12683d72bea089429e8d29066e0fa40268615089e2532026c4950cd6003c3848475120a20e416d882f2bea0934112833707d217f42d48613045a08ac131804d02520c340c78f44809b1254335800f0e1211d4482883905b620bcafa824d044a0cdc1f4826304ca08b41eb83c30ad204a4026864d061a0b0c03388c6866f0dac6d88897066e3f9a24ac00f08ea20bc18b4475801e1c249398495043a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2429f889907060efc25481e50322065431b830f1a5210c4217430f849a4f1c69941f98b9a17642d485f714da38f4af693f311e60c3c4a4809503f24f34b5f870d2566049c32a803d03223d2497f83b304922534a178d990c810ece01e8d9b070219941d941f98bb207e40f285d903f237942ec81f912920c3c2d485cd14da23cc71e827d079e0f7c25d809504921eec00584c518ee3932262c655098a15242e58d8718c10f7e2ec925c83f317644a4830f0b520f7c1df856703f125261b28f01106107e604a81f887bf003c86a430f9c7a17942d485cd14da23ccaf685d904fa0f241e6800f1062366c4a493cd0e1a194c32a8d0707be3d2492e824d061e0e049608e21011e4bfa4a4cd9b10620f342d485cd14da23cc9f98e3d0bb220a44a0819d032a068c86e92ff08b624f492e8d99129231dc814427d9396273c13e8707105e003c1c1923f24320f240c983bf2cfe3d9c53d844b088e277a4e7c5d91396003c9a281e51d6e09324e5c905139617f42ff8fa29397272c28946419292190481f49cb8bb2272a4e6cbd9079d272e2d48a6d283e23cc92e90830499271e37d86f5160925662fe8c8c92830f0c7a747af84f21eba04fc09f08b522f666494371f4121164228bdc833f067c45e47c189161f0249ed39b199102069ff8080892714bc249492f8d06354a488d165215923de38495f4914b1b4c452407786ca01da1aac3551a41233648288cc91eb076c62a48f383b2333a477c1d91e1923b61a8893c91971b9446548c78d0a2912219c5250865230e0eb8cac917b06440d548bb869a23da452c6df1ac122765b1851916d1225e2d4866080cf0f0c0334847999251047d0484586022f32173c2e7173110ae1d8842a85df2da458b82ef143120a648288bd21ad209e22495e68f3716bc92b91388ec71e6c8014623837a282a217c457085d163614b8f8a8a3f2f4c22489a689333c4488d83f7220d0df6542844928090a168198ec1081a40aa0fcc7631f660a8c1538fc4800b0a14609851f03f20014537428586fa0874142437fa74e1264650428583f20df4002800f0b5e180428f8a6d283e0c142f2828507ce19321bec51f0b1a5aac0f193f3049207e4289837d032a0dfc36b86d32d5604a48da862322cd163628f96ab1e9a147cb558a6d06fe1b4c1be81911a5a090c19c88f2886f0f0c21b451f812a147c2c68e450a25208e29796ce903748841c047639f662c6c7dd46618ba2166228fc0950a2616340f080950a3e51048fe821526e5183e67f833880ff01fc973934b0dba1b942f485d71a21147e04a858d03c2144c8a394410c89144e28f8512853f0a9414f82a71ebd16ee24e8a4927c61b9a0fcd1e903f109960558aa883f307e460985bb012a07e4536941f120a183c0f18249047a078430095ed27e61794330809f04c91c667a1907084cb4b9c1b4821f042a53b416b86d50e320f241ef962b04c91c668b4819125fe171c8859405205119860f19147050a458c2e390708c1f02542dd8cc8850b0a1413f82828b7707e460985bb2bca02540fc89050bae38f49f985e90c1e4fccaf2809514da45248a3911d0b8e428485383fb1dad16ee0fc8e3d0bd226b448295e5012a16ec307c24d03c238fc10a809f05a116ee71e85e90bca26b4a178a6d2292451c19a85c7214242741fb8ed683f31c248f380950bfe1c2448281f90b76183c38c95f50a82162433f88231f42465c700460f812a183a2ddc1f9012a17fc48285bb0c1d19168149037052e4062307c1290a25163604a90d483f302542ff85fd120a451c6de865d21aa08f40fc90d5228e04a42c692192c563a84529407fa5ce07cc116823d04460b5c03f88b08b77174438c458d95fe45ba0fcc81d0e32064c0fc82d68a3f147c79f82a1208d147e15182a91e61144e8149037055e3cba002c00f000a144a28ec48d0501144e04a81370326065428984390c624a3c3b1451387ce003c1e48a7a89a7134c5ad84d51439134e2698a1487cf02541f3837b06ca003c2d783590c021914536941f17b601240928513060a304a289c661077e362224ccabd092714e424943e7801e01241f38d2d02490f9e00785af0092049400c83e70c0217a440b824c87cf003c04a942f270e0d942fe839503021c2c03b83e70706065431143c1889610fc63642279036089c56c42bf85623972093c44f122102fe19e835b2526054c7ba80bf0a26147428f8afd0c0a2b8205fd13513ce314204ac00f024e025405f85af0c021794af6835b06ce117a067c2bf06b502fe04a8127001e1abc06780950d4a1abc1ab81270e0e091c19e80bf001e16bc2fb82db078218c43109197096a0e8400582810ab2183c30184991ece186467c43c1801e0f2404a8247017e1f3a067c3c92d7d025600785af04fa18042f485e52bda249404a8127017e241406793450492011425a864d230228e48cb81130ab24db41da87ae84fb025409385fd0e0e44f42c4816d920a240a04ac127001e16bc04a860104fa003c2d78095283e24940b69345008a12a42c6416d801e16bc04a86010bd2033e002824c812b0fc40078127017e24142d785fd0c9e001406785410a7a4d141d0824d000e4fdc69492b30b76240c1df85d903260654423830d099a10c43e78e59012a0f02067c00f000a0fc405f80cf008a5b1c05883bf011a2112067c24d0d46) (ReplayFast.packedGroup 6 0xf241e184550bb20dfca35831126da1884755806286ff057c0798451043a0f24007825122ca11542ec94bb005a0dfc0e2830522fe0d4c3bf84fb12110dfe0af80f3043a0f24007835b065218820afc217043a08fca56815f060a0dec1a994b51fc618820afc5050bb20dfc10b821d040e0c4430c83570d2e55443568a6b058a057a356ceab0c411a5e1e1936d00c6092c2cf80d509063aac6b746198bb214141bf8217049602b4057835b0c321a5c9a0955103b6005445680628d2f0c441e18fca8c3302bc25d854926261d2434b89448a0b11542ba81c708aa3604aa893410bb2085c99d81da86ff085c11f94ad015e0cf410e82db079216ac1d095510bb217441df95b106fe51ac1ab933b06224db4524849d0f9e18842238607058a23048cb961f0c3212d41f786ad19b214121bfc217079255441df95b10ba217649a080af0b560e8411f94ad049602b419e821d040e03540ed830506f60d4ca5a91731fc6423434f85850ebe3c7c264890d028e014c254837f1e46314c8bb41db847e0c441ad8d19067620f40ed88b69213153440745858d3e16144848a491dd6231cadd8c0a921324248d2465788e6152a28ace911fca403c32b44fb897612dc6b3854909f611947184453838e031c22980f688df279c35c82430a2a11bc46949e78952273c9a2857f2ccd22b61da88ac8b5f16bc00745c58b8a57824efc3ef20b1273e25483a093971b7c11f9282915b22b4ad84697815a0c444588c931a291a5634a869720dd271e835869320d925361f3814719b9252666c92f682bf465c0af49479b9215124a0cc4d087631f249fc67f124b1c2435948ab924a22aa037c05100dd249675c8bd707cf389c1f3489d913a2a820ccc199273124266e887cc83fb34a40fe48f78cfe32aa44cc94721363fbc14c8f808b3f167c8e6460f8262183a44ac6151fe121be09888b307ad14ae295887089af210c49f84d715b9210eada8afc8a033a4c731829b1cf101be037802b284d026e280809a9053171c3934821801e09423cdc83919550e9636a83a48e4f372c7794657a2ee19042d0912a8c8316948bb445ba83e249422d45dda2423f8414d908e8b970d94a4f917f0ac516ee45b94ba8ad722dc077409f912a027c0dc89bc8acf41bc812829d1e7914264c985fb132d141e0d89100893308cc1274493834e329a240c3df0b3111a69b68480813f225404f8a5687ff0ffc827445b8a0e10ba1f3ce8d1d160ff472543bb803211a4717439fa6da195a1bec1f326c90afe72982bf1ced0dae74b8ed1053a3afa069c52d0925027e0e08cf4812b0dac53c407f8dd61422017c09f0bb2001404a86410d561abc1ac809f0496091c03f83c90ada0efc10380d306fa00ba03fc005049602543578c5d000a025432086a50d5617fc35785fd06b2027c1258241048e2414262846111a60e7c0a9807f08ae15c48a38191075e21bc6a0955527da39021cfc4c508c235d484a81e71a3611844828d110abe08142588537230e0b8c7204095813e176404a438fa8e627e2174c2e9149d034e8188ec1080e40ca04ac005048e092c04f820701a602541c783bf005e09042d786010ace0e1463180490bb900be7cb8ec920ca40c482985a5005e077c3ad872728560f2c738438f81a6001412589ad12990a1e2558128812b034c04a8575000a027c1828353001e16bc1238a6d07ce0a0c1df85672119034e1438129071e113c5368005013e091c14383e7098a079c68d8905286a50a41cf94c9229201fc16682cb01a63f442b581ac873f0e3c2278287286a35040028483013e091c1e482070496340c1dd8fe8871f507c5368483000a027c123828707ce13141e48439049609042fb845702a60e7c38980050482115c0a9941f013e091c14383e7098a079c68d83c90872081c12585f728520e3c10282cd1fa10e7e241820706a650dc1c7c1e7285208148b786e7149216ec68180ab138d0a1e00281cb848e0fc463141279a620d6a05fd0b7053641ca04fc005120a1e6c2d4809f06b217f435586a5039a16a4482953f22963444884409f807a1e6c002809f1826090422d870d2d7e02fc12383810b524fcc12595ed024e2534a1787cf1b32162c50d40bf8b5238f4af689091e91027e002833d04961e6c22d8287182616a49f981831c7a57b42e588290482241463b80bf29da027c1c7839f129902fe60985a92bda38f42f280050f36116c14381830b9a172c19e824b27e620a463b865514da090412385f718ee0da40c1835b039620f442194c9059606b486e88210932153409480be89330e7c24c82a718bd210eabf918e905343d485e8edf07f642ca2e5c24706ca0d4c3878ce31212199483a814d1cbd0a1e22d85a90f3600141238381041e4fcc143863089a7134c7d2445b8b521e6c002824b0792304c22d83850e1a38f49f989090b95116e60983c90b521e6c002824b048e29b49f98941105206740ca81a30352437422d838127622c4c42148778a7221da3cdc0050c8202541b28f008c830d6404a45cb98ee210a28ad34524320932262c3cd0445124e28a8c3884fb37b413e8aa2885f124c9d38b010a422be2209d1a523610f7e7eb854c876728049d48a04861f0704209427d8a5e2daa0fcc5491b0a38ca002c005120a09f40fc85fd0bfe1c1c41c88f70c9e240c0e685cd0d6a02542ec800f0f36)) (q (ReplayFast.packedGroup 6 0x15c2fe88d3039a488410a807b01e64d0412180ad2406199642b893c834b1abc09886a90d46120c2fe85ff0cca21740e6805722962df465f8d2b0792028412481a490bb19944f386a90a7e1a8c02b800f079217fc2fe80f316fa2174121914b0a8e52b433588948ccb015c332800f05060f245be46658bfe17f4a3586af02621aa402b81cd04460924acb823d297634aca4f8451278e52b4875956b0cca451c32249e793ce27fc02b82230786565a4ffc9e70d5e04c44f5c5a90b821d2c92d8d9b12b1279e1df800e93cb373c4f249c5938a480a4f2d0c721fa3b7a4a3c11b2a3914ce2998c9892571b54162809490134ca440449258e0e38da3e4c4a70f91244e21e8a109213035401748fb879223be079802e91b7085471c48c78086231610e91b6916b13e469448b380ae00ba456c351069a2a4a252cda913ca1292455c8b52259212633a8349253d210652080190c5120f684b84768f9f1c643bfcf4120f63d523b8d0ff05ea0bcc51945d594ea3a8475245cf82621c1c2e785d522191d7e1e18759899a018a21bc4370fd1027e06f8917013d0e2e9d683bb07151b066d7824e8d5b04c43cd4697805e095206cc1bf01b111e6a7d847886ff0144105837e8c8334ac141461982ca34fc99081ac8bcb0f841d745cb8b0215f45748d1689f746049e89374876f13ec1db45b99f1623ec7f94585aa8a498a0a1c55902850a2610b82888ae70f4c340455385fa0dda28ac6f50bf6187221ac30713910ede22783ad076e4cac21a45058c0a10f44894501ac6e1e2c39987b3297e037a27dc44f075a1b5c80441f1a55a041601e80f280e301c4092803d020a07c4079812907921b42082c4fb007a14042b081f100e207141b280d522e245d412281290356007c0828109018a031c07385051aaa0c1c2b1824b115e512ca3585cd274e466c28a4505a7fa33ec18944fb80e207141b281ab026214042b08071038a030406180c5117223d408483830e1e13ec189450183e24e1c08b81c5143214045b4870f07062a74282946b16d514160d88307162e14e4ae583531649140603886630626198c0e28365024a06aca208109018a13ee67d8b5689af00f407b432f865e1c04a66432f96ce1bec5b441f180e207141b28129007a12bca1481ab018e07c407384d7139907c60389173249607c418384fa83e301c40f8812502520c4c01e81c50b960d940d580c7018a0414a1a84af06f6003c2e688170cd60cbc12841f1838a07c4038924b22da0c1c8f48b5683e307c418944d780e2492c8b6831327ae04920cfc0e7033e3452038c1c50a021c3c1c1803b00e2010418385cb09ae0d948bf804700123ff2280c07109ae00ec020917f008e00245d8855289f745b45ab407186ca00ec03844d78092003a24ac36500e34efc0384481ac360e1a197c241065d11be12892e904620d6a22dd10521f20fe488143938816445a197c255065e3fd2137c35904dd0e3629d846511b615c436e950086ff00a43ac434783661dc219bd14d0ac6066cb3f42838bb201c204ec6d521d901c603880f30792003c04e8129090601c407983c9102e167c10b820701aa094422891651d724b6445541db838e15ca08ac5410d7101fe768840f20a101c604e807100fe04542d4881702620104007944127f624ac2e883d90b7e116c424411580fe085c04e881700e204c4020824f22e250a4a208f5b0212175c2e8833703b647a48ef85490229076e0209171021204c4a149441102e093c7ad83372aa20c4416c86d50dba0e9493892fb022b10bc424407f9e0a0272038c09d0082081c06a833d22ea04a48b894351e0a120c0848105020609141258115038a0c141bd835328d6218493882170bae174403f84af0b3e01c46f092d908023e72038c3930a024b6403880511f0d01fe00f80d50da201fc1df842f188e161428a4115847e092c122917102060414094942922ea0cf418881152b36085c0ed94ad05b2498c90b84af1492127448e8de1088e181c200961d2c3d04560e392710ae61b4cac8409d8bb2045404e815f87e203ca08ac09d02be087412a409d82be085c10e85d70ba20e3404e8131015e003c12183c9077e4d14a5693412aa2183cad888b70506234c2379555022a3bbc42e862f23450a0e71e93f30bca4bec77781130c9902761c685d10bae057c0988217043a02b4057824f050651ac35c95a1221a22cc18892e10de21b544588495068e25148b286c101390d1e28880a1077e0e8425487cf09965b4426b94d302fa1a7a141c21d02be093c1c685d10bae085c1038347268255442408283060a1c4c27d8947090629942e3894506fe09ec90d44fb849e325c53285c70ce2251424c84b92a663d6a141c0af02620c440e28282890302bc09883bf074256c445b864d02263bbc2a488c70d0a210404e4347826210e41e483c321b238b41a38d930932120224ac0af015a039c07683c30b710a0e1c19189235a360436988b911de12542c782830c990e360af845526824cf48f481c70ac217442eb8217043a081c188838d001e090c1df93450c1e15bc99d84a90b8e41047368f310f8240ea1c6c0af08aa4d040e38d8123d20354127838d282e17c449285c71fee39b47c7904700a219021c6c24f02621264462892f0b310dfe905838d0a910cbe1288329046208ac8c98615065d057e10e815f01e6) (q (ReplayFast.packedGroup 6 0x3b0c2079038852f18349414295852a0a5c79f465b86ca24aa161c009058508b602b8d6480470314482802280eb031448292e703e63d8411692e100ea202a32cc65904850b0e00c82c283f7196c46740cd838a03340fd86d7295a08fc1c141a18a6206823f2c653271509ce139969a8dbf0c1453746c18776195e32b84ca8ccb002c13c8ee68a8f0d942a3461584a6505431c45e38426172c3dd4393872644641f991248b7b085491045a3849233222bec049288107d602b8452804708ac136826903ea1b7c0118e3b0671118e47d869a866b0d5c49f4333984e17ec61142358a46212a0c8c3630fc905761158333033a2022011c131045608d419c824d02ba07842d1802282c30d940b085c7067a159c36b86e51fa2094a0b0c3650dae1b942e3833d02c23f442be416186ca159c36b86e502c2010c7e8824e82c30d9436f8567067205840ae8191066a16f436b86e50262008c2d185e31eee118ca3d45a383ea21ea2bec5c7067a159c3604067879a019a2b3c22b046655aa231c5bd043a093c24c822b0c290a2e97495fd04a903961b281d5008622e408380e501ce03040ca828b05061eec122857d115a118c18681810caa1992231c89b23b20c4c36a86648517075402188b9020e0914145846289233e741f78f9488d302dc48b438f928e029c09089f285d321141748a6886d316cc899423d847a57cc1c7436586ca33b46d3436586d20d949f38c768863170c86f40cb819610c2201d6c304a501be10e81e5209e51e473a88170ace41bc462800b141608744ff806f1b5e07942d184910806419c8318639124613e48c08635078611a2505c21d1b5e3b3a4ffc8171e7901be40b8f3d00de0a74837406fa0de08746d7806f02d63b3a037d02528f239d44628007001608742598daf03ca456c0558147093e413c80085a300dd27ae0a38e6c93cf29cc52f8a51106a29c2041c0570105210627c92771081271e2d68122938b04c42a485451072069465548618a5e2bba140c2812b163f8c085886087ab055c1ea84112b2923ee35e94e691df23bc47d824b094923ee1e588fa91df23bc4598e5291df23bc1e48f3691df23bc1248e9691df0284034843911dd252601e8e5292833cac25483a10012002c80f492b9daa44c248ad2e9016112460a3849091e71b4c97d88b8915b134492948a5826227122a9c02b212510ae0dd855286cf0d9c69e439388020e4a0d4c1a912910eee00583ba802b005421546418e121902421c6e51255141e0db85068dc71b8c452481b8732251239bc6870e6d013619e804c8fbb081c40d475f8bd647720f7c03903dd10ae003842a863f04c418f4197832e3c1228bc131221913c6339851709e11bb61fe92a68d6b14ecb3d466184aa050412646418cfa577a1e9c1871bc50d1e05c815907a60d1c39f87ad0f8e107c36387dc8bd314e4ae544c59282111c60e44679086111c21d8ae28487175c330423d836206cc0da89648283015c0a0845504790906141830c8283015c0a0823d848603ca0a0c5e91c7a08f42ff81410dda015c22894a503b254fc14184c483b30fc46af414180ae07642f482430bfe119c3208241047a34ac14194bb293e088c0a085c311e611440af91650d6a1b543af46b58d6a157c65a46418e0e193c33780570c81119e2ff82430bd2076401e8d2b08ce17346464467807a51ac2ff823d08ce0c5c40d44678bfe090c01e94bb16ae24d490e846711e518064568b3b06962a8a2d7c5af0c01225e3c894908bc7178c30a473da86a23d2377c1bb06961cf4377489581c21cd448a474189063dea36dc4d916cd0a3614690268d2b179c27c948f24ee006423f86290b021aa49f946918d221a544e346458816416a28fd033205e0fcc81544d785f62faa231d01b208e0a44814428b8c8a0a2c1519026832f02840cb84630a3e091426b451f8142065c2318dc51b460a5c6d544d79962371414d8da2832f147c36d81a9032e0f2426b46db8db61bb40d496c72582191cb5a87408db71b6c0cb857122d2386483f451f8bb2363c6cd83cb032e0f2436d916906d20d946d38b7d0a3e36e242ec0570445202e11682630dca35940f088c88ccb44bc16c80af2975134606284d688c34074799829d20a108261e4902b01ce03b424183c90786015c06a846104120e046ed81d7015e22dc030819f1c81118696c8e611f72202c7df418185060c5a0afc1a50b52057c125846103021734437446182620f2436884bb285222da0c0c1a502be02b4057824b09a2090c0c08131049217f4a3580572d124d049e384610cca225a230c0572aa216a44f5846110365b44a25903089a304c42fe946b0b52015c00783c916fa0a0c268828592060c5a0afc05702be0a1242bc3c901e513462c4886f01fd0a160d284d100ae03cc1e4828489a317f4a3585a9034a015c26886ab06ae03cca5d83c921c61b442588125232e00346ca86af839a451a268c5fd28d616a40d280570262134489e81cd0ba252ec23044d1834a0e5409885fd28d616a402b870701e652ec1e484b108c21744a99930088c316a491b90ee834b069442e885708a21abc35485a903ce346c3518461026217f446981cd244208547d08cc909a23c14a52824c90bb079c68d86a30d5211843578131042e452c335889b11a6003c18684a91f81215e35786a90b52069435184610262) (ReplayFast.packedGroup 6 0x7240b8929d037a2ebc556811b270e238c2888347174d06f606b8b8f02e24a74011899d01720724514803b17561bd42fd861d0fe64ef439984cf161105c65ce80d729de2e3a06bc03b01ae008c4ce8a290372070c1b7878b02e207cc288967d173a06f45d541f3955a008c47c899c82e3008c4ce844b1755035e5148023133a2ea40dc81c306de1e2c3a3802f01ae2e041b68a2900762ab4094811b02e229a47988ba70a220d6c33e968081af2ea4011899d145206e40e1836f0f161d1c3c3873b155a04a408d8f3106ae2ebc0d0853111da035c64e41c386962ab20dec02308ee26720c4c00f04a904162248ba8807728a401d8b8f17562eb4011899d060224dc5d4844b08ee136c5ce83b7174900ee5d58a291a6e008c4ce8bad03921c441c294ef173a0b245848383060a2dd409b8353175e32445c04023820a070c0de95851752008c01d836d061a07cc51482fd17560c8426c8ba503fe062441a8b9c8313015c2288189077203c4116c13b116d06f60828937037a2ea20e1c105038608b45d641c3804604140e194cf145256149b68edc845b008c08281c3299e28a426d936d1749070e01d836d0046041451481c3175a0c5c26d94ed1749070e01d8023020a07cc51482fd175605fc3c587b32b0a2ea40e1881f09b214445d295e324c64db4b48916d173a0e8cae68605083a0f4494941c3820a56145d48447175506f608281bd2b0a2eb20dec1f30076041451482fd03762eac26d8ba5259e0edc5d78505173904160e1802303e600ec1b681bd045a11440a98613007a04148af8f7d047634a4107867d1a120c5a116c0c50c264adc0a9803d08a610e4082915f1efa08fc694867d1a123bb418b9029224614a20dec023007a4e142628023007a00ec0f981c3270a09a41a181bd11aa2bb20dec1f30076008c01e938504d20bf40de812903860db411685110a3619f46cc8317061a1c1c2ac860310665a021a1c2fd025231f45758c4b0e06046c1a583711e620f541ab8c0084d329c446a89fc8387008c01e93850076008c09481f30a9a36940e182691e760b76538811b15d5070e5398aed190a31f417e81a10df205f421c81c284d3369401d822d14ee27f41a7885e845b07cc01d82fd088e207a0f9c02300762c245a78a130e0600f454b822d169a433405081f316a614e40be41f3807a4754866865b014207cc54b8b4f0e06284c4a38f3105e656541ab8157164108b60f98a97142606ec5a78703088e14bcb5487df0f1a4e7a0f9c34b152d070e0508104837b070c0dd8a70819b0bcc16e8a3a8047033401d836d045a0cf40118343037a09a40f9893d067a008c1a1821504d30314970826902825682116c5d90076033411681f303ce4cf424a422d837a03340628269028200ec1b685d5045a486411c823b1b8108b606292e1045a09a224ac36d05c6566ca6595c30f161f6c24a854f17c213cc63f454f89c621844bf449594e227f4297897e88c70fa433e8916819b03340de85d91a6e00ec51482f300ae2eac3818453173a2ab409486050696046caaf8f51087a1e243f783570c2e0f545c041bd80ae0a0a066c5d9145200ec5d793a10f0a1fe43c38801069a0bcc5d58703175a545c2fd8462807729440de803b019a2eb42a78057092a17a22a7c03d00762c245378bab037a07142a780f72682031c50a8b9d087a46a22a7c0cd00762eb42a78a5094df03340de81c514a2015c2d68a6f03ca49745d88daf0bb603bca35941f25ee2532537c0cd00762eb40de8a51043a17a61c295748a9f138c22a8ba8819b00ec0de870f038a3c3c1c18b7500762ab401d8a51023606c40de946b06a62ebc2f48b80807706f40e28a51018a00ec06693bf0e1e3c3c01e838301de4bb4a35824b0a3a153c6658abb02362bc456085fb04ea4092535c6f5276d153eac28da50a9a3cea01dc54f0076010407740cd837a03140e2832100ae03bc0668cf1047e0f6a066c1c5018a03bc8d584950626033445b810d08aa4442532cc8109c6321a364d443190506f65c781bd02524514364933d29a11b262ea83171e5d06f6ac28a650872308c610870114a206f402b845118222b348a2852f0c0a5aa43ea87d923661fbc36480a1293e29a45f9944f0666185a534c3451d951b264299569184e05443644a65984630843808a51159a451402b918d2682028422388532ad2309c364c157289e2fca281c6530c2648ac1d686bb0276140c36447e38fc63de479f4a459a220252420c11b1e610d961b2884084830d94120428186ca0a0234ac3650d29153e1b2854e83030d940c0419f86ca067a455c365115518661b2861885070d94141433786ca0cda520c3651ad914761b2851c92b30d944ac442986ca10a251cc3651e0128ae1b28e7a942b0d9486e4a1186ca2902505c3651bb512361b2848c8bdf0d942f749ff86ca33aa3e6c3650f9924ae1b28cd8922f0d9484548cf86ca387a456c36519c921ee1b28d6690970d9468a456386ca158a1d4c3650751000e1b280028db30d9436c450386ca140a314c3650c5116d61b285b48abf0d942af455d86ca15722adc3650ab504361b2810c90330d9440c445f86ca117a221c365088506ae1b281aa87d30d941f441ad86ca06b2422d38b08ca594a405c3652ab6157a280c3451e6102661b28099046d11de0df86050172140423b4809a08a)))) (q (q (ReplayFast.packedGroup 6 0x15742ff845107e2168ca4f824d196a202c2af94ad03b216f23a7c8d30bfe1d2c4ac80fe852f0f242ae8549005e05040e58d8700ae11441f8874f0a2210e498982970492318a14bca6d02621574acd81410bee09342d8829721c256748558ac929551d3ea3583db038a467c2a48adf048e092c3a686d322fa025c97d8ef71ad51d36125949e8867051c21947239226286a2aec7230e1a1c240178c1300ae0a0c017805724e64e149678455038e1b54a0f8c1301e64d046c0807b015a1d34124855d04451d36125818d0b451c8e939802e8e3f27b487983ef21cd1c6e02280b1005e4ba22c5c58b14ce10fc4b846c39f063e645798f928d83287c2fd8a1a8c3b0f0c263460d838222522f4c0b701c249b498745e7869e1fd22f0c24901110b0e16193aa8b1b54cc6ca4557aa4604a479f45558c863cfa2a8c1e9101a1b3415e42ad855a16322a7c3f51cfd10ce2a784331cad153e730947f1ca11416b34914685cf0b9ca168b7287ff4cfc1ff44f39b0203ccaa886d50d8222da0f6d04f03da4122273c47d29da4602272c47b1c1628ac00981392c5e0b6224bc4331e460aa47f6422da97604fc11644958c721d7c778447786520d6a22dc3e90d0a2842219c2a520290e4e1c9845a8847108c54983451639108e1a58a90883b046c1a58f30858b0b1416682228833432c85d8e830f823d4a17aca0505ea27e2190c257064218320c8d61f083213642718c2e800300040c8436180020d82206c001263d0ffe000874c87e700043a843bd80021c8a1d5c0010e9d0e3600087e0806700cc6d08f90806700dc0198f3286870d0c83183ff20d50d0e1a1904b080a41321a1c4011df109767998f3507ea3cf20c6c8f51dcd03ae31082c118c5022e8cb9068807f43447de829b20ed00a6014893080630e3436a8030806b24ac1f240318da62112000c08b006a000401f8031083a03ac0c6840b10560fcc715418d800200c420e803501d600fc72183f5105638a2075c001006203ac6e383ab007e351c2058d48806300d40008031007e371c67e8e0d1c120fe46ff8093105602c46978043031903ae01a8001006200fc0758cfd1c1a382466683f9010237fa075c00101d6097466f40eb911a00fc20583cd19c100d60008343006a0ef4446803f01d50ef60188057195d0d0e2068001111a00c41a18cfd1a5e03b4073804103550d0e1de888d1b8e526c3c887170686102c1e18e1a877b00fc6e140eb81d60ef220ec031007e343c2058d0c881b045c000888d0aae154425084bb08aa114462543bd99be102c6704035911a00c467e80eb199900060008035077a34bc0cb888c877b371c01a82af1bd200d40008dc7056209146b4418d856235a201ac25d000222341de8197081a371c01a818d19aa0eac69c4035805600d4659418d9b8e126c2aa855124ce52443ca87c509ca199c0c683ab1a86349c9fc82830bdd0ef612e8001081a0ef466a882b031b32cc6e3849b006a22342aa85510f92499c3c8879519b61c5c3e284f927f213948df86670846331c668818d1976085c2f743bd911a371c015949b07561e44933871706860ef420e8d3919ce350a20ec82b1c4910366e3803f081a00ac1d583f524ce5aea206c03f07ea33821dece15105634d2000c0311b8e33f40008ce90756097465743ab894e15542a896b3293500060188001050e342a12ec3cd11190006018888d1b8e1164000421b8956086a105c0450b56273a018c031007e22041058411110d082e0188dc7007e2204105840f1115082e105887d12820ff443f421b82125232105c5550aa2103c4458411110e1224b5c87b90f86082c25788910562220cb5884e51112199c10d88848417103c445921911060ac40948890831b155c2aa83aa806300fc10583c91c1a00c41e18e1d007e371c24d94910f220f3438b818c84170f246e3859d0aae15541e683c3081e33346fd8053074e1e8c3cf875d0e3e1f141fe8dff0416120c24f8489092e2fa46978e051c1248542c793ed291d082e2aa855109ca5ae427386671c0a051c6ef8d2f102e35a4a4c820b053636443f38dcc831b0d0c67040018aae1554685848f24ce5ae4000802b0f7232bc38d83c5074e3402044c1f1005d00fe017841d1b8e33cc01f82471ab602246db85e7011636cc206892d1b7d022e1e4888c81130fdc1fd8db31b7e50bc15888ee807f33cc0a08d9f0bee09342198db7011617843d387a50ece1c6c044888d007e155c0c686c30aaa154422a845118ca0fdc12e8db322f60ef46da44338b6236b444685570aa2179c9f98fdf08aa11444888ae12c86305220ecdc70492092c6ad82ad1b590ee6386891e86e3057c9a243438aae1554b56426988a200ba0f9c1bd21ea40d47358f8d00b216841df917700a640b20e1ce831d02102472441bd879201620b8c1bf2ce504160d9843281af26c44d489db13aa14c4ae5403b9452035c01d82f3171d00ee08280d7145200ec17b85831611041606b810502e23f0c5844171955a2ebc01d81712a762ea20b8ca29007614c497887d5109a46cc1a98a6917010416514803b020a2e3c17e85d91611041621c8023133a15d408240d78046267406b8ba908922ab4011899d0156035c5d4852f145206e408d817101be061c8878701175505c65148023133a14bc0dc87310fb225fc5d540d781ae2e3c5148023133a) (ReplayFast.packedGroup 6 0x2dc40388b2916da19d41a481b70aa501c619785a30b4e169403884d28b4f28741978b71154220fc4ca45a5865e134c1a9832f16e22a8425183511e61168e19785a3132a134c1a983da8b4728741978b71107e2a82197caa10ac22db419783570b4637cc2d28b390b4e520444e834b24fd169e2d18b6d132a460c55045a58b4626541978b6d15424bb48c145a38b1a51ac59c8b6d11d22a822c6d46b1b790cbe59485610b1a2ce4a3589951542055c1978df08b1b2a840ab8561065e2db41a084470a5e128c438455b82b2378a2a9c52d26f1143637b937a89a7154c5b68b7116722a841a781b509a614e42fd850c89a72ce42698d8b1329134e59c834f25ea10e43c287f907b2237421e8b63168a14ec1db84d28aa72db45508b3916e22da450e834f088e0bcc49c450d9f5a4ad2251ca1d02362a8223bd429001a1cf209dc057018e4a3c09d813f01e10c86190962e870f0894954437d8bf629aa194d1f123b50a26303844b016e229c06f87330fe60e1c30f86fb18890226508880e809328141798ad6801b0104024850d0112003477841a58bda17c422f409d8b720a6c0c7400d8082011c286812901120944256800d0012001c0d285f309fe459469494b1089e14fc04e845f005a0fa41448c0f06a60c5c32c8310813b01042868129011212ac02384ad001a027427780470082002c0048fcd0652128c07f837d26dd02762e98903039a1c3c23b809c834b01042868089009218e2044c1a5011114360248041001231744918d7504d23502277c9190396436c7cf44ad8cc21a5a243c2911d5112169a38f69093e444a065c905019500fe286803e88ff16b42a385da882f195446443a1901611fa1a1c6f50bf621da140c281018a147200ec675102a0072143c5fb0dea18f41a188050c2e1b1414343438c7a1b3436396711c690a1e8f1869a82bf055c9b840eb81d61d8a027ca4d218d00a683280291e6e1efc0af804b118a00a40278f3682bf51e482580291ce2526c3cc872902be3fec2a99031118a010c64d82471de1057e0148f37053a408410a91b7000e1c54027c2a9206100a6014815f0b66011c1d0815f06860a1c7fd804f20c6419424184ad095e417c8308625288a1fdc38b89dd22b90d0e83280290cce205c818428798e200a20afd06502be39c4014904b29361e6439488172062154c6388ffa82bf51e4014404f8bc200a60af905f0052121c2428287209500a67cb8029121e40c2014c04f0b6e0f3c1a1904b1f2e33dc3cc875d0b4e00a47384343842e470c48e404f809e0a1e9fd9060809f41947cb8f5d02be013c28884b1020e44c462e404f82be417c7cb804f20ca0f2c2d28e71054e40c41438ffb077e414c4aa89dc850f170c0eb85ab0092085c2c6855b246e200c3278599288218da027d0651f2e418c2d0815f20be18941e58e71054e40c4027875b0ff651143318287005300a47fd4287842e43c2027c15f20be3e5c1e58e71054e40c431287a10f7a0efc829805328aa12fc4ee902108ba0e9c7fd81070e2a13b427784171a2e0044027905682bf057c143812b0685057e2d181090b1a00bc02b80f302be44c22d1d031121e3e5a2c6c02f00ae16bc141855a8abf04a48a28f2e8a1b0b6c0e596e085470a8c1508f3e8597025c04440f1916e03c2101c96914e6294496d8a5e833716b42de4103812600bc1f5406183ae064c03082030432068c081848d058e08540cd82cb1482157c286917118c5157e45b96488207080c0c982190346040c0778215058e1436103802f03e5040e1018215058e03d4081917101e9080e2e1806104060b2c92382c70346157c28685ad0efe1c6411c874b04d914362e1850c8abf170c92e850d80c2080c16582c71231132e190826c88830c0417e8c830bb22d3a1f8d03d20720fd482243af9db246fc74a4395903a064cb4485410aba485c651432d87864db2018c53b00610a5ea8581291e6101d63e88074851b1c1c451405580aa110446b424d87d20cb42da41d9a01a0c5a0e5c2a705190506166810e812f025c01781cb283e2b7c0a08057034a15740ec82490b62091ca4f93f30c1e09320ecc02f00ae07643a6809707e2072ca0f8adf14da05040d2835b0b520f241e193f314c233bc1cf8c63004a04a20ecc02f07e205040ec424d94c2171c217904283b309340cb8c62812f0fc401781cb14da015c13481a50aba5a1c1ed81c5233e092c3a686d50da645f4a5d80970a1a0f241e184cd004a3dfa0e5c3f1039504e609c85ba839717f4017946b0bfe015c13481a50396092c35286ab297607641e484bb09621b442a39435024a16346a0800d0d5e0eba0ecc1cb048e04a463141cb84d206940e581d907921284017946b00ae157414b85d10b9a3bb46cc89e6852f12841ca81310bfa51ac2ff88d310de1754265941d29760a5c03144cb8b460eba14bc4cb0b1a11c417185e483b3072c0d283c90975072e0178141039609340af865a83970f240178057049252ec09881a50aba072c469921d0b9a459c03141cb8b1238fc09885ff22c216fa0d2c02f039607640d2812883b300bc02b81cb0aba15342558549283e2b7c2d489ad17ca065ca4f41cb839604c42ae802f00ae11441f882970bfe1aa435181a50bfa151c0ec8695283a52ec37489530e9d076614b81cb026200bc02b86a90d4605040d2854711a6)) (q (ReplayFast.packedGroup 6 0x3c6c2ea427b9196352c6dd421986b6451c13d892e80b700e402d8219010511961e688b30aad00be1e6802900ae0f3401784650aaf0f2c7784465879a015c31883c7120a00f403c8d2d03dd0ffe05c86050c1909ce07f86ad07bd07b632281ec823b15fc3ee400584e600140948a1b169e2a7c08e8b3705e63cbc18684df16ce169c4c984d516b24db41db8b43087e595c1e183bf1ec509ce54f800504e653521aec165121a1a246c392c3075a4592002c00516de169c4c9835d16ce2a7c41f8a1a800b0d745b383ff166e1c142d38993000a0cf41ab8557153d0ffe1ac8005800a11941ff400586ba2d9c1ff85a7153e14fc5b081590aba22841ac80050f35157654f85a713262cdc3828de3067a589c33f800519550ffe1ff8a1a8aaf21cc59343ff80e2540c1aec169153e16bc2d39387166e0d744c98a1b0372155c05596890aba0e542278b6116b22d0c0ac813501720d2c1ff45af8a822a7c2abcb6f0b4e264c1398b371276286a139d1e914360d642ab811b06a62c9c5b781c90b4e264c0d9967b0a2257c49a882731631155e08d8b6f00e2155c69d84db16c200c45ac45a79436169c59b85af16de2a7c0d885b10b6e2d9cac2937723d201c4593833d0ffa00722dbc5a7166e16c454f85af16de286c2db8353164e57c42718b192cee01c22dbca1b0b4e2cdc44d85a48b632a7c2d78b6f0b4e2cdc28885312a1a2d9a2d7c5a728d62cda2d3c5b11a262a7c2d78b4f06da00f42d885a708a6150429d8be716862dbc5b087f129d21d522d8cb671436138c2d380708b5f286c2d384e100e1169eac28b670b621c1450d81bb1142169c5ac800f0b5e05a47b68565067a1f7c356878d27422dba2d8c2f3143516be2b084390276512a2d3ca1b2b0a1b6a299c5a725e9149e288833d24fd0dc6a54844715090ba6289821d09490b2e007802e83e3269c071844505d1025e02b8180801f0b2c02b82831472003c1b8809703e1003e00782ca8927491ca0984928597015c04b92c705960924057884685c70b8c031432f94b2046c56a42e38a66015c29388570dca468496780570ca6197c197812905c514ce09493f100ae1b948d092cf0ca6197c293832f05c5149e36a94b905064d32171d62b1b320b8c4f34521a28e0182261c5e3000e130a20dc53911f10f4e20d80dc8687194caa440db80da036a147c35107a503d607a828f054e0d0a151c2a30e31142e9d18e9a850f0a1c0e493bd007a348c8f48353067a1c4441791690872115428580a7028e046c57885fb005e39d2285c121023e27dc50385330bf64c1440842879a460e1416d91e9067a0724388882f22d210e42858121023e281c1438a048a170b6c053811b2a0a0a1c578437d836602ac1be44ed9af200ea232c13111d50f5e50784db166109f60df844b11761b1cb1b426988a62cf20b4c51102c609f468983d702c609f42888169154614841348a9a82d30f5c0b185390a4605a45b243d782c61dec54b853916a505a60b1827d0a2205a4134d387152627cc2d896bf05e625dc54f92db089e2a520b4c16304fa144429c899701564e1c3008a1f167613b42d7899709b601c4b3e8b470ca22dba0b1c5110a4e16dc29a81691bde2d341eb8b350696286459a8163132202ac6828b6703064afc94581870f161d1c13443d78b6e149c0b485111bde14d45a681630cfa16e20b1d46b02c509a608d817282c728640d8867d113e142c2ff85fd02c60f5c327824b007a527caaa86d882c728640388dd308ca058c02b82692681142e50c81b1051a01c46e9850b02c61196232812e82c72d04a258b67166a1c0c50c816502c658341b9878b0f6611946a683d122ca563c98792831619142e02b828d00e2286433e845108ca4d04285446588ca55b20b4c5b70e12148c29a855d142e2d2c0d8956f072a5a249398b6116662d5421c844f131e0d7409a8b3f015602e43288169081916e601795dc8abb157432045b78a4e144454e85b713e659f4ac29387152a25dc5498a9f05e64b6a2dbc527153a1c24288807113e649d49c3856d089e2a7c5498977152a0c0618092da8b6313b42d884db00e1149e28885610a5e380c293867d0b6e5a049ab45b793e600bc33e84d915321194473850b1a9a1b948d08cb88b632a640188a9a8b5f2d940188b5c8b4f53a494c43d38dee0f4c9c845a589c601c22c4c79d0621134e1578f2c852b0a546f54037805600dc72e437584660dd2156c2ad2275057e1a2815e89471a1c62c41418c5e0502234c44d08d110ae37d9194868f10fc1a342a385461dfa1ddc0190cc9039607295e4803f1c0c2154015803e0eea009c013002907e62c481f888f3120c23c414382860fa2243c1310f5d0c3e224830e86eb164c39b43478a460d1a05fc1cb017d0b3617986ee839b174c0e6419f8082067a04ac095059a09321a1c29105523c62147cf3f204e0a3c07a432f85060c520fec9210396121c75d41b782a607f49b24071836e01c45b4832f161e0dd48b98994865f287455081b109460cbc5b881b725da2db41a18b2886eb2a841978b7127262db2197c07116d220bc0dbc4d315422ce41a58b3900e22da455081b5036e2db438183750f160cbc4ca917911f2194429a8b4516a2168e2279688865f01c49678b6883eb3eb4b1c41b780e22da45b6844b087a26540fa8b4480e32db42238aa1065e) (q (ReplayFast.packedGroup 6 0x3b7c02783eb218a2f6c4a083cc8147100c4a080a324ae3cba051c027028e028c7708edb0f8212fc029843b089251641d344038806102420390ce88073b942028ee28147102485d80a321950fae85c8edf009e431492b84a9079b3cbc05190c2878f0d3450f43a1acae3c7424f8fd48523331415482911e590e5e08d8ad2872708ac69f438facae441c24f8f62861756642e194d70026110a12ac8310e1e476416585d3061609541394373a0d212dc04042738806093a12ac37304aa0e3c165830b0262069448191e904e50e3e25d84a10101095612a88171061095638791d90596579412a4373909a0b2c0f2870f23b21c6c12a42f598c645d4277421f8252087a135c77704d5012617a82fb0091006e00d8972866f3a241f5853f07c50cc626a84e113c50c9630380b7063b1134306411f823e5602171c0d1086d0b3647c85f8835700340d5428582ae2b5a0f9c3812895069e021894e80cb1764a9e8c7680bb170c0f4821500ba069c0328205058a13ba032c2cb03d20854103805d034e07dc032914703e64ffc1e7820908aa0b8a0f4d20700ba004ca9e922080c34fec310405d842e491c00388c5240e0b04a14862080270174009821706b216042bf81d70509004e009858100c250dc2d684ee80c301842d68e4080c301741ac85810afe075c48182431b7901762eb805d0b5a004c2c088bd0b5216b412a82c70b9619340cf95e480bb16b42d4825525d2017403081e928d60b320f4c02f0b5a07a4166d2c10c9907a62e9818080c315fc00985a90b5a0954127941700ba0e942d596ab00c23df42098c7707d501862c0857f03ae0b5403089031b79017600985ad0b024dacb55943700ba36f4720405d8b520e949e740138b020d5c2d483a50cfe15fc65583550b5a075cb0a8255049e069c1219247240e017400993ff01da0cc40c08430802716b42d4961503ae15fc2c08243248e0d5c12a867f195656841aa85ab002646940f4858d050f0c5c1f541e98b5a16a4b0a81d70afe1604121924706ae4ffc12a416b939646320afca51148e0d044fe40d786ae4c62040c28701022094143836d14a2035c040816b0252046c1b68a5103d20c2c26c815f169107a6797836d14a23f4c26c82e117bd05ae0948aeb06da05ac52840818252035c143836d14a20204575816b823605ac7978fc30bb22d320b5c11b0616057c5a6408181ae0a1c1b68a5103e21c3c03e831d02d6213454b806d03d200ec2818adb01021cac3d68421074657ecb3f41e9816e181c226806d0c1905ae06b807d02d6130401d416b83d20c7406b812906da29442c192ed02d60e3c2808b2082d700f403e806d02be39b40b58e6883d30c7409480d7050e0db452881f100fa21340f4803b25da0b34184815f16a507a61b68a5102522134226821902520db4528830916a601b47e18c7903d23cba18ec0d7050e0db452881f106a60cf403e844d02520c74560835915e219d42a9431d80fa0db452882cd063a0d64603431d80fa1c0419e8872859b113497887d70e760dcc9dd8bcb02360b8409983251e5e0c2c59040d7850e0db452881f113aa25f418e89db0252319c1668f31066e274c1a980d706e70c1cb34433786da330218ec31d0cfe1c3c0948c670b064bb44c6803b1f8607bc18389a91c225a1218ec9b112fa04a4633834506b23cc214bccbd01010a1e14382968613046c5784297852e0e12166c35112f90a5e094882f00fa0b3414b89da859b0c2c094882f06da294403e815f16a60a5e16585fb1e7907a6183830b1352057c58a407d80fa00140f489d714e6348c094815f80da252206cc1e9184601f400280d914e5056e29782ba80fb056c611807d1906057c642882f19a5057e14b807d82b6308c03e8aed0b0654ec4268c8518fa0d4ca708c0282b70b340ad815f052f1a2c36481291a463cfa0afc15b19061bfc53981e913ae2bb46428d2306960a5c1ab8c0302ae057a0adc31d190a0a2c5398aed061204a46918be30696056c798835718050c765398aed03d224ec4eb42e7816e4cd215dc1c110c901f694e81e900fa275a0f4ca7303d20aec2208c22857707a45398fc305f60aea166c44114e507a61668c2322e60b3461181c50046095ca658f67277e10d4002833717c607a469181291e510b3653982cd18ea511c53995851dd10b3657682cd18fa24a417384c50f1d0b9e228813a859b015c49481c708aa0f6493992cf09e50aee00293bf19050a2e0948d231e5d036657689d701560bf44eb81bf01b21cc43c4834b06dd03664eb806d01b2062c166415f815656520adc15705e606d41a5813304ea0aec1b986bd0d7e056c0af42898d7a1b1c30f427b822616d210fd523071e3cfa10cc351108107c628386231b2d07be0948c671e5d07b61ab920a820707248cf40e3828e3cfa048c35923e90206222920480f307b41cb405b85b64b72017c0570796241401788b3079a0f1c2ba846500b600f411085d900f257f4696808103de040c048856f072615b40c9931b03e1024602b83cb079a0f1c232802f00b600f411085d92bfa040c48280791a5a07bc18e857501221c2429e854127da0e8483485d48123015c1e583cd08ca00bc02d803d044222cc10f85d90bae57f404081030122023c696831d051615d411e80a1120a086413d855705ce269c14480e28aaf53b416991750e82) (ReplayFast.packedGroup 6 0x3c1e48439023a0cbc08f88930aca1f548d9945f15b217ec64990f2823f0e5c52b411d81ce03b40d58f3101761154acd80a10092003c21c8f6d1a8a570c3c5874702f22c042fd90448113142c044409b8b1e039c04d80ed035602b405780bb00ae047414188c9023e451c08787ce823f176408ec57f009202ec00783c904e617cc11985c707e1026e2c380e701da06ac05680af009202ec00783c908aa026c1278499045e17cc2e388c319260e4204dc57f034d022e00783c900f1022608f8f6d2289017602b822c80930124045809b01120b6c05d811d1b7a01d41e4805700ba088a024c00f01160e9404d865f011202ec08e94a90872115454280490a5e23fc3e987ad08a20b6c6de80750ee2015caae81e30472352c1e8930f1265022e228811d0176022402b8dbd05b6557404d813900ea022c00783c928f60b5c16a816306ae24447da95a10946090a0b1c4772a29026e04480bb27ca31da045c0890176003c045809b228e173c63b409b801e022c22a8925001e022c1d28131011204a416d80bb0792015c6de85d502720b54834919708fa573404d88de8117022405d811d228e0b6c6de80572aba04e42ea835702520f2422a808b0cbe449a045c08b05a9047604482db0e0e241c04480bb0bb231da044c4510111026ea3d916f07760c7c0f084868113026c04480bb001e10e41749165023a1ae4ad0824f0a223eac0ec846507c20f8c2bf919c823b0ba48b2808901760f2402b811d02c61c1c0bb82410caa118ca4e958f001223144104177867a0d5c21c8f6d22ca02ec007855f051a06b40bb416381120474174809b0176015c0c0833d08723db405d855f06ae015c0b183d50a7e0f841f1857f00121eec3ee43d5801e0f242228ed8823b0d5c19e82e90136022405d800f0792015c2889465242e118c369870703b2058c76c91a5048a0472174c00f00ae02ec102818101120f2421c84310c72207c0cb8441228a1ab4755849e82c702ec22a959b087200140b196a91eda1f5458e8a93141e46cc5344205801e0f2425e409b801e0f2402b828301363a5404d80570506003c1e48511040a0ba4222914085d3026c288820500ae0a0c00783c905d210dc8a042e989560ba2102c0570506022405d843907a9026e8b2800f0176022402b8283040a4a0c04d420588725194ad085eb0a220cf41f08f6d0a7e157a04dc0570506022405d8439040a144404d93c702ee119629f83d5903e157a0bbc0bb08aa003c1e48057087246fc1f18e4f04a650d419e8f2f1eda051c0bb420580ae0a0c00783c908063b62044c45507aa022408b8d45040a119400780bb08aa015c0c083eb1c8e11acad08603079210e4755849f129a280488f8a56893f09143104139827a04e2235c0bb00ae090400781810caa0a341e48455097622b44e244658792081400784bc888b091410442058112045c1ea83c9210202ec02b9277088a0a0c10281d8888b10ec22891be8877003c0de408987aa003c1e480891e5e50d40cb91411db214fc22883e281130f5405d800f0792115402b824103021954383828d07d6391c21d80890ab249dc22081970c71110600783c904b9022614687070d4e12ec0cb9435011110ee00783c90d7232ac7988197286a13fc39343eb86ae23da1eac00f08aa015c05d82dd03021c1c71b8357023e04a41e483eb1e7a308403e8c0115d61c0c1ea43eb992e047c2a2901704b90b760948f2f023f047c16e42df85e623a2102c4512cd906a60a394930f2613a209fd349028503be015839a80ef151403b854c8177071405d8f0f277e095407780e71b5e065c1a9851d0c4103be05d9687038a015c077870f0cd606a410240bb838a015c09f80bb176203bc97b8205801e0f2431c413f81760f0c09f820526da039c57280ff038a0f24505917101d2212c09e88b6840b36bc18982df041104fe05d83c3027e36bc094820526da0e7c18980f4840b1154031413f81760f0c22a80572976377422a94b90daa1d6205dc05705060f2422a80bb027e08141f5854909610fae102813f079212c4a5c8205027e1b4c0e28057087652eca4f88190a1e08141e4813f017612dc02b917f07b60f440e280ef018614441e194b90daa131c19e86f108aa0d4c00683eb1dce292422085fb0285110622a8a4908a2003c1e4843900b2353c303861702861fcc3f587b30ff24c3c64c893317fd10ee1e48437832e12da102c13f29721b5c36980572aba0f6c007820508da11ac121843709fa13e42fa88e5047e52e436a80572aba0714a5d80ef22fe0b5445c81e1148110de0e283c900ae12ec0cb80ef001a22ba102c0572aba07141e482050976065c08480ef001a22e2102c0bb08aa152209fd4b90daa02ec228800f0792115409f820500c618742388543075d081609f858f017652e436a83db0786114400783c908aa015c031861d099a0e7c23894bb0396150c1f082451fd504fe02b955d048652e436a83db0786174422a806326da1334a5d813f1b1a08141178cf0869b0d3448544318792144403c44218bf631120d6cd5f2505050e54093af14a9030605680c122fa11ba00ccfab01360f8c93b8427035a004400c8142882717ec0fa4403a06640ac28f840b283a40d218fc131116e198211bc1a5063e08da1f5c00d11e90f369a091ab1481028e21f932c809f27940e180a32172))))) (q (q (q (ReplayFast.packedGroup 6 0x136ac28097001d00fe063805700064622007c00f00aa012402b800307b60714b4391ad23120d648cc824b01124d048cf80c1018e030c05786d50d3e119c08d803f031a3cbc17d8198807f015402480571482158c0f9400f80aa0124007803f004602bc056807b011208ec07380e905160134797832f1606351404481d5001e000c74781e50bb2013a026c0490006013474790a9095e101485340e9888e3ac481440e780aa012407383dd14f9039e02a80ed01ce03a420b40ed80921a7c17994d281d3054c46d40e786e20122072c05700060f3a03dc2f5004501962d685da807f00fc02a804900ca0dc202dc9fb0242297a027c0550092000c524813b0d3e138c0cc403f80aa012401f82dd088e0a2a01fc00f00aa012402b8003009e1a7c23394d302360d2c797943500b602249a08337286a0124257857d025600fc375840507da177202dc0030d724fec747404f801e0154024804f075a016c3568191149201ec1a5844715e901ee00183bf1d1d013e007805700060f3cb6895b7073a1b5c2f5804f1146464202dc057000603cc04482f480ab015c00180f300f6015402181d5038e015c00183d9267649c436a955101ee114c6c088b901ca27349a9865680ab01ec0f2807b2b0a066c1df820700f616cc0259585011247d40ea81c700ae000c90c955101ee17441ec933b24e212bc25488b90daa1b4c13f805b0b8e026c80290a5213e0154736407b81d20e1407381d7038e015c001933b24e21b5403d83cd01ee22e41dd835b108d03a607381c700ae000c9a084d11429039eac280e901ce217402b845300e20124270872281cf03b442e80032c525a3c40392730daa551c07340ed8046000c07681db01d2158402b80f1059616ac1df83d924ae082c797841910ba10cc36040f181da000cb1481db10ba304c74e40ed80fa03a40248057087a088c13440e980ae0e02073c05700060b4c16b813d021603c206cd5db172d035652980d925b6313c52f401ba1620cc400d8968819f434c14d9078819b063c15f82b12371031601c80828177497c97740a382521552045c1b50d3a14cc1a783fd1af502260018057048a03ca03ac0cd14a20b845e740678426130a031c0ab0145017624584891e7d012600180288047015c0798003809202ec1e484550872019c00180a1032e566c25b906900fa008c338848118422b345288853184d000e001805d0cd6195405d85d9022101760078057017606041e4845500ba022c031808b00ae02ec0c0808900ba115421c9147150a52a403a8771023a02ec007805700060604044914701160b1411180c50792167c1e1820700ce03540cf90691add031616785208117017402b80bb000601240c080892aba0f2422a84510116064c0d194bb027206ac8a38dbb07be100a045c089042a015c05d818107865574ad8808b01ce03b4122819f116e1234151408b801e015c05d81810792016400186e501120854970805d0176012422a8439150a52a43b88143069a064202ec05701760604044955d00ce01741e184c88113019c57283c3011201742644089801e015c05d80030daa06046de86dd08fe0f2422a806380c6082402c4067819e031407380ed021a02b405780030c5a015c04481d51b5e08542b58dd500cd022602480cf01d2031405680bb08aa043c6de8bb1011208242a6808a821f000c07480c501ce03b40d580570446050407a40e9819e02ec04b40cf800619ac00186e5018a02bc07380ed021a033c0fd86d50ca60ea431689ff03561b7400783c900ae5574074823b03c6193c84085f481d3194c32a80e91481033e001862d018a03b4073865313fe1b9436a83a90caa06ac05d83c9061a31dc8408204818b000c31686e5009202ec0079599019e0314805826d25c208bc2e485ad0b31033e00180bb019e1954335810f022331dc21d410f8bb2033e00780570176060406780032b3252ec37283c908aa10e40879147150a1dc4a54865f02220476330833d12160642088c2150b5a0b4487584e71c16465c2518e3f2101043e0078057017606040de40cf8176003c1e48dbd00b1026e1ad85c71e6101e6512811b1551000e001800f079218e4024807908aa4cc42a6809b079212da04dc0790006012405d800f08aa11dc04d845122ca049c129409b80f2003492580bb08aa003c00180490792152406792c91051022622883e480f3000c00783c91245000e04d81110b1e03b4073811d021e012422a80bb00f20d6c11f857f0996164c3438367116e000c044842f048a00fa04dc09b023b012405d807906b608fc07380ed0222163c2bf84cb0b261a1c1b388b7000602b405788b110960cac4c08ee703ee17bc0454003817601241ad845500ae152409381650c32043c00195a8822301e411f80bb00920d6c07380ed03560f2422a8057022215242a6812702ca1d24425813910ce043a088c079047e02ec024835b01124644045409b8176015c120408980ae05943a48d3f109604e427d40798136039c07681ab0a2604c405680af009202ec00783c908aa015c12088b1109602242e381650a92464403c4089815e04c405680bb00ae0904458884b05b6039c07681ab0092003c1e4845508723cc4044811d0a2210bc25c816502220e4208ec0e701da06ac79880af026202b405d8057048222c4425815105b61154acd80a10092) (ReplayFast.packedGroup 6 0x7be024802883cf17ec52c41df838a07ba0e8d06900e9073e0c382ba836b079c874418f8ca606d2097c0f109c603b207ec8fb1e2503ae185900a81ab10f409740cd819a03547de82a11f8d035615582a5214d0336791829f1e5d006e06a801a810b013c103822d048a0b2c1108217010a167c039c0731e2e3e447cf8e5d1f062a343e44073ac564b640394085809e176410b8221045a09140cf82cb03ae01149f883c9077e00a406680cb1b3a08143ab826304961d8c15f84db06fd01ce7378ff904520dfa027c08500e6067c05080eb03ae01149f883bf079200a406581830a7615d4b44804f087a0012075c08501d608b412282cb1b3a00cc0ef875b0f2e58ac67b8f0281d7021401e822d048a06f478b8f9f01d603f40c78f8281fb3e4472e80511f3e25443e440eb8596075c1e480cd892200a2042c245019a3e7c12282cb019a3e742ce803d1cba08b478b8027047e3e242ef8073037a063c7c181d1010a024c7ca820b1f3203ac07e8625077e073c7c9420b84160fd47c841d1848a00f406681bd00e608fc7c4822d1e2e063c1658f9d05463e44075962d0bde4fe2075cf91071239740758f8305963e742ce85df03a23e6431282990eca1d4c0f5876d1f2a0b0c25b803a85333e4472e879701dd063e38a829d1f1503360de8245045a00f406640eba3722bec253818e80e700f41168245037a0a6403981d701d60b2c16a82d785a63cf216ac3c9005210144ef42d3856241ba075c2cb1f3a3e6c1fc8f9480e70b2c03980cd1f3a102c7c840cd819a1c5431040738942413479d8f9b1ce6388c0a3807301d644b214cc169045a00f4122819f037a0b2c79d8f9b20d639cc2d08299028e408c259837f1ffd0b3e482838a8007000c48a42c580060dca151c003106d07c600181f083df000c0f740818006020214dc00321310a2e001871a8407000c1014283920a2912140c0030b1508f6001823c84ff000ca5b4243920a090a04fc003013d09e6482912e84db000c2834269800614220e6c9050399099e001882684c7000c41d424b80061b82120c0030c8d08de00182668467000c23a422f8006454a116c0032bc9088e00186228427000c8724209920a33ba00dc00300350816001863083f7241462341f980061b9a0fbc9051b0507ce482865c83d3000c63341e3800620aa0f0c0032581076e001877483b3000c2ca41d780065b1a0eac9050d09060e0018182838f241441c41c5800650120dec00327fd06d648293ac835b241445f41a7800654220d1c00329b9067e0018d2c833b000c9cb4199920a110a0cbc905116102c600180b0831b000c4b44181800625c20bcc003130905de001898882d7000c4d94163800626ba0aec003130d054600189628287000c4bc41418006266209fc003134904f6001899a8277000c4cf41398006262a098c00312cd04be00189b48257000c4ba4127800626a208fc00313b1047600189b68223000c4e9410f80062782086c00313d1042e00189be81ef000c4c840f380062572078c00312bd03b600189a281d3000c4b740e7800625aa072c00312c1031e00189728187000c4cb40c1800625ea057c003130502b6001895a812f000c4f74089800626aa03dc00313e1018600189a080bf000c4b24057800626e202ac0031379013600189c08093000c22b403f8006270a011c003131d0076001896c801f26ec001c00f00ae0a0c007801d062e003c00e830d004602b4057803f026222c432a8055009a0b2c02480570006231c12781a500be0b640308477196e303ca0b8f311cda457c4ab405f801e0b2c01f8023118e093c00180572682007418680ad058208dc2e1800f003a0c3416082cb007e008c463824f034a19b40988655015a0134024815d04c6117c3cd85d31206116c34281f9085e1c7a01fc01d00be0d6c01f800f061a000c02b80232aa222a411f93410112195402a80610582170ca678cef0b560392030c00300ae5544011804d00920b6423b8279116e56a41d8806080bf00fc00180572aa24d04044800f003a0c3432a8055009a1c1c1ab81e905b211dc8cb805f025e388c25a851a80bf008c007801d061a000c02b955100aa07a416c84770112013402488ad0d4e151c02f83bf0b5656a4460860b00c3119c34f811b2376394a02fc0890596015c00180e515f6171440d403f801e0074186800300ae008c11f9341067a0134acd80a105960b6c024816b250652b40a982c129a6119c34f833b02360d6ca32851102f646cc3c2836e803b000c02b81c5255600fc02a8023003a000c02b91ad038a003c8c4819d118e2854711401da8d6008c00e8255176246940988023009a015c00180af231223cc8ec401d801e008c463946b009a15342a4804908ce00fc0018057235a071419e837b2aa24d046c08a15015e0d4c00e96770fca0a0403089cc803b012434f811b0362003c0cc831309c6136c09f805f003a302201fd46b00f61444011804d00ae000c04b80c3007e223c06040c3809a142a04bc04d085d00fe03d8511009a00fc4a580c2807f013403d803f012e0122061c02300ae000c060c0af115e462204bc43d0a7231a203dc00300ae0714955804d009214bc233405582d20124002844700920134a2580c700ae000c8c48023000a028459a8a19153a1c0c0be404d800615d4026404f967e2a545a3869d1659)) (q (ReplayFast.packedGroup 6 0x1dc24b8f2e82e72b5c06b95c717f63104026837d188a02ac0d981ad06be00c46178a5b026a046c0b9873f077a02e42d18c18835b035c1428bfa82270b2c227912481af075c0b286890b361c2429e94f901ae07b49e385fd0bfe18d40899165035a0a0a0ebcc410842014a0d2ca3f01ca0c9451041718cc60bbc1818a3c82df2fb41758a888293250c1354123982e10fc085410d80da043208ac1a51761038e0258ef0819b146419440b1887220f403685d902d1023e02582cb12450236025892280df17ec10d4069884a49dc29e80488097014c03493fb079200a4204806f1d2e012c0338ea680974fec74b804b118a3b041548ed080df01dc9fd828b010a318a034c3c905aa00a4204840503ae3b32033c2b100890196042822d094900b60168513048a091c046804500b20aa4047402d80d201bc462800b043a0b2c2d682730dc6019c03288c50016087416585ad04e600244639479079e18e43718843059617bc49183e5089e109422f824d115a00b2032c8c7043a0b2c2e08065092a117a037c04500de0abc46382cb04722022037c06f118e023e799807f881e3a5a034c04502e21184148824500de103c1b540538596086a022c05320a201a42528c630596086c207804480d3014c2d680692d8601fc046c21b00de091c2894069a8f2014c10e82150a26363403f82470435014e1e58e7700d2012c46280770a263b441238053079210240144069894a318c7cf82cb05ae0f240148409008b02147684041926a000e0018077010a0bd201cc06902c1004e03b824e8007000c02080450072023416582a500ee004c33e853f0d6e47cc47383171b7a03f479780cd028e0ecc0b790ae8027000c020807719920a94047857f00260c5c16595a100ee0d541379666811f000c02080450072002c04682cb054a048cad0808f0e160c4c14d887b2bb1023e152831680070b2c001408d8596150438482a504b21adc0018009008a28448f483171b7a3a52001c00300ef09140478077049204541248245008601dc0478209033e02c4046814901c600a410295a10fd1038e021820901620234ad0824101c5052681e8149207a086c1f783f10052568411b4149843615041fc9042811f09240478043048a0524124808f01c7010c11688c501c6082412e40e38542082425e408f8492086c047822f032e0f24014808f0492086c1e58245045a038a117c22d0796023c1e480290426092410d824501c5084e22484470301038e10982330d26038c155421393d63cc20f3c1e714b9065e54385fb1505023e1e4824523d2092410d8daf0476010c01481d70162023c0cb833925fe1a0c12141978b8e0fbc81e41719bd60a54269902682bf065c168414984120fc203bd2190492091411d829300ee05243488a7702be02048f48a6482bf0a4c1248245047601dc0a4869114ee2bc4116841d184d0526124824504760a4c03b80430a9a08242a591e922a20fc203bc043045a1ae4ad083a506d20a9403e80a1033e08240de8c33114a23c41f8825d0076057c1b1807723d214f411e8c05045e1bec05b8149028a05c42068213159901de288807d00ee14a4a33822e85274864116962a84970774156877d0526409a10dc053005e39d2029c053043616ac11683c924ae3b3c014840720d5086e10d806f054d086e1258f3c80a7086c02982a79e7a0b4c7ce4053a0de413c10d8f9d2936126c3c887170f6e0a9c81a822d1de218e449182dd20ce18941e190551e16014c25f8217074e11742f7857885bb22d4128421ba09e0b741168ef112460b8c837949b0f2a1f14174821b20cd0ba603783c3206a41540a686671e110b8e24d906e85c3111c07442dd9e7a01bc125d035055241ba109c15717e9055605b815483c714bc1e940b5816a03820e1c03d01f9058601780fd82c23a0407e83c91cf9058607e8e7d05963a0c21c83ef0386075c73f40fd81fa0b2c74140fd81fa05840f1854e81fb0e6407e41618732058473e840f1c92010c1fa8e7f0413024c05841619e5e39841588e8481fb17dc72740db8de6036c36686c70ffe19a206dc6f30c3e1fb43f588010ff203f204dc72f0e561dcc8de855080bb0b2c15f404f809e5afc241812907921282027c209090604a48a2870d0bb2013c04d854b038e0584335845f061a184c272805d1e71026e386804f089e45a40c985cd0ba617642418129228a14f40ea809b01b605862af88d118ed036e2e985d90cd6117c18681ad0c26381c24982d8809f17642e685d30a22120c09491450426013c29e81d50496157c22f8f3f02c2190c01f83c115b2036c52e424b847a3bfc17b805f13f2293c52c80ab0585013e2ec82130412120c09491450e1a152c152804f0abe4f3432a8a36809f1764165866b009e245c66e83c900520a0426a824a8413120c094914505961c3432983b70bb2174c2e682090a96245c15283b9061a013c9b683bf19b90826329870d0a7a075404d83e902ca159c104839f077e58aa109c177165a084c0028a93017218140d9812110da0d1c85a8b32839f14bc05581cf1bc5082e05c820a858702e47ac42bf8e0e071c35842ab9cee0abc72942a585961ab214fc611067e0d2c560429999ae04ea045c5230115018e0d9806284c7184c171423f85965772037c2cb00dd08d643c80548453111c2a942218362396a105c43d0469) (q (ReplayFast.packedGroup 6 0x36eb028a5c819f2a4c06780e507ae036c59a800b167605dc00283b700622cb459980e78ce6082a072c0cf165e138450740db81ca108c06d40e581b60cf416580e70025036e07282cb0026036c073c177000a08ac58381690651039600280cf01b60d5c54981731675036e58e800501b605da067c00501ca2cec0bb80cf163a0df454940e5819e2c740388177000a002c1528b35067a036e38088731525033e03880c716760d5c15240c7859601bc002401d803a145205fc1b303620002056ce3f286a057a051cfb7017e3992045c1cb019d01a60dc82c280bf106c3f98813250d008675e8a4e803b00843f94001800203940c080e9088e00a2000c0010116028c02f80e5009202b413680db030203a44bf87d30ef201a400e923302a2054c1a083868147060407280e9088e02b413680db109e03c2045c08b0146031a045c08b025602b4072826d01b60604074897f0faa46cc3e987c7059601a400e82a507d60cf40a886ed28c5028e000805f015a03940c080e9088e198c0894001811604ac02d80c70002039c0a8400181ca0124056826d01b60604074897f0fa61f1c3ed870100d2007433b92a72a5e0f4422c80a30002098c07840e7811604ac068c2cb06a9022e0c080e501d2111c05680db0bf6022c424815125da059c06840e5801604ac04581c90e2245a4005812b01165a4c005812b030201a400e80ad252a113c098408b80d20074056808b00bd036e034801d015a146429280e9001604aa068c223264a0602051c64b0c9203948b680e680d3060406882e100d204ac05180ad00d204ac0688439030214ec9ae96bf00be21d406340d1831a03a4034812b01b603440e480190e22031c1c1919f06a60c140a88c9101c90346056806902560d440c080d1035a03c206dc0ad00d204ac1a8818d01d2060406880f101e6036c0d6c05f0bf64aea06dc0ad06a2060400c80c705f2539406d418d830201a409586f501a203c405691ef25e105ce31e886280d3060400580e9088e05cc0c6806900b606b2034c181001603a42238173031a02b402f81ad00d221420d6c4dd018d0346068812b035a0544056800b04da03a40c084470a5e25fc0b987d510aa06320b9c00b01d20b2c056828d0122017c089c1c50f1d03460b980e901a214ec051c18d03d2028a068c18102e603a42fd80ad0a72034408981310c0a4e1c02f823d069e58e2068c0ad03020a042fd85390c2603440c086f5015a054c95b82252aee05420b9c181088e02b42f3805f015a4bb4a70815082cf181c0784105800a1bec1a8863d01564e4c1be810502cb2c2c9768b2282b70064005821e823f018c39a8f1481b718f406d41118cea0d2411441038a7e1adc47340fd8bf6325205acdbd103d01ae03580b4819302ac0ad409b8266026a048c67d0a7e08fa03ac7030c0e1da44064069867a0a9202dc359054900e62fd805280330724388919f003202148f4401980964e1c2ba94ef05960724388803900b60064012405b8a7604a201cd3870aea53bc0e487110036006427c82c480370b2c012400b823e006c2b494c1001500960258638801701a4005805b1e5e00e400d811f07920b2c012870920d219bc1b28cdd00360b2c29e8025033e024419a850508f501a601c800b0036047c1e482cb0a7a15a401287090dca41a44678629084e067c66e405b8072047c00d83c9059614f4012870920d2016c37283a50cd628ac32f83590621016e00d853d023e0f2401c800b05961c2402d83c90d6619e41e184788073002c08f801b07920b2c01c806900ea016c8f4407586b20e92034c11f00360b2c0058025007201a41e48511062201d419e805b0cbe044203ac2cb0016009449f829f1e6101a61e482a50cd6016e04288ad00d2337201cc00b004a3cbc04880750ba9002e005805b0122047c227802503d24514064803900eb4f3432a8074819307a48a285d50071016e08f83c92c55002e08f801b0ad204dc16d811f0786113c01281e91a46006c1e4853d0ad210e4384823d228a164496d86030c0e13b4005906914be046c56d400bab9a28ac46786290b120324005818e8073348c01c80fd25b6051c02d40138026094a00dc2cb00ba4e1c081801b042e0c5a00dc05d270e040c08f8709089e009409482db062215c40c992170d62519416c867f04f616143f1801a82071c2490b86b10cf619e49e68243023e113c32083c9075e1c240818dbc804b0b2c2a087090d6219e4451811f072a0f2401241118baa01f411e811114a6059c22582cc823f012c3849689025218ec2ba82cb01c6067c03b811f054a02141dc866f08f619540e88e40823f1c24165802f0aea5a2431d80e300ee04a41e785c1023e1214834838f074257342008c48823f17540b286b30a2e19ec2eb9191050d044608f818d09b604420b2c07700fa02141ac81df0baa112c1078ed281af05cc622804d18822b5c06b93931731035e0eb8173188a013462080d7187a113456b92f10faa1ea4298871308420df4055841517f63b241e8868902ca4e341c9804904fe3ec404a936483af05cc622804d1882035c61e844d15ae02844298a5a82430484295417381ae30f40268c4115ae13045cc8173035b0594a27417398821c040268bfb2b8e21ca06bc0d717f631040268ad706fa311429e80ab2b8e05cc6128535024204a47518f31010a) (ReplayFast.packedGroup 6 0x15c225800705960154178805915620c6c40f803b0a2200d202cc00700ae06fc381805505e20ddc3c5873308961e3c14c80dc80af001c02a80610596086c2fd813f001604ec0a1844711a9015602a8b0d0016031c58840559412169402a805b162205e40028a8f0a6203f202ac2cb0436001c0bc8005089a01542fd8b1080ab0b2c1528527057d014e23480a10a22023a026c04b005a318a01fc03f18c600fc021c47709dd00fe2ec85d3239e012c016401b83e609e200bc00502de0c0c1768a3e8023012c02c400f84d2086a004c00109b2043a003c00f000e0024aa1803f0022006c0e08893019e099c069804d0a1a1f64398806b00a601b426c915901c230a461688fd014202a400b80b3016e17ec1878b9107a2010a029c00f000e0024aa182cb00de2962004c03f0022006c007800701a601340048a5903ce3252004c0110036070400780d31126099c2b287d90fde1cc43e987c70fae1dcc00380cf00da456407080a10166061c0c580b7001211640298c39186a2e4caf188d900862f443668d2905d606d415e400986860022029d26509ea0a24621404d84ce07ba01fc00f0022006c06782671126385c026828f015600fa026c1c11126385c2b28ad515b217ec8f788d915521b1c930833d2902171a00dc01b001f004400482cb054a0134060835702c6055c029800f04ce042c38082a5067a052c08d800080a7042c38082a5067a0a341338121023901360048011059601340298c35051a01f426f8a5880a70b2c0298ad1051a2b3426f89f880a7113438082a5067a073a026c0090022001c06782672b360a9419e8357009a2b540ac8519015649a40368a58809b1c04152833d00ba071c28891db0fa647bc3bc87ad0ae6156c55f8aa9159646143098d09157100fe8ac8a5c802f4f143e987c70ce60fdc20784f1252e005c043848f112d006e01f8039021500460088007019e3bf402a816100da295a008c00714ae0b6c00380550022305405c94d30036076c61d80cf00da046c267830d09ee1cbc1d1873b26da053c09a8c2a8023006c0038c3b00aa004461f8eb1009900460038efd00aa033c52b806d02c20c3400d8009054a0d5c5fb95e300ba30ac11a81350021013637a844b0bf614e402f401b800e2b4a004c009000e5342004c009000e033c026801b00a6018c0008a4f00ae2bda031c0cf000e0024026801b09c6014e02a8a570592305200dc04d000e033c00d80551ba6295c03684db02c230acaf18314803701342718007009a5694004959b0036000402b897f192a47bc0298a2480af14bc4fc40538002001c02695a50012566c00d81e70006014caf183ad24460c5435d83d113f214bc06480ab2646061c77186c7064e5702029c007032101360038009019e013452d806d187a01344118ad68087184c165915f0d7609041e283e6806b000c046402184ca04f200ec1c103c50026620810b019e0bfc0048a588037001c00d82671875006e133800708960152008c73904410026036831702c1001e00480070016089c008801b003a00846228c37009a039c60c4021806a02542fd861b0fd61fe4350401b82162b546218c17186a1d543e5873100c5004600483b7089e0044848801b009a015c26d80008037112c76480ab159e2b5c26d89f88023113c005800700120b2c00d82a30022152c3c08bb12321006e049804b128900460cf83b703c20a8c07f8f1a8013001c00582cb0e1a0044010819f037a006c2279679018a152c00481e105460f3c42d80d68013002404980d70195006e0038021037a067c03b8011019e012c00d85cd00a6080401780430701014e00880210e1a001c0cf804b003646fc1658077008607346af874325a1010e04280428037002c2a5847b0a6e006a021c00b033e45c425d8f730c9900d606a812280430b2c010844f01c500760608ad515b22b2c00e8ad08043001c0104025805e0f3a010c00b0596009416583e307c200242bf87bb08dd006e08e8acd015601f408e8c27182201a4528401185961c3400383b70ca6245c01280110e1a019448f40118ca6001c38683b7122e01dc00d40078596014c1db803100220024010870d0ca603c400394792432010c02380351299001e02983b700620084329870d0022002400382cb019e00bc2e985cd03aa1f341f4808301ae4db4186838081af0f0c1df8944810717342e98fd913a211c4190402181b6035a008c053076e00c404180d700220e8c00580cf01ca03a4379800114b2079c010408380a600c4b57801107860b2cb5f8a6309f22512008c0070106014c01882cb26da00449f6830d0016086c6cc81e681b7036c06740119e4a11cc0fd400780a600c41db80cf000e00441da818f01ae036e074800114b227e4140811f149d035622580d4812b00fc08f8c1a80a7033c11e80db00a6042c52c8ad5185a01b404a84d500f902560058c4302161c3429d86b52cfa5afc0ca8c17087202e4031872b0e5a1eb48d9890117f24a4c9e883d122ca11b42f4841f1b0e34fc5cb8603012a09c2029c0db047a002c06780f1007200fc56c8c3100da112c09a80dd0e561cc43d6805309aa0ccc29d80f32cfa306a079c03f01721a041e8929317fa0d7c0ab83f281e3002c16581e70435036e00582cb01ae03c403780da81e3296426d8c2c81d3138403e811d05923042072d57114b9)))) (q (q (ReplayFast.packedGroup 6 0x400e8a19089a05a493f401d803a47a40058021800e0f1c010401d80160cf400e8007004300040df8a1f000a1b040b4844b03e900760058a1f000200141a989f306fa2832009c01d002a004c50c802100b601c401384dd014d009e00280010122285c06689f28043004c002801d1432088c00a860711b2287a009c015000202dc00e82cb00420d6409b8013035e0894013844b23ca086c3b587db0e66037c20880ab23b62802013c05b002a000405b8a831512280c22486fd0191008600082cb00422a0c5458449004e00c61a98a4b29c2280a013c013044a21345448a8b00021124111850d0faa46cc3e991bd0dee14b44358869016e280c38e835100aa009c05d80a502321b1c15a805104bd008600082cb0436065c2fd84c1140d007600580190e2207241658001003a4ddc1c291e9060a02146bb844b0052086c21485fb148615da00ec001001600540028a1f272627ca00ac015003a4ddc01a401d80b200745cc80210076138402f402180b200745cc801500162e6c31e8b97144a136c5c88031076e00f200ec059027a2e5c22580150016036400e8b9b0dea28940dc8aa90042013c1be853906a2015401d80691df61d145c987ab0a76428c949405f80b2289202ac0ab0a720d440bd403d97261a645c6401d80b201e200ac01d00c6005200ec01500b200f409e8b970e02007419e8357155221cc034403d80c2007600a806f002a016400e8b9b054a00f200ec01d00aa213400a805f010500560328015007601645ca801d00aa21346b9406580b22e54030c3530069005602c8b95006a0d4c00e805500c20e0c36a8137178621341658013046228bc55882192852003424e80151e49018602c8b95006a0b2c1aa8059172a2ac40c9801d00aa00d41a9884d010628bc5e18d3b17720d7424e405980ca01ac030808700b2050c55a84db155e0edc1808aaa80b3019402c8ab1010f019403582f300c205fc3c587330e8e01640dd836d0696046c043813b089602ac928809e810f0194030800b011a021c076408d801601ac179806109b6023409f8bb7076e4b6c5d1408d90ea0182043cd8b1791020e02c8bc080d70194030836d0ee200045198059145e002c51a85fb04f9016601e805880c301840358bc700160b2c5df8705010600ec04382a5051a2acc19e855b1775021e0358bc7001600f45df4083946201ac5e3800b09be2efa035c06b156501be345806280d728c449d806080c7019402c403580d200d4035405980b2018a035c083003a015451a808700d628cc5178385060a01ba043ca310002006451793bb13e9020e0058a2f00b601aa037cc91144100d6034803500de020c0438bc9178604fc0dc801d00aa2adc1c28157060a2dfc13a8361017215d42278ba2810f00d4037808300d2007402a800b05962f0436f835916f6004c13a8ab1044a1c941a293b90645020e00e80550032160c5e1406f80ca01ae02f803d00c500d6034806b00de19d400e805503e2020c5588035109a0cf4114408380d201ac037811106fa04ea037c061177e2164559406b80d201bc00c8bc50de601aa037c069003201bc076837d156901be37a806900d7007402a8385060a32440a08aa5037234ec3d884db16f200ec0188b7680d32a9c0328b8900d201645c38b8b144634ec26d8b8509c22e0c018803a80d30194005803d170d019600e85d900a9018e01a8bc8807b0194031805f0079018e55a8bc50e0201945cc8a3300c604bc165811b09b22ed41ac893702062ef428c8159228501960348ab506da01945e2406989c628c41b689f500cb1dc44744063889204ba02cc03500b1017e01a80590dfa04bc1658359002608942718a3113ea1374226803b012228b494887d30ef2017c1aa8a2280bf0d149544035806a04ba02bc4e3000100f62718a24806b00d455a84e313e900d60e084490a1a1f543fc8035007a20fc519403d8bf614c43504035978a138c518401d840e00d402f80570032016c00e8bc7007a2f0c4118ab6803b007401c8a30803b081c02b82cb00be01b4037803500322efc37b8449003a2aca02bc05f00ae081c01a8bc5146601b40dc80631782002c5e486f50bf60a5ca778ba080c7015c02f8bc5146601b44118ab480bf015c103803501da006409d822300ae03b4103803500b604fc00c813b00c223643638229067a095202bc06300ae081c02f80010596086c2fd803d0016138c14c405f840e012c03180570cc600d4484821b0bf600f4005805f06b20a6430a8003126d018e331820700ca018c24e95e300d20c4c0b0406580ca018c03584e3088e00041ff8a2680d728bc09d82c9173d01a6103817106060bb40d2406580c6531c51840638cc6081c01a82f900c628c426d8bb302c215d4196831280c70b2c037800b146a002c5e3813f09b60b245db83b71745017e068803480af01840368a30807b04fc0368a34806b001c01a800b007a015c02f8a351b1627d202fc03500160b2c10d803d000e015c02a801f00da1e2c399844b0bf6037455b403d806a002c0038057037e01545e382cb00961be410d803d14620bf403683771cde1e2c200840f2da900d6003805505e2015c01a8bbf0892001c3c78ab2806b0b2c10d85fb006a001c02b805504662f0c01480591792017c17e8a3480bf2f0c11982cb0436207c20880b1146901662718a34806b) (ReplayFast.packedGroup 6 0x124018859f00560e2424d949b01021e44005800d288250d447081ab024a00ec16788ab0212074c313802d00ba4554028800903d615ea005c2c5232e1882003c003000e04a4003800f000e08b400083530016012c10b82cb04a2303c02b400b80020d4c00380ff286e0de4241800d00960b2c2cf80390436012407787910f6e06ac1899429024a04248b6805b07862f64216802907de0092003c4a50002001c1ac80610079001e252804b096e021402582cb00020d4c8cb91a71132103c02c4001805e00040038817001d001e000800d067a205c08b82db00960b2c00586630bb2005c003804f0436012401c80310c06076401b949b09361e1c3c187910ec21dbc07c80330c4e4554345868f0d1a00741ad838d0632001402082b904ee03ec080812d0956008a005c001001a205c1658317042e175c23b9429286a0c4400d805506ea0d6c005822d04a2089400f40178ba61734335819908be07dc1ad400180960b2c000821d0b3e085c10380728003000c252800305b60c5c003833d03b21e243f787870ee6198c02582cb0b3e017c022803d009200e43108017028e0a740d4879526c61f14275870500420b04000805500a605b443382028043012c319918108be12dc301807d030a049a004c00500120082030c04528da18f4ad1863f0611002612b80088027095c009400184ae000200ec01d249900560a4801480bf00741d0405d803a1b0a02dc01d17a9016600e859680af007475c4055919a0052029d365002901468e28014809f00746ab4049803a3e42020c01d042100f600e8f16807700747c54039803a397201ac01d1f1900ce00e82b2806300747cf402d803a3e0a013c01d1f25009600e8f94804700747cc4021821a2a0a00fc2db0622498c0fc8a49272a064200ec2cb003a007c0ee84ee803b009400e801f03ba0084116824b0046094408a82c7004e0de41a9809904c206aa013c5c3045a00740ee80270cd603aca148200804f007418b4025803a0012011c01f005e077404e4021803e0774310401d803a081c025801f03ba072c07a80a325b20b2c24180bd2b12008200ec01f04960214165804b003e077400e821a8043007c0ee81fd0116103c051401f8096008400f81dd004607742524023820e45c40c4402183ba435400fc4770042021400f402180420b2c10d806700fd00860ee8f02803f0774631401d9bc2103c48d401780663c0cb15839a801f08b4256400180020054004800704460b6cb1187890fde1c0422391948007012c40b802c800300fc0018015000a0024003800f0002007c3c487ef0e0215840ce9194801f00540048607044600142268591016e11343038075041a0c72004c009002e000c544805b151600041478a028013003c0048017002a088c002806d003a016c01181c3060e1124012401d801e15845244017801e00242248007001e00540028017000202dc50180010e0a032200bc70502aa0022007c015044600140078021002e0074003870505fa207c1bb85110f161ccc02e82e700f60684057401d802e008400780150446001402d843500460074012c2e70e621f6404d850d17dd008e17b8004802f0054001800f000a088c010809705ce1cbc3b9872b237a005c3d6936d07464b2c1d68c6a802f025c002801717da04cc2a840218872158410283ad0096009200ec05b086a095403d8089015e0d4c08d85312b9605aa007c001089215840f780031512000400a82cb000a578c51f800f000e0adca4b82e50436104440f400f80b62a2c01882548007138c0078663002a15840028003149227240ff80170e4228fa001c00f0046299c00a8001016e008437e86630ac2532c00e80270142000c15d852d1515009e00a80210dfa0b2c9528026803b198c2b0802300920072013c609000202dc111825b2cca4b5c3b587db07f61592011c00f0cc6158452495e3062500862718212803b51e40f289c6801f003c2268056801f088c00a860708564c943f984e30e66014c0004005800a00e40108aa3004200740078b2b068a008400e800f1656055c01180c3000a2dac3808de2801f008400e8023018600145b5800f25da130400a401d800a1bd42fd800f004600740d38183004e20b400a837d25da20fc5924027800a17ec07b884902ba4bb449380148047003c010801d003201c401380350a7615d4227803b017e008c1348105000a2d945a3820b0ae60d1c0ac80b90d961ed40a283aa804700840078027006a14ec2ba844f007610e428880050046030c5b28b47015618ac2b940238042003c00c8071004e00d429d8575089e00ec00286fb007a4a140028023105a0df40b2403d800a04e4416837d002a4bb458f403b800a2a8c54d9285152900d60ad800e804f4e1c007c00f003a001c0dd8021000a00d4944878b004e001c00e81bb006a003c00281690896104a01ac0210c01009e551800502d2112c47c400f8596003c010c01d0016060c010800705e600143818169004e05f416f80ab01ed009e003881f153900860058183003a069c02d807100424d5c5ab893509c6046c048816901ee2d7c0558159068e3b240ba8b4105361d140db873125e60052010c05b0016010200ec005003a28643808021002627cc9768a0d02ae37c40004021806a009c19e82a5004100d600380050002007450c844d02d202d2013c007000a)) (q (ReplayFast.packedGroup 2 0x1400182cb18e201dc000803f0022451c02380ac8007000401f804b006a00e402480310056199ca4d849b029a1e643ca87290f8a13ac2b08003040e506c01383c306e200a2002c0010099000e000803f1b7a00d2000c02f0002012c16580070cc6095400c85d91fa619ac2e6835306f2001400180390436) (q (ReplayFast.packedGroup 1 0xfc02582cb001201dc0cd8e3f23fa005436781290da2004c288801129b6068c19484d6801300140008042800f001423b8005000249742774003805e) (ReplayFast.packedGroup 0 0x50006001c0008385040e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33930 : (runProg 6 (evenMask 217) (s33930,get4 s33930 0) p33930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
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
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h44 h76 h78 h86 h88 h90 h100 h102 h108 h116 h120 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R (R Z7318 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z966,(R (R Z4917 u76 76) u78 78),Z966,Z966⟩,⟨(R u38 Z1936 38),Z5689,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6540,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4144 u78 78),Z7584,(R u100 Z186 100)⟩,⟨(R Z1282 u90 90),(R Z5046 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,Z5849,Z2135,Z2135⟩,⟨(R u127 Z3162 127),Z6822,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4532,(R Z7747 u122 122),(R u1 Z426 1)⟩,⟨Z1413,(R Z5189 u78 78),Z1413,Z1413⟩,⟨Z2330,Z6067,Z2330,Z2330⟩,⟨(R u63 Z3272 63),Z7001,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4764 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1655,Z5447,Z1655,Z1655⟩,⟨(R u113 Z2527 113),Z6226,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3613,(R Z7172 u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R (R Z7494 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u116 Z1016 116),(R Z4953 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2002,Z5734,Z2002,Z2002⟩,⟨(R (R Z2885 u24 24) u52 52),Z6603,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z247,(R Z4242 u120 120),Z7635,Z247⟩,⟨(R u26 Z1300 26),(R Z5071 u78 78),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2153,Z5868,Z2153,Z2153⟩,⟨Z3203,Z6895,Z3203,Z3203⟩⟩,⟨⟨(R u26 Z478 26),Z4652,(R Z7817 u122 122),(R u26 Z478 26)⟩,⟨Z1467,Z5251,Z1467,Z1467⟩,⟨(R u38 Z2356 38),Z6118,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3325,Z7046,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),(R Z4810 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1763 u102 102),Z5486,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2548 49),Z6308,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3649,Z7215,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R (R Z7516 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u86 Z1111 86),(R Z4989 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2038,(R Z5750 u120 120),Z2038,Z2038⟩,⟨Z2982,(R Z6672 u122 122),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z328 79),(R Z4358 u120 120),Z7665,(R u79 Z328 79)⟩,⟨Z1369,(R Z5131 u78 78),Z1369,Z1369⟩,⟨(R u44 Z2193 44),(R (R Z5976 u24 24) u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3234 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4694,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z5288,Z1503,Z1503⟩,⟨Z2386,Z6146,Z2386,Z2386⟩,⟨Z3452,Z7095,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),Z4857,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1848 100),Z5504,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6388 u24 24) u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3725,Z7238,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4100 u76 76),(R (R Z7548 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1167,(R Z5030 u76 76),Z1167,Z1167⟩,⟨Z2107,Z5830,Z2107,Z2107⟩,⟨Z3068,Z6752,Z3068,Z3068⟩⟩,⟨⟨(R Z378 u24 24),Z4468,(R Z7696 u122 122),(R Z378 u24 24)⟩,⟨(R u26 Z1397 26),(R Z5168 u78 78),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u44 Z2258 44),Z6023,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3255 127),Z6976,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4738 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5304 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z6186,Z2454,Z2454⟩,⟨Z3510,Z7129,Z3510,Z3510⟩⟩,⟨⟨(R u86 Z902 86),(R Z4891 u120 120),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R Z1918 u102 102),Z5634,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z6467,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3765,Z7270,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7352 u122 122),(R u65 Z20 65)⟩,⟨Z972,(R Z4922 u76 76),Z972,Z972⟩,⟨(R u38 Z1940 38),Z5694,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2826 63),Z6555,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4164 u78 78),(R Z7596 u122 122),(R u1 Z200 1)⟩,⟨Z1287,(R (R Z5054 u76 76) u120 120),Z1287,Z1287⟩,⟨(R u44 Z2139 44),Z5853,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3166 127),(R Z6838 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4542 u120 120),Z7755,(R u65 Z441 65)⟩,⟨Z1429,Z5215,Z1429,Z1429⟩,⟨Z2343,Z6076,Z2343,Z2343⟩,⟨(R u127 Z3293 127),Z7012,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4773,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5452,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6232 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3617,(R (R Z7188 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3990,(R (R Z7501 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R Z4959 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2013,Z5738,Z2013,Z2013⟩,⟨(R u49 Z2929 49),Z6615,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u38 Z260 38),Z4320,Z7641,(R u38 Z260 38)⟩,⟨(R u26 Z1304 26),(R Z5091 u78 78),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2167,(R Z5872 u120 120),Z2167,Z2167⟩,⟨Z3217,Z6904,Z3217,Z3217⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4662 u120 120),(R Z7839 u122 122),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1478,Z5256,Z1478,Z1478⟩,⟨Z2360,Z6126,Z2360,Z2360⟩,⟨Z3359,(R (R Z7054 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),Z4831,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),Z5490,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6356 u24 24) u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3672,Z7219,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R (R Z7523 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u86 Z1121 86),(R Z4996 u76 76),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u38 Z2045 38),Z5818,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3024 63),Z6719,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4368,(R Z7672 u122 122),(R u79 Z340 79)⟩,⟨Z1376,(R Z5137 u78 78),Z1376,Z1376⟩,⟨(R Z2237 u108 108),Z5986,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3239 63),(R (R Z6952 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4708,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1510,Z5292,Z1510,Z1510⟩,⟨(R (R Z2398 u78 78) u102 102),Z6163,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3458,Z7100,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z794 79),Z4878,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5508,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u113 Z2635 113),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3735,(R Z7247 u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4109 u76 76) u120 120),(R (R (R Z7556 u24 24) u88 88) u122 122),Z141⟩,⟨(R Z1176 u88 88),(R Z5034 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2113,Z5834,Z2113,Z2113⟩,⟨(R Z3093 u52 52),(R (R Z6793 u24 24) u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z390,Z4488,Z7710,Z390⟩,⟨Z1401,(R Z5173 u78 78),Z1401,Z1401⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6031,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3259 127),Z6982,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z681,(R Z4744 u76 76),Z681,Z681⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5308,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2495,Z6195,Z2495,Z2495⟩,⟨Z3536,Z7135,Z3536,Z3536⟩⟩,⟨⟨Z922,(R Z4898 u120 120),Z922,Z922⟩,⟨Z1923,Z5643,Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z6495,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3826,(R Z7282 u122 122),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R (R Z7400 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4929 u76 76),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u38 Z1944 38),Z5725,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2850 127),(R Z6566 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4176 u78 78),Z7612,(R u65 Z226 65)⟩,⟨(R u26 Z1292 26),(R Z5061 u78 78),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2145,Z5858,Z2145,Z2145⟩,⟨Z3194,Z6865,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),Z4624,(R Z7765 u122 122),(R u65 Z450 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5221,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2348,Z6096,Z2348,Z2348⟩,⟨(R u127 Z3300 127),(R Z7021 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4780,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),Z6255,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3632,(R (R Z7205 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4008,(R (R Z7505 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u86 Z1057 86),(R (R Z4963 u76 76) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2025,Z5742,Z2025,Z2025⟩,⟨(R u113 Z2955 113),Z6631,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4340,Z7646,(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1308 26),(R Z5098 u78 78),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5958,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z3224 u122 122),Z6908,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨Z1490,Z5262,Z1490,Z1490⟩,⟨Z2364,Z6132,Z2364,Z2364⟩,⟨Z3395,(R (R Z7084 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z759 15),Z4842,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),Z5495,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2574 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3684,Z7225,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4076 u76 76),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u1 Z91 1)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z5005 u76 76),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R u100 Z2063 100),Z5822,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3049 127),Z6731,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4440,(R Z7684 u122 122),(R u79 Z346 79)⟩,⟨Z1388,(R Z5143 u78 78),Z1388,Z1388⟩,⟨(R u44 Z2243 44),Z5995,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3247 63),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,Z4716,Z618,Z618⟩,⟨(R u26 Z1519 26),Z5296,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6170,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3464,Z7107,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4882,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5603,Z1871,Z1871⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6416,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3756,Z7253,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4116 u76 76),Z7567,(R Z164 u36 36)⟩,⟨Z1181,(R Z5038 u76 76),Z1181,Z1181⟩,⟨Z2121,Z5838,Z2121,Z2121⟩,⟨Z3124,(R (R Z6799 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z401,Z4500,(R Z7717 u122 122),Z401⟩,⟨(R u26 Z1405 26),(R Z5177 u78 78),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2316,Z6040,Z2316,Z2316⟩,⟨Z3264,Z6986,Z3264,Z3264⟩⟩,⟨⟨Z691,(R (R Z4748 u76 76) u120 120),Z691,Z691⟩,⟨(R Z1628 u24 24),Z5312,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2503 u108 108),Z6202,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3572,Z7150,Z3572,Z3572⟩⟩,⟨⟨Z940,(R Z4902 u120 120),Z940,Z940⟩,⟨(R u38 Z1928 38),Z5655,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2744 113),Z6511,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3830,(R (R Z7293 u24 24) u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R (R Z7489 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u116 Z1006 116),(R Z4933 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1978,Z5730,Z1978,Z1978⟩,⟨(R (R Z2881 u24 24) u52 52),Z6579,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4188 u78 78),(R Z7629 u122 122),(R u65 Z237 65)⟩,⟨(R u26 Z1296 26),(R Z5067 u78 78),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 Z2149 44),Z5862,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3198,Z6890,Z3198,Z3198⟩⟩,⟨⟨(R u26 Z465 26),(R Z4638 u120 120),Z7801,(R u26 Z465 26)⟩,⟨Z1447,(R Z5244 u120 120),Z1447,Z1447⟩,⟨Z2352,Z6104,Z2352,Z2352⟩,⟨Z3319,Z7040,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),Z4800,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R u113 Z2540 113),Z6288,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3641,(R (R Z7209 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R (R Z7512 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u86 Z1107 86),(R Z4983 u76 76),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2030,Z5746,Z2030,Z2030⟩,⟨(R u26 Z2972 26),(R Z6652 u122 122),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4350,Z7653,(R u15 Z309 15)⟩,⟨Z1356,(R Z5116 u78 78),Z1356,Z1356⟩,⟨(R Z2187 u122 122),Z5964,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3228 u122 122),Z6915,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4684 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,Z5266,Z1497,Z1497⟩,⟨(R u38 Z2368 38),Z6139,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3433,(R (R Z7089 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z763 15),Z4853,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,Z5499,Z1809,Z1809⟩,⟨(R u49 Z2608 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3699,Z7229,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4094 u76 76),(R (R Z7542 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1141,(R (R Z5009 u76 76) u120 120),Z1141,Z1141⟩,⟨Z2083,Z5826,Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z6737,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4456,Z7690,(R Z374 u24 24)⟩,⟨Z1393,(R Z5147 u78 78),Z1393,Z1393⟩,⟨(R u44 Z2249 44),Z6003,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3251 127),Z6972,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4732,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1541 86),(R Z5300 u120 120),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6178 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3489,Z7120,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4887,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5627,Z1911,Z1911⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z6448 u122 122),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3761,(R Z7264 u122 122),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4130 u78 78),Z7576,(R u100 Z177 100)⟩,⟨Z1273,(R Z5042 u76 76),Z1273,Z1273⟩,⟨Z2130,Z5842,Z2130,Z2130⟩,⟨(R u127 Z3151 127),Z6811,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4524,Z7741,(R Z405 u88 88)⟩,⟨(R u26 Z1409 26),(R Z5183 u78 78),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2326,Z6060,Z2326,Z2326⟩,⟨(R u63 Z3268 63),Z6994,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z695,(R Z4753 u78 78),Z695,Z695⟩,⟨Z1644,Z5438,Z1644,Z1644⟩,⟨(R u49 Z2522 49),Z6208,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3589,Z7159,Z3589,Z3589⟩⟩,⟨⟨Z952,(R (R Z4910 u76 76) u78 78),Z952,Z952⟩,⟨(R u38 Z1932 38),(R Z5660 u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2755,(R Z6532 u122 122),Z2755,Z2755⟩,⟨Z3847,(R (R Z7310 u24 24) u88 88),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R (R (R Z7319 u24 24) u88 88) u122 122),(R u1 Z9 1)⟩,⟨Z967,(R (R (R Z4918 u76 76) u78 78) u120 120),Z967,Z967⟩,⟨(R u38 Z1937 38),(R Z5690 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2806,Z6543,Z2806,Z2806⟩⟩,⟨⟨(R Z188 u76 76),(R Z4146 u78 78),(R Z7587 u122 122),(R Z188 u76 76)⟩,⟨(R Z1283 u90 90),(R (R Z5051 u76 76) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,(R Z5850 u120 120),Z2136,Z2136⟩,⟨(R u127 Z3163 127),Z6827,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4536,Z7750,(R u65 Z434 65)⟩,⟨Z1414,(R (R Z5191 u78 78) u120 120),Z1414,Z1414⟩,⟨Z2338,Z6069,Z2338,Z2338⟩,⟨(R u63 Z3273 63),Z7002,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4765 u78 78) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1656 u88 88),Z5448,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),Z6227,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3614,(R (R Z7174 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R (R Z7497 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R Z1017 u88 88),(R Z4954 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2004,(R Z5735 u120 120),Z2004,Z2004⟩,⟨Z2912,Z6604,Z2912,Z2912⟩⟩,⟨⟨Z249,Z4248,Z7636,Z249⟩,⟨(R u26 Z1301 26),(R Z5072 u78 78),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2154,(R Z5869 u120 120),Z2154,Z2154⟩,⟨Z3211,Z6897,Z3211,Z3211⟩⟩,⟨⟨Z481,Z4656,(R Z7822 u122 122),Z481⟩,⟨Z1468,Z5253,Z1468,Z1468⟩,⟨(R u38 Z2357 38),Z6120,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3327,Z7049,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),Z4811,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z5487,Z1765,Z1765⟩,⟨(R u49 Z2549 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3651,Z7216,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4038 u120 120),(R (R Z7518 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u86 Z1112 86),(R Z4990 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2039,(R Z5751 u120 120),Z2039,Z2039⟩,⟨(R u26 Z2984 26),Z6695,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4362,Z7667,(R u79 Z331 79)⟩,⟨Z1370,(R Z5134 u78 78),Z1370,Z1370⟩,⟨Z2229,Z5980,Z2229,Z2229⟩,⟨(R u63 Z3235 63),(R (R Z6948 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4696,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,(R Z5289 u120 120),Z1504,Z1504⟩,⟨(R Z2395 u102 102),Z6147,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3454,Z7096,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z768 15),Z4858,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5505,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6395 u24 24) u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3726,Z7240,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4104 u76 76),(R (R Z7550 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1168,(R Z5031 u76 76),Z1168,Z1168⟩,⟨Z2108,Z5831,Z2108,Z2108⟩,⟨Z3071,Z6757,Z3071,Z3071⟩⟩,⟨⟨(R Z379 u24 24),Z4470,Z7697,(R Z379 u24 24)⟩,⟨(R u26 Z1398 26),(R (R Z5169 u78 78) u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u44 Z2261 44),(R Z6026 u122 122),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3256 127),Z6978,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4739 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5305,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u44 Z2465 44),Z6190,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3517,Z7130,Z3517,Z3517⟩⟩,⟨⟨(R u86 Z903 86),Z4892,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1919 u102 102),(R Z5635 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),Z6487,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3773,(R Z7271 u122 122),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z7354,(R u65 Z21 65)⟩,⟨Z973,(R Z4924 u76 76),Z973,Z973⟩,⟨(R u38 Z1941 38),Z5703,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2846 127),Z6562,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4168 u78 78),Z7598,(R u1 Z213 1)⟩,⟨(R u26 Z1289 26),(R (R Z5055 u76 76) u120 120),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 Z2140 44),(R Z5854 u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3177,Z6840,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R Z4544 u120 120),Z7757,(R u65 Z446 65)⟩,⟨Z1438,Z5217,Z1438,Z1438⟩,⟨Z2344,Z6079,Z2344,Z2344⟩,⟨(R u127 Z3294 127),Z7014,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4776,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5453,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),Z6242,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3618,(R (R Z7202 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3992,(R (R Z7502 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u86 Z1051 86),(R Z4960 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2015,Z5739,Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6623,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4322,(R Z7642 u122 122),(R u38 Z262 38)⟩,⟨(R u26 Z1305 26),(R Z5094 u78 78),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2169,Z5890,Z2169,Z2169⟩,⟨Z3218,Z6905,Z3218,Z3218⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4664 u120 120),(R Z7851 u122 122),(R (R Z509 u76 76) u90 90)⟩,⟨Z1479,Z5257,Z1479,Z1479⟩,⟨Z2361,Z6128,Z2361,Z2361⟩,⟨Z3392,Z7055,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z755 79),(R Z4835 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1791,(R Z5491 u120 120),Z1791,Z1791⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6358 u24 24) u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3675,Z7220,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4052 u76 76) u78 78),(R (R Z7524 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R u86 Z1122 86),(R (R Z4999 u76 76) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u38 Z2046 38),Z5819,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3025 63),Z6721,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4424,Z7676,(R u79 Z341 79)⟩,⟨Z1381,(R Z5140 u78 78),Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z5988,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3240 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4710 u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u26 Z1512 26),Z5293,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6164,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3460,Z7101,Z3460,Z3460⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4879,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5591,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2636 113),Z6408,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3738,Z7248,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4111 u76 76) u120 120),(R (R Z7562 u24 24) u88 88),Z147⟩,⟨(R Z1177 u88 88),(R Z5035 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2115,(R Z5835 u120 120),Z2115,Z2115⟩,⟨(R u116 Z3106 116),(R (R Z6794 u24 24) u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z392,Z4492,(R Z7711 u122 122),Z392⟩,⟨Z1402,(R Z5174 u78 78),Z1402,Z1402⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6032,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3260 127),Z6983,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,(R Z4745 u76 76),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5309,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2500,Z6196,Z2500,Z2500⟩,⟨Z3542,(R Z7136 u122 122),Z3542,Z3542⟩⟩,⟨⟨Z924,Z4899,Z924,Z924⟩,⟨(R u38 Z1925 38),Z5648,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2738 113),Z6496,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3827,Z7288,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R (R Z7401 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z998,(R Z4930 u76 76),Z998,Z998⟩,⟨(R u38 Z1945 38),Z5727,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2852 127),(R Z6568 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4178 u78 78) u120 120),Z7614,(R u65 Z227 65)⟩,⟨(R u26 Z1293 26),(R Z5062 u78 78),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2146,Z5859,Z2146,Z2146⟩,⟨Z3195,(R Z6868 u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),Z4628,(R Z7768 u122 122),(R u65 Z452 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5236,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2349,(R Z6098 u122 122),Z2349,Z2349⟩,⟨(R Z3316 u120 120),Z7032,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4781 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),Z6256,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3633,(R (R Z7206 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R (R Z7508 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u86 Z1058 86),(R Z4964 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2027,Z5743,Z2027,Z2027⟩,⟨(R u113 Z2956 113),Z6639,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z4344,Z7648,Z300⟩,⟨(R u26 Z1309 26),(R (R Z5099 u78 78) u120 120),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2184 u108 108),Z5959,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3225 u122 122),Z6909,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z518 15),Z4678,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1494,Z5263,Z1494,Z1494⟩,⟨(R u38 Z2365 38),Z6134,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3397,(R (R Z7085 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z760 15),(R Z4846 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),(R Z5496 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2577 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3686,(R Z7226 u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4078 u76 76),(R (R Z7532 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5006 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2065,Z5823,Z2065,Z2065⟩,⟨(R u127 Z3050 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z349,Z4444,(R Z7687 u122 122),Z349⟩,⟨Z1389,(R Z5144 u78 78),Z1389,Z1389⟩,⟨(R u44 Z2245 44),Z5996,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3248 127),Z6959,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4720,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1528 86),Z5297,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6172,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,Z7116,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4883,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),Z5604,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6428,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3758,Z7255,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4120 u76 76),Z7568,(R Z165 u36 36)⟩,⟨Z1235,(R (R Z5039 u76 76) u120 120),Z1235,Z1235⟩,⟨Z2122,Z5839,Z2122,Z2122⟩,⟨(R u63 Z3127 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4502 u120 120),Z7728,(R Z402 u88 88)⟩,⟨(R u26 Z1406 26),(R Z5178 u78 78),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2317,(R (R Z6047 u24 24) u88 88),Z2317,Z2317⟩,⟨(R u63 Z3265 63),Z6990,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z692,(R Z4749 u76 76),Z692,Z692⟩,⟨Z1629,Z5432,Z1629,Z1629⟩,⟨Z2504,Z6204,Z2504,Z2504⟩,⟨Z3575,(R Z7151 u122 122),Z3575,Z3575⟩⟩,⟨⟨Z948,(R (R Z4904 u76 76) u78 78),Z948,Z948⟩,⟨(R u38 Z1929 38),Z5656,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),Z6512,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3831,(R (R Z7307 u24 24) u88 88),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R (R Z7490 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z1010,(R (R Z4934 u76 76) u120 120),Z1010,Z1010⟩,⟨Z1989,Z5731,Z1989,Z1989⟩,⟨(R (R Z2882 u24 24) u52 52),Z6587,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z238 65),Z4208,(R Z7632 u122 122),(R u65 Z238 65)⟩,⟨(R u26 Z1297 26),(R Z5068 u78 78),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 Z2150 44),(R Z5863 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3199,Z6891,Z3199,Z3199⟩⟩,⟨⟨(R u26 Z471 26),(R Z4640 u120 120),(R Z7802 u122 122),(R u26 Z471 26)⟩,⟨Z1452,Z5245,Z1452,Z1452⟩,⟨(R u38 Z2353 38),Z6106,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3320,Z7042,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z4802,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),Z5463,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2541,(R Z6290 u122 122),Z2541,Z2541⟩,⟨Z3642,(R (R Z7211 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R (R Z7513 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u86 Z1108 86),(R Z4984 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u38 Z2032 38),(R Z5747 u120 120),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2977,Z6659,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z315 15),Z4352,Z7658,(R u15 Z315 15)⟩,⟨Z1364,(R Z5120 u78 78),Z1364,Z1364⟩,⟨(R (R Z2188 u108 108) u122 122),Z5967,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R Z3229 u122 122),(R Z6916 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4686,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,Z5267,Z1499,Z1499⟩,⟨Z2375,Z6140,Z2375,Z2375⟩,⟨Z3434,(R (R Z7091 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),Z4854,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,(R Z5500 u120 120),Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3703,Z7231,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4095 u76 76),(R (R Z7544 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R Z5010 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,Z5827,Z2084,Z2084⟩,⟨(R u127 Z3061 127),(R Z6747 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z375,(R Z4458 u120 120),Z7691,Z375⟩,⟨Z1394,(R Z5165 u78 78),Z1394,Z1394⟩,⟨(R u44 Z2252 44),Z6007,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3252 127),Z6973,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4733 u76 76) u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5301,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6179 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3495,Z7121,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4888,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,Z5628,Z1912,Z1912⟩,⟨(R (R u116 Z2695 116) u120 120),Z6450,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3762,Z7265,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z179,(R Z4138 u78 78),(R Z7577 u122 122),Z179⟩,⟨Z1274,(R Z5043 u76 76),Z1274,Z1274⟩,⟨Z2131,Z5843,Z2131,Z2131⟩,⟨(R u127 Z3152 127),(R Z6817 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,Z4528,Z7742,Z406⟩,⟨(R u26 Z1410 26),(R Z5186 u78 78),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2327,Z6062,Z2327,Z2327⟩,⟨(R u63 Z3269 63),Z6997,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z696,(R Z4757 u78 78),Z696,Z696⟩,⟨Z1645,Z5439,Z1645,Z1645⟩,⟨(R u49 Z2524 49),Z6210,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3593,Z7161,Z3593,Z3593⟩⟩,⟨⟨Z960,(R (R Z4913 u76 76) u78 78),Z960,Z960⟩,⟨(R u38 Z1933 38),Z5661,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2767 38),Z6535,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3848,(R (R Z7313 u24 24) u88 88),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3862,Z7332,(R u1 Z18 1)⟩,⟨Z969,(R (R Z4919 u76 76) u78 78),Z969,Z969⟩,⟨(R u38 Z1938 38),Z5691,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2814 63),Z6547,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,(R Z4148 u78 78),Z7590,Z194⟩,⟨(R Z1285 u90 90),(R Z5052 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2137 44),(R Z5851 u120 120),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3164 127),(R Z6828 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4538,Z7752,(R u65 Z437 65)⟩,⟨Z1425,(R Z5192 u78 78),Z1425,Z1425⟩,⟨Z2339,Z6071,Z2339,Z2339⟩,⟨(R u63 Z3274 63),Z7009,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4769,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),Z5449,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2529 113),Z6228,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3615,Z7180,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u76 76),(R (R Z7499 u24 24) u88 88),Z35⟩,⟨Z1023,(R Z4955 u76 76),Z1023,Z1023⟩,⟨Z2006,Z5736,Z2006,Z2006⟩,⟨(R u49 Z2920 49),Z6607,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z256 38),Z4252,Z7637,(R u38 Z256 38)⟩,⟨(R u26 Z1302 26),(R Z5089 u78 78),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2155,(R Z5870 u120 120),Z2155,Z2155⟩,⟨Z3212,Z6899,Z3212,Z3212⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4658,Z7828,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1470,Z5254,Z1470,Z1470⟩,⟨Z2358,Z6122,Z2358,Z2358⟩,⟨Z3352,Z7051,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),Z4812,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1782,Z5488,Z1782,Z1782⟩,⟨(R u49 Z2550 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3663,Z7217,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4040 u120 120),(R (R Z7520 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u86 Z1119 86),(R Z4991 u76 76),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2040,Z5752,Z2040,Z2040⟩,⟨Z2986,(R Z6710 u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z334 79),Z4364,Z7669,(R u79 Z334 79)⟩,⟨Z1371,(R (R Z5135 u78 78) u120 120),Z1371,Z1371⟩,⟨Z2230,Z5982,Z2230,Z2230⟩,⟨(R u63 Z3237 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4700 u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u26 Z1506 26),Z5290,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6148,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3455,Z7097,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z792 79),Z4876,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1851 100),(R Z5506 u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2632 113),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3729,Z7241,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4106 u76 76),(R (R (R Z7551 u24 24) u88 88) u122 122),(R u65 Z130 65)⟩,⟨Z1171,(R Z5032 u76 76),Z1171,Z1171⟩,⟨Z2110,(R Z5832 u120 120),Z2110,Z2110⟩,⟨(R u44 Z3083 44),(R Z6763 u122 122),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z380,Z4472,Z7706,Z380⟩,⟨Z1399,(R Z5170 u78 78),Z1399,Z1399⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6028 u122 122),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3257 127),Z6980,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4740 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5306,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2478,Z6192,Z2478,Z2478⟩,⟨Z3524,Z7131,Z3524,Z3524⟩⟩,⟨⟨(R Z914 u90 90),Z4893,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1920 u102 102),Z5636,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6490 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3774,Z7274,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,Z7360,(R u65 Z22 65)⟩,⟨Z978,(R Z4925 u76 76),Z978,Z978⟩,⟨(R u38 Z1942 38),Z5704,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2847 127),Z6563,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4172 u78 78),(R Z7604 u122 122),(R u65 Z221 65)⟩,⟨(R u26 Z1290 26),(R Z5056 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2143,Z5856,Z2143,Z2143⟩,⟨Z3182,Z6846,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z447 65),Z4548,(R Z7758 u122 122),(R u65 Z447 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5218,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2345,Z6087,Z2345,Z2345⟩,⟨(R u127 Z3296 127),(R Z7015 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4777,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5456,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),Z6244,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3619,(R (R Z7203 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4000,(R (R Z7503 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u86 Z1052 86),(R Z4961 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2016,(R Z5740 u120 120),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z6624,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4326,Z7644,(R u86 Z276 86)⟩,⟨(R u26 Z1306 26),(R Z5095 u78 78),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2171,Z5902,Z2171,Z2171⟩,⟨Z3219,Z6906,Z3219,Z3219⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4668,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1480,Z5260,Z1480,Z1480⟩,⟨(R u38 Z2362 38),Z6130,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3393,(R (R Z7082 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z757 79),Z4836,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),Z5492,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R (R Z6359 u24 24) u88 88),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3680,Z7221,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z87,(R Z4062 u76 76),(R (R Z7527 u24 24) u88 88),Z87⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5001 u76 76),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2050,(R Z5820 u120 120),Z2050,Z2050⟩,⟨(R u63 Z3037 63),Z6723,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4426,(R Z7677 u122 122),(R u79 Z343 79)⟩,⟨Z1382,(R Z5141 u78 78),Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z5991,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3241 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4712 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u26 Z1513 26),Z5294,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6166 u122 122),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3462,Z7105,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4880 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5600,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6411,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3739,Z7249,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4112 u76 76) u120 120),(R (R (R Z7563 u24 24) u88 88) u122 122),Z158⟩,⟨(R Z1179 u88 88),(R Z5036 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2116,(R Z5836 u120 120),Z2116,Z2116⟩,⟨(R u116 Z3115 116),(R (R Z6795 u24 24) u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z394,Z4496,Z7714,Z394⟩,⟨Z1403,(R (R Z5175 u78 78) u120 120),Z1403,Z1403⟩,⟨Z2295,Z6034,Z2295,Z2295⟩,⟨(R u127 Z3261 127),Z6984,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R Z4746 u76 76),Z689,Z689⟩,⟨Z1606,(R Z5310 u120 120),Z1606,Z1606⟩,⟨(R Z2501 u108 108),Z6198,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3553,(R Z7144 u122 122),Z3553,Z3553⟩⟩,⟨⟨Z925,Z4900,Z925,Z925⟩,⟨(R u38 Z1926 38),(R Z5650 u120 120),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2739 113),Z6500,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3828,(R Z7289 u122 122),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R (R Z7404 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u116 Z1000 116),(R Z4931 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1948 38),Z5728,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2855 u120 120),Z6571,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4180 u78 78) u120 120),(R Z7617 u122 122),(R u65 Z232 65)⟩,⟨(R u26 Z1294 26),(R Z5065 u78 78),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 Z2147 44),(R Z5860 u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3196,Z6884,Z3196,Z3196⟩⟩,⟨⟨Z455,Z4634,Z7774,Z455⟩,⟨(R Z1445 u76 76),Z5240,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u38 Z2350 38),(R Z6100 u122 122),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3317,(R Z7036 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),Z4782,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),Z6260,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3637,(R (R Z7207 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R (R Z7510 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1063,(R Z4965 u76 76),Z1063,Z1063⟩,⟨Z2028,(R Z5744 u120 120),Z2028,Z2028⟩,⟨(R u113 Z2958 113),Z6647,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4346,Z7650,(R u15 Z305 15)⟩,⟨Z1341,(R Z5100 u78 78),Z1341,Z1341⟩,⟨(R (R Z2185 u108 108) u122 122),Z5960,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z3226 u122 122),Z6910,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4680,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1495,Z5264,Z1495,Z1495⟩,⟨(R u38 Z2366 38),Z6135,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3399,(R (R Z7087 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z761 15),Z4851,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),Z5497,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2594,(R (R Z6367 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3688,Z7227,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4080 u76 76),(R (R Z7537 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R (R u86 Z1128 86) u88 88),(R Z5007 u76 76),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨(R u100 Z2074 100),Z5824,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3051 127),Z6735,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,Z4448,Z7688,Z353⟩,⟨Z1390,(R (R Z5145 u78 78) u120 120),Z1390,Z1390⟩,⟨(R u44 Z2246 44),Z5999,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3249 127),Z6960,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4724 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1530,Z5298,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6174,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3467,(R Z7117 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4885,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,(R Z5605 u120 120),Z1886,Z1886⟩,⟨(R u116 Z2688 116),Z6444,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3759,(R Z7256 u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z173,(R Z4122 u78 78),Z7571,Z173⟩,⟨(R u26 Z1236 26),(R Z5040 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2125,(R Z5840 u120 120),Z2125,Z2125⟩,⟨(R u63 Z3128 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4508,(R Z7729 u122 122),(R Z403 u88 88)⟩,⟨(R u26 Z1407 26),(R Z5179 u78 78),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2318,Z6052,Z2318,Z2318⟩,⟨(R u63 Z3266 63),(R Z6991 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z693,(R Z4750 u76 76),Z693,Z693⟩,⟨(R Z1630 u24 24),Z5436,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2505 u108 108),Z6206,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3578,Z7154,Z3578,Z3578⟩⟩,⟨⟨Z949,(R (R Z4906 u76 76) u78 78),Z949,Z949⟩,⟨(R u38 Z1930 38),Z5658,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2750,Z6528,Z2750,Z2750⟩,⟨Z3832,(R (R Z7308 u24 24) u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R (R Z7491 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u116 Z1011 116),(R Z4935 u76 76),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1998,Z5732,Z1998,Z1998⟩,⟨(R Z2883 u24 24),Z6595,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z4232,Z7633,(R u65 Z239 65)⟩,⟨(R u26 Z1298 26),(R Z5069 u78 78),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2151 44),Z5864,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3200,Z6892,Z3200,Z3200⟩⟩,⟨⟨Z472,Z4644,Z7806,Z472⟩,⟨Z1464,Z5247,Z1464,Z1464⟩,⟨Z2354,Z6108,Z2354,Z2354⟩,⟨Z3323,Z7043,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),Z4806,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1752 100),Z5481,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2546 49),(R Z6292 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3644,(R (R Z7213 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R (R Z7514 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u86 Z1109 86),(R Z4987 u76 76),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u38 Z2033 38),Z5748,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u26 Z2978 26),Z6667,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z318 15),Z4354,Z7660,(R u15 Z318 15)⟩,⟨Z1366,(R Z5123 u78 78),Z1366,Z1366⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨(R u63 Z3232 63),Z6922,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4688,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z5285,Z1500,Z1500⟩,⟨Z2377,Z6143,Z2377,Z2377⟩,⟨Z3437,(R (R Z7093 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z765 15),Z4855,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1845 100),Z5501,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6376 u24 24) u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3704,Z7234,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4096 u76 76),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R Z5011 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2104,Z5828,Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4460 u120 120),Z7693,(R Z376 u24 24)⟩,⟨(R u26 Z1395 26),(R Z5166 u78 78),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u44 Z2254 44),Z6008,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3253 127),Z6974,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4734 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5302,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6182,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3496,Z7122,Z3496,Z3496⟩⟩,⟨⟨Z864,Z4889,Z864,Z864⟩,⟨Z1913,Z5630,Z1913,Z1913⟩,⟨Z2700,Z6452,Z2700,Z2700⟩,⟨Z3763,Z7266,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4140 u78 78),Z7578,(R u100 Z180 100)⟩,⟨Z1277,(R (R Z5044 u76 76) u120 120),Z1277,Z1277⟩,⟨Z2133,(R Z5847 u120 120),Z2133,Z2133⟩,⟨(R u127 Z3153 127),Z6819,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4529,Z7744,(R u1 Z415 1)⟩,⟨Z1411,(R (R Z5187 u78 78) u120 120),Z1411,Z1411⟩,⟨Z2328,Z6063,Z2328,Z2328⟩,⟨(R u63 Z3270 63),Z6999,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z697,(R Z4761 u78 78),Z697,Z697⟩,⟨(R Z1653 u88 88),Z5441,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2525 113),Z6211,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3595,(R Z7162 u122 122),Z3595,Z3595⟩⟩,⟨⟨Z964,(R (R Z4914 u76 76) u78 78),Z964,Z964⟩,⟨(R u38 Z1934 38),Z5662,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u86 Z2788 86),Z6536,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3858,(R (R Z7314 u24 24) u88 88),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7343,(R u65 Z19 65)⟩,⟨Z970,(R (R Z4920 u76 76) u78 78),Z970,Z970⟩,⟨(R u38 Z1939 38),Z5692,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2815 63),Z6548,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4160 u78 78),Z7593,(R u1 Z199 1)⟩,⟨(R Z1286 u90 90),(R Z5053 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2138 44),Z5852,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3165 127),Z6829,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4540,(R Z7753 u122 122),(R u65 Z440 65)⟩,⟨Z1427,Z5211,Z1427,Z1427⟩,⟨Z2342,Z6072,Z2342,Z2342⟩,⟨(R u127 Z3291 127),Z7010,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4772,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,Z5450,Z1659,Z1659⟩,⟨(R u113 Z2530 113),(R Z6230 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3616,Z7181,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3980 u78 78),(R (R (R Z7500 u24 24) u88 88) u122 122),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R Z4958 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2007,Z5737,Z2007,Z2007⟩,⟨(R u49 Z2921 49),Z6608,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z258,Z4318,Z7639,Z258⟩,⟨(R u26 Z1303 26),(R Z5090 u78 78),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2156,Z5871,Z2156,Z2156⟩,⟨Z3213,(R (R Z6903 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4660,(R Z7829 u122 122),(R (R Z507 u76 76) u78 78)⟩,⟨Z1471,(R Z5255 u120 120),Z1471,Z1471⟩,⟨(R u38 Z2359 38),Z6123,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3357,(R Z7052 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),Z4827,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z5489,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2551 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3670,Z7218,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R (R (R Z7521 u24 24) u88 88) u122 122),(R u65 Z69 65)⟩,⟨(R u86 Z1120 86),(R Z4995 u76 76),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u38 Z2044 38),Z5817,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3018,(R Z6712 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),Z4366,Z7671,(R u79 Z335 79)⟩,⟨Z1375,(R Z5136 u78 78),Z1375,Z1375⟩,⟨(R Z2236 u108 108),Z5983,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4704,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u26 Z1507 26),Z5291,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2397 u78 78),Z6155,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3456,Z7098,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z793 79),Z4877,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5507 u120 120),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2633 113),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3733,Z7244,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,(R Z4108 u76 76),(R (R Z7555 u24 24) u88 88),Z139⟩,⟨Z1174,(R (R Z5033 u76 76) u120 120),Z1174,Z1174⟩,⟨Z2112,Z5833,Z2112,Z2112⟩,⟨(R u44 Z3087 44),(R (R Z6765 u24 24) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z383,Z4484,Z7708,Z383⟩,⟨Z1400,(R Z5172 u78 78),Z1400,Z1400⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6030,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3258 127),(R Z6981 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4743 u76 76),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5307 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2494,Z6194,Z2494,Z2494⟩,⟨Z3525,Z7133,Z3525,Z3525⟩⟩,⟨⟨Z917,Z4894,Z917,Z917⟩,⟨(R Z1922 u102 102),Z5639,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6492 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3823,(R Z7277 u122 122),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7363,(R u65 Z23 65)⟩,⟨Z984,(R Z4926 u76 76),Z984,Z984⟩,⟨(R u38 Z1943 38),Z5707,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2849 127),Z6564,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4174 u78 78),Z7610,(R u65 Z225 65)⟩,⟨(R u26 Z1291 26),(R Z5058 u78 78),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2144,(R Z5857 u120 120),Z2144,Z2144⟩,⟨Z3188,Z6861,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z449 65),Z4552,Z7764,(R u65 Z449 65)⟩,⟨(R Z1442 u90 90),Z5220,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2347,Z6095,Z2347,Z2347⟩,⟨(R u127 Z3297 127),Z7020,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4779,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5457,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z6246,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3620,(R (R Z7204 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4004,(R (R Z7504 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u86 Z1053 86),(R Z4962 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2024,Z5741,Z2024,Z2024⟩,⟨(R u113 Z2953 113),(R Z6628 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4328,Z7645,(R u86 Z285 86)⟩,⟨(R u26 Z1307 26),(R Z5096 u78 78),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2180,Z5955,Z2180,Z2180⟩,⟨Z3223,Z6907,Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4672,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1482,Z5261,Z1482,Z1482⟩,⟨(R u38 Z2363 38),Z6131,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3394,(R (R Z7083 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨Z758,Z4838,Z758,Z758⟩,⟨(R u100 Z1797 100),Z5493,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2573 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3682,Z7223,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,(R Z4072 u76 76),(R (R Z7529 u24 24) u88 88),Z88⟩,⟨(R (R u86 Z1124 86) u88 88),(R Z5004 u76 76),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R u100 Z2061 100),Z5821,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3045 127),Z6729,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4428,Z7683,(R u79 Z344 79)⟩,⟨Z1387,(R Z5142 u78 78),Z1387,Z1387⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨(R u63 Z3244 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z586,Z4714,Z586,Z586⟩,⟨Z1516,(R Z5295 u120 120),Z1516,Z1516⟩,⟨Z2401,(R Z6168 u122 122),Z2401,Z2401⟩,⟨Z3463,(R Z7106 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4881,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5601,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u116 Z2682 116),Z6412,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3741,Z7250,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4114 u76 76),(R (R (R Z7566 u24 24) u88 88) u122 122),(R Z163 u36 36)⟩,⟨(R Z1180 u88 88),(R Z5037 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2119,Z5837,Z2119,Z2119⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z6796 u24 24) u88 88),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z400 u88 88),Z4498,Z7716,(R Z400 u88 88)⟩,⟨Z1404,(R Z5176 u78 78),Z1404,Z1404⟩,⟨Z2300,Z6036,Z2300,Z2300⟩,⟨(R u127 Z3263 127),Z6985,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z690,(R Z4747 u76 76),Z690,Z690⟩,⟨(R Z1627 u24 24),(R Z5311 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2502 u108 108),Z6200,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3566,Z7146,Z3566,Z3566⟩⟩,⟨⟨Z926,(R Z4901 u120 120),Z926,Z926⟩,⟨(R u38 Z1927 38),(R Z5651 u120 120),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2743 113),Z6504,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3829,(R Z7292 u122 122),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,Z7416,(R u65 Z27 65)⟩,⟨(R u116 Z1005 116),(R Z4932 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1977,(R Z5729 u120 120),Z1977,Z1977⟩,⟨(R Z2880 u52 52),Z6572,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4184 u78 78),(R Z7622 u122 122),(R u65 Z233 65)⟩,⟨(R u26 Z1295 26),(R Z5066 u78 78),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 Z2148 44),(R Z5861 u120 120),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3197,(R (R Z6887 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z459,Z4636,Z7799,Z459⟩,⟨(R (R Z1446 u76 76) u90 90),Z5243,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2351,Z6102,Z2351,Z2351⟩,⟨Z3318,(R (R Z7039 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),Z4783,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5461 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),Z6272,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3639,(R (R Z7208 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4022,(R (R (R Z7511 u24 24) u88 88) u122 122),(R u1 Z45 1)⟩,⟨Z1075,(R Z4980 u76 76),Z1075,Z1075⟩,⟨Z2029,Z5745,Z2029,Z2029⟩,⟨(R Z2961 u122 122),Z6648,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4348,(R Z7651 u122 122),(R u15 Z308 15)⟩,⟨Z1355,(R Z5101 u78 78),Z1355,Z1355⟩,⟨(R (R Z2186 u108 108) u122 122),Z5962,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3227,Z6913,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z531 15),(R Z4682 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R Z5265 u120 120),Z1496,Z1496⟩,⟨Z2367,Z6136,Z2367,Z2367⟩,⟨Z3420,(R (R Z7088 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),Z4852,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5498,Z1808,Z1808⟩,⟨(R u49 Z2606 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3697,Z7228,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4092 u76 76),(R (R Z7539 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1129,(R Z5008 u76 76),Z1129,Z1129⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5825 u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3056 127),Z6736,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z366,Z4454,Z7689,Z366⟩,⟨Z1392,(R Z5146 u78 78),Z1392,Z1392⟩,⟨(R u44 Z2248 44),Z6000,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3250 127),Z6971,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4728 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),Z5299,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6177 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,Z7118,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4886 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z5606,Z1897,Z1897⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z6446 u122 122),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3760,Z7257,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4124 u78 78),Z7574,(R u100 Z174 100)⟩,⟨Z1261,(R Z5041 u76 76),Z1261,Z1261⟩,⟨Z2128,Z5841,Z2128,Z2128⟩,⟨(R u63 Z3140 63),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4512,Z7733,(R Z404 u88 88)⟩,⟨(R u26 Z1408 26),(R (R Z5180 u78 78) u120 120),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2319,Z6054,Z2319,Z2319⟩,⟨(R u63 Z3267 63),Z6993,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,(R Z4751 u78 78),Z694,Z694⟩,⟨(R Z1631 u24 24),Z5437,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2515 49),Z6207,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3579,(R Z7157 u122 122),Z3579,Z3579⟩⟩,⟨⟨Z951,(R (R Z4909 u76 76) u78 78),Z951,Z951⟩,⟨(R u38 Z1931 38),Z5659,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2753,(R Z6530 u122 122),Z2753,Z2753⟩,⟨Z3842,(R (R Z7309 u24 24) u88 88),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R (R Z7493 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u116 Z1012 116),(R Z4936 u76 76),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2001,Z5733,Z2001,Z2001⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6600 u122 122),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z244,Z4238,Z7634,Z244⟩,⟨(R u26 Z1299 26),(R (R Z5070 u78 78) u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2152 44),Z5865,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3201,Z6893,Z3201,Z3201⟩⟩,⟨⟨(R u26 Z475 26),Z4648,Z7813,(R u26 Z475 26)⟩,⟨Z1465,Z5250,Z1465,Z1465⟩,⟨Z2355,(R (R Z6116 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3324,Z7044,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),Z4809,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1753 100),Z5484,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2547 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3647,(R (R (R Z7214 u24 24) u88 88) u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R (R Z7515 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u86 Z1110 86),(R (R Z4988 u76 76) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u38 Z2034 38),Z5749,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u26 Z2981 26),(R Z6670 u122 122),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4356,Z7663,(R u15 Z320 15)⟩,⟨Z1367,(R Z5127 u78 78),Z1367,Z1367⟩,⟨(R u44 Z2191 44),(R (R Z5974 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3233 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4692,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1501 26),Z5287,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2380,Z6144,Z2380,Z2380⟩,⟨Z3451,(R (R (R Z7094 u24 24) u88 88) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z766 15),(R Z4856 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5503 u120 120),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6387 u24 24) u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3706,(R Z7237 u122 122),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4098 u76 76),(R (R Z7546 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1155,(R Z5029 u76 76),Z1155,Z1155⟩,⟨Z2105,(R Z5829 u120 120),Z2105,Z2105⟩,⟨(R u127 Z3063 127),Z6751,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4464,Z7695,(R Z377 u24 24)⟩,⟨(R u26 Z1396 26),(R Z5167 u78 78),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u44 Z2255 44),Z6015,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3254 127),Z6975,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4736 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5303,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6184,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3505,(R Z7127 u122 122),Z3505,Z3505⟩⟩,⟨⟨(R Z887 u22 22),Z4890,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1917,Z5632,Z1917,Z1917⟩,⟨(R u49 Z2707 49),Z6455,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3764,Z7268,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4142 u78 78),Z7580,(R u100 Z183 100)⟩,⟨Z1280,(R Z5045 u76 76),Z1280,Z1280⟩,⟨Z2134,Z5848,Z2134,Z2134⟩,⟨(R u127 Z3154 127),Z6821,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4530,Z7746,(R u1 Z424 1)⟩,⟨Z1412,(R Z5188 u78 78),Z1412,Z1412⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨(R u63 Z3271 63),(R Z7000 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4762 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1654 u88 88),Z5442,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2526 113),Z6212,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3596,(R Z7169 u122 122),Z3596,Z3596⟩⟩,⟨⟨Z965,(R (R Z4915 u76 76) u78 78),Z965,Z965⟩,⟨(R u38 Z1935 38),Z5683,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u86 Z2797 86),Z6539,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3859,(R (R Z7316 u24 24) u88 88),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33930 ok33930)
