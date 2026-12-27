import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s36593 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506487) (lf 8117396136133673811988) (lf 90117)) (node (lf 6715398561535624495238) (lf 6420223621556246741008) (lf 936849884811231288) (lf 6715398561535624495238)) (node (lf 7047159877) (lf 8264961095818015064110) (lf 7047159877) (lf 7047159877)) (node (lf 6778560549) (lf 990885382885965866) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3514795) (lf 7305712384087305895972) (lf 13624500363)) (node (lf 3154468903) (lf 8265096187314162008080) (lf 945863681135755332) (lf 3154468903)) (node (lf 16175079633) (lf 1080987063388209204) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279995991999184976) (lf 122608700719172) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1237015) (lf 1080953530431176720) (lf 7453313359374526644262) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 9150566931048665137180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254355) (lf 9150593986731289870426) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615723) (lf 14966128728) (lf 8389615723) (lf 8389615723))) (node (node (lf 778263) (lf 131948912074804) (lf 828760193877082162) (lf 778263)) (node (lf 4094074909) (lf 9150666016837537234984) (lf 4094074909) (lf 4094074909)) (node (lf 123709890928797) (lf 81370840555540) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034785) (lf 103359999082508) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597575) (lf 3195205) (lf 882786896731209748) (lf 1597575)) (node (lf 101716168335525) (lf 7822194185559232315408) (lf 7305793462074738245692) (lf 101716168335525)) (node (lf 129206509461643) (lf 8043735274921919152174) (lf 129206509461643) (lf 129206509461643)) (node (lf 1108016365720617126) (lf 97862910935090) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731956871) (lf 3482023) (lf 828752498637864996) (lf 9731956871)) (node (lf 368681) (lf 9150666003643397701648) (lf 945864779305205830) (lf 368681)) (node (lf 102158438020455122562727954) (lf 8043735281518988918842) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 122608834936902) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416376981) (lf 963862690173468712) (lf 7674737338654227218470) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 8855211866882985787432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 105014769303564) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 7785480287) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627507527822) (lf 1008919577168183374) (lf 7748524321546269409330) (lf 8191210140627507527822)) (node (lf 1564859) (lf 954857684640104492) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 909817291058266148) (lf 1827031) (lf 1827031)) (node (lf 3252619) (lf 990906273405468684) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1613957) (lf 3490127) (lf 8117513229723985657876) (lf 1613957)) (node (lf 8633859947400709554314) (lf 9297942718657935556624) (lf 909830484728037436) (lf 8633859947400709554314)) (node (lf 100949364644900102929432590) (lf 9150666020136072118318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 122607895412792) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3506557) (lf 882795694703280164) (lf 1204243)) (node (lf 102816619585683) (lf 8264916049926136627228) (lf 945870276863344720) (lf 102816619585683)) (node (lf 51133264076883) (lf 8265123242996786741326) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986798647) (lf 122609103372362) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 819749701120606252) (lf 6936804527508742930474) (lf 14698111123)) (node (lf 16711622839) (lf 927833887449972776) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 122609640030220) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754468946108) (lf 828752495148040204) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 352291) (lf 1080981565829988387) (lf 7305757431078695960632) (lf 352291)) (node (lf 1613893) (lf 7896161321232462676012) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 860285396503117862) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 6789140490831622602772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11342585991) (lf 3359067) (lf 7231871364596804927524) (lf 11342585991)) (node (lf 7315234853) (lf 9150404794865009737744) (lf 990895279094595644) (lf 7315234853)) (node (lf 7583965263) (lf 1135020364117164084) (lf 7583965263) (lf 7583965263)) (node (lf 16175194347) (lf 909834883244310596) (lf 16175194347) (lf 16175194347))) (node (node (lf 46731190509587) (lf 79168327147536) (lf 945846088949710884) (lf 46731190509587)) (node (lf 29140480991253) (lf 1134992876326256668) (lf 120953527566424) (lf 29140480991253)) (node (lf 64327672045637) (lf 8855446078252865290324) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 122609506091088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730843) (lf 878304193596047406) (lf 7674737340853250474026) (lf 121508719730843)) (node (lf 138001260109995) (lf 9150512894450206359592) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 860278798225293332) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 891810587452260364) (lf 2056439) (lf 2056439))) (node (node (lf 8412490009117514285188) (lf 1117024657037197347) (lf 7453376419664914595896) (lf 8412490009117514285188)) (node (lf 118211393151111) (lf 9298167914032467279916) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 122606687420454) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 6789203541226405904404) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 90119) (lf 3391803) (lf 7231970434992514236436) (lf 90119)) (node (lf 8486322024707295297670) (lf 7600815242275805528080) (lf 945857084065988664) (lf 8486322024707295297670)) (node (lf 1663051) (lf 7822257252446690033710) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 105014769844266) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652990688889487364) (lf 3260771) (lf 801730899531415588) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 8043744265628499492880) (lf 107759388000324) (lf 131403384971407)) (node (lf 1080987069898670224) (lf 1135039055815114804) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140753663541456) (lf 909835989198389318) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5838659591) (lf 1134996725959720976) (lf 828753598149492774) (lf 5838659591)) (node (lf 65424767508503) (lf 9298167905236374257692) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 9298276025712291807322) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255266875) (lf 12818743384) (lf 8255266875) (lf 8255266875))) (node (node (lf 1319055) (lf 136352529055796) (lf 7231970451485188653106) (lf 1319055)) (node (lf 8389107741) (lf 6715398563727063498796) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 122605479559188) (lf 16980353237) (lf 16980353237)) (node (lf 1056865) (lf 103361878130700) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1335443) (lf 3342661) (lf 882786898610257940) (lf 1335443)) (node (lf 101166412513444) (lf 9150359758868735950864) (lf 882808888037507132) (lf 101166412513444)) (node (lf 14832722117) (lf 9298113871936450363438) (lf 14832722117) (lf 14832722117)) (node (lf 108807751488355205487820840) (lf 105015306715186) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892706443) (lf 3309941) (lf 7674692301558441803812) (lf 13892706443)) (node (lf 335889) (lf 6420223628153316507676) (lf 108858899628102) (lf 335889)) (node (lf 118211795902611) (lf 8265123232001670463546) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867061) (lf 1004417079669555274) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1515669) (lf 1008913530189774888) (lf 936839987864404006) (lf 1515669)) (node (lf 1515577) (lf 6715398561528040243240) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 105015708942348) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366109) (lf 14966227052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830173) (lf 963886881576763476) (lf 8117504239017405317170) (lf 6509830173)) (node (lf 466977) (lf 1116987273641361452) (lf 466977) (lf 466977)) (node (lf 106390194929471084095537232) (lf 1004418176631062564) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326211) (lf 115454627168268) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3162451) (lf 990873288056700948) (lf 1105927)) (node (lf 3020251173) (lf 954842291477315600) (lf 936852082492309564) (lf 3020251173)) (node (lf 131405666967751) (lf 1008906378532012084) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 882808887433527356) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570453523) (lf 3408255) (lf 891802893421166628) (lf 5570453523)) (node (lf 837769598262853778) (lf 783712100559470620) (lf 114356994637904) (lf 837769598262853778)) (node (lf 51132995625029) (lf 9150593980134220103758) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 1004418179583852624) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 963864889196724268) (lf 828755795830571050) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 1080956277062271016) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 120952655151116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754468700348) (lf 936838887815544844) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1400995) (lf 1117010368419266646) (lf 8117414170323392626744) (lf 1400995)) (node (lf 15369543813) (lf 9150539918246993887276) (lf 15369543813) (lf 15369543813)) (node (lf 876579) (lf 860290894061338662) (lf 876579) (lf 876579)) (node (lf 3408159) (lf 7453223277486374420500) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384581) (lf 3178845) (lf 747687704002871332) (lf 1384581)) (node (lf 33538124849165) (lf 8264979093723850162192) (lf 103361878491196) (lf 33538124849165)) (node (lf 62127843434513) (lf 1080980466318344244) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 945863686705791044) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981059645553156114) (lf 819744752043212816) (lf 90167201955876) (lf 10182981059645553156114)) (node (lf 33538930286613) (lf 8855364982673246896156) (lf 7785513048) (lf 33538930286613)) (node (lf 102762974726248130400632852) (lf 9298239993616737894484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950943320) (lf 990907373118521426) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 846764701413228692) (lf 1008913530592428078) (lf 936842186887659562) (lf 846764701413228692)) (node (lf 9224227824150620029082) (lf 8855392010868080934952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441811996) (lf 882786897200971796) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023663) (lf 891813885987192844) (lf 2023663) (lf 2023663))) (node (node (lf 30239724199943) (lf 6420169578360718196752) (lf 891813889074315320) (lf 30239724199943)) (node (lf 963883583311200390) (lf 819750793317351470) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990819) (lf 882810541734133802) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 7674647256766074994708) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 846758099712180244) (lf 1106053)) (node (lf 57727112241189) (lf 8264898028930557345808) (lf 101162318233656) (lf 57727112241189)) (node (lf 12175328513094792527882) (lf 9150422825756193669166) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927719) (lf 882810542271004722) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3228009) (lf 6936804524210208047140) (lf 1171471)) (node (lf 1071961176664227982) (lf 9298122862643030704144) (lf 107759925002308) (lf 1071961176664227982)) (node (lf 63228026200147) (lf 8855392018564662329398) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679251) (lf 108858027212870) (lf 7852679251) (lf 7852679251))) (node (node (lf 1499287) (lf 954870333855924252) (lf 8117414160427787976742) (lf 1499287)) (node (lf 11437512781245968695334) (lf 774711498374479912) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 999917328870719638) (lf 9298276037806919712880) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599003) (lf 122610311299164) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269903) (lf 963877534855512118) (lf 846774593728774194) (lf 1269903)) (node (lf 139100906021037) (lf 7895990184446622285868) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811344028) (lf 1004400584444756004) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249018097) (lf 107759119400972) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 909808494495481876) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 6862972500923845558288) (lf 7674737350748855124028) (lf 90068884532266470469812234)) (node (lf 14765605060) (lf 9150548926545760272430) (lf 14765605060) (lf 14765605060)) (node (lf 7315742795) (lf 860290895269298232) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 846766897147379748) (lf 7600842263877932630150)) (node (lf 11216124825265393434640) (lf 9150341751067296202780) (lf 108859436630086) (lf 11216124825265393434640)) (node (lf 120410953375891) (lf 8265096221399022469198) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582258228) (lf 111057050468426) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3959660571) (lf 1116985074618007587) (lf 936839989743452198) (lf 3959660571)) (node (lf 8120639543) (lf 7895990182247599030312) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278219) (lf 107758515421196) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 846758097832804364) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319069) (lf 1080980466318344227) (lf 990889780731117618) (lf 1319069)) (node (lf 565315) (lf 8855256905078282829868) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 990882084351082532) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293453) (lf 7248478220) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3342675) (lf 990873288862040084) (lf 1368199)) (node (lf 33538124898341) (lf 1080943082922737680) (lf 936852084371357756) (lf 33538124898341)) (node (lf 113813078204559) (lf 954865381221548084) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590572) (lf 105015977639996) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161191059) (lf 3539327) (lf 909817292467552292) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 9150368772665060474908) (lf 114356994801744) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 8265105231896812109908) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 990906273606893648) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 1080958479508570156) (lf 7453331375972059414570) (lf 51131384569877)) (node (lf 11585104750433446281258) (lf 8264961092519480180776) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332555817045) (lf 14966128652) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 90167201529868) (lf 1007735) (lf 1007735))) (node (node (lf 88255274414894044227608610) (lf 1080983768276009050) (lf 7305793459875714990136) (lf 88255274414894044227608610)) (node (lf 6912860231) (lf 8855401020266358947884) (lf 6912860231) (lf 6912860231)) (node (lf 1925349) (lf 1004413778718703654) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 738671709728833556) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3293533) (lf 747687705881919524) (lf 1006739467)) (node (lf 103915460059301) (lf 7822347307946563190800) (lf 891820485338775620) (lf 103915460059301)) (node (lf 62128917192721) (lf 1008923970718318644) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 122608700555332) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537312403) (lf 954852740864573456) (lf 990882085760368676) (lf 10537312403)) (node (lf 64325255864341) (lf 8855392004271011168284) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 9298140915524447191126) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445145505848) (lf 115455969452114) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990895282651873428) (lf 1116999921649516590) (lf 93465468403754) (lf 990895282651873428)) (node (lf 4094124085) (lf 8855401018067335692328) (lf 4094124085) (lf 4094124085)) (node (lf 123709890977949) (lf 936830092729516052) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 101160975794188) (lf 1958079) (lf 1958079))) (node (node (lf 88859811120685952419553314) (lf 7822122127965194256400) (lf 8117477220718175928376) (lf 88859811120685952419553314)) (node (lf 5436399685) (lf 963865983540690990) (lf 5436399685) (lf 5436399685)) (node (lf 7852597349) (lf 1004411579963850794) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 801722104780570644) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 846758101591228436) (lf 1597573)) (node (lf 3825541157) (lf 6420241635954756255760) (lf 990893080876646456) (lf 3825541157)) (node (lf 15772278987) (lf 8855364992568851546158) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 909824987639660594) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723147) (lf 3260781) (lf 7748461263454904713252) (lf 5301723147)) (node (lf 7583686697) (lf 9298140877041540218896) (lf 909835984165224518) (lf 7583686697)) (node (lf 50033618214931) (lf 8265123229802647207990) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 108864469794886) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 878296496611885096) (lf 7305793449980110340134) (lf 12282159239)) (node (lf 101717107957911) (lf 7822194198753371848744) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 105014366601228) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846250203) (lf 12818677864) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564823) (lf 963877535123947578) (lf 7748515314347014651954) (lf 1564823)) (node (lf 138551150198956) (lf 9150368781461153497132) (lf 138551150198956) (lf 138551150198956)) (node (lf 778327) (lf 882795693293994020) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 108858631045132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 936830093333495828) (lf 4630683653)) (node (lf 102815948431499) (lf 8043564121643404345360) (lf 891816087292264508) (lf 102815948431499)) (node (lf 61028331806795) (lf 9298140893534214635566) (lf 61028331806795) (lf 61028331806795)) (node (lf 7181262891) (lf 105015709204536) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389081661512728588) (lf 3219847) (lf 7748515306650433257508) (lf 10035389081661512728588)) (node (lf 32439284424723) (lf 6715389547731715719196) (lf 111057654448202) (lf 32439284424723)) (node (lf 8929188018558074372242) (lf 8265105228598277226574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 111057654505546) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 783720904101576748) (lf 91266713714726) (lf 10537361547)) (node (lf 8120639529) (lf 9150368779262130241576) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961242) (lf 111057050353676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 81371645247500) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1843361) (lf 1135023667417153620) (lf 97863783481394) (lf 1843361)) (node (lf 1614019) (lf 8043708252224643252268) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005126304) (lf 90167202013220) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178773) (lf 7248609292) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 81371645935636) (lf 11208417415)) (node (lf 59927477723179) (lf 7896026197850478526480) (lf 990895278289256508) (lf 59927477723179)) (node (lf 8781650092566125265038) (lf 954876376337989684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 103361073111100) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 774708755769425936) (lf 936838889694953508) (lf 14161240211)) (node (lf 64325255864371) (lf 981870486713958428) (lf 115456506265682) (lf 64325255864371)) (node (lf 51133264076821) (lf 8265123246295321624660) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 114362027966544) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 1135014320024813612) (lf 846770196219133994) (lf 85837127663780156267462668)) (node (lf 103916399648923) (lf 9150422822457658785832) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294557) (lf 12818743308) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 91266713174028) (lf 2105591) (lf 2105591))) (node (node (lf 95119098552453) (lf 1080987068958376032) (lf 882806687940509752) (lf 95119098552453)) (node (lf 56630687948871) (lf 9150566939844758159404) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 122606687289382) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 6936723450620822208532) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11476787339) (lf 3408225) (lf 765702103854563364) (lf 11476787339)) (node (lf 12617883818) (lf 9150512881256066826256) (lf 936856481612562500) (lf 12617883818)) (node (lf 14027448465) (lf 1008926169741606964) (lf 14027448465) (lf 14027448465)) (node (lf 62129722695761) (lf 107759119622212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295474325) (lf 981874338628845584) (lf 801732000116785190) (lf 14295474325)) (node (lf 64324987297813) (lf 9150548916650155622428) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112082825364) (lf 9150666042126304673878) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754200477880) (lf 120952655151192) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 270351) (lf 119857706909748) (lf 7231952437086679138354) (lf 270351)) (node (lf 33539064504349) (lf 9150566937645734903848) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353243) (lf 81370236518420) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 101162854842380) (lf 8658067569) (lf 8658067569))) (node (node (lf 96218610196615) (lf 8855139796094808195088) (lf 7748569360841078079544) (lf 96218610196615)) (node (lf 7047094343) (lf 1135002771930906670) (lf 7047094343) (lf 7047094343)) (node (lf 7315693637) (lf 936842187357421610) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 7453313349478921994260) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 828743702276407316) (lf 155653)) (node (lf 8486322024707362447522) (lf 756683905725431824) (lf 936849885348102200) (lf 8486322024707362447522)) (node (lf 7047159889) (lf 8855256906177794457646) (lf 7047159889) (lf 7047159889)) (node (lf 15369543845) (lf 1004423674591936554) (lf 15369543845) (lf 15369543845))) (node (node (lf 909820593553129611) (lf 3539297) (lf 7453286336677250744356) (lf 909820593553129611)) (node (lf 11142328842320922066958) (lf 8855391997673941401616) (lf 945863681672626244) (lf 11142328842320922066958)) (node (lf 15101206673) (lf 1117015860944044084) (lf 15101206673) (lf 15101206673)) (node (lf 140753663541456) (lf 107764958265412) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3691175955) (lf 1080971122617221136) (lf 828753596807315494) (lf 3691175955)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 9298167939321234718810) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615707) (lf 12818677848) (lf 8389615707) (lf 8389615707))) (node (node (lf 10551960966120767406094) (lf 136347495333923) (lf 828760194950823986) (lf 10551960966120767406094)) (node (lf 8389107765) (lf 9298239969427482083368) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 122605479460884) (lf 16980386013) (lf 16980386013)) (node (lf 1056889) (lf 990895278289027084) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1204363) (lf 3227973) (lf 8117450179329202356244) (lf 1204363)) (node (lf 11342766245) (lf 7895981161854204739600) (lf 7674728343549600366652) (lf 11342766245)) (node (lf 8634058124478159274122) (lf 8265096203806836424750) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121098345) (lf 122607492595762) (lf 8121098345) (lf 8121098345))) (node (node (lf 11745239183) (lf 3506545) (lf 828752499174735908) (lf 11745239183)) (node (lf 3020234769) (lf 9298239956233342550032) (lf 8117513257211776352326) (lf 3020234769)) (node (lf 102158438020456222074355730) (lf 8265096210403906191418) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1126035163082014898) (lf 122608835002438) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1515671) (lf 963862685005930536) (lf 891803991590617126) (lf 1515671)) (node (lf 9076653869361651925142) (lf 9150359772062875484200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901719) (lf 122606955347980) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 14966227048) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1318945) (lf 1008919579315667022) (lf 891810588660383794) (lf 1318945)) (node (lf 1564855) (lf 981879282806980652) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 1004413778584485924) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 114356189265932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 945837292588253204) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 819734300642934800) (lf 8117477222917199183932) (lf 8633913990596238000266)) (node (lf 114912858300615) (lf 9298239972726016966702) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126030764498567338) (lf 105015709433912) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3422724115) (lf 3539325) (lf 7453376408669798318116) (lf 3422724115)) (node (lf 133603213631667) (lf 8855211860285916020764) (lf 990906273405534288) (lf 133603213631667)) (node (lf 48933972369477) (lf 9150566958536455831630) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 111058459811914) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 927836092177694764) (lf 7305739408983605051434) (lf 12550627467)) (node (lf 16711622825) (lf 954855485616848936) (lf 16711622825) (lf 16711622825)) (node (lf 120410684874907) (lf 12818513932) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606779068) (lf 846766893925957644) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 417827) (lf 1080981569252753494) (lf 7453331383668640809016) (lf 417827)) (node (lf 11953940565910645915652) (lf 8043735273822407524396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942183) (lf 1004400584578973734) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 6936714443421567451156) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384583) (lf 3391835) (lf 7305658340891777351716) (lf 1384583)) (node (lf 4094009357) (lf 9297978747454954586128) (lf 990895279363031100) (lf 4094009357)) (node (lf 5436465169) (lf 963886874261880884) (lf 5436465169) (lf 5436465169)) (node (lf 16175194343) (lf 1004413780731969604) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 89619861766160) (lf 945846089486581796) (lf 46732801187861)) (node (lf 64324987412517) (lf 8855274910680699322396) (lf 120954064437336) (lf 64324987412517)) (node (lf 51132995510293) (lf 9150593983432754987092) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305946681) (lf 115461539430482) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506840682645) (lf 963877534318641198) (lf 891806191687614506) (lf 121506840682645)) (node (lf 138001260044443) (lf 7896161319033439420456) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 1004396185324437524) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 97864319909900) (lf 2056431) (lf 2056431))) (node (node (lf 1026913085091496068) (lf 1135039060579942512) (lf 7674737348549831868472) (lf 1026913085091496068)) (node (lf 127007486173319) (lf 9150666019036560490540) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925315) (lf 105014501408806) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 6936777493816350752788) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 7453331363877431509012) (lf 155659)) (node (lf 1384489) (lf 7822176171160722800656) (lf 945857084602859576) (lf 1384489)) (node (lf 58829979607051) (lf 7896044228741662457902) (lf 58829979607051) (lf 58829979607051)) (node (lf 7986815079) (lf 122606955888682) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887652997286160605194) (lf 3309923) (lf 801730900605157412) (lf 9887652997286160605194)) (node (lf 855780147877691534) (lf 8265105194513416765456) (lf 107759924871236) (lf 855780147877691534)) (node (lf 1728595) (lf 1135043453861691444) (lf 1728595) (lf 1728595)) (node (lf 140753663541456) (lf 1004413780866187334) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5838921751) (lf 1135014318145765392) (lf 7453331373773036159014) (lf 5838921751)) (node (lf 30239992635415) (lf 9298239962830412316700) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 9150666047623862812768) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 7785406552) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564833) (lf 138549404860468) (lf 7674692309255023198258) (lf 1564833)) (node (lf 68723570810909) (lf 6862972516317008347180) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832803997) (lf 860278799299035172) (lf 14832803997) (lf 14832803997)) (node (lf 17249050873) (lf 891820483057057804) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3457353) (lf 891794095985967124) (lf 1597587)) (node (lf 1400875) (lf 9297933711458680799248) (lf 882808888305942588) (lf 1400875)) (node (lf 14832771269) (lf 8043744282121173909550) (lf 14832771269) (lf 14832771269)) (node (lf 1925227) (lf 122607492759602) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3252619) (lf 846766895805202468) (lf 11745222791)) (node (lf 925737) (lf 756690502795198492) (lf 108859436499014) (lf 925737)) (node (lf 133605361361107) (lf 8855419042361449857082) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528305913909) (lf 945866978798223434) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1515681) (lf 1080956277062172707) (lf 8117504232420335550502) (lf 1515681)) (node (lf 3825655861) (lf 6862972514117985091624) (lf 3825655861) (lf 3825655861)) (node (lf 8120967257) (lf 122607894986764) (lf 8120967257) (lf 8120967257)) (node (lf 68727329366077) (lf 738671705165299724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270353) (lf 981901277938794580) (lf 936846586276347954) (lf 270353)) (node (lf 1056825) (lf 1135001672419278892) (lf 1056825) (lf 1056825)) (node (lf 106390194929471084095537184) (lf 105014367027236) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178765) (lf 115456506216460) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 81370840498196) (lf 4765048839)) (node (lf 4094009387) (lf 963849490866274320) (lf 8117504244514963456060) (lf 4094009387)) (node (lf 114912858267791) (lf 1080963973643681844) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 909830485197799484) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 3441023) (lf 891802893958037540) (lf 10134659219)) (node (lf 1089973376620322978) (lf 6862972507520915324956) (lf 990906274210873424) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 9150666037728258162766) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 114362027802704) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 1008900885470511148) (lf 828755796904312874) (lf 1286173)) (node (lf 32439015923739) (lf 1116985074618105896) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 122610311200780) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 945846087204503564) (lf 1056891) (lf 1056891))) (node (node (lf 1466531) (lf 1135024766928781398) (lf 846777891995222072) (lf 1466531)) (node (lf 1026937276495052932) (lf 9298113870836938735660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942115) (lf 882810541465698342) (lf 942115) (lf 942115)) (node (lf 3473695) (lf 7674584206371291693076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1384593) (lf 3195229) (lf 8117315080136474017828) (lf 1384593)) (node (lf 59927477723173) (lf 8855274904083629555728) (lf 103361878523964) (lf 59927477723173)) (node (lf 7584096337) (lf 1117009263874179124) (lf 7584096337) (lf 7584096337)) (node (lf 16040943791) (lf 945863680263340100) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645083369476) (lf 878301992559493136) (lf 90167738826788) (lf 10182981059645083369476)) (node (lf 64325524332597) (lf 9298086840443081441308) (lf 120954064535644) (lf 64325524332597)) (node (lf 121510330785989) (lf 9298276022413756923988) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950943288) (lf 1004423677276291154) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990879889489084564) (lf 1080959575597105187) (lf 936842187961401386) (lf 990879889489084564)) (node (lf 9224227824150619963546) (lf 9150539916047970631720) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 1004410478975811604) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023647) (lf 909828284765110284) (lf 2023647) (lf 2023647))) (node (node (lf 56628540203047) (lf 702640710196887568) (lf 7674755362948341383224) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 837765192095268910) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8929278100447367282850) (lf 882798991828877354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 7748434233061047418900) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 8117414150532183326740) (lf 1138821)) (node (lf 3825541159) (lf 8855193839290336739344) (lf 101162855104568) (lf 3825541159)) (node (lf 12175328519691862294538) (lf 9297996778346138517550) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986798631) (lf 891817741525762098) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140973575) (lf 3178861) (lf 7231952429390097743908) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 8265123208911926280208) (lf 107759925035076) (lf 8781505959233624260750)) (node (lf 50033483997203) (lf 9150539923744552026166) (lf 50033483997203) (lf 50033483997203)) (node (lf 7852679219) (lf 122608834773062) (lf 7852679219) (lf 7852679219))) (node (node (lf 1761431) (lf 963877533110681628) (lf 846767996390572070) (lf 1761431)) (node (lf 11437512781245968695318) (lf 6715389554328785485864) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1108007568553951382) (lf 12818571352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 120953527591004) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564827) (lf 1008913531129298998) (lf 846774594265645106) (lf 1564827)) (node (lf 139100906021021) (lf 8043564137036567134252) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 860288694903832612) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 107759387836428) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 909808496374530068) (lf 2483134469)) (node (lf 102816082665643) (lf 7600842263873569800208) (lf 7748524327043827548220) (lf 102816082665643)) (node (lf 14765654212) (lf 9298122879135705120814) (lf 14765654212) (lf 14765654212)) (node (lf 7315742763) (lf 891817741928415288) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3506553) (lf 846766897684250660) (lf 1187857)) (node (lf 1466419) (lf 9297915703657241051164) (lf 108859436662854) (lf 1466419)) (node (lf 133605092909203) (lf 8855392031758801862734) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434528969722038816768052) (lf 122609103208522) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 6107144219) (lf 1116985077504344104) (lf 945847188192903206) (lf 6107144219)) (node (lf 3825639465) (lf 8043564134837543878696) (lf 3825639465) (lf 3825639465)) (node (lf 67626206978123) (lf 122608700391436) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 936830091722391564) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813393) (lf 1080980469741125716) (lf 97863514914866) (lf 10805813393)) (node (lf 581699) (lf 9150404810258172526636) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 1004423674189283364) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326221) (lf 7785349132) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3391829) (lf 990873289130475540) (lf 1630343)) (node (lf 24741897609229) (lf 1116971880478572560) (lf 945859281747066940) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 1080966172666970164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314358828) (lf 103360469073980) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 12013723795) (lf 123158389325859) (lf 936838888352776228) (lf 12013723795)) (node (lf 33538930286643) (lf 9297942725255005323292) (lf 990907372917162066) (lf 33538930286643)) (node (lf 64327135158293) (lf 8855401042256591503444) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 1004423677142073424) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 1080958476085649452) (lf 7674692304856976687146) (lf 51131384569869)) (node (lf 11585104750433446281242) (lf 8855256902879259574312) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725987057755) (lf 12818677772) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 90167738400780) (lf 1007727) (lf 1007727))) (node (node (lf 88255274378863047984037892) (lf 1117012562409111587) (lf 7453367412465659838520) (lf 88255274378863047984037892)) (node (lf 5302181895) (lf 9150548925446248644652) (lf 5302181895) (lf 5302181895)) (node (lf 1990885) (lf 945860936248999974) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 738671709997269012) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2885787659) (lf 3342685) (lf 6936741473815424745508) (lf 2885787659)) (node (lf 103365704237220) (lf 7896134284241535614992) (lf 891820486144081988) (lf 103365704237220)) (node (lf 12396716473473078771728) (lf 1080981565829988404) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8855513644349823500462) (lf 990899676537126980) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295408787) (lf 954870333050617872) (lf 90167202086948) (lf 14295408787)) (node (lf 33538661720085) (lf 9298113862040845713436) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960574963908) (lf 8855446079352376918102) (lf 120960574963908) (lf 120960574963908)) (node (lf 113643749955257345633878072) (lf 122609640243282) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 990895282853224596) (lf 1135014320159031342) (lf 93465736970282) (lf 990895282853224596)) (node (lf 4094124077) (lf 9150548923247225389096) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 1004417076045676564) (lf 14832853205) (lf 14832853205)) (node (lf 9445859000902036996286) (lf 990893079265738764) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88859811084653856798556166) (lf 7895909104260166680592) (lf 909828286778523704) (lf 88859811084653856798556166)) (node (lf 5973270597) (lf 1008901980485484590) (lf 5973270597) (lf 5973270597)) (node (lf 7047258181) (lf 909820589593149482) (lf 7047258181) (lf 7047258181)) (node (lf 3309875) (lf 801722105317441556) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 7305793440084505690132) (lf 1138823)) (node (lf 7046766629) (lf 774698304234946576) (lf 101162318364728) (lf 7046766629)) (node (lf 13893197963) (lf 9150512897748741242926) (lf 13893197963) (lf 13893197963)) (node (lf 16577781959) (lf 936853737799548978) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723143) (lf 3309933) (lf 828752497295687716) (lf 5301723143)) (node (lf 385041) (lf 8855446040869469945872) (lf 936857580050448454) (lf 385041)) (node (lf 102158438020456222141603906) (lf 9298140897932261146678) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 108858631249990) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 783718705078321192) (lf 7674728331454972461094) (lf 14429642887)) (node (lf 135802102669491) (lf 7895981175048344272936) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401685) (lf 122606552645644) (lf 5973401685) (lf 5973401685)) (node (lf 16846119099) (lf 7248609375) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826967) (lf 1080966176089964602) (lf 882803389405626418) (lf 1826967)) (node (lf 138551150198940) (lf 9297942734051098345516) (lf 138551150198940) (lf 138551150198940)) (node (lf 778319) (lf 1004410480049553444) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 108858899480588) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 936830093601931284) (lf 4630814725)) (node (lf 102816082649227) (lf 8264925050528321617936) (lf 891816087560699964) (lf 102816082649227)) (node (lf 43435743043599) (lf 8855446057362144362542) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 122607895248952) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940559) (lf 3375485) (lf 882795692824231972) (lf 14026940559)) (node (lf 63225878470707) (lf 6862963500321660567580) (lf 111058459754570) (lf 63225878470707)) (node (lf 8929206032956583854226) (lf 8855401038958056620110) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147495) (lf 122609103339594) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550643867) (lf 878297596391964716) (lf 91267250585638) (lf 12550643867)) (node (lf 11511308765289750364200) (lf 9297942731852075089960) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 104576584825608357357895706) (lf 122609103093772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 747687700647411724) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15100813457) (lf 981902379597906006) (lf 97864320352306) (lf 15100813457)) (node (lf 1630403) (lf 8265069181109560524844) (lf 1630403) (lf 1630403)) (node (lf 1153045214564843680) (lf 122606553235492) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277077) (lf 7785480204) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 81371645968404) (lf 13355901063)) (node (lf 59926403964941) (lf 8043600150440423374864) (lf 103361073053756) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 1008919572671742004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 891820484734795844) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161436819) (lf 878296495001272336) (lf 936838890231824420) (lf 14161436819)) (node (lf 33538661834789) (lf 1008892084880834588) (lf 990907374527807570) (lf 33538661834789)) (node (lf 64327403610181) (lf 8855419056655101018196) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393785) (lf 114356457824336) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736230924) (lf 107214061076526) (lf 7674728333653995716650) (lf 85837127663781805736230924)) (node (lf 103916399583387) (lf 7896134297435675148328) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 7785406476) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 828755793682972684) (lf 2105583) (lf 2105583))) (node (node (lf 125905692598437) (lf 1117015863829921888) (lf 882806689014251576) (lf 125905692598437)) (node (lf 47834057990151) (lf 9298140892434703007788) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 990896932522786854) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 747678908983590932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624270987) (lf 3440993) (lf 6789203550022498926628) (lf 13624270987)) (node (lf 103365704237220) (lf 9298086833846011674640) (lf 936856481880997956) (lf 103365704237220)) (node (lf 132506252353743) (lf 1080983764853276724) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194665) (lf 122608700686404) (lf 7584194665) (lf 7584194665))) (node (node (lf 14295408773) (lf 981891930814890000) (lf 801732000922091558) (lf 14295408773)) (node (lf 93091568025198314593337380) (lf 9298122869240100470812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120960574849172) (lf 9298239994716249522262) (lf 120960574849172) (lf 120960574849172)) (node (lf 16712122552) (lf 122610311200856) (lf 16712122552) (lf 16712122552))) (node (node (lf 221207) (lf 123156241842228) (lf 7305739413381651562546) (lf 221207)) (node (lf 68723570860085) (lf 9298140890235679752232) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853149) (lf 122605479329812) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 882808885621522444) (lf 8658067553) (lf 8658067553))) (node (node (lf 127005338443943) (lf 9150287701274697891856) (lf 936849883469054008) (lf 127005338443943)) (node (lf 7047159879) (lf 6863008546213539004462) (lf 7047159879) (lf 7047159879)) (node (lf 7315693605) (lf 1004417077522071594) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 7674674278363839266836) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 828743702544842772) (lf 286725)) (node (lf 8486285992611741450374) (lf 6715371526736136437776) (lf 945857082723811384) (lf 8486285992611741450374)) (node (lf 1477237858288402502) (lf 9150404811357684154414) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 15369535652) (lf 105014769811498) (lf 15369535652) (lf 15369535652))) (node (node (lf 15944059559941) (lf 3162467) (lf 7674647265562168016932) (lf 15944059559941)) (node (lf 96218744414351) (lf 9150539902853831098384) (lf 990899676335767620) (lf 96218744414351)) (node (lf 16174948497) (lf 1135030259721961524) (lf 16174948497) (lf 16174948497)) (node (lf 17181843694) (lf 107759924928580) (lf 17181843694) (lf 17181843694))) (node (node (lf 5838659603) (lf 1116982327450206224) (lf 8117396146029278461990) (lf 5838659603)) (node (lf 31339772796967) (lf 8855446047466539712540) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 9150666044325327929434) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615675) (lf 7248535640) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319067) (lf 136350381572148) (lf 828760195219259442) (lf 1319067)) (node (lf 4094009373) (lf 9298275998224501112872) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 81371108990996) (lf 15101304989) (lf 15101304989)) (node (lf 8657969249) (lf 103361072824332) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335435) (lf 3260741) (lf 882786897804951572) (lf 1335435)) (node (lf 12416524455) (lf 8264916043329066860560) (lf 7748515319844572790844) (lf 12416524455)) (node (lf 14027415749) (lf 8855392014166615818286) (lf 14027415749) (lf 14027415749)) (node (lf 7584161833) (lf 105015306682418) (lf 7584161833) (lf 7584161833))) (node (node (lf 13892722831) (lf 3178869) (lf 7231970443788607258660) (lf 13892722831)) (node (lf 368657) (lf 9298275985030361579536) (lf 990900775847395398) (lf 368657)) (node (lf 120410953392339) (lf 8855392020763685584954) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306159701) (lf 936859785985917002) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1319061) (lf 963877533915988008) (lf 891803992664358950) (lf 1319061)) (node (lf 9076653869361651826838) (lf 9297933724652820332584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 105015306240012) (lf 6510288981) (lf 6510288981)) (node (lf 70926889558125) (lf 12818743404) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2214830097) (lf 1080977171206242382) (lf 891810590539431986) (lf 2214830097)) (node (lf 1564847) (lf 1008900880973856812) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 936838888822538276) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 114356457701388) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 945837292856688660) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 837748699420852240) (lf 909830485801779260) (lf 8633913991695749628042)) (node (lf 131405666967755) (lf 9298276001523035996206) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930667) (lf 122607895478328) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570207763) (lf 3359103) (lf 891802892078989348) (lf 5570207763)) (node (lf 133602945163411) (lf 9150359765465805717532) (lf 114356189331536) (lf 133602945163411)) (node (lf 64327403610195) (lf 9298140911126400680014) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 122609103437898) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 954857689941966892) (lf 7453313361573549899818) (lf 14698111115)) (node (lf 136351858475176) (lf 963862685005807656) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029675210) (lf 6376062988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 882795691481792524) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1351843) (lf 1080981571400237142) (lf 7674692312553558081592) (lf 1351843)) (node (lf 15369674949) (lf 8265096202707324796972) (lf 15369674949) (lf 15369674949)) (node (lf 942187) (lf 860288695038050342) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 7231862348601457147924) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187973) (lf 3490139) (lf 7453232293481722200100) (lf 1187973)) (node (lf 7315365933) (lf 7600896307069098344464) (lf 990895279899902012) (lf 7315365933)) (node (lf 62128917192783) (lf 981901273039798324) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 936856481008582724) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182836931262867980292) (lf 79169333919760) (lf 990882084149723172) (lf 10182836931262867980292)) (node (lf 64324987412501) (lf 9297996768450533867548) (lf 7248609368) (lf 64324987412501)) (node (lf 64327672045589) (lf 9298167936022699835476) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621024313) (lf 115455096979538) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 121508719763613) (lf 1008901980485435427) (lf 891806191956049962) (lf 121508719763613)) (node (lf 7010609527555859234970) (lf 8043735271623384268840) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861204) (lf 1004400583371014164) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056415) (lf 846777889042399244) (lf 2056415) (lf 2056415))) (node (node (lf 1026915284114751620) (lf 6198808649475800924176) (lf 891813887195267128) (lf 1026915284114751620)) (node (lf 127008023044231) (lf 9298239971626505338924) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 105014501474342) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 7231925398996240449556) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 7674692292762348781588) (lf 286739)) (node (lf 2751782949) (lf 7895963147455695224848) (lf 990893079266000952) (lf 2751782949)) (node (lf 12175328519692063694914) (lf 8264979110216524578862) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7047274567) (lf 860288695843356722) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652997285959254020) (lf 3342691) (lf 801730900873592868) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 8855401004873196158992) (lf 990899677946413124) (lf 1071961176664260774)) (node (lf 50033618231379) (lf 8043735279319965663286) (lf 50033618231379) (lf 50033618231379)) (node (lf 17181843664) (lf 1004417079401119814) (lf 17181843664) (lf 17181843664))) (node (node (lf 1237139) (lf 878296495806578716) (lf 7674692302657953431590) (lf 1237139)) (node (lf 65424633258023) (lf 9298275991627431346204) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 9298240000213807661152) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 14966227032) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826977) (lf 138546787147828) (lf 846774592386596914) (lf 1826977)) (node (lf 68723570745373) (lf 7600842279266732589100) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053717661) (lf 1004393987374891044) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050865) (lf 936856480001851404) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 891794097059708948) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 783705503489703952) (lf 882808888842813500) (lf 90067113590792198824411146)) (node (lf 13960298692) (lf 8265105211006091182126) (lf 13960298692) (lf 13960298692)) (node (lf 7449976939) (lf 97864320278578) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706439) (lf 3375481) (lf 8117414159328276348964) (lf 13892706439)) (node (lf 7583637521) (lf 6862945485923151052828) (lf 990900776652734534) (lf 7583637521)) (node (lf 120410819158163) (lf 7896161339924160348238) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329169461) (lf 1004418179181199434) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101165808402580) (lf 1080956280485314600) (lf 936839988938145830) (lf 101165808402580)) (node (lf 66524279136309) (lf 7600842277067709333544) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987498068) (lf 122608163454988) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727329235005) (lf 801722100888010764) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6509830161) (lf 981901280086278228) (lf 936846586813218866) (lf 6509830161)) (node (lf 1441222253529727008) (lf 7822239236948668891180) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 106390194929471084095471648) (lf 90166329540644) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3244301) (lf 120952453791756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3277139) (lf 81371108933652) (lf 1171591)) (node (lf 3020251149) (lf 981863889644191760) (lf 936852083566051388) (lf 3020251149)) (node (lf 131405666967695) (lf 1116992771199516724) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429734148749317144620) (lf 1004413780195098684) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403094675) (lf 3473791) (lf 909817290588504100) (lf 10403094675)) (node (lf 1089971177395601554) (lf 8264925057125391384604) (lf 114356457898064) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 9298239990318203011150) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 114355585351760) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 1008913530458210348) (lf 828755797172748330) (lf 33537050976269)) (node (lf 67623924949035) (lf 1134999473396023336) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 12818645004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 90165859352588) (lf 1056887) (lf 1056887))) (node (node (lf 1351717) (lf 1008926174237950042) (lf 846777892263657528) (lf 1351717)) (node (lf 1630279) (lf 8043744281021662281772) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1004410480183771174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 7748371182666264117268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92368641507460) (lf 3244381) (lf 747687705076613156) (lf 92368641507460)) (node (lf 59926403915789) (lf 9150422809263519252496) (lf 7674737355146901635140) (lf 59926403915789)) (node (lf 6510223377) (lf 1135023662652096564) (lf 6510223377) (lf 6510223377)) (node (lf 16040911055) (lf 1004418178778546244) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840616371454885892) (lf 837759150552727568) (lf 990882084955062308) (lf 83418980840616371454885892)) (node (lf 31339638464533) (lf 8043735265026314502172) (lf 120954064568412) (lf 31339638464533)) (node (lf 121510330785941) (lf 8265123247394833252438) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950812216) (lf 115455701016658) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939732) (lf 1080959575597277230) (lf 936842188229836842) (lf 8117414157133615939732)) (node (lf 9224227823600260169882) (lf 9298113868637915480104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 1004411578487455764) (lf 15101305051) (lf 15101305051)) (node (lf 2023615) (lf 936849882931986444) (lf 2023615) (lf 2023615))) (node (node (lf 56628003266567) (lf 6715317483540607893520) (lf 7748542339243313807416) (lf 56628003266567)) (node (lf 1035945575395639430) (lf 927837185984856110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 1004410480452206634) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 801722103438393364) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 846758100785922068) (lf 1204357)) (node (lf 7046766631) (lf 9150341744470226436112) (lf 990893080071340088) (lf 7046766631)) (node (lf 99740291233317385788735498) (lf 7822347324439237607470) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6912794663) (lf 1004411580500721714) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3195245) (lf 7453313358275015016484) (lf 3154255887)) (node (lf 385069) (lf 8855419019271705673744) (lf 909835982286176326) (lf 385069)) (node (lf 63227623530515) (lf 9298113876334496874550) (lf 63227623530515) (lf 63227623530515)) (node (lf 7986896947) (lf 990900776048754758) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159251) (lf 1008913529384468508) (lf 846767996659007526) (lf 12282159251)) (node (lf 11437512781245968597014) (lf 6862963506918730334248) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1108007568553853078) (lf 105013292728332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 122610311331932) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826971) (lf 1080963977066709046) (lf 7305793456577180106802) (lf 1826971)) (node (lf 139100905906333) (lf 8264925065921484406828) (lf 139100905906333) (lf 139100905906333)) (node (lf 794719) (lf 1004403882979688484) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 936857579513495564) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 936830092259754004) (lf 4630618117)) (node (lf 96218878664843) (lf 7822203192758487072784) (lf 891816086218522684) (lf 96218878664843)) (node (lf 1695823) (lf 8265123225404600696878) (lf 1695823) (lf 1695823)) (node (lf 7449960523) (lf 1004411580903374904) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973581) (lf 3539321) (lf 7305793448880598712356) (lf 1140973581)) (node (lf 32439284441139) (lf 6420241642551826022428) (lf 945866978328461386) (lf 32439284441139)) (node (lf 8929206034056162730178) (lf 9150539936938691559502) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676543674628493180980) (lf 990902975072010314) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6107389979) (lf 1116985074618228776) (lf 91266445148198) (lf 6107389979)) (node (lf 8120639541) (lf 8264925063722461151272) (lf 8120639541) (lf 8120639541)) (node (lf 51133398212635) (lf 122608834625548) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 81369766199308) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15100813469) (lf 1080980471888609364) (lf 97864320221234) (lf 15100813469)) (node (lf 614467) (lf 8855274919476792344620) (lf 614467) (lf 614467)) (node (lf 1013431976714698912) (lf 105014367158308) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457297) (lf 120953259130892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 990873289667346452) (lf 11208351879)) (node (lf 59926403964965) (lf 1134986279256490000) (lf 945859282820808764) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 1116994970222805044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 990895278490615868) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 734172510832263184) (lf 8117504231320823922724) (lf 14161207443)) (node (lf 31339638579237) (lf 837755296490618908) (lf 115455700959314) (lf 31339638579237)) (node (lf 51133264076869) (lf 9150548947436481200212) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 114356189388880) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 1080971124496269356) (lf 846770195413827626) (lf 85837127663781805736280084)) (node (lf 11585104750433446215706) (lf 9150404808059149271080) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332555816989) (lf 7248535564) (lf 53332555816989) (lf 53332555816989)) (node (lf 14093889000144529899614) (lf 846767993437601804) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 88255274414891845003001860) (lf 1135026965952036954) (lf 7674728341350577111096) (lf 88255274414891845003001860)) (node (lf 6912925767) (lf 8265123224305089069100) (lf 6912925767) (lf 6912925767)) (node (lf 1876163) (lf 1004418176765280294) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 738671710534139924) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033271307) (lf 3318163) (lf 7305676355290286866468) (lf 5033271307)) (node (lf 103365704237220) (lf 8265069165716397735952) (lf 909834882774548548) (lf 103365704237220)) (node (lf 15101206735) (lf 1117010363385823284) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 1004423676336767044) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 963859940119330832) (lf 90167738957860) (lf 117108525670547)) (node (lf 64325524299813) (lf 8043744272225569259548) (lf 64325524299813) (lf 64325524299813)) (node (lf 990909030104334484) (lf 9150593984532266614870) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17181909238) (lf 122609640308818) (lf 17181909238) (lf 17181909238))) (node (node (lf 270363) (lf 116561319460916) (lf 93466273873962) (lf 270363)) (node (lf 4094124061) (lf 8265123222106065813544) (lf 4094124061) (lf 4094124061)) (node (lf 139103053766869) (lf 1004418175557320724) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105473) (lf 101162049536012) (lf 2105473) (lf 2105473))) (node (node (lf 88859811120682653817520134) (lf 8043483056850111528976) (lf 909828287046959160) (lf 88859811120682653817520134)) (node (lf 7047012421) (lf 1080959575597154350) (lf 7047012421) (lf 7047012421)) (node (lf 7047258149) (lf 1004413778987139114) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 6936804515414115024916) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 7674728321559367811092) (lf 1204359)) (node (lf 57728185999397) (lf 6715389541134645952528) (lf 101162855235640) (lf 57728185999397)) (node (lf 15772377291) (lf 9298086850338686091310) (lf 15772377291) (lf 15772377291)) (node (lf 16577781927) (lf 936846585403932722) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3342701) (lf 8117396144929766834212) (lf 5301985295)) (node (lf 925743) (lf 9150593946049359642640) (lf 936857581124190278) (lf 925743)) (node (lf 102157552558725185994768402) (lf 9150593966940080570422) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 122608834904134) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 954870334661230632) (lf 882796792335859750) (lf 14429905047)) (node (lf 100617327796375) (lf 8043555127638289121320) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 105014500835340) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298289549712696230074) (lf 14966161512) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564815) (lf 954876383787122766) (lf 882803390479368242) (lf 1564815)) (node (lf 1135011022429847708) (lf 819749693805723692) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1843423) (lf 891817740586237988) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 108859436351500) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1220741) (lf 3440975) (lf 936830094138802196) (lf 1220741)) (node (lf 6862972516324592599178) (lf 8855220860888101011472) (lf 891816088097570876) (lf 6862972516324592599178)) (node (lf 100948774286038799349235726) (lf 9150593962542034059310) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 105015709335608) (lf 16040943787) (lf 16040943787))) (node (node (lf 14027071633) (lf 3391869) (lf 882795693897973796) (lf 14027071633)) (node (lf 92487031301390908245950482) (lf 7822194192156302082076) (lf 111058459885642) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 9150548944137946316878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 111063493083210) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 94568939159596) (lf 91267250618406) (lf 14698127515)) (node (lf 12416639145) (lf 819747494782468136) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 114355585286156) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224522429) (lf 765702099425329164) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 303139) (lf 1008923975214694486) (lf 97864320385074) (lf 303139)) (node (lf 1663171) (lf 8855364991469339918380) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 122606553301028) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 7785512972) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 6789149506826970382372) (lf 13356032135)) (node (lf 4094009381) (lf 8264961079325340647440) (lf 103361341489212) (lf 4094009381)) (node (lf 1712209) (lf 1080977167783411764) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 1004411581708681284) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 783715955024183312) (lf 945846087607533604) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 1080949679992504348) (lf 115456506396754) (lf 33538661834773)) (node (lf 48933972254741) (lf 9150566961834990714964) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440295481) (lf 122609506025552) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 103914386186389) (lf 878301994572759086) (lf 882798991359115306) (lf 103914386186389)) (node (lf 138001394393243) (lf 8265069178910537269288) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 14966226956) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 93465468026892) (lf 2105567) (lf 2105567))) (node (node (lf 125905424130181) (lf 1117015865977405536) (lf 882806689282687032) (lf 125905424130181)) (node (lf 56630687883271) (lf 8855446056262632734764) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892547) (lf 1004423674323501094) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 747678909788897300) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11476885643) (lf 3473761) (lf 6936777502612443775012) (lf 11476885643)) (node (lf 12617883812) (lf 7896161305839299887120) (lf 936856482417868868) (lf 12617883812)) (node (lf 123709085573265) (lf 1117012562409111604) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584194641) (lf 107764958199876) (lf 7584194641) (lf 7584194641))) (node (node (lf 117108525670533) (lf 1008895936393117712) (lf 6936804525309719674918) (lf 117108525670533)) (node (lf 93091568025198314593337364) (lf 8265123215508996046876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9298276023513268551766) (lf 1761367) (lf 1761367)) (node (lf 140754200477880) (lf 12818645080) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 778267) (lf 123158389325876) (lf 7674674294856513683506) (lf 778267)) (node (lf 68723570860061) (lf 8855446054063609479208) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305045) (lf 990873288258060308) (lf 15101305045) (lf 15101305045)) (node (lf 1056893) (lf 909830483788398604) (lf 1056893) (lf 1056893))) (node (node (lf 100616656707719) (lf 9297861653864642740240) (lf 8117504242315940200504) (lf 100616656707719)) (node (lf 5973352517) (lf 7822239238048180518958) (lf 5973352517) (lf 5973352517)) (node (lf 7852564549) (lf 105014769680426) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 7748461254658811691028) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 828743703081713684) (lf 548869)) (node (lf 8486322021408760414342) (lf 6862945479326081286160) (lf 8117513249515194957880) (lf 8486322021408760414342)) (node (lf 1477237858288402500) (lf 9297978763947629002798) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 1892455) (lf 122606955855914) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 3228003) (lf 7748434241857140441124) (lf 24740957921293)) (node (lf 131403384971431) (lf 9298113855443775946768) (lf 107759119564868) (lf 131403384971431)) (node (lf 132506252353681) (lf 1117024657037197364) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175186128) (lf 122608700784708) (lf 16175186128) (lf 16175186128))) (node (node (lf 3691175943) (lf 1116999919636250640) (lf 828753597881057318) (lf 3691175943)) (node (lf 65424767508531) (lf 9150593952646429409308) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151126) (lf 9298239996915272777818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332443) (lf 14966161496) (lf 8255332443) (lf 8255332443))) (node (node (lf 1319063) (lf 136347495456820) (lf 828760195756130354) (lf 1319063)) (node (lf 8389107757) (lf 783720896652492844) (lf 8389107757) (lf 8389107757)) (node (lf 139103322218653) (lf 122605479493652) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056881) (lf 103361341259788) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1597579) (lf 3293509) (lf 882786898073387028) (lf 1597579)) (node (lf 12416524453) (lf 8855211853688846254096) (lf 882808886963765308) (lf 12416524453)) (node (lf 14832771275) (lf 9150539919346505515054) (lf 14832771275) (lf 14832771275)) (node (lf 8121032745) (lf 122607492726834) (lf 8121032745) (lf 8121032745))) (node (node (lf 11745222795) (lf 3277173) (lf 7305757420083579682852) (lf 11745222795)) (node (lf 925741) (lf 6346436651858344083484) (lf 108858631192646) (lf 925741)) (node (lf 133605092925651) (lf 9298113878533520130106) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 936859779543466058) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416458901) (lf 981891932425502760) (lf 909818391173873702) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 783718697629237288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 122607492284428) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926889558109) (lf 7785513055) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 270365) (lf 963886874261880899) (lf 909824989048946738) (lf 270365)) (node (lf 499769) (lf 1080958476085526572) (lf 499769) (lf 499769)) (node (lf 53332555800657) (lf 1004417077119418404) (lf 53332555800657) (lf 53332555800657)) (node (lf 3318163) (lf 114356994572300) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3260753) (lf 945837293393559572) (lf 13221798021)) (node (lf 1417261) (lf 927820693310439440) (lf 7748569363040101335100) (lf 1417261)) (node (lf 114912858300559) (lf 954863182198259764) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930661) (lf 882810542942093372) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5570256915) (lf 3383707) (lf 891802893152731172) (lf 5570256915)) (node (lf 133603213598867) (lf 9297933718055750565916) (lf 114356457766992) (lf 133603213598867)) (node (lf 48933972369429) (lf 8855446074954330406990) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 945870277333106768) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 954870334929666092) (lf 7674674290458467172394) (lf 14698373275)) (node (lf 1531963) (lf 1008898681950601256) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 14965997580) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104999932092) (lf 891802890870751244) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1368227) (lf 1117010366271782998) (lf 846777890921480248) (lf 1368227)) (node (lf 14295801989) (lf 8855392013067104190508) (lf 14295801989) (lf 14295801989)) (node (lf 876611) (lf 1004403883113906214) (lf 876611) (lf 876611)) (node (lf 3359007) (lf 7305649324896429572116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342585989) (lf 3539291) (lf 7674593222366639472676) (lf 11342585989)) (node (lf 7315234829) (lf 7896044212248988041232) (lf 103361341620284) (lf 7315234829)) (node (lf 53331750412305) (lf 1008922871206674484) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 1004417079266902084) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046450943836164) (lf 107212047810576) (lf 90166933520420) (lf 10182981046450943836164)) (node (lf 33538930286629) (lf 8265069172313467502620) (lf 7785480280) (lf 33538930286629)) (node (lf 64327135043605) (lf 9150666041026793046100) (lf 64327135043605) (lf 64327135043605)) (node (lf 66527500640313) (lf 122609640079442) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121508719730837) (lf 1008901980485607470) (lf 891806192492920874) (lf 121508719730837)) (node (lf 9224227824150620029098) (lf 8265096200508301541416) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406669852) (lf 882810540257738772) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056383) (lf 882806686598234124) (lf 2056383) (lf 2056383))) (node (node (lf 1368103) (lf 6346382602065745772560) (lf 891813888269008952) (lf 1368103)) (node (lf 1035945575865442498) (lf 9298276000423524368428) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990851) (lf 122606687518758) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 7305712375291212873748) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 7748479269057321205780) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 8043537100045640073232) (lf 101162049798200) (lf 31338833174565)) (node (lf 12175256455500754599946) (lf 8855274920576303972398) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7047274535) (lf 1004403883919212594) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652997286160605188) (lf 3211625) (lf 801730901410463780) (lf 9887652997286160605188)) (node (lf 1071961176664260750) (lf 9150548910053085855760) (lf 107759388131396) (lf 1071961176664260750)) (node (lf 47834460741651) (lf 8265096208204882935862) (lf 47834460741651) (lf 47834460741651)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771))) (node (node (lf 1237127) (lf 89620667072540) (lf 846767995316830246) (lf 1237127)) (node (lf 11437233557518980268054) (lf 6420241649148895789096) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1108007568553951430) (lf 9298276029010826690656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 120953259155548) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269911) (lf 954870335600754742) (lf 846774593460338738) (lf 1269911)) (node (lf 103916399599773) (lf 7822203208151649861676) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980353181) (lf 1004396186398179364) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 107758045659148) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3162443) (lf 891794097865015316) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 6715398548333900709904) (lf 7453376421863937851452) (lf 90068884478223274941366282)) (node (lf 14765654218) (lf 8855401021365870575662) (lf 14765654218) (lf 14765654218)) (node (lf 8255283307) (lf 122607492825138) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892968591) (lf 3424633) (lf 846766896878944292) (lf 13892968591)) (node (lf 925713) (lf 8855193845887406506012) (lf 108858899759174) (lf 925713)) (node (lf 133605361377491) (lf 8043735292514105196622) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 111063492919370) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1269787) (lf 1080956277062393896) (lf 936839989206581286) (lf 1269787)) (node (lf 3825655849) (lf 7822203205952626606120) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 107764957872140) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 828743699054886924) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 794657) (lf 1008922877850550356) (lf 945853786067976242) (lf 794657)) (node (lf 1597507) (lf 8043600165833586163756) (lf 1597507) (lf 1597507)) (node (lf 106390194929471083827036192) (lf 122606553071652) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3260685) (lf 6980042764) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3293523) (lf 81371645804564) (lf 1237127)) (node (lf 7315234859) (lf 1008885487811067920) (lf 936852083834486844) (lf 7315234859)) (node (lf 131405532717255) (lf 1135007169977434164) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314407980) (lf 936852082962071612) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 12013707411) (lf 3506559) (lf 909817291662245924) (lf 12013707411)) (node (lf 1089973376418857106) (lf 8855220867485170778140) (lf 114356994768976) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 8043744303011894837332) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 122609505861712) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 1080958476085461027) (lf 828755797709619242) (lf 51129237020685)) (node (lf 11584825526706189451290) (lf 7822239234749645635624) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1810525) (lf 6980100108) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 90166933094412) (lf 1056879) (lf 1056879))) (node (node (lf 88253503491431971867082756) (lf 1008926176385433690) (lf 846777892800528440) (lf 88253503491431971867082756)) (node (lf 5839118407) (lf 8265105209906579554348) (lf 5839118407) (lf 5839118407)) (node (lf 1892581) (lf 1004411579695415334) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 738671708655091732) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1138699) (lf 3277149) (lf 747687705345048612) (lf 1138699)) (node (lf 59927477723149) (lf 9297996761853464100880) (lf 891820484265033796) (lf 59927477723149)) (node (lf 7583965201) (lf 981902372551442484) (lf 7583965201) (lf 7583965201)) (node (lf 16040911023) (lf 107758515585092) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645553156100) (lf 927831143100301328) (lf 990882085223497764) (lf 10182981059645553156100)) (node (lf 64325255864357) (lf 8265096193911231774748) (lf 7785513064) (lf 64325255864357)) (node (lf 117112149942421) (lf 9150566962934502342742) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643491687329514818043960) (lf 122609640210514) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 990895282853224602) (lf 1080971124630487086) (lf 945849388021465130) (lf 990895282853224602)) (node (lf 1548349) (lf 8265105207707556298792) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 909808494965243924) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 945857082320945164) (lf 1958111) (lf 1958111))) (node (node (lf 56628540137479) (lf 6862891436130552741904) (lf 909828285704781880) (lf 56628540137479)) (node (lf 8486466157489704943750) (lf 954858784151732270) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315726437) (lf 891817740988891178) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 801722104512135188) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 846758101054357524) (lf 1335429)) (node (lf 57728185999399) (lf 9297915697060171284496) (lf 990893080339775544) (lf 57728185999399)) (node (lf 14698537163) (lf 8265069182209072152622) (lf 14698537163) (lf 14698537163)) (node (lf 16040911047) (lf 909832140035276850) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3244397) (lf 7674674287159932289060) (lf 5301739535)) (node (lf 385065) (lf 9150566924451595370512) (lf 909835983359918150) (lf 385065)) (node (lf 63228026216531) (lf 9150548930943806783542) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 1004423676470984774) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 774711505823563816) (lf 846767997195878438) (lf 14429642899)) (node (lf 101717107957927) (lf 7600833269868454576168) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 122605478772748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 122610311397468) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237135) (lf 954870335869190202) (lf 7674728338052042227762) (lf 1237135)) (node (lf 103916332482716) (lf 8855220876281263800364) (lf 103916332482716) (lf 103916332482716)) (node (lf 778331) (lf 882810541331480612) (lf 778331) (lf 778331)) (node (lf 1157563659344281824) (lf 108857557303308) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 8117504222524730900500) (lf 2483200005)) (node (lf 129204361732267) (lf 7895990169053459496976) (lf 8117459208518689669180) (lf 129204361732267)) (node (lf 44535523139655) (lf 8855419035764380090414) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255266891) (lf 1004418177973239864) (lf 8255266891) (lf 8255266891))) (node (node (lf 5435957261) (lf 3187075) (lf 7674728330355460833316) (lf 5435957261)) (node (lf 63225878454323) (lf 774704901304713244) (lf 945866980207509578) (lf 63225878454323)) (node (lf 8043744303020015894674) (lf 9298113889528636407886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187076642734132) (lf 111063493050442) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10537361555) (lf 1135014319756378152) (lf 990883184466690086) (lf 10537361555)) (node (lf 66524279119913) (lf 8855220874082240544808) (lf 66524279119913) (lf 66524279119913)) (node (lf 50033349713947) (lf 111063492804620) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852565098911132447113276) (lf 81371108376588) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319057) (lf 1117009268907638868) (lf 990889781536456754) (lf 1319057)) (node (lf 680003) (lf 9297996777246626889772) (lf 680003) (lf 680003)) (node (lf 1153045214564941984) (lf 90166933577764) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490065) (lf 120953527566348) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 81371109064724) (lf 13355835527)) (node (lf 33538124898317) (lf 7822239221555506102288) (lf 945859283626115132) (lf 33538124898317)) (node (lf 8781650092566125297806) (lf 1135009369000722484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 105015977771068) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 878287698908119056) (lf 936838889426518052) (lf 12013756563)) (node (lf 31339638579221) (lf 963856087936040988) (lf 115455969394770) (lf 31339638579221)) (node (lf 64327672078421) (lf 9298122900026426048596) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150697582724241866934) (lf 122609505992784) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 1135001675037114412) (lf 846770195682263082) (lf 85837127663781805736280076)) (node (lf 103916399648939) (lf 8855274917277769089064) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605909) (lf 14966161420) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 91266444738572) (lf 2105595) (lf 2105595))) (node (node (lf 88255274414894044026257412) (lf 1080987066810892384) (lf 7748515317645549535288) (lf 88255274414894044026257412)) (node (lf 5839052807) (lf 8855419034664868462636) (lf 5839052807) (lf 5839052807)) (node (lf 1876131) (lf 105014501244966) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 6789149498030877360148) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033517067) (lf 3375457) (lf 7748398213060121411620) (lf 5033517067)) (node (lf 11611226276) (lf 8855364976076177129488) (lf 936856480538820676) (lf 11611226276)) (node (lf 16174948559) (lf 1135024762163740724) (lf 16174948559) (lf 16174948559)) (node (lf 7584211053) (lf 107764958167108) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537312389) (lf 963877532305375248) (lf 90167738990628) (lf 10537312389)) (node (lf 64325524299797) (lf 8265105201110486532124) (lf 64325524299797) (lf 64325524299797)) (node (lf 120960574963860) (lf 9298167937122211463254) (lf 120960574963860) (lf 120960574963860)) (node (lf 140754200477880) (lf 120959097602136) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 270359) (lf 117660831105076) (lf 6936804531906789441586) (lf 270359)) (node (lf 8389107771) (lf 8855419032465845207080) (lf 8389107771) (lf 8389107771)) (node (lf 121510733455517) (lf 105013293285396) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067577) (lf 101162317971468) (lf 8658067577) (lf 8658067577))) (node (node (lf 100617059377319) (lf 8264843985735028801552) (lf 909828287583830072) (lf 100617059377319)) (node (lf 5973352519) (lf 1116988373152989230) (lf 5973352519) (lf 5973352519)) (node (lf 7852630117) (lf 936853737262678058) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 7231952420594004721684) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 7748515297854340235284) (lf 1335431)) (node (lf 7046897705) (lf 7600833256674315042832) (lf 101162855268408) (lf 7046897705)) (node (lf 14698504331) (lf 7896161322331974303790) (lf 14698504331) (lf 14698504331)) (node (lf 15503777959) (lf 105015306551346) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3285391) (lf 828752498369429540) (lf 9731956875)) (node (lf 7583686673) (lf 9298167898639304491024) (lf 936857581392625734) (lf 7583686673)) (node (lf 102158438002440724053245970) (lf 9150666024534118629430) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 108864469827654) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237141) (lf 963862685005709347) (lf 882796793409601574) (lf 1237141)) (node (lf 7010591510958326464662) (lf 8264916056523206393896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 122606686879756) (lf 6510288983) (lf 6510288983)) (node (lf 2072701) (lf 12818743400) (lf 2072701) (lf 2072701))) (node (node (lf 1826959) (lf 963883583041880142) (lf 882803391284674610) (lf 1826959)) (node (lf 138551150084252) (lf 837764092583641132) (lf 138551150084252) (lf 138551150084252)) (node (lf 1827035) (lf 1004411579561197604) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 114355115524108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1351813) (lf 3457359) (lf 945837291514511380) (lf 1351813)) (node (lf 8633913991695816810658) (lf 9150368766067990708240) (lf 7748542341442337062972) (lf 8633913991695816810658)) (node (lf 100949364644900102929465358) (lf 9298167915131978907694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 122607895380024) (lf 16846250155) (lf 16846250155))) (node (node (lf 114359947894926) (lf 3416479) (lf 882795694166409252) (lf 114359947894926)) (node (lf 92487031319405306755432466) (lf 8043555121041219354652) (lf 111058459918410) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 9298122896727891165262) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 111057922941002) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 107213926858796) (lf 801734199945347114) (lf 12550627475)) (node (lf 136901614297257) (lf 837761893560385576) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003542139091) (lf 115461539381260) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754468946140) (lf 801730896981164044) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 319523) (lf 1008923977362178134) (lf 7231970454783723536440) (lf 319523)) (node (lf 1728707) (lf 9298086849239174463532) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 860280998456541222) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 6567779561946705330196) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187975) (lf 3277145) (lf 6936723459416915230756) (lf 1187975)) (node (lf 3020201997) (lf 8855256889685120040976) (lf 103361878360124) (lf 3020201997)) (node (lf 6510223439) (lf 1117005965339246644) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 909834889686761540) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 878297594512916496) (lf 945846088681275428) (lf 1220629)) (node (lf 64325524299827) (lf 1116978477548339228) (lf 120953259130968) (lf 64325524299827)) (node (lf 64327403610133) (lf 9298140914424935563348) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077785) (lf 114356994695248) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506572230805) (lf 837765199141748782) (lf 882798992701292586) (lf 121506572230805)) (node (lf 102816351084699) (lf 8855364989270316662824) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 1004392886789505044) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 93465736462348) (lf 2105535) (lf 2105535))) (node (node (lf 774711505958748292) (lf 1135030264486920288) (lf 882806689819557944) (lf 774711505958748292)) (node (lf 127008023109831) (lf 9150593961442522431532) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 105014501376038) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 765693308298412052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624369291) (lf 3490145) (lf 7231925407792333471780) (lf 13624369291)) (node (lf 1433647) (lf 8043735258429244735504) (lf 945863679793578052) (lf 1433647)) (node (lf 132505178595473) (lf 1135026961187029044) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584161873) (lf 107759388057668) (lf 7584161873) (lf 7584161873))) (node (node (lf 954848892909928580) (lf 1008913528579162128) (lf 7305739406784581795878) (lf 954848892909928580)) (node (lf 93091568025196665124454420) (lf 8855419025868775440412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587207) (lf 8855446081551400173658) (lf 48934106587207) (lf 48934106587207)) (node (lf 17181909176) (lf 6980100184) (lf 17181909176) (lf 17181909176))) (node (node (lf 188431) (lf 131948911951907) (lf 7748461271151486107698) (lf 188431)) (node (lf 4094074925) (lf 9150593959243499175976) (lf 4094074925) (lf 4094074925)) (node (lf 139103322218709) (lf 105013293416468) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034801) (lf 936852081955274764) (lf 8658034801) (lf 8658034801))) (node (node (lf 127005875314855) (lf 6346436645261274316816) (lf 936849884542795832) (lf 127005875314855)) (node (lf 7047094341) (lf 7896026214343152943150) (lf 7047094341) (lf 7047094341)) (node (lf 7852564517) (lf 122606955724842) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 828743701202665492) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p36593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f747ff80372426074c41081bd0bda07543eb87a3114e1f543d088970f4e4764908938926ef1ca427286b48fbb074c2eb85d524261e7484d88210f4e4764020802d018248440de85ed0ba2033c8c0869327221f443cd87f1057e0d1c3ee9149048a4e2c9bb9102a717484c0e9879d213620842eb85d50f4e4764020802d019e46040de86930bda48449c887d10f360344902938b0996483444283b70c1e1734318842923dd4dde71c8e3b050a4dda3eec7dd0f3a08ac13b47dd8f3a426c90981d310421e9c8ec92110bae1754020802d019e460406081bd0d2617b49c887d10f361fc415f83470fba0af418188850fc6034490283b70ba2173c12191490c66173430791031ee20824039827f045d1f762eb85d1048e09543ee5391a71a3dc29c7c21b21354e360de803304da075a9c5c7d50fae1e843d18897114e1ad43949389a41a10ac2148f7123f647bc9c3c26d270b19e4447c6310c9920862eb85d505f20b8c7ff9181007a033c01647a78f3a426c01d83b1037a484c2f68821007a3ffc17c935d104e1e9c3ec821b03a920863ce909b007606f40e992130bda175c2ea802d1042209c3d387d90436075417c82e3270a3ffa3cec1d32426175c2ea803f242200b43ce867b0c06476490885ed111e3dc29c2c0cf2301223e12380351042208c3d088970c9e19343958633238e09c48a4479d83a6175c2ea803f005a3dc49c2879c90430ec49ae83c31ffe133c06892048f7718cc12d864c8f3b180c8ec803501820ec490985ed0f3a3ffc06780d12302481434984cf0786207c3cd8849093e13f42ea85cf07ea0fb48f2479d8c06476401a92110762484c2f685d709ce4d744108823104a1e743d087a3111e225c3dd93870416088c881860f04ce18a432786a901d54e1e01f81dea70b19ec9085375836204b23eec2432291074e0e987dd0c064dd48ec47dd83a6426c0198f7083a70144881805323ca1f740e9938387ea47629c0c82326f722ac44b41d3837e484c2f685d70ba2180c84d92110422074c0ea824704aa09ac171937b22911f7602991e507ea47643ee860321354df614091488fbb484402991e50c1a014488187d10f361f7402481bf042207d418181cd110a0ecc2f6860507f247ec9be85cd0c6210948f7537f8e561ad29bec01d2426175c2e98693059a46029b5d36b0fc54dee12191c706ae4602286c50d23b14de610d9304a6ef04940655373a41e06f42f685d70baa174c2e78e391c764d5c98281d71ffe082c10882f5008a033c88182cf059a471c028831d040a0d6401680a7024a0682417c6d5023a0c8a286c50d26e647ba286d20f26ea143440f879b105e0ec42e7806f004e006c1fa91e507d610d4208863124214dd601a8f708a1b484c1d885ed078612fc9ae84e1099e3ffc906920526ea009c2e980230976051425c85cf0036004c71c8e3b07d6143405481a102c603fa9b9d37326eb47941fa920ea6e7173c013801b07d6110c9b8d1fb26df0ffc907536d905e4dae45b881ea6cf1e8444b9364804b174c01280230c06484c84d803303ae0b8c1679180a6c74844301909b26d2483c2f685cf00de0ed49b191fb0cf24d9c326932708214da61368f70a6cf009c00d8435086e0fac8f25363a42218c41da86032136484c2f685d300de009c01193631ffe3dc413693670856483439480cd11261e6c41784130a5e14c425d9204a6cf484431883b5242617b427884ef241a48143948531019a4c9c2095363a6c63dc29b2c67b0c994d8e01b9211242601bc0de826d26ae1f5421587a1241a1eb40a7808ca6c320bc45b87d0a6bf049408f81a0a6bb17f401c84e707854d6e34f871b059d4d6626980c501d94d5e2ff82f903ad4d5636a811d0a254d4e07693518fae4d3e44f87baa69b20bc45b87aaa697053c04753498cca1a229a3c189030e0a443b48324a68b199c14846538e2215222ddc59d0b75193e32985bd0c9d1a36093812103411a1e343875b0d19033631886508197033406581a0a6871fc445b88a4a68319c422b533f874a0a3a3a4c5a30ce2116a3a3c7470eae1d22996c00700024cb299ec5a308ad4c9699287e2a67722dc4175339916e1f8a99bc005000218cc11753358e561942999c113034121363d1884ca6631e74447532f8c060792996c63108214cae41888ab10954ca63289327905e4c9645b88928fbf22e43ef428b874a0a2a41ac7a710694c8e45b87dca6430ee41e541e5838a07923dac87d11421ed298fc117023600b298ec119022a00b298dc10f021a00b298cc05d040d4c5e40388c71175019e06782cc80c30184033802ca62b1d7c3ad8235051d2d5619a832b06662d52989c26104be09247af5311a1d2099c7a6530fa1ee099c7a942d3a61e0b4c8be82df24050b4e17582d323594c3e8c591c505b24942986c189032205ba985d21905ea4272984c40324514c160de81d2a603071c2ed82c304114bf6982930125fa42cc16a9192a60b4c1417582d305ce423a97ec2d905de41f24b7d2fd12de0a6c4815301a60a4c02983c0cf005a179c1675305a60a0b7c17a907aa60b428c16d9186a6070a741578a30a60342448bb82e3239d4bfe33e867f24cd4bf614e82af11bd4bee3af875d25f3015402c81a0a5ef0a741578a3ea5eb1d743ab81470a914bce97985270a3a33b2979cd010a3233ba978c1af0759) (ReplayFast.packedGroup 6 0x20e2403c8c7100d1fee46387fa913f227c453486f913e21ba42fc89f10bd201644f880490db22ac4364831915620c23f7c8ab0fdd1eb645587ac908b22e442247ed91721fb2442c8b711091e6645b8798909322dc4244755919a1d52464c8d10ea923164648754911b233c3aa488b91961d52444c8c50ea9173644485cc910f221c2e64885910a17323e7c88d0b991f3644585cc83071f340c147cb8f96060a3e3c7cf03051ea63e38182801f1ea400747a58f4a003a3cfc79f001d1e663cc800e8f8306a42ca85ad10f222fc3e0813102aa22f4382873310ee231c40382e506a550ce211844308651f8e0de85f70fc514e62cb85388a0f166428345098b32142221ec59b087911062cd8440881f0ed42074413876a104a206c3b5081912861db84a08b5716542d545a98b2a16a2a0cc1af28315056111941487970ee41e546538b3e194a9f3c76327cd4f960e393e4a78b16849e253df87424f7a9f7c3bf27dd4f0631c93c0a73b1a849ce535d87624d729c6c5fb27194dce0da93728f37014c3cd535b83964d6a9c9c59f27254d161d29344851b0e941464293874a0a4a0f1c1c503c5077e0e281de88b7168c22d423d839208f2120c1c9048108fe0e4823e8a8b167c2a24423877a108a033c1cb00cd11562d1845488a7168c22944598b461162190c3a306410c961d18324864f0e8c19344b5877e12d21b6c3a106d90d9e1d0836686cb0e841b24207838e081a101c1c7040508260e382088487072412142c983960b22166c1cb059912f61df84bc896f0efc25b4201838e08021f6c3bb07d9145e2d085168a2b168428a45138b42144a18fc3a3063d0c8e1d18322a62b029c98a42d183960b42165c1cb05950b3e0e582ce848b072412243ef87760fba1f5c3bb07d50f9e1dd83e687d30eec1f444bb877e12ea287c5a10a1d14462d085108b6f16742db454d8b3e15322a4c59f0a91151e2cf85468a97167c2a545b58b3a16d22d9c59d0b6516e62ce85b8a8430eeca10541b8682506a9f1c3bf27c54f560e493d4a77b07149de53558b424d520b9c1cb02e520be1d1882e851f08041038619051d50c621590eca85f034407f47c98f92060a9cdc0d101964f149cd47bd90ea1ef4075542d82264fd242dc88110b51ffe45887fea84f509c359542b8cce1a12a14c13b02d1509e41388a8a84b4edc454542380aa507c102542180ba187c1f7541f8156029c016541d8bba0084102541b87461b2c0888322a83316543c485aaa03f506426284df09b6407aa0cd41909a6133c8105419a07e139c93f44b9877e12e2a0bc3a501464d12a0ac1c5007e4f942e781e0a827069c1ba813102a950460a2809f034150063c085270abe5004a07c1a9110650360aa87c5903a1f12a05c1350e16123429c45af8b2a16baa04c5270a3a2dba1e5c0410795501e33186610bd550161d18111063d500e43d88af916222baa00c5950352157c2d553ffa0524a2c2639282a7fb1d643b0873e89731a8425c53fb877e0ee427c53f9827205a29fbc78d0e814fd62d0931927ca1b4428a44b981b612e29f9c78d27124f842f5436987420da23f4c8110fd14fc60d8818f02d94fbe06884baa7db4f849f253eba7d6132426090baa7d7437426a90b8a7d336cc6d484c11b5d4f9e3ad8744a7cb014410353e38b3e168425a53e18c3a18643b942bd83860af29efc71306d14e263c69388a7bb0efc25c53db82220c921c9c1b30726163c9eb436b87420daa9ecc3a10e260daa9ebc13b02dd4f56320808104854f4e3bb86a90e654f460d980be85230e94148422d838201cc11653cf851a4f36337866b0bd54f2e0e0807304614dae12d936aa7931d843ab86fca78f1de439953c58226144a9e1c035277d4f060e0807704614efe2fc83c2a6d717e431983b1038201cc01a823126d60f0a413c875104d4ef6301804703c54eee062803705f2134c9ab93b9a6a203aa9dbc8750f794da61d8814f26ba4da441487bf90221efa9dac1b50eca1d5c23a85850b714ece2ec85db0e394c6630f9318a763038c0aa53af8a4e16aa22bc59d08fa029422b53ad814602fa9d5c77d07594cd62fb9334a7534ce43e853a78fe21ee29d2c3bb0b4616841f753a380ee08ba3f8c8b70fe14e860e2804303c54e7e85f85f721814e7606d84bca7370eec02b80af07dd0b16016931d058a0c8a9ccc5a1263e00b409b81a0a72f21e49cac8bf0f811c36387870d0bd507860e281e0840b071c1025319838e4c629a0c5a3015e4d029c9c715095615229c8c81910ff220443f538b8e1604d41a953898cc21dca9b9c59d0b0216da0b9c6a101b60b320b8c171030a05ca3d1c5cd0f4619429b4c2e509ce030c07653678bea07529b1c07d0bbe17742ec8245112f04fc01648218cce1a22012c025241d1f8e17a826b03ad1bfe38987728df71bfc3ac86fa8fbb1e3439f47a1a6f61f52286c7290ca1074e3d088970c99009690881d3004a426c301850c8f3717542e783ea804b074c0e686050f3600923d3c5cd0f47224c45b88848f3718c49b14025839a18149b492130bda3dc401980250fc61e6c3e89373271a0b8c8c0402583a647bc7b88081229218cc0e6860526d206f403785ed04620d1c012879da6ce1f520e9d21303a6175c2ea879d21361e9c8ec8041005a1f7410d87a28fbb1a44349920501b646023d1c79d2136)) (q (ReplayFast.packedGroup 6 0x322e088812c9907027c05f48978286225a5a5c239169531567bf8267249d07eea4781fa97ef218c43c4a5382ae1f0c40c41fb94a607ec157944897531e3ca374b4b858200b24c4c051005926160988984930f04dc09c802c83f7523c0fd498586fa4cca4c1c05f005914ee3d9889c83f7294c4c38a530356260c641948705520a9414d8b4b17522fdc333853b04f209f41158233046a08dc0ed81d903f6322c45ec78d0d0907ee62a853b131226141bb947502e24c349a281fb03f217ac01688bd285603443ac87570d4552f63668772a97703e40b454b98cbe10fa34dc69b0ee552de99887d2a96b206443f85aea81704eca0554b3906a1f32a58c0350119526e25285490ec2144aa3ec23328fe06449ec5473834a513432ec37d0cb951362b08adf8ef616b24c1c98315bd512e11987570eb60dac0c8947e9307294c4c189878902261a4c1cc8314a6521c4c1944d1915261e1578c8693071e240d2853b130e260c1c48561055e16b464382a505362ea432e8bf718aa199c119947f03220dac3ab942aa81708cca3f876306d54cce3828354989b05cc1b4453b989a526c242853a98d71684999453ba93651f429d845d18d6320c63ec79528d531aea39853ba93651f429d8795036a31aa63ac8a7102931aea058481293514eea3e81b10a763132415c82b10f93136343949a8a7714ec5298c83054a2ea414d8bf7035a313262fc0f701e200b2626d49b0f120dbc23b8c5f18d616bc43d888310ae206c9788329293650ac1d2949b28fa512c4c489850eb21d7498a8c7d189a525c63a81132962057407b80f1283e0682a58c16b032201a403193988a7751f45298c83054a2ea41ca8c8b071e3154382829b0f1206b41b7854f0b5a21dc43c8861114e1cd49bb853a98fb07dc1928197268914ee2a7947d17520e54645838f18aa1c14a4d867506de260c2bd947518fa18cc09a853b0c9a4c9444054af895a00b2a56c841111952ae44594a990ae1422635d47d289626244c2852518d6517c09b813900d2018c01654a7894a4f12a52c0fd02d5528e9988894a88f1e3c2c19446a9431214343549f85160a443358242a9231f6c414547da8fa5242410c481104151c63c69470a8fb51f4a4d944d8f1a0a6ca26549da63a0c92a4dd493190d526604e8440a90f521c643547da8fa0e7aa42c71b0a9951f6a479493190e2b7c645948507361a1c5298c830ac21dec0d4845d0b5a21ec14d885717ee199ca3f80af18be512c119828d03ee31340cb819103f601541f5949718ea50ac3ac875728fa145aa4bc51f292b0f3c360c6c30216142232ec705026215843bd81a90b2a21dc43c8807272a229c1aa835302aa055c39a873326ee01cc31986930186193444993390fe2221411782bd0d8219744445493855e5246529948f80d6512aa46c1110645522e36082bca90b5214643948989021a1aa42d485290f0abc52954858376120c05f80a3053a2fdaa41c717027e0b1c1b65481814651fe119933ea8fb05cc1b6547b8796108c21647c58f8a230aa25cb4b0552512c5295479848a09daa3ac54f28e951de0288204a8eb1c143bd857b0b1631f4635813506aa2034403887f105a22ec2d58539098a1ccaa39c46d14a5508ea1185aca8e312042c185b2a8df06d42c385b8a8db160c2dc546b836a502aa34c1330ab6519e381853aa8cb20b4460546384da4e34a30c7a10ca1517e0d880f902d5517620b9340a8b7051c38d854aa8b30d54115933ea8af029405f545581464cfaa29c03f03c5512e5a582ab190e1214a255451814650faa27d3910b595136a158bf6a8972d2c15594498d0e321aa23c1bb090616e2a22c3cf0809510e9ed806ca88304cc381848d0a7150fe333933ea87b19c499f543b837216daa1cc0a300d950de24185baa86b2134412542d8e0614e2a11c7352823229c43c540b8b0a16e29ffc8270f994fd63f487cea7e703cc09653ed911221da9edc04d009e06823d2c7a50f994f3e0c1888ca77f00fc0ef53bb8ef615842d553af8cce0a329d1c80f11054e6e06d86a1059d4e26008801d01fd4dde39985f70e694da61d2939aa6cf071c9f942c587460b12147c1c7051d4d5e0e3942ca6970e8c9ed5347874a4f3a983c1c727d923460e39422919f071c9fa48cda03e4ffa465c781275d231e018934a917f17dc9bb450d8bee143245ec1cb260d22e62cf9410916f165ca05470f8e1e4e22458c1bd277522ae1d893be914300e49b448818c724e8a43ac18b268d219601b9356903b06f49b341cf837a073a118c1c1046108be0e0822e882b0ed420a45ad8b2a16b20fac1bf03e907c60df81f083e706fc0f94411876a10420eac1bd03a907460de81d083af06f40eb42bf83860afa1e1c3b10785127e1db849e89370edc24d44a3876e128a24ec3b7093914ee2cb853a887f166c21f47c7903a1f1a40dc81d1035203e40e880e9007207440147f9903a1fe20c1c88103051f0e44087c290832204420482d910221923dbc8810f6d2046440882c801f204400747db90221f6a3d9c8110f651e9643a87a490e321d443847b190ea1ec2427c875109d20fe450883e9057228441547eb91421faa3fbc8b10fed215e4588856914f22fc45e4863917e218a429c8bf10a5202645f88088feb22fc3fa4889918e22223d4c8c70f512186463886090ab231c42a4839918e) (q (ReplayFast.packedGroup 6 0x14c1f64de580ea02326f1c8270785377e36f84df0d65374e3ec87b1011937261d083a31b8b036c35082d09b83375c0444dbf808e362e30193209ac30cc468ec0eb284a1aca3dec3a107461ef46e98d8b1b7e377c68e80311ac2089ca7d8dc51b820b646f24dbf9b7e37246efcde30ee21d7c1d295a11bbe1a1433d95a385362fd2ad0cde30f7a1dc43af8ddf0d0a19ecacdc06b14a137266b08dd31b161ef46e482271b89376e2f793649b930bc46f24dbf9bc6376c6f283a3074253ec6e087670ebe36fc6e4874105be1cac570959986ea315a6dfcde50bee376c1d183a129f637041cd83970e3e091cacc8dbf1a3a18cc03986511126226c99c87b1045e0a6c0444ddb87460e84a7d8dc11ba6362c02187670ebe0e946ed81e50ba208fc6f18dbf2b36059c39f83989bb7378c1d183a129f63704acc8dbf048e052c6f286332b36059c68e8ddb00e6567e286959d8a760232acdcde50ece0e843af8dc90e820b7c395834918ad56666f28dd31b161d9c3b8875f074a09c46f187411b920b7c3958bf9053a1a14644559580e60232ac0c3490c664f2a6ebc7ad0fa9374e6e98dc12b02375aac6c169029a561656a837715c10aee15d8884a927188ca4953518fa64cc43ea937b0bea098433d9584903b03ac9a8881cab1319ec0e887d50fa64dec99895858c9a17043144dd79bbe56143de834303f6375c36f8de4ab0700dcac155858f7a07341144dd38f7a082c1d083a3059205cca7d80c11ba635846f284d305f200dc2ff9583a7720752abfc1d70d66372e44f87d68f7b1ef46c595832b111fce38f814b07351ef6acb8dc1277a372cac28de52b2a3584ac6803909ce55fc34982bd0f7a1fcaacbc3a107460b2c16485d3002a078aabfd57f05ca3702acacde507420e8ca7d95891b820b646e29593ab0e0d12ac8c0452641563e34986b2ab1b0e841d180c101860b246e05585ab0e5612ac5c75f0eda1bdaac2d585074607ec1a283311b8956266f283a31bbe561c0fd83450dc23712ac3c75f0eda1bd2ac2c75f07461db4abf8dc11bca0b646e286f50689560eabf8dc12b030b541708dc502523582abfc3a107460b2c16494fb0ba600546b081e31bca0be46c5557d87460e94abdc0510401558e23d9562aaf30e0c9d555778e0a2222abac189032205a2ab9c37702161b0c15a832b06264eac3fd8812a923524498244b38bb60fac25955718392071c14644b38966145a34fc7910d091a6e34f869aaadf1afc15a832d062155b63828734aad73fec90182f9212d5346016941f29a1073e01b81ceaad306e408985b70eb21452ab3c6bd0a461ba2ab2c1bb090e558e3ca85baaac3063c2a654b9813a52e2aafc7590ed21a12aaec5530e061dec0d4944d071653ca42cc1ad012e541c2d7474f812e216442a883f10ee11043a79540aab7051c38d8548aab31e2c37c54f58ef653d2aabc7930df1555604f80a10059554e2c095518f26551aaa7c139026e260e0328982a8db06e43c7946caa9b04c43828352a7b30e449ec554b8b061e3c1c88744aa931dec2a985acaa8f06d42db55458f26534aaa1c7892a814bee3ad92fb052155060d6846d0b5d54fe361810b062954f63ff880aaa77202446255398fb61f3aa9bc55b0ab23392574c46b08be2ba2a9ac26704c23d3aa99c26704c23d02a98cf7704be4282a97d0f304be3ee2a96d52d24361b8c977552d8dbe1b9c90f4f3584ca0974879435582620df4382835497b705440a98f34957f2afc5ed8555158d2afe2a98561157d33f6295851f19de154c67e5311a622098412f8fb0aa57047428b55298d7a1bb206ac0d901aa0682655c7050e0632aaa93c3a102760682a52c13b06d5332e2c594a52a0200b2664ccc91a162a842338cca9993549c23884691991549e54e846514f1549633880af08b1538608594e086ab201c1aa5523aa422a742318cc8aa4311b422f8a78aa3f163c3a2551d86562982a8dc1330ab24ec2a8cc4230861545e08586c303062004189551581e603ec0164c4d8eae3132a89c4a50a255436a8681410591539633894e4aa230a2c0cb8326aa1b05cca8682caaa1f1c0c39a480d901a0552a86c69f0a91542e145823b26395426160941eaa0f10fc43ec83f10f954161c793d6aa070c7c36782ceaa0304dc07a816aa9ff0ad49c554fd8ff2220aa78c10b29e153ee06782c8a9f3047428a54f782261452a7ac5ab29e7504439954f18b321b0c15a831329df200c46454ed812e025460d54238ef6508aa75d41f0521107e20f84a50ec21522a74c3bf077a151aa73c0f902e153960578290a9c7162c0c7945ea9c31b0c189441f894a151c289841f263d537e9a093d52879537616c938aa9b3107c0a2854aa7e7018c034931b27e600b2a54c41729b1210ea54883c8f8f1f1c42154db82820682a6cc7570eb6152ca6bc191267953563ac875b298920363e1880ca9a715f42db47c18ac21f02a68c235267d533e40387a906a60404a66c2b30645532e0c8854aa993201c41c8353087e04bc204854aa98f07dc146828b0ed24bd2a62c1f705224bd60cb8324989b051c62692f4a98712949aa54c18c3e01741f654bf83ee0c82a47c233287b02bca1e4c87882620c43cf41fba926321c0fd948788ba1a1aa3ac03d27b600b2a37d25f2022139c9135449a82216aa999c82d02661c0c0c185030a71) (ReplayFast.packedGroup 6 0x16844d38b5b19a63c746a893c3006a20a43d982af2c4b099cae956238b42167c2a9855d199d58862d0859f19ae15446784afb99e2155457d561f8b42167c2a9856115e9247e5ad891ea9df12143454b5b8ede1d74342492389ce3c8a48fc75d0b3a16843b5961f123e33cc780852b0dea33e2490c3950e89247e123876f033e16842cf85a329de0abc155829d16b628344908925123e248c598933f052208d411b8d51025250844c184231b063a740608ebb00620f4c03a80890f5a1e7aa77d6210f0a0d0c19e806b055e0a743b7819f0b42164c2cf85a314e6292c5448a3714b22a3c32b829128fe1afc0f38a672ade1c2ca7756218b3a168415582af16de01ac545553b8e1654eca7f561f8b42587c5e88d5104ce3c72b0fc2a70b420abc51182ab00d62c6ab0ec1770b5d586e2ce85a10b4632e42308cf2ac3311ac2d085a308be32eab0bc0b3091158560d787890e06154c1c1957918ea1ccab09c5a10b3e1a3c3488d412c23034425e560f8b42167c06884b6ac1b0efc9ce560b85f20752b04cd352842347ab03c5a10b460fd469a960580a60fa2b01c77b0e7158063c785872a8d57fe5798aed8aa62bb2afec71b028e0daa744c6310bf23a2263ec48118f957ee0e381c5045157e62ca855d0d4e232ca0186ecabef1e4437e46ff8f1a1bfa9d3c33d06490afe061869305ca03ac9d382beabeb012c0f940938126060aaf9c26d10c957c64048352abdf171425055a780ea18c4ad355d984d25762af6c0ed2bd74d3c3d755e9a6a64e32af3c7690d0556963d395a4abcb0bd413481d6abc70d5c12155e18e221512aefc5db040d5766179814d26a6075aa5bd4b72609575638f9328aba701d4044535980ea18c42084e0985ee38240a688a9276e4d629e5c63304b64f2aae3c317040d571618b82ccaa571b54a95532980ea18c49948410ab8308e40a18364ab5f16fc0eb55a98a5e104aacbc7890b594ee63c183ad1bc61bb29bfc3a1072d3c966f4828103a53b663d488129d7b032434b84a083d3074c0df83a1074a07ac0f487cf0f3218ac03782449d4b030c0724e99973e0dd455b4d379a6e075a709c6330ca1378e40d88b49ac3074c0df87670ebe0e8c1d2872b0e822fe43d181eb189d356644f88989a7f0b942fe80391a7e20a41e14d3f818634a63df80ea9a43378c4544d198a62128268acd3f1a3235641d083a305920b2c2f083a50046091434780c11bee384c0e98d291a2a34bc690828109ce00e417883a3074a35845f44d29ab2e089c69446b38d6650940764e139c2617f42fb8e7c9c273a0c2fc8f249a7f34fc30085ff1d0534fe6ac8d2f1bee34546e48d3f00763a647094e9f8c66193274cc20d03a53a261e18e33a7021932714c4cf0785386e69b93049c270be470981d49c2f008c1644e1389a603149dc4e0989a61a449bf4df787420e8ca7d4def8dc21aca6cec4d1078534de6f187d89a4b09b498247bd8c6614320e9c7bd2b8a074a3cec0750a62104a0e9c79d1d321ef4ad78e1303a60fd470841d39a4a1e746fb8d371b3a3a642fa8e09084a4c147148e170faa19ec31881d29a4b1e746ce80331a4934de3ce87bd2b5e34dcae28e129aa71e843264d379d320fe43de879d2b8a386a3cece091a6e367474c85f50f7a56bc6a98df7260a1e743ea937b2bbe18cc3188def2b7e3a226fbce99043636723cece991aa6382469b8d9d0bea4c143ea937b07f2577c319863107f61e746fb95bf1d491e763ce84251d5d354e6a987bd2b5e3a7c704879d1a6e367474c85f50ee206743af818b0d0a086c98287d90f620fe476c84250856116c75e8075011202cc2db84888f3b36743de879d048e56a471982491a4138ce12f8d9c8f3b34dc6ce8e990bea1ef43ce9305041655f23cecd9d1d3217d43de95af0faa4decae983f52b8e38cc16a8e9f2bbe1e74ae055d38faa4decae94d379a6e38266ce82611c1134deaea87bd1d3236742fa957d041634dc0e855d59b3a0b5417187bd2b8e390a69bcd9d00663a643ea937b1a6e354aae9cd9d1d3217d473e93650c6618c4aec4e99abc23c64ae98d9d0bf657543de957d041607441d183a500a2082430381bd2b5e3a641d987d1110a571471286931e3d57563de95c71c7a367416a95d4abc31ef46ce8247049256a470255d38c6618c470295bf1d6d34deaef86330c6234da6cec7bd2ba6367269bcd212b7e34daaefc5ef0f7a19ec3268247049e099cad48d209b3b36d43de95af1b3a0fec6d555dd8f564cec2084e098f7a091cad482491c11576e77180c501d557666f495bf1cbd4fd631c93f5278108c699c8230abaf286c14d8b86abab571471255a987420e8c1d2823f2b5208f2ae9c2232af9574614d8b0eab9f4cc431455cd865e324aae5c6f72b931b840fd55c7844a55f2ac9c3a32b255706ae086332b7e37baae2c3a107460e9416582c90bb6007410455c380e60222ae0d5af07ea3a223cec63100761e740eb55bf87420e94adec64101020912addc633110956e631c8410ab6f08849d055b589d616daad8c5f105ca56c2ad9c59b013a060a40ec0c305c22072ad8c6931bbd56be1d183a52b5b187c02e8208ab5756acad68f090dc23bf2ad6c6e70dc63c7aad5ce391c7a1b7c72155a98bb2006c10455a78fa21f643ea933b0f624dec208808908d219326e9c0751ba5569633c864cab43)))) (q (q (ReplayFast.packedGroup 6 0x2fc3038ece800b17bc01a8007000a398c305863104ce4d9444988850f3f1a44743465189e2194404d83fb1b3d19460178d8a8c0f19e424cc0b70b42167c74544979b763a041edc4f11b15012600685351b1a070c3b7875d0ed601241ed86851de63c1c37a86df098a100474084f10856339c33f8edc87b73ca4024c535001a070c3b7875d0d0a278402484bf09e23b14743867b15ad01266c68ec507b619ec02443db8c6217bc2ce85a304ce4d9444d87b12ba602cc05b84891d9101263188075076a17bc2ce85a10b3e099c9b286511126226c9bd933b0f624d6420995d3011a02dc0a585910e3e27041e189b119a6125c24c83db0f461e7c303860b00924e942158e8c938317bc2d0848d092227043d1860f0c1a379a4f0c76f0eba1a140e185ef001a14d46c689e104ce35ac75687271b460edc348867b1b4e10ac73184cf178e0f0c4d8881f104622149bd86330c9e37d439582711c99369e0cf85a1031a167c75480bf016e3a2a6b5c1c30bde36343288d6b008a10ac6c58da69ad718c403a83b50ede1d7434281c30bde16846b58e6d0c161a4433d936511264cec4428413136212344e046518c6201d42ce859f1052208c3d9865093c3070c006853509e238cc13389e09c6718c473184011d652786006853509e212fc0e185ef1b1a27847568e63076e19ec71993c293c31dac3ae800d0a6a1bd427884bf0ede1a140e18d8d076a3c042f78e6d0c1639c434886df26ca19ec44989e111093c0633d8e889ddf0ed43e887d9104e0f0c7368e870c161a444424ebb886e224c99d93589b4f070c2f78da7270a224c99d9359086e026c6cf4e9d8b3a167c3ec87d50f6219469bd808d0ca2052c38f85909d172a0c54a848d151938a62fa93049ba30fd41ff809b1d193636276960e9ad735ac0e14d739b1a50846cf4d6b880239c47868e291dcd14d600685351ae635ac1fa81c29ae710ac0e183f91ae535b6a568440801b00344e9c1c31af61f1e1fd8535813635b2006ce3f08621f1c0068d2903861d743b586f50a6a34a44e9853107f6026c74749d38b3a16842cf8d010b27147c67745358b26167c7868ee70a62274c74e8534801b38fc21887c71a52070c6e88e8b0be21b7c7738691097e070c75d8ea30c1e003275dc60d001b003474ec6311e0d3a2e2ce85a10b3e3c3477a85310a56148c6764dd18b3a16842cf8dd11e1a3bd42608e9c9ba3070c3b2875d0b3e1b7c77384cb0a621cfc1ec8f069b9b373437086df1c75373678686e71c891f1e0e18eb307f6026c74547278b42168c307860d1ba2508474547238f8e10fa1edc49907b61e62006c531076a1e744198835109a1f3400684a08c1716842d1860f0c1a3734a108e5c8a6b132c29886910be20ed43ce8833106a227c42687cd0d5e126c25086090c1618343918727020a52aa299c5350a664f3a751c5a10b463764a108e929d3b14c466c8521199d379e2d085a31bce50847514e978b42167cb084e7b88023bea71fc1c31df60fec04d8e969bbb16842d1860f0c1a3774a108e969c4f033c1674e07844e514a6c1c03f03c93546a0186f0923f014c9d241c3838639ec6a88f0087b31ca466f41c38386381c77742b78c6214c420641c39e3a3c8c2fb83b9056e3aec31883b5123e16842cf939d1a52389c6c181c30d26030c1728e3f097e13ac78888bf013622944548e9d267622149db83d9265a03aa71fc5a10b3e12dc9f180150ba64c82703cf01123e13fc04d8e9c9aa3026c1f98e9c9a5313bcb0742b7ac2e381c71f8eef056e360cb0784ef097e13b473d8f111e4617f46a880350786208c9bd8f1d0f7b096c3de42b79e3a354401896171c0e01cc12d8633056e39ec2148f11029e02343d9889d0a1a3c8a15bcd51006216842cf83bd1c7e3bbc9ce8e270186168c1d882b70846008c25b84bf1e464f0c17283dd9a5220a215bc5f90762585c70386331aa200c403985a10b3e0ef471f8eef273a389c06181c1123e17642f093e3097a12fc00e93c326d64e9440f88291d3a1e643df83dd01d60adc4424af38b3a167c5798cdf0aaa3392b0dc36d073558661a186fcac2f167c2d19425810219042114e3f923e38fc780409b8b42168cb0240998132026c3cc4e3f89fe38fa76bc5a10b3e583271fce9d18df16842cf85a307ce0fa42ec801b08452bee1ab839695eb00ec70d49a781d6248ea1286b4923f247cb0c8e7b1aa2248c25f8f1d2c36109c75d8b5b07624f0c41487b3006a269a56bc2671d11269e2ce85a32c2e589248fc923123e16742d08f11134e360c56b8af515ee053c6a84af592460654a2f4ad792460654a2f8923123e269c6c18f111c7e2b5c1788f22934f3c4407c89a72c4e2bd256bc5a10b3e31bc2aa8ad695eb587c2d0859f15f5269e71f859d0b4231c43ae859d0b421dac37e833519e9248e3b7875d0b3a16842cf89a712463c4457a8ced2c42583c777853109923aec73d84251dad58866c184e51e452bd62d08f110aa2167c2af8af5031a06540b5960f1dde132c7914923ac3239ec4d389231b06583c77784c31e01586e3b7875d1dad58663b7875d08563b5e76b86832c32586a4d3d621134e39ecb1085a10b3a33443b7875d08563b5c235868319a5588678885a10b3a3344b1196212c4f1d943ae873e934f16842ce8cd10ede1d744d38ebb084e3b5c3419618934f) (ReplayFast.packedGroup 6 0x3fa756c6d529f13aa629395f89d1f15dc7474ea38d7e0c4a750c38f046657f274ec5ad10fa1102747c4a51d1704f42a44e87836a16d2740c7690ec61a8ca034e7b80b60fa273ac18f030e05aa259c01d022e12ca663ce751cf6118c2378cc69cf739d453a8461153518ee31d84229ceb11b4235845f14ed39b62c5857b0975399e30b83ea9cc7015c0d041fd83fa0c9221ec09708ce10f2726ce4d1fda0b6c7e74e4d85e60b748444e358c1e07ca719ce3305c20be48d64e33a07a0b8c7f44e159c2a0b8c170902e9c2b3f9c17c91a49c17382c8dd82f91fdd382e17182e120b1380e0e98211041e38f26ffc69b059d37ee2d180a50341373e2908dce9beb21b44254df18cd217aa6f6c56d082e52a42dc81850312152c3b1933c9a6f00ec69b4de78eb61d8c39f4ddf8f161bd26eec1b71172260c2cf94da9bb304bc0c894589bab04cc0d481569ba30a9c1578a249b9f1e04a9442bd8d260af26e3c2f905ca364268cc0c51a312d8e5b1852116cd370e01b935303a936ceaff8aee9b4f346c0a78db29b3f21544564d8d85da07526c3c22300d935ae6b58dd88f3b14c4af7879c95ef156c57b4d7384664f626b5c3fb123d358e2e981e29a9716842d18d729a53033c07f4d1788be3202664c1d701cb1f649db80e4923f247c2ee8de71992026c6944cc98b42167c348869319924e7468b4d2995ae34a46cf8de705f200dc2f8821b03aa1f5c44f8ddf1d4534a66e7891f0b9e348e1119452923f1d743b5891f1a46345c6948c6f1a96367c1db8de70dee0bc4ae44d4b9a46345c6948c6f1a960bbc6f34d4b9a46345c6948d4a9a47247c6e7805103361dac1598d2318de0c8c10382231b3e0b546a5cde718de1d743b595ca9a47247c6e788a51a46379c17282b328363a8c0fd86df1bcd34ee5be845f16bd34ce00e82cc9a2f16842d18d169a5b08849de4d298136373c11280512b8d348e09489d29a3f00dc0754ad7800a2b5a68bce152842370a664c5a10b463754a108e8e98df16842d18e352842371a56bc5a10b465822452c22527c91eb6657855d19891e7e0e1849987f60fd473843b7893200140e18d170f3e35740e183b71a6a36346a0875d0b421dac37a8d470dbe13fc2628cd4876f355c0e18d5d0b461684a108d1f0f3e17bc6c68d41076e010cb0987ad15ae229463786af0dbe351a637c59d0b3e1c7c395859102ce34b256bc60f037e17bc44286830c621f1e69196171a751eb62678d8b1a651e7e27896071a651a0e0e085ef2b7512663b2875d0e7e001424c8d5d1a961ca46ab460b859a0db224cc9d3000a070c3b7875d0d0a182c24c8d4a8c17167c3058d068933182c2ce8d0d0932154407c8ce88c1719ec6ab449989322c2a303cec10a623bca29ac5351615169e14d8c0e800f15544fc4005800a35ec00287c7038500163038007000a585c0e185a71b1e1a0c6d9860b1b3634a46d48daf27d236f42f786df0d221ef46ac87a28d0710a46cd860b880236ba2d3c1c30c0e17bc00296170b4e1a0c6c6879f0c16070c30380050b4e1a0c20087ac8f3f1eb4200879e8f5b36343d68ee70d223c323cfcd8d0f3e39b23d6cd8d0bde585c3d6860b9bda182c73681c104b618cc1db95a5084e399a3d6d6171bfe0ec46c685ef038218cc7738f0d099e4f0c40f88850c1e183475146838b4e585c3418ded2c2e070c1fa8c6f1be11e8e39486ae8d07169c0e187a30d1e3a5c56b86831e191e8e2d381c30f4631bc3d647a38f46183c30684011d451e8e2f787a31cf51eb673883fb1cb91e8e01a83b10c66096c0e08887110a1e8c3d6881f2b2a158c9e14ad78c6607042f78ad7076227846ee8eeb099e1a449ff93c295af18cc12d81c10bde39b43058e75076e1ca434887a293c30ec427087bd27024f0a341c4011d0d169e0e1875d0ed6180c4f084f10dea2b5c78685a71b9a089c9d045a79e2e10940e1876f0eba16743418ee10cf2169c6854ad78ed61d744f086f50eca13c439f96170386167456b8e031bfe1ca436f8d0f084a169c6fd4ad793c213c43018d290386332436f8ad71dcd33263b5875d0dea1d94278873f03861dbc3428425033e16740c685a3017e332476987290cf6344256bc691076e18cc12d81c10bde1b7c6e68efb2b6e1ca46ec860f0f4527863018043264127063558ce88c0f070c30380048e4f082c9de4651804603fa303cc6f1d420fec78345359a0e12662aa8d0c801b09b41298e0a800f070c02487d526f6097c2fa80052c2e001c6b1800d1b0d001eb0b81cd04ee1dbc3ae8685038601243ea937b0fb2209c3d8825f006617d400385351e2a382cae180b71dba109424c8f0709aa0f0a29ac59d0b3e19ec9b2864f17ba2f5c31985531c0512667408ded001b18cc9b240078ede1d7434281c300921f64413821b006617d46c68007097e13c41e18e871d0239c436f9350800f10a42138dd1000e39b2002c1c3001a14d4002803304be01243ec87b109323b0403a8089016e3b742158e8108023c1a24cc1c3037a17d4019825f00921f4c998821b0cf612643938ec50c521b7c75944998c6201d46c68e9d097e13c477744978fb6012601985f504be4de2002c00d0a6a00140244007833e063473380bf0cfe1262002c1c30ede1d743428035005e363424b80051cda026c2158e8f07f23b22002c19f031a001427886510856)) (q (ReplayFast.packedGroup 6 0x1d8c3b487410dee19145f28be30fc246aa322c7690eb61bdc2ea87630c8a43bcaa583a7053a0abc5d58b9f243a2e6c515838105ee0b7c563900323065294067823b00c143be3ad87690dee19143f0c72b074e4872322d1cb0c8a2f9c19a8baa8c8b19f430185d30c8a0abc92692690e5249847c28427248a01d4914803529b6574c3d587b3267620a420988810a5e12fc26793ef24a9022e3b1875b0e8243bcaa68265011656045f2408b8ec61d6c3a090ef2a9a44c487a872b0115023e35f86f0811709943b1875b0e820a745cd8671177e0abc33e820b0c0a435c112879b20da3d3c863804b07a207cc3f087b12862054c000c08f0002022a898c26522620994aa595818e5643d2aa6d0ef215d552e1558b24aa6f119c5de5535855e0aac4ff50ef8ec61d6c3a0822721dd54bea0185aea1df43bca7cc26704ca3e12877d3f50c061744a7c90ef055644c2a8bc13b06d153e69349229202a00e427394f917ca2c847448bc70e520aa414b924524c22e5c3388f85110220a42b987b3084601bc04454f98cfa0abc1558b2529b749a49149015249a1ca401c935d24c220a421387b31f0a574c92249898496499c4c483a7243526261258989044e43caa26c0a3051545665c383831735262612593bf21e5092e4c4824b22b25132a68c287045145663b4875b0dee19ec8ac94d1054a566c19a806b154145663b4875b0dee093c132867b29a2087c5c083310dc22d4c8ac8111225e0c92a68c26504ce3d92a56c32b176201ac0fb94a9944e524e14d8b96a89b19ec3ad87630ed21d0437b8be517c6513433d91ab974e46463548335239d26264c4824b23561d6c3b1874123220a9ca5451918ed21d6c37b85d50ba61d8c93591cd0dc2087c9ff81dd03f60b641789191202e033c71382cd023200b40a1836b04760a9c14a8c40a7ff0a9c5c04989849626248d5d0b1074e42824c4c7690eb61bdc3b18741131246aca2694930706188c5f34b9f973e2ede1c18371176d46ae93591cd0dc22f8c0fd829d06562e645d981f7269526263b4875b0dee1d8c3a093ff23562624a569421a8422c82a56c215043e44224c4c7630baa44bc1b58143027e00fc4c451aba3560aac592837716294ffe93591cd0dc2087c59153d98d5a1aac5f34b9f97560ddc5cf50ef964a0e0c588424b849643bc113940b0cfe1d8c3ad93ff078a1d045e38be508064f6487553ff8cfe51349ff54ab80a60faa9ecc6ad174d43be12590ef277e4f64132867f28994f66a05867f0b9e2c8410a93d920bd4ffe1ff90a4a1df19fc9df940b21621d8c3ad8b21042a41bc3a093fea0e3035c166424b849643bc8388227281552a61c3837f191151063388e66a1df41c4a2090ef0cf651363b1875b0e8244c2877c22721de10aca2650efa882089c7a887630eb61d14877815321ee1cb4563812902e151662248e66a89b42fc1fa93c3219151063b1875b288219ec113944d214a10ac3a090b3215a1ca45f2544da8b21124a2654598f3651361fa90a6a883089c8585071a0e24efca05d40b04ca098c7a8540b9e86099c85853e39c6a012c91d93c388921e6a897c5d10b9e4f0a838c7630eb64f8c89793bf2816085483787410cf62f943959070a8172c8433d940b0c0950863118b22a8171d8c3ad842b0e8243dc877872d16494fd602181dea25f4f8c9df912ea7c71d8c3ad93e30e824fd49ffc5d10b9e0144ae393a7055646aa9fad3bf164219ec2e885cf00a251dcae38287274e423483c834916294fa6005808ca7c7173c9df93d9a1623d0ca3b827f050e41cc31981fd264a376a8b6c0c3057944be858905f0cf608545904d33862e34ccae34c558552289a125c24b18aa45b4132912ea2db1d8c3ad8741225e19ec62a913197ca0e0c5d3512f844e436262ac2272151092e1258c5504ca098c7d2424b84961d8c3ad916d042a44bc886867b0e8244c28b6cb210cf6493c86c92d103be2c4402182f72075092e2e885cf22da092c9e1c287040a006c120516d8ba21d8c3ad93c3274e1d048b653c38ec61dbc3ad8317260d4e9e3b1836706d20a1c9d0c07d048145b62e893a727864e848b68287047d45b68b6867b23572f941bb8bb4a2db46ac8b6834905562ed29d0d0a9007e4e829e1cb21164a2c5433d8377249d44c65f2872b22614e9e2e985cf062e571c00e82d0a74b04dc06e53a183be42a2125d3a104ca092c8b653a1a49e093c8a9539d806657a29c3c3b527e94e16ab894d0a7031664a8b42c58bce0b126f7c5f11bdd4de62fd93868f4717dc3d14d9d807236729b2c0332bb13aa63bb8ea89c1317dc704535184364d423a7c4630e9d207601b881c90b3119c42c5353aa6a54ba3e0c37b0f814c1eabe93069a6f180469b4dd58aaa3752692c0331a49363601b8d8c9a33133468c46ff87421bfa97dc1bd2be54bc601a83c2a24317e40664fe98bde4e12794c2592b013c8e2aa95369e3b02ac97d4f17871e502a78ac5890e7d3b262ac94409197165446541fd84b63b2208cc11903f93c4608893a69e0f0df4aa64f018e26552a77dc1a9289922061d893c2838307044404865837a21926f6c78925e1378623a8dec876f037c1db4d6b9ad63782777c185032202fa775c60d0c1e4482773c295052e245a76ec1cb03920e64769c39f02760db2764c0730c6608ba762c0431d83059c07f4eb38196) (q (ReplayFast.packedGroup 6 0x2c7c7ac912f2b0231ac58d954d0a3e4aa27acc6710ec61dbc3ad944d22ca58949834393964209fc2f68393154e597c01993050fa24c8cafc936127c6499a1c9c671162e2c84051827f016617b40a581b32cb202fc7c3965b278644bc7cd8f5907a618540f993230fa207441c183712a960e4c58a424998aa02cc04585ed04560924a268b212cba1d8c3ad876f260e19c42e781151f3658967569624acbf2a9c7c395f9870257e2b2ec0331bae570ab2dc763294a2c547c383712bf1596601980011baf375c9825361a2ae44bc88a415ba6c2104a0acc15902ea056ab2ac037260958be2a78744a7c719ec33f93e3249d56ee130931304be44bc7ac5535888254261e68514a9a30fd47cd540181c65002a20c25d04c2097c7c3530f85f2139c69b4c55a07654d462a8b20a17f1dec3e041dd87d602ac1454115ac8a0174a20408ba61e01ac0ee808b217e4c3c08a90d929a2536a08ac06b022921d69d695ba822b1da43ad86f7044600fca6d9581022a5954153962e822b17542e9876910ea0c94a8481150641595615396552bdd58beb17965900495946673833119214c3e85f81dd0eb61da49df93532ca21bdc98786e127fd5966b29952d0dbe099c7ba5657843e084c8365655854a0cac52f56539ef2099c90f5651aa664282a6dc2a729b5590e02c8206a93f2d4c1958b48a7ff0a849ff50d9a1b2590a85fd49f00d642faaddd5bb017d3f1e8658fc705ca420285fc1dd217e4f0c8989650a17f42fc0ee562f854a2a82864d39b064d42fe2e790c89e8b3d1485f50c9a26258bca6d867126a63d241fc94ab21913d161338f44a93f0774898949f27865946864964fa6a60fec98850c99e8e099c864564d8856181281dc2a72075527eb26808b03ba591c338913106520dbcb2380a32c5e4d4c05f8f490806068c0dd82a1293d5936898962f20760772b25c4a9005959262bc873eac8f0a9c1508295166d591602e8204a93f34eca4f5643a0f209347a847f58fea1ff286cc267049e3cf27a4d0d904ce3d22b1ec3ad1bc61bc24e0c6a9138158a635f8ea8ab030644ac0828a8ff31fe4464550b86b20b3aa84d509032e542aa84c7710ede1da40d09509064d57be1528a50a9b70a9414a8a3ca93f566c5be503b854a0a845095039a59e19ec968494f8cf649ea3dbc94f0f6d254e3b1875b2bdd253e33f867d20ad1ede81d867b2071077604581dd2c52527c1b7963d173e2f8c3c1894f12a617b432a822900d6289c14d81ab172e19c40fb8bbd1762166c23183310d7e428484f83ad1032204c3db884129b62222b1ecb21173e2f8c19c8be31642189c84f549fac52022cb1e949eac831ddc35486ecac7b0dbc1a18be30f060ca432a876900d6048c0318a27053606ac5cb83ad0ce220645de8e671082025c23185152c7a1102a4fd62901160774a4f563fa1ce0854834549f96420aa414b8a27293e2e5aa1bc75b286d527e3388bbd16421da4a4f8be30246017c73386270a2a431cb1ec3cf17a158ee028804f064d527e05187630ede1d6c0958341260e527ab1cd0db05b24212b19c6a92651045608a82ceac530774b199628ac6b0cd41958bb2ac5358d4b14875b0ed201acae583350dfa46aab1ad62905561d6c3b48b11066a1bdca7c549f8ee21dbca268123034201f4a4f944cac5f58d433e962eac6b43cc33f90d8ac670774b1a806b0ed257fc33896330cfa19ec86b93c3218e58940918514ac6f06bcacd549f86b6527ab1ad6330cfa19ec86b860521ea10ac1e2824b1bce2622b19d0f30cfe43649e190c907f643a2b18c6ab2b9158be33d90d6ac5b01ac877562b8e522622b14d0a10cf6427ab12c2ab2a9b553458b5445a88a20ae41585aea86f06eca1b4315915a22d43fd881b062a05dc1d6558186b601f4a4f554d879e2c6a0eed54d03ba1d8c3ad8769174e44c437b8be3066a560490e56118eb61da437a554da2620774aa69610ac47206c1d6562185562c4ab08c7690eb61bdc3b191ab2b960cd4b08921cac3f1dc43b782cd05960d6406981a0ac274b9c82582e52365584635586a92b923c544c45609879e1422b03c343235557fe14e82ab161d57e61558b1083bb0774301875b0ed219ec89886f717c657e45d3806b0cf60cd4513829b172e19c4aff91df00c6399c1fa91e8abff1b7c01255f98ed21d6c37b8be32be7189c59055ef8b061cfaaf4c1af2bb314acacd54db8c5e025c05c843f088201d4306864d11264cec442870708250776045875b0ed2536c89886f7243607745f191b9866a2e9a0eed13124361da43ad86f725de17542e993bf03ba5764af482d905e246e482b80cf1c4e55541ac87710ede4d7aaf4c1fb053a0cc45c387e1173957663b4875b0dee486cae583352355572e1578a1aab930abc51054dba9b644c43b4875b0dee2f8c5d387630eb60cd4ac0921eab77029433955a5a8324e469c88decab371e24a5a8decab031aa43558be51e2a2f1aa6dd13129b5553601f806b03bd536e3b4875b0dee536c035862329f30aac59154db8ed21d6c37b91ab2a5a0094a18c6e125d146ae1578a28a3072e845e586a9179144c611393bea1df0a741578a1893130abc515464581aa12f2125c2af14361ab4510408b84962624a7c824b1312022c32290ef215d35462958d510b5d43be1d3909e973f1d6c3b486fc8fc307dc78846458eb6) (ReplayFast.packedGroup 6 0x22ca508a190116199c3ad87692562599414d9619145159963ad87692c322e62b31c3cf1d394ab63ad87692c31286604594a1255a0a541528a190116199c5165661827a05aa956c08b2942286404592ad0536286a956c667170d286650c808b0cce082c956966125992866b308a18aba3044ca845159870601ac5924a1994320a540458a19290e0cd48ac54ad8af2152a8acd1590ec61d6c14d95e906de0e04a565159866a0a6c5158f9b870657a250cca190116521c19a852b1f352e3629595d09433022c3338b0f00d6022c3338665171a1da450c846722b219943338b8d1432119c19a87630eb657a41b783810e8a163c55a5159866a06bca2791590d525854acd8b930a4e14845c794a7172113a635680e309d15986a50808aac9f1aac3548b6cac9b117c50f562b90f621e445788a70dda1d449e9424180f20902b03c2972b4a2c7a94dd2c524ee0fd494d48438216210ab01c703026657fe39987c502a957e635681faabeb1aa43538b42aba30e1cb1b4843879e1b0c42155c987065692896cb23052e2e62833d067225956265c38297162144b686b820d2259419e10d821520cd4c4e3019292a1b34c4c86c54d1852a28eaa56d51f13cd52a614d8b8ca89f0a6c5cd4b9585362e52a24c357047d503e35f9576a787300415a8c0c861f1fec18753a980460074058430f900e0c3c1408350a66f4ab495892cd85420a5c50c52b1a55a27fc14a8a00a55b0aa415295d0a53f04741935297a892580a8b9d40f0b5942162389084a2d707dc1145161aa6e289a842c465143d3d6e3c08b809c17382c7ad916121e938ce71990db1f960b94842516580a611528b0c2e505f2422a8afc77b0aba16aa8a6c56d0b65452e0c285489087210c22051478c1e18a27e3c561071256927dcc57d2b913e9e810902b07ea412a7d1c46b172a19c42308bba9f370dfcb1b4f958f12513c6f64f5d8f0a16ba7adce0b1fa1385670a8fc69dd715fc2db4b97870258da451c17f08812046a6d90ef29510e4e1c996472bfe0a5c5cb47238a561a0622f963684930d7c0d0408b8bae022c0358248845b1cbc3959218820f0e04ad24103828e04fc25d408b81160924081867129b619c408394a88207022c0e6810304c2097c116424b823a0c92081c08b0492041c5138bbd08c6025c2e885cf0ce607342f6875b0206092c2448811041609fc99b859b0eb619543b4828703ee08945d886811a4a1f549bd864f0c9a1df4318862f087e20fc3aa86bf0e451a06112820b1eb63d74a5683312b11092e04582490206041c5138bbd08c6173c10581cd0bda1d6c3b494ab0d0208a44518d250fa21f4c99c93232662092c77586290256048c2dd851517ba2f4429583cf2535228e7ca8fa307f63e7a340c5cf29561744339827f041617b414381f7044a2ec43408d250fa21f4c99c9323266207f4125914711464582340c75b0ed23e8c7b686f71f4e1b845f14103820e289c5de84630ba2173c33981cd0eb61a0424494ab02062046114812b2c9a16da081c27f041617b432a828703ee08945d8881100664c143e887d302064cc48a6917322ca228e198860d0c5120463ad87691eee0cc4391c6f717c51a062e792cd29564a7c1fd92c68b8f11ac512424b8ba2173c33994ab04fe4a740fe916b050e57d48964107820e536c338825f04c20734116c5cf2956593c7cd41f380760752083c1070b9e43bc33894ab041617b42e386810e4634943e887d526464dec33d90ef0ce257e4b2d827f04160f1440881f3227644b4244824b0459204694e92b1084a10ac94b92ad0c621432391c67b21de19c4afc8fa31f76122421589532c563ed2340c67b21de09fc105875b0ed208940fb82870dee56ec8d5868127520cc47ba46818662452a2e3c1cd0c09101e7cc83f31f5d08b64a98988820f173c8778671295617b408383c1045a0f1487786712cb6082cae4840726461f44b309606880f0894877827f0416171a116d0ef0ce257e43ad86550ed21bdc8d5877f0c4654b434084071022228a083c5cf21de19c4a5595f92cb609fc10581cd0bda08b401993050fa2041c99182290b8f171c957913903e70f4c1e881f28b8f188cb03422d9f4a4f0c7dc4107a1de19c4afc965b04fe082c32a805103ee0a1c73395bb1f7200cc982810702061f42083d17322be0fd48b24103a67200cc98287d90f62166c0de81c100e608b4aca965d045e04c40d280970b8e1c8c08181070f313ee67dc94d11f2559860e893050d5600cc7de565f8a521a9c37953a99a4a4ea40fe565b855e287ab12ca5108c6317205cc46d0f0202e299bc6330c9a224c44e93390fb64cdc98247b5837216ea05cc1ad0a5616bc3da80b8abeb1854afa55f988de118450f55bb855e2872a85c0d72a15552e0d3838927554f8e0bf85088493022c124820d2b76022c124821b18aa0aac14b8b970ce2028c7ac93e317b951164318814a7c71e240d78bbd08be017c733936127c62f42124cc5501160e4c33880a3049209845908b170cf63d6458f8465035e1e140db80bf27864d8458d93e38a3e51129b0c76929ed44be2c5945e8727591caff8b2084933154045867101460924989825f288244bcac082a707263d660dd8483017d0e4e5af87711a763e949e180bd1f360f3c6358b708493092462a808b16420e4c33880a30ee206dc05f84832786))))) (q (q (q (ReplayFast.packedGroup 6 0xcd4980963706de1d045db487d90fa526250fc08f1572287a5dfc46d2c992e4633186650ed21bcc089894b0a2a501c00fc01f07d52ae646d81351571287e511829b1721255e04e845f108522d6295966f0de605fa2dcd62d011e22d42dc8be32aca2e522dcc8b5011e513c2dc95650a524d9a2dcc5b900d6255a2dcc08f289e4d9c33295d70d562c3c2dc8335143d16e6a2789570b7222d249ec4810b7516e6047866526ce575c3558b0f177e0cd43b4948d02323c440dc808f2bae022c3ad84810b72236c98096650b0e24f4ac44bbf86520cf450f4b0f8cc619943b48fa2943f1e0c55c86bf0dda22cc42d8a1f29520a6c49f8b90943f287c49f8a22956b069c1c083ac92af22d4a27808f2aca4cda45ac8b5011e24365ca806b225922d6a2794930a52513c04788b52942286245ad44f011e22d4a5095d6916b0cd4151944f29261aac45a93a1121a255ca508781011e1d8c3ad8ab506de2ae435f86ed116621fcb17941895732e2414d8a1c956b521cb1b4957841619940478bbf1d324564340490da89e198c330808b0ed2044419e83231576255c16196648547513c04782a2916b513ca49808f01162ad445a806b2bad22d619a86ab0f021d8c3ad93a1121a572455c8ac70d7e1bb445988b510fe206ca0c8ded0a9e0dbc3a2490da7421aac33186610ed2044419e8f1106460c8408c8b0f2b9224342f5893d260256261cb91ce961f0e7c5638381239d2ad60479589011e0cd458795c9052e2ad2ae4c55f020d2c3e5538b0f0abe0e04b035493811e52849b3544fac5a023c1c9949300d6289a9d0c55d2b91041e19a81069277069c1c493ab1bc650da339c5db0bc219ca46dc6630cc2023c04588db12760a6c49c493b8cc61984047808b11b6501c14d893aa6cf2e3c14d8a209d33513c51547c582aa1f149e94abb8b1e379a49ec93d12b32aec74c493d86de198c3308763274224f44ac8381121925663b887630ede1da4a0393670392072c4ac4abb87020dc455d566d9bda1af4abb8812accb0e645db91cea7430b0c1b393a106d158ae0cb80be92b358ac193495792ae25642f5565b894e144aaffc5632bfd4f8e3bb93e2ac5b023c33a962d0725194e0c78652a7c706a49f1563182620de49d8562b831e0db2b10c1b32c330294ae5c479017d56ee2c581708643071c0e58320a7c70e2c2b086a92c5616aa45dc8bb0e6545862cc8ec90e06218c46246f18c461bc2406cf0706fa04c44064ed9a72a05526f8c66d1be1255622e8440826b06bcae5408fa7c619c4333808f177a166c045895112aa4f3409a875b0ed2289c04b95bb0fc22ec40d586f317a2042c9568be3066245845ee81b90b6e3bac9b9856b17ca2b0c5eb8389275604cc76c5161944e06ac8b095cb8f120cc429085af259a21eaaddc6710cce023c5de8a27012e04d433786550ed22f1c3f08bb11f46118c5e8851b108555362b68bd6a9f32b0c1c48be4a86f1ddc35386ec9f73118c4214dd1929617aa047c08f1ba204d43b483432aad354682284c3204d19ae2558e8a811f04d40358dd10eb6023c0dc91ab0b6e14a47dc408f826a19ac337867101161da46a891ab0fc2023cae54fa3a95653da047d5bb0d7e1dfc311965b066a023c459885b055e24fc51186f32c624b9a49fc10b2c1124f649f893d0bd5374609a8fa300d637425cbc32b172d3e8e7d193e380d604d27d1c1350eb61da47d1852b2c3246aa7d1c1350eb61da4b0c827f1f4606bc7ae887b115e1e1409a87692356188cb3b87e12b75354615788da929b144c287811b07d5252e1df83bb0a1d24660e583bf0d4217aa0bfc94b129a17aa09ac667026a3154045817f286e2f720bfc6670ce22ef43ad86550ed2117c3c481af1aa22f4428f83cf0b5e21ec43b88571072525c2208bb102fe582435e891917c535460d787890ce2199c5de845f2c7e25549e68b21022658445f195f30a560ce42d78d5110f61afc4578bb12cea59945e3966d174d04d63338c55286e0aacb08813492330d0437b4135963e06bc3c38671162e09fc7d189190cce022c62a963f0caa53e4af9852b1eba21ec43b8857115e20e443096772c420444b3a81352cca553458d84410d7a4f8a09acb1f035e199c3388b19026a59c2b3bc331011d246604582ab123104d6335811d2cea54ac09a86a106de20bc194959aaceb19ac33786710ed204541f5944d064e006c1618242a59b1b0c08587630ed2215c3ff92ccace70bdc87553a785ca42229c7d38f241d04d63b4811d2a56122c35084af064e2c749d38551162a1c2c09a8538ace32c8c58d954d2be6148c9534bd3acde2f7c28f8bd2acdf14ac2918bce97832f04291851b17912f065e0852917a559b6af986ab0ddd59ae7ed820d1fa15996a9583bf094e4f32af9c6232be558fe0e481c728994ac6b1f821b25614b3628394e109160acc35152b1841a44d23a6c5210b5e21ec3ff88af2a7e085404746f3894e4f12377c6f30e9a1bba46dc8db11b217aa48cc91712324f325ccc3cd1d390a8ea5093368117022ca508b99054a0a8c0458667291253425ccc08b29420a8c0458667291228625caca2905362e6250ccb9514490a8e04586672cca286415192cc9433022ca509665052a0a9450c808b0cce1d6c3b492b12c3228fab34c13d0975599604586672cca0aa4966d4a12599599e1999578accb) (ReplayFast.packedGroup 6 0x28c4a078a2e94f329e414d8c1a988b311455248098e0a1ddc35f82b5118a202478356e58ed2144ab71c9fb154a548477d56e1853630fa603c29b180d5b7eade8276adbb0a6cb6a8c371d1e5a32a8fc3950ec61d6ca8f55f1853a28e23fed5f10ff95a6e159812f06d1297eb4d8a5e8ff31fe417d56db947629d4b409498adb30a6c0d581fb188a30146089573186127be1c0837113dd5a1e47f829b12d12fce14d8bf2812b025c04a8c1698030a6c6004a9dad0e2a72b6bc67f0cfa4bbab6ac6a90eee06ac19a95792da7378ca9456d1a5564b9c1fa928aad9f0bcc81e56cd853e308ab64c2af2d915b2e14d8c42ad930a6c61256c7a3fe1b7c90156c5a3f64b2437092c4ad872a0c14e8a34ad8330cc3798c28ad7f06b414d959b15a62b247e38bf8ad6f06bc2d754b5835e52d40d7959b2d6e29541bb8a44ad7b1d8c32a93f72d2b1e040d785af1106206c43b96b72d295aee0d796b2ad730e0cacd56b7ab3655e4b5ac37114dd5aceb4f959a91bf08a402888dead370abcb4d49718452018c104490792e2241a568c29b15a1311614d8c44ad631484293968d294e3092b57c29d13d15ab606d84baad5715bc39f48a383f6293c5168a4714961e0445156a985365a9e19a833117d15a9614d969986563012a8ed51d066a0cc4521551daa3a07eab1ec3890d7e0cc4b1e4a5fad32297ab51c77b1d395a8635486ab150d5a7eb4f8383071227aab4fc9fd070229524b8c29b12e15a7647e88ff280d4e0e9c195a515395a6e14d8c02ad330a745175697ad2e28b2ad1c2af2b455a5e14e8a50ad2b290c5258a55148a1afc2cc9576ad27290414e8aa2ad2353dc22485baad1f0e24b1e568bad1a5a16b458a36ace35a14b38568d85365a32b42c2af2d095a361578c2eace359c454d568b853a2a325c8c52b0a52148c14d8c2d1722308ab44c52b0a52148c5408b9115155a1e14d8c3c920b1da44828a9d120e147ca038525151e1bcc5425685853630ea97bd68525ee0a6c6205685a5ee2a82b41c573097a13e2b40ca75079e2a2ab3fca4f070227dab38c29d14750b163b482c5064659c4a035383953a2a942b089faa36f0a7c61a5051a3ca4e0c9074921a0a243b417091b68b0f1d8c3ad8587124159f611c8082acf706ec052847d017d59e63c383acac5b089c1118324905701f4b16440590561012b3bc03b006e4082b3ac783075959c601582ceacdf185c1f7561da49e19ec926508d9fa60b948464b4b96965874b164ff185c63fc2b1ec7832c795996908867b241d58be2548512ac5b18f4122562b837616eab11c01303b251e2b0ec023059d581e30b83e6ab130b748c35565a39e3fd41729176aa67017473342c582320b12572c37107020e0c572551184ee09f41c78244a9b707240e28276a8d7513ca3589dca89f14aca2754938a52148c60f829d19a52be628f8af8a8d7147c4e4544f8a4626faa1bc27906d209128c8c38323214ffe1c083831619294e0d3838114a62ad25f5c37517d52b2e1c083711595470681d8add06ea314a81dc38106e22b8a740ce81053a2b4e1c0838315a53a061c083831615237e3b887630ede1d6c46f483d8d7a20f2451c1af0b7120f61e78441107a20e442b88772c3a5822284c561020d05e62848179011e228c333903a927f284422f8a089207035c1ac82c8916b015c1f548a382f24cdc284c179011e06dc45a866701464ffc05f808f0cce1e0c15382a10ce22d7c32a845d11462dc4291848316fa06bc2d7887b10ee215c41c85089147017c73393608a131af41e788a30a1122d60bc885da9420e4a42acb7f0a3e2dca0bcc855011e0a9c03582a515421da4a6d87e114be19c442e808b120622d49e686bf06621e0c53b875b0caa294467c837f151a148c0bc92cd08ba205c55a946b13f12176047885500d6536c3b487e10ce20a941538aa114be294453b8f5d06620dfc3914179908624fc0bc962310b933e63b494f71467185ca5548dfa7c20822445c52b0a3e33e242ac08f01161da433286670cc61984a499511225a2c3c1f38855067a04441908323054a0a5446f8a33146e17ac1e782c3145a0dfc19a91c112a60e6242acb0f0cce198433186650caa0a9414a944f0f0628bc46f8a3311ba28dc35f85eb0b36148c085893f259a217442a888b100622b418982b31d02254c5208703286e28e42558a34aa631174a365511aaca524e3338665011e01ac8968295292614ac1528a2d14660dfc19a8680a95314847e348df854a237aa49c2a51475513e1528331145d4fb61678326a72714ac9f147c5834e038c3e25367823a2464193531783220db2980c6e125c525862b9854492bf25844af9406a55b061cb155159a62e55b2896c295054a28fa839c3cd0a2d296e1e694988f8b1c0c2ad81330f8923ae38293ed0b5d19ae47488eb14ae296c33585ea9d33051c74c4fa38ae6556a4aec7810b2a2584a07895c9ebb0a9454d4e998ae64e4a5dbc1a902623d749d1834e95730984127907294cb54cca984a1f8ec61d6c3a0490d856a2992481c2a7054a240245ac2a7054a240a151c1c9038e072ca88408f811e4ab4151487d8702546a2dcc45f079e21f42d7408f811e24342dc875b116a236e0dc94d2916b513ca50944f0cc6199404585b917221da433088b50546023c3b1875b14322efc50f833d1e220464a4695d711b6)) (q (ReplayFast.packedGroup 6 0xa6c0d587832cea205c40c87ff10fe241460093c31d4524162d785ad0a42149c2a7945f183d200e4ad88030bd5237e08881db0246237a013c111021a0b24089818f0cca198c33094db0ec65b9c13e9437039a009c2f5880311931a1c22e8809853606ac40496e1180230b4ab98c0c901306ac14d81350d5255e41c188172c6e1fdc29082fb18160ad45ff41358536301c09a8c3290072fcc2c3c29b17e22fb45f484670269043e0c08111022605f4332806b0caa54742c385a7021e0dbc343845d10031e0c4008a75153e2974534859b0fe920063c185952d2a14845488a6714b21fd63828802821f1954035811303020444a8e85870b4e05f43318665021e0fbc0c3818f0fea05a407c81212d4247a4909852b2d011fd60358113022206042c3951d02fa521c32a85a70cca1fd453a89f7153e29744048a688feb14acb5e45a794aa29141bb8a4f14aa292c52285950f0259b22c3ca9d188a07ec5368a8f14c206bcab941818222065c0c3818f02fa1994331817929b601ac3b186550246169c1c7858710020764138836d2c3e179c0c08409120a5aa432a817900d605f433287630b4e0e3c2c394db0cc60444091880104e207640c38197031e0db4b0f85e70302102448281db039a0dbc464868708ba1fd45c8842524263dc4908914913c24762464c76302f2169c1b788c8920b2a74a908952900304444b8458782f21d8c2d3838f06de04440898197030e063c0be94db00d6547440081cd03b2076c138836d2c3e179c0c08409120a2b44a4386650ec6161c4f68a5d2726298a568ca4f14aa27aca548a4a920b05f4035890527052006088812302fa198c4b845a784fa07642d347f5831e0db415987f51802301c3c081ad0d5216b4a7e82fa8feb063c1b682b302023a8c3fa88010d5221fcb7087812de5254e54e8ad1188a29e4a7695071df523260be868708ba07ec5f98781035a4e4429585ae8b4f0444086818f29b609e41b48239059a179c98d4587831e0db415981011d461fd440086a910822904a5c8a7a86f3293c5258135148505f61bc89530eb605f4ad18379037201ac4b7817929b6540446494a50b0e18f413c82770372551c0b382270259161e03592f70ec6195408981110b0e5a2c52f85a70ae253622d3c5990eee0abc1c18cab1006169a464c06b25ee05f4ad195010d520de40dc81791d0223241cd827d04f218f40888a5f065a40ea464c17d2b463a0403592f72a021aa44b78179048e0d1ca8f8a5f065a232413b82271ef2487c8a7863327964ce44498ddb24391fd61968101031e0db41598ea30fea0bea464c17d2b4601ac97b8a5f065a0de40bc94db0472161c46482712077089c8e748c9847206e43ad87710ede09f41ad81a1280211342dd458780d625bc034931a8303063c0cb8083263505f61bc81b900d605e432a87692d2e40ecb7794f10b0e5a4c1bd870511924bdc3c196972a3a297c15a8803030205f43fec7fd1d4553c6035903b06f206e44a996ef25ee1e0cb4b81790caa5a4c1cd870504f218f408981112d165474a788a5ea07701ac4b781792a3e5be481d551f8ed20cf4b7b503b80d64bdcb4b817929b625bca5296f50f060de4a8e903b1569500603180b0a7c71d6c46d503ba5ee297c35f951d2d2e5a4c354969f0f0606e43ad8817102a22bc45386eb0b6e153c39987390e0619ec2b68a9486f301ac97b817906f25a149f1951f00d64bdc1bc968527c659c4ad1876905360abc19a903b181e2b3c6f68131102e204ca0087ff100e3094af88a5f067a5234159938b2dd630dab46c1db04ed57c615a94e11d4653fcb4681012a2630da9f1d6712b461da4a8096b127c52326088880fabe218f63b8876f0c7a091441580790341200e35f832d056a2324401880f1d460d4e0bd8352ad631aa40d687630ed20a6c1578383066a58546078c370e0a5ac4b7896dd18495a16035896f02f2536ca5296f92d0952963b1876f0ed206c409d838f294a05a41b4823901ee03c462f931b2df6549ab7bc111291a0464af896cb8586536c1ab8b4b03b209f29f1d3e32ce15a163b4806b25ee59c41bc93e3ab465404354829b055e0cd4b0a8acf27c65ac461b5501855e5b2a1bcc06b2ce205e4b7b95012d26547c03596ef2d2e4bdc0bc83792de955be2ba873e86f30de409894012d861e043b48335156a205c40987ff100e55bc52f833d02225234159834f045657c6b168276aadf1afc15a94ff2ade0c4ca70834f02025a1414095131471540603596972ce24bdc3b495f103625bbc382969706f61aa43c085950caa1da419a81af2af25bc440b8813102a5b0c4579577114e373c35f93d32d0a297c2a786f3067a5234a8082ceadef01acb4b896f02f2536c3b887630ede1da4b7b96932be206c409d838f294a05a41b4823901ee03c498d8c5f03425bee02a80ad1e2219cc16655f1a5ee59c4b7a85610d520cd4b0a81070a42149cb4296c30226544caf88a94adef1d6c0bc87632ded5be63b1875b2def0e443a056f5ad5e27e2b79c1ad0a5616aa36dc7050b2a1df42d6887710f2220cabb88a710361ccc36d8decade31a9c293855d29e95bbe9818a6aaddb117c5235411a8224f4ab75c5751bcd2fae14d8beb2c6d5ba614d8be892b70a6c4ad48098b362022b73c1db04f9378e6f186eeac83378cb20540f839207141394c1b8eee) (q (ReplayFast.packedGroup 6 0x1afc15a83712a762a4c08085a72dd62a0435583152d121bb218ac6bf0f0622b418a87fb100e0a04751817b069d040635f87830202044c7518a8b0ff65bac4568a810d56147437642fb826a01aca8e810f02fa05e417d9487035e1e0433286630cc2536c32a87690a2e169c1bc87c50db60eb4b1b88190a4e210428a8a3514b629c236dc36f13de19ae33582788a2f044c1bcc52b035e0de217dc6652dda29140d786630cc2536c3b482fb0a2e169c3e28a490a4e566c1b7837504f219ac4f545a78cc6076c13b8971025618f228bc1af149614841bcd6bd06de566a17dc8e70226237c1bc9406826b01aca8e810f02fa199432a8769153a29e451f81fb14da2984a90809d0f1206bc15a8371075a205c40c87ff1082538422095d1151d043e013817d02f21d8c1c893f6804f05e43b48027026a1b6cb168179004e04d436d81db039a043c0be94db00d60bec54e96872dc22fcc6009407065a1a1c22e87c118020cb440442fb82f2009c09a86db021e05f4a6d82fb0b4e145a3e2c6f31ba1169e27e81ad03b619543b4829b2d52521c2d387c50d520e0cabc96152c6e204c293895d278a501c25786f318411f163b48c1312e60dc4a0396370a4e5b022d3d6a9053606b43b4895b17d22fe4a0396290de62fba28bc17d0cca01aca908c4514f253b428b81fa85f7043c0bc8027026a1b6c0be94db2db21984331866503b6200c0e696a905f62324a034135821e009c0be866500d605e43b48135067a3c44a46811903020efc483895b061e5a1c17dc29b12e6258c29096d483030b0ca6d8180826b043c013817d05f604d4b708bf318020cb42d387c18cca025432a8769053606acabc8c171032210428a8687079a25522d3c10f026a2fcc17d96e1053630b429196d4826b0bec087802702fa05e409a829b2d5211b433287c11f3606b43c086550ed22fb404b85a7159214542b08b988f8306b43c0866517f2307404b85a715a657a22d3c7630caa1da40d8838f27ae04ec1b4854f02e641cc74e4135821e11b408782fb2d5205e4a6d817d026a3e6cb54829b0cca256c5f885870a42501cb5f838f2dcd04d6236829b2d5204d46198973280e1484b73836f2c6d0bee087802702fa19940358a9d2a42311453c94ed03f60bec28bc6550ed25a941c18ded10322104a9a42fb83f6043c0be866500d6311454e952105365a941c18c310347147cb1b410f804e05f4332806b02f219543b4810f03460cf4788948d05664e6c18782fb0db6073428b8a750f062a7c5278a691516166c19a83830d521c1435e87f88a2f05f43b481a31e22009c087868708ba0bec332833d291a4e6c18782b300d6169c28b46db84fa09dc1cd866b836218f22d3c6650ec619540d785a70d520cd41c1961512a637b45448a3714e6299c409809d0e0a1b6c2a794c88b4f06bc3c085951496291429086bd11d5145e52a8a6f14f60cd41b8872285f705f433280270346043c0358a9d188a548417d430f8ed254cc28b42fb8ef601ac53681fb0ed205e43e089fb0362203a0d1c06b021e068c0be86650caa1e0c17d8a75153e29745278a690b360e0c3fa42fb80d6043c0d1951d02f205f4013830f290e06bc48285950f06199433186610ec619543b494b50a4e14541e685a706de0e6c6f681b1102e2064409863d0fee21fc42082770b5a27cc0e681db0a9e154c3548c1b0cd60beca4c890c8b4f5b9cb44430f80d6043c0d1951d02fa199432a85a714b220041c196b48347547454e8c45147e07ec1c18a6d14c237b438282b51026201c1a9830e821f05f4331866102f2536c03587630ed2043c0d1833d291a0b0c3e2838f06ae0d6413b81db2d3a17ac48c8687077a242c47388d70a9a1174354955d11f51f16b7385eb1216464447341a3834601aca8e810f004e05f40bc89ed153e28eca438a4f0cca29d43c186550ed25b940b987c5071e27dc55a881910825424a4c47c587061d8c3b496e706d25a7409d81470de627dc54987c5150127b6035951d021e05f44f6836f14c7521caf449f39482526453d49ed82f201aca6d817d004e043ca8e81a3035e241433186612dce14aca4381af2d721d8c3b4890b0bd61bcc54396e50a4e05cca8b96ba920b199432a876914aa291c5218a2d013a58a452495130a2a293434383cd0aa61174b5141a380d65474087817d0cca05e432a8783120a27b40d1838f13ee2ad440c8a5910825b6a0d1c06b13da2a2c52e810b0caa05f43328027021e241454f83830d5228ec53a951d02f21d8c3b7827d04f2073411c89f30346069c4fb95270162015cb40923c93e70e0cabc881710321fdcad9969b05f527b632a806b02fa199408789052a3a198c330817929b606bc52c89ed06de0e3cb3a96371032148443f8a911df627ca4f6d6e713d92966a43817c93db06bc4f688f7152229642f586a92c52585453e8e99151127b60d7852112a65accb5081b1027652ea482ca4f1147292c29088a2821f05f4332817929b601ac3b48907021e0ca4a8e948d058604640c0d6cb2d1a501a087c1fb188a0e0c54e877b035e37b440c952110fe5b8c2d681b1071e153c9eb402782fa1994331866102f2536c08981110302043cb6c88df10060cd40bc94db02fa19843318665022604440c0810f02025b6446f8803031e009c1b7839b0d0e117448249538f021484a978dce920b) (ReplayFast.packedGroup 6 0x120c2da4095812a5a82603d5a32d2d3016157829d140109060da8585032205ac07b945f261a2dbc603838f048217443208c04980f0914ade85d1180b4c842184c018f2616da5ffc0f701e20e94a0f81a10272317a5f6cbed03f52dbe1d281b50b3a2dbc08f8bff0272029c0d04bff836a16145b785b70eb603dc0788b4b17fb55c4016941f00a20a425b7c585036a2dbc2db4bfb83f62dac3568b8497e728545f8c2af17012fb6313862316912fae1068219220d2dbe0da858502d606447ac8139027a04ec73a875b05224cfc02885b5025a11d4112806d00822dbc9ea843097d3071c1494b99ac4a11bc2308a4697231744a8c4b6f846e54625a7c1b50b0a16d424184750b6e1d7c3ab875918d653dc9e288b500ae176c05894d927dd2d2e1de83b9086129de23a934083ab2a3453b8a9515460f3c24685572545039601b80e503a92b8e19a8c6895a32b4415782a5178d2b4e55082a517c52b4654182a714412b3615782a503562e9c5e88bc717c60cd435596d30759007e2ef801e9597146c4db4ac98d7a148cb044a9195222ae615395ee9523286c1578ba69513176c45a4a7d80da013402984588ffb014c036435396d6188c5b44177872a1d1a0bac17702ea1ff2189c81710261ffc4038353062529ee2c4874694f30474756935513de432253ac7630eae1a12537c111064d29b60dc8a698f2616ea077c60109a20314ac140e981de000c0744a6798d20abc5244a638c6209846ed480f99fe34342ad8b048cc3203c3304a61a3aa10048ff4a5d853a2ce252dc0311c111f0630087c094b31b34b2d4a5383723baa4fdc65f293112ce36684b293e717ec69246f38d9a1bca125c6d5049527be30f964493db17dc6b045338b2e14ca4c2c5972665107ea74841e822b186408a497392e6087410b906892e7439c107913492e31e042d549678426087c89a4965842e0874835495fa20a4854108909c8303060412ccab904de09641358f3c92bb4454858821124cd256e9b3935492ab254c93683fb24f1254e20083f32539243692d83ff244d241e09181a0920b0fcc20083fd253923ee466901f09ba130c82348eba4b6443c10890aa91cf07446e586b68e1301443844549831e152246fc56510da208a2a1c07f0a86052246bd269222e084485948c9829e2af2456c29705563092451c331169d2156294852319a520f630c8202901f0a5c1558c3a90132c8c1988b129007189c3128ce680ef01dcadc4801898e136496d47fb89be135c26290408f4b012c3d247f9965e0a745b447f58bea4bba3e0c5f90be643ca3d4c5f50bf6180494747098c32081236dc6db09ce134490546dba3be134c8eb46b58d261ad2335c663136e146c4e446638a4614a44d4466196fa0a7459a45a781aa05222c3c8550a4614ac5b745178bf617bc873437984da51821a7c6a12d590c567a482611f4a097c7a4430fa46a49241fc925a85f7486c136909e858b3e1413690ae83033e1c8ab8253216105f606a84b6826b04d4561837315c504d61c2837517690466129965c821f08d413b41098e0604cc2ad8538820b034435141019df64e8c4c240958d521aac14d8c28810b06e43ad87692d2101be1b5907106cd009e0be948902fa1994330817929b61d6c3b18769004e040419e8f110222523408c810f2c460c549cd830f03020bec09a82c500de4fdc39f836f0a9e0d3c5f980950caa1da414d81ab0f060cd4606896512ce305c5668c2d156a166c09888191026533c3d48a5310821c243858105021202dc0428c87087d0d3e19e8769291a04443328f1127360c3c1a741358baa04d21a7c29b08da06b43328655069e0cd428b95d8869f1e045f68bf1012e148441e42fb83021da40808f1102fa1994088833d291a043c9cd830f004e1d6c03587630caa2a74a908a7929da1cfc2a781ad05361e24b318c30830305e401381010222043c18a833d0ed25234159875b00d61d8c0c082fb149e29a44fb967f0f060cd40d383ad0e7e2064409854f0f86201cb18938b15025bac54942fb830205f40808111021e05e403582fb0db60cd453142fb80d60404088810f030205f433287691e220cf4a46939b061e1954451418182020cf43b4948d05660464088802702fa19943ad806b02f21d8c4838a9d03f654840c08789035e0c5436d8a6d13f61cfc2a785ad10ee21e44039395271658c454b96eb150904d6a6d85d303b62d2c13b410182fa19940bc94db00d6043c080813505f60d3cb438bf318020de4a03431583620e5418a4379865a1afc32a8769053606ac3c18c0d182e4f0c1b8859b075a54ec40b8c350ffe538461684af27890d3e0bc817d021e040409a8027035a0bec14d96a9069e11b4331866129b61da41bc81130f8a145c6f696371026149c403894b0a262ff460494ff280e12bc610451786de19ac56543798f02165432a83790a42149c6058bff183e0dc435f96eb2a7630aa1bcc7812b3616bc1b8887b18162fec966895e869f5aa414d81ad0cca536c3b4895b17da501c23385870de6044c5f7852717d6566c564836f0cd50c5631e827885f7237c2d341358202043c0be866500d62a74a908a7929da07ec32a876905365a946088c05056a0dc46f6881710321ffc42094e1088257446184101821e009c0be866502f201ac32a951d026a0bec53a8a3b14ba293c534859b0f06)))) (q (q (ReplayFast.packedGroup 6 0x6e4ab1445788ae11741f08513030e16ec3ad8a690b6a065ca9890470afa1c6499e84292191115e22e859b0b2e1d643b485b30b76062422b933d0afa32ba22bc3e108ba1d642dd81870a220eec2d986d10d921b34a9883c9208e15f42cb871913563bb21f0c3e108ba115c54bc57d1e55115e1f0840d208e117454b962b288e06ec3ad87930b6a1c6422b84291dfe0ff473c4a9787c2411c2cb845d152e16cc3c987950f1e341254bc3e108ba1ed41f085831a0e10341e490470b2e11743ad87930f2a1c6454b933d08de331466d4d07a08e165c22e81890b6a29a42dd87950f1e15f438c80a51a0b2a5c2378cdb1a0a1a9c68347198b36165c38c8cae952f29fc54b86a715310f861e4859b0b2e16642ca845d19da330488a83e1229e02a4228842d0b2a165c4e6859919da0efc020964b2641453e2cd85970b2a330422e914f267a1664676911507be27341df840d0792411c20c85eb094e3364662ccc51dfe10a426d8e78a29f165c2ca859919da445428589cd0b3633041df840d07921d6c6f884a719b2165c2ca86f51dfe14a468051158b2a165c2cd8cc10b3233b41df845d222a4d8422c51158b2a165c4e6859b1982166467683c908ba065c71c85150ed21b342298eed883217aa661c4bf1dda133c2698cc2a083114c22a876329953a6e2a285470ec6535a74ad5a7271939660a394849beb15e42a249618b3216544de859b1972165c67689bf0ec637c4255896090d3378465f47198b36165c43447158e2a1c642f54d81814a1162662cf0f09c21394661ce792b223602435c78d0d1121a666186a7198921161238f9a881b411c43483ff108a37d4206886b0aca100c772440d908a21a41e4904708063b941e58429097e3ac424d932b081921ae2018ef8908b100c6a2904710d20ffc73786790792166c2ca83cb097e13ac77c90ef10d621148204e21808a13bc9904def89c23be26dbc2f11bdd0f2682390c907923c6c434c4031e091f8e4238497892e20da1e4c6030b9e165c2ca845d079236dc77f83f71d360104a5583c50fc610a420b8f0f0e52135c66f8cd90f1e16ca3f1c45d1d7218c4206883710664cec3ed884d1126445472c88691dda10bc6a787e3229d21a62cb85990d22159424d84a31e1e134c0608ec11b010f2620183c90c0636b4758840d2676224c9bc8d4488e7103443490ee8793100c1fc8e950b9e180c6d685d30bda0f141e484291d2252ac20b84730d263b941a78e2088e719e40298ef91a8a3b94136803327de11cc6bc889f05f222fa74ac67907f2180c2eb85d50bda173c2cb85990d220f242b284291a9236c474a826d0066014ca5584730836213401680c10945455e22888b4a29f4bec8a747e380664bec3f18d8102ce39628a7d42f1b0144561359334a21f4ca4356938c908f166c2cb8846a1df165c2ca90ee8937165c2cc86910935432686483ff07fa3bfa864ce791beb100c73745658b2e166434884cb0aca37d424d45658b2e165439484cb0ac922ae2cb8599099e1a4486488aaa1df1ca42b250c9a86a126a206c59b0b2e18c42064d8d843a3632423c075081d11ce2cd85950fae211c9828473041602cc0364567829e159a839c40f10d34cec434507181a200b2823cf0b08063c82820c0b708e540ee3ca934882ef163c0bb44b78a8212ec25b86cd29ed3e9631884129f37011c9974f958f0a16b27a4d4530b9e51da79fc1af1f29361e01f80511b0d3cf61d186cb0ee53a7602e8e9c9e5706e42da4eeb8d921bda76ed2f9041137466e882f905c63f92751cf8f1f2e0fd47d74e9d8c3e0faa74cce0b07f6385271cc6d10a2938261df84a9283d37467e282e520fd343633393451a1a0a326c5c69b059535862ff957e9a4b1a9cafc46998d3a1a643b9470f8e1e090a686c0a7048532ae240868a871b06941c6808702ad1cc6389836c81fb1c0c2ab873081eb03d407e941e990f1dec2ae86ad0e0a53cc2d44c459c7638e40d04c338d8e1b142f54c2ba40a484c26791d8983f1b5453c4c1d86824d2a60dc6c90de9305eae9934d26b1304e36587e098131e146044c0d8f161cfa604c1ad08e216ba602cf2b05ca3cfa5fdc64f0a7600025d4c6c90a292e466028b370536284a5a5d2f70a522b36b6496c283ab186c3b94095ac0231f42c281d5169602547ac8acd02760e640b880f70252315403195fb130d2dbe0ae827c969f593c5fd41d583aa16140da9505012a2dbc5668139169e2e44b6f84309723010499085d128f12d3e2c28095159a04dc09c818f036a54145b78c0126e603e43ac812d09f60f1c5a7827700c609141a285e1059e58ea5a7c3b929b6261a0eac1b50b0a075407c84fb1cea04b44b7c227277907560ea80950b0a00fc6c58acd027a04e44b78b9128a525be2c28095159a00fc0e28f5916de31f4031896f130d2b360da859d02d64d7c3af85b684830cb452f41d5836a161423a85b4812b06d42c28191261a05ac04a93b508ea02a40568ba9085e09041de8c5f038a09dc76e409583220754606809500360fa20eac58528be06d40b58b6f169d02562c2819128be06d40b580f7181a01e460480f1261a0dbc5b78c0118fa55a42db96010eea1d5ca6c84b7012a362c13b90d917822b448778acd03a90256a2f968b25ee301c29180952da13046a4992f6981b30245b78c0b809a02c2604c585036a) (q (ReplayFast.packedGroup 6 0x9540eb87d126721fc444281eb057a002c140822e83d7074c0f581fd1a8507be6a1807309ce35dc2708ef7099e3b8c06884bf1d8a39443958dc91c3e17e413781ef1d5e56fc6fe8e13264a3ca20f7c07309ce35dc2708ef7099e3b8c06884bf1d8a39441378dc91c3e07b434983b10c6227b20f6c2e305be07b46d540738bf20ec41d083a3074a01cc6fe95bd1d5e18c46a18035110201d440f88290f7e1f6c1a48d7725f636ac0f782e505ee387c72882cb04e21784a2441ef8c62074c0f78e1f1b92576a0f7c7f1037e1a4c06188850f3207bc15e434983a606fc6fb8e1f0d2622143078efc80e727841a480731dc527866bb8d15110227847348e1e9a2b35dc1e08d151a7e387a4f0c2e501860f7601c83dc8693397c6d58d4301a2372470f89e126d63bdc1a484ed03db3b1472840739cd2387c34980c900e622046a140738c6617e41d881d3037e207c99c88851a8601cc0fe81ed006a1e62734c6330bf20f041d881d3037e37dc6e48d151aee3b8c01a807311020314348881f0f324ce444281ed03f9397e1d083a304aa34dc72dc2f905c635dca7d8e1e9c8f0ad48bb4e118b4252f26f4c4a51f45365e97e81fa9acf1e5465544878f2a121c3444d1d8d22031468e4141828212b42a345b58bfe57922d3c195032606440c781850b7616d43ac856d0b4e144a6a8c60125e134be01e907090a7214c43c466f8146513499f81a10cde590a0bac37b02e9341e36586fc896b14fc25a4be98bf62fa2682d5f5169909467a882511ebd33be4a5851303420344aaa4cc582ce09f2661c1cd1ba2467c1709028997b17e42f985fd25dd32ee26184db1f5532b68ec920509a23ffa5f4c03304da3a521a8c37722b20d422a6c54d24dd2e3e0e48be8971316147434a739d5a27bc12542fd866a0e0c35482fc867f1e4419f86fc8577261c0b4423fa80e1a1211ec23d1a2a384411f8f251cfa0e843b8875f07460e9473b86850cf6303c60182b517e908f611f8de91cfa3c940fe9339112618cc11e824714e508fe11e82471cfa0e841d295bd1cbe0ed43188d2f047e34bc15d83a5074256f472f8e7d0c6208f41238b8905a10aee0e982151ced08fe6cb82711c8e0aec11f8e10970f00c40a6808c94e7376c73b42d18bf6354c4f942bb87420e8c6e28df71cd23a0c52d8d66847f3a0c16f869313d908f65c3829d07420e94539823f0bc20e8c11e802305a2384473e8d2f04ce4f5472f83b50c56074c0df87710ebe39dc342860f1bb617bc5d88bb50576224a5c4c67b1ced2e1e1d28e7d14e634bc13383a317120e8411f85e1047a008c1688e11195a2e2a539ce7d07420e8c1d28de91e4a093c5c58b8914e62e1ca7d82b51c2129ce5398e4707460e945c483a11716359c5c78e11195b0ad45c34b8f8ece0e843af83a3074a37147348e8307320e5c269873f0b1a2e3a539c3a507422e2c3b3875f06de0ddc3a08b9a939b00f4759815f26bd26ae4d5904d2512134496b49ab9aa21374263928092c3067c2ce818d0b4602fc663493babd603aa3d2c1bf0f4921a63bd92968a9b4aac26792a0895f1a4425041758e0a0ad419686bf062605d49d54457837204b20bac32d056a05d2227c9ef015e3a7220ec561035253d20a2c1450839107e2be840d837616d21f1c73318ea59d21f0c33112750f2633683df08b1005e22e83e107c645341f083e30ada005c22e83e107c6113c3ac84af08ae1e543ab90470b3616d40c281bb0a961034659846f14e1005e22e83e107c6113c3ac84af08ae0f24990856d0022005c2da81870a2a107c1f544af8ad6544c0c385b4889f0f8c1f0859b0b32113c25787931bc232f2257c45d07c645341f0444f87c60f84823859b0b32117422784af0d4e21a42d985bb0ade06242a68cbe90d3411c25786a707c60f842cd85990f1e21a2257c45d07c60f842cd859908ae32b42b585b30b6a1e540dd8cbb08de29ca22bc3e31bc20f82227c3e307c211743ad914c883b0504016440d881a136c26b84c51ce614f4735440d9cde133c2708ee50a7a3be21f1c3e10792166c2cc859507c632e44d089a3089e103425783cb0ae61294368871508ae17ac20e8544895f16542cd83e3089e1664a7b8cb888af12bc22b444f8b2a166c1f189a10b3232e420f844e88af1b344a6441f87c20f2436890c9079601042b99513031e107a227c3e3295510362068e6f07e23a42206c3f707fa396a1f1c3e3081a0f8425283c9079643221f1d0c907c2105c20683c908ba0f8c82084eb07950f8e1f084170b3216544de840d079211741f183ed0022015c990896126790f8e1df866d07c64cf405483cb008252ba206c3e1082e11741f08e9b0b321654227840d0792411c661857319a1113e1f0845d198a115c3b48763089e5584289445788ba0f8422b81970a99115e22e8cc507c2144c3b084570a9b105c99e4457832211442a643e18b36165c2cc859508ba0f8422b8ced198226ac67789cd0a2602943ac8a9308de1a2467f49ab88ae0f844d549cd8b2a115c2cb845d07c21664676859b198233141ef89cd139e0f2499e8cef0a261b347764cef8b2e16542cc811319d93316288850f032e1da422c49ab8b2e16542cc8ced0ed24f1222bc5970b32117422b89ab14da33ba4d5c5990b2e54c422b8cf108ba411c3538a97199d115e1f0840d0792411c66184568e33) (ReplayFast.packedGroup 6 0x5aa3e0c1432cf912c693b92c909ce40d2243c1a90aaa45ca202c405096234ec24344b1880a120c25882ab0f820a5c620862706721e0c20281b70b763cac5c4878f159e310caa58817115e597c2be88ac89634644202806500a60eec2418f592cf6027caaa960507d6173c2ec861b278a12c4254947a880b06dc3e083cd112e39a433081af0f1229a46778a5d0a5616bc20288770c4620e459b89fb2c322d7a534c45d28ae29a2734cd3b29dd37461bb956c94bb29745c04cef8f1206bc1558297188214ac3138404912f52843e089ef222a1d7c03281b7112e02ec23c80532c0a0fac3cd8c6b26c646aa44bc7c113de1d7c3ac8065036e026c02983bb017e029404f801f2c0a00b40db92ad1dde0194677812d208e0d123e0cdd10f8202ec05e809b00a60eec7ab81c5007e0e4c940875f0f161bec0918e69034209e44c3889707354a5e2b081a928454a0682e86f49eaf3d5c37d522d88f258127abd05d0f8202ec05e8f5700ca048c734875f0de939a60e4809b1cd2068282ec61b0d9256827abcdd104ee0e4a734c09b00a60eec9b1807d2b4200b406a8d6c97d72facb2b8e689e774cec741c4350821374624287c09a87350c1068e829a873d5c10d8f3a9a77199451947c1836e1f02622cdd118891f0602983bb255a02fc052809f003e58141f585cf0bb234ec02083cb0f8200b269dd2ad1a8602fc04f80a5085a41742194a698cc2117c2358c19052e34ea0ddc1bb14d146aea298276a32324b414e891a951b28341578a8ca2b32d2414e8b26a22b44541c9514f85362cb28a6c29b1675449e501829b164d0d463828350a22b31540bc8d7692b71b544ad43efa9ca092cb3783ef0522186c97a4a8d96e20aa454650cf94360aa458850c996860aa45244f4fa1923d3c5284feda09e3f3c1718feca1930aac1578a02a0e30bbc173925e95472d641bb8b8494530aa4551431d942a0a845144249863a0922832c6cb2ab1164629e8590a0c3289ca9b8bdca0bb14f4211473ba8661cec39e877293f327e414d8acea08f315c06d9354a0830984a0547c18d9258ba210c0a908411ea63d487c1273d253e820867f129d410693c867d251d408e87386e121d53fcea1892e49f47106499e4f4f85522d225f9cf4f17e53d7e0d88bff02593d3e15582a915412b4e56982a723553ca654182a916d13c96a378f252012136c80c4f2589ba137c9164f09a5fe5872781c5270a322dca77fc45108593bf68eb84c523bd38d681484d7204532ee1389130849f32ec7d484cf1f6508be12782810c6638d4004822e9def13740948fd09ddb3bb410a821b20dd3bb6879820d22713b8e9bd864e9d97162427d4eaf852e0aa451a4e9b85e604a47ed4e9585ba422a748ce9120c2085485e4e918436083488f4e879d0e086c10691269d0f433c10a9064983b178460e4e83842a3d3a73ec2ab052e0aa451e4e79a6fa440a73bc22303c139a65f5905d042a427a72fd68309f52fae10d8bea9cb7427c36f90a29ca3199c0134e1f866228125a8c33116a137f63ac95e68843108499e4dc9843e08648734daba73620ba6bbc0a3052111fe052866508fe4cf26b6c1131a871b2428943db82660f6a68ac78d2855169e1d281b918d601fca3f80950b4d344e08896429987023c3424c578daa4a7a622ccc32181307611b93468fcb0dec15a94ff2a7a53823efc57f0f1e16da0f8c2150cf6183c2f781ed05021f943ef933103e20cc431449ed834204ac19149e184fe07f24c6c4431d391d0e9db80e88e4b0b8c17a82f91fc51bc637882e105e6464a378d01905b63fca325c6cb1839184e35e85230de11846098837d02ad0f6e0d485551f2a2fdc29c41ef802600fca3c41e985560abc50b40739a863c0c0398dab04da00cc0f781d307420e9410689f30fa21f6499c87b103da37f4ade8de51d5d01ce039823d03d239446a18f031f3609c46fe81d3050207f499c8893048e184c6ed8efc83df3c0c6a181ef1b5617ec1ed83a103d239440a5839b0c263bdc38f8199033a062c0c983a3029e518c6bb94fb1c3e0b540948c4483df0e840f48e5102960e5c1388d431bfa07bc2f78efc87b707a472883a102960e5c123839b0e3e074c7818f090bee350c1ed86130c96224c44e93390fb618446d5827103da37f2308c6112719184e1d083a50c6618c46fe95bd1d5d0f6e78183db0cfa3b2a308c3a10746396a1edc073085608f215ecae52b0907a6784836f0ece1d7c3a081e91aee0bdc0f48d7706de0e840c581932b1a350a0f4c073047a01140f48dab07b60e841d194fb1c3e3c2416f836f0ece1d7c0c581931dee1d0c3968c5706ea05bc57042b98ece1d7c3a241e99e1217fc1d083a329f6387c34982db06de1d9c3af83a51e061d046a1872b18ae00cc2da82bd131a313c5fc82b90fa21f6c0f48dfc80e701cc781434989c24bc2039c0731e110af679482db26721f449c641ef84b6074c1d0839b0e3e384c449933903db0a040fe41eb87420e6a039c5f90762074c0df8d1307420e9403984bf099e139c2708ee31aee3bdc6e480d11c3e1a4c0f681ef1b5600ec0f58dfd2b7a3abc6a1863100ea2fa49c6826d28c61f443ec87210e4a4cec44287b126b2185430986110112025c6b641eb83de36ac01d8073097e139c6bb84e11dee133c77180d11b92387c0f686930bf20ec40e981bf0c66))) (q (ReplayFast.packedGroup 6 0x376630093049a1b0ee41df901f25162fde82784d125b12e363b087408e4b11dc1b145018a0214e21b1c3bb077a0d8a2d5c56103521dec28c8ec917ee16aa378c7250de12d4622e842c96530ee41df92df25aa13249434aa7877a0efcaf0465d9df642fc32e49ed93da158c2b089ae93db24442ae891493bb08cc13c48218f2a208249ec1b92a8922ee07186ad2bfd1d3e0dc8c008e930ef41df87111be91c3e338870e8e470f3ca4b851f0e9d1c3e1dd83bd015e116a37fc1290df518fe1dd83bf089f044c28843ef877e1494294851b13ba35b44df43638cca114a1b0c13d29d109260578748847f0bd484441ef8b9e176c11f41158e063b243bb86a710c222ea05cc341191500be0f781150e3a07bc08a8d3b06c61cec04d83bb005e028ca0b8b29263100be05c81ef07de00bc08a8d3b06c639b439d83a50136014c036803f0492062409581b903624d1498c8361105e1dcc3c6844f0c7e0e74a05463f86ae502a227c22b164627fc58f8aa7164a14ac2368389020242ac1ab8b1487df186c53494ab04bb4c64a72424980a601b4009802f03de045469d83631cda0e9404d825d04921bfc387424993fe026c69d805300da00f439d8b25049224f458f424996460d8c29595430492064422780af162e27b419483ef10110926441881b10ee201c08983a5268a31ac98c863f162a0924a938323154e0ca4aa5463f86ee1c146ec425d822a3cec017809b03de045469d8e6d00a63a6c1f58e9d0bb2343437f893d04ba0a945048a11142e117c5c6425d805e3a6c02981ef06520fbc1528e1e817300bc0f781151a7639b404d80530c7e53947ab941707d602440c8818900da176430d803d1a1a1bfc49e825d06520fbc404825f1d362d4405c8e1e84bb09745928b23162e27b458f425d84ba097c74d8723054a284274dc2a514291c8e05c8723141124f63ca893c93db14ac3918fc706de05a455348c996460cd4588463fa22a04522d3c1b12a4d0d8698c8a691a760d8c31f8360805f045488a8e6d03de1cec08a867500a653947ab941707d606440c48197014e01b434385d90bb6186c00a802f007a010401f8d431d223bb495885131cce169c200826717d63f4477b8e891d0e108c2139513119243b22d3c05303de3d5c0c8818929ca0fac2ed8115282e01b400a803d2856065c30d873b007e2fac2898e671a863bb413380411d224ac43c68e6d041a086c7ed84dd1a6e3a6c17c839f222d0d8669d83630e760e9404d836086c74ebc227933e86c3113c98c811d0b4e090c1b0836313d90af61c482bc95cb0af45729598a50306c4b305277a4ee2dfc2948b66a4ef14ac2928b6aa3570ddcb784e6d822a4454736514da406436c1739250a22b3a7479dc4770d0d39b60f7873b00a653947ab83eb032e186c289811503de5394a0b805307d63d5c0c493af046650ac3c6806d007e00f400a85db032209f41cd8e679cda05aa39dd4c129ca581238ec7912855169e04d83bb00262ca43fe411583de3cec1d2809b00a60454a728f572c0a0fac73381910312065c05185db0c360a34a218015007a169c11982cf18ae3d3c39d86f50e391cee38e87930912331c719471d868a04b22d3c05303de3d5c0518c54822b07bc79d8053089e045498c911500da004c00a8041229a169ca3f8c548b4f3a7420b943d0c82110c53494c1074a026ca6f85a70e3a1cec13e471d823a46aca0d85130f2e1c743b951aba73637fc6b68796a29b07bc79d911500a601b4a60931914d20454227809b2299453e86091df05da40a28a6c041074a3154a3f914f086209f40b0914d0af20e6a8a7c11d13da4e6c289514d802a004c0b081488b4f110c2d35115a9824c640f78e9d287a0454227809b07762ca2858d01721620be493542dd85ba0bd437842dd85ba3f5416f8fbe85bb0b7417b908e9653047459493549eaf539473382909e7700fc3fe80a3036e514c2e795cb29552e5e1bb8f3e966f21fcaa04b29874a06dc03281a101aa01f45fe4571a15e085482f440584660e6c13e41ef880a15c40f78e7c8c5714ac63341ef9a761a7c4f7840500a601b401f8571266e09f433a8b29048e00fc0208d431dda1ea413b81ef2b7a18ac2ec8e870c9a52ac03a8f3b11252ca6202933713de15c4029806d007e2fac091834514d20c9c1ab82768e3b1a6438e4571880a15c45c887911a761a122b8c4050ae21a2e59c829b142915c6202933700a61014036803f0ae22cdc345911504fa09dc1c883571eae45343c08405172227bc1e6846d0a56550443b88390d0e11dcb02914f18ae27ec5948aa9172e2c9a8a6c9e5140614262958508a27756f42185115880a014c036803f1722010413b81ef2b7a1764216847729551a2e3458a10966f101459b8b908ae310145c8805300da00fc01e81b11cd209f41b783951eae15c40b5813d222a1e54aa35115a22a284450785532275445688a868a8ae310145c8805300da00544f7854f227645342b8868b85362cd22b8c1b11a7616042b887952356176c25d868b08f6581430d93c4a357558ca55514d9a76014c0368015013628445018a070f2a05d450283a3022229a46ff8326a2774454501852b066a569288ac29b164e40d62368f598a560cd4b1b4f57a29a285a734c38f285133be5348324966f34ec6b34a698c361b54ad04a5da1ea083489d4897a6be) (q (ReplayFast.packedGroup 6 0xd040e8c6cb2aad06f607e83bb077e148c1f9908123423d848d286010d22509c97840fd87720eec1df919909fe4652070c3bb077e54ac08889a9025a06e4064c51f135d031e25f802b077200641df8ec111f5024e13690aa804318040f9400f8006091c2ea801903c9000e01083b90006031c111911d044e4764943800f0baa006404981e5251209c40f8915c81270ee40108003018e089c74d91d880430eec1de8021252a0fd495c4021804217e42f992e48043003c0018021018e088c06480e11136209c04992f081c30abc44740c98c62003c03a8035075e0eec1df8089182e1eac3d9933b105222747d292f11bb64b5495391350922124c1e887a4818f37d4001402187764aa41fa92e48007000c007c3b907763a8a001c0030776247400180c707ea0ef495c80030c02031c1f88035001e0d84010801900e601d4064820b00da02cc0db80890f6620a497884bf1a1a04a471d91fb01762732064c0030c0200d46ec87d9104e4bc406481291a19032600792b4818f000c01a800f0bce00ac010801907760ef41df9295254243148f28075018e0224059806d0252082c19e902b059a4a9c268881d2345031e00183bb218a180400791e5077e4a843d988291b3a04a481540b5a5360fc41ff92a681270ee41dd83bf0a9a0fd496a84cf25cd003e1d380b5001e024c2df80b5000600ec10c93050fa21f643d888270b7e000c1e1933b0b9617141b0854f075e0eec1df80c725423ea403a84110826023404483d302661c1c29c81a50f32219c070940c818f1a4406340b580060d841de90cd2482180401d8219260a1f6441383c3097e3f6c764400f801e0e9c00183af012606f4300803b04324c143e887d9267622143d88827016a0322077d23507ea496a064c3c3077e093a05ac00306c2153c1dd83bf00ea023404484130822069423180b502660f4432d8441254220ec6ce8ed88127249c001400f8c6243a400183a70c62024c2de803b04324c143ec8827001e0bbc00183610786031e25f8d0d1fb6497a049c3bf25ad003e00780c70192002c001821901de00ec2de93050fa24cec31c863107560e9c1b0854f077a0efc69b848f0926103c2cd83a90126074435c894b137639643a4899906a2272a049c3bb077e061c0db81b90362144447b89bf122611b48b9400f800618c41dc83bf1a6e003c09289aa801f000c01d85bd04324c143e888491a6e133c1b087d7100a003c1d480ef07560e9c0e886b912960f54049833b0d7a25da049c849001e18c42e483af0d860c2425189cb124a14dc20580fd00d61e64460809311ed0f5600187d526f60d842c7903083a318d431b86310a9e231444688a710fe1cd4a0c81d107aa160c4be43d593be24dc2dd806b12160abc24089e283a3074403583d513be242c3ca82af13c50f5639e925c83a324dc3c78928801f16642cb84a2800707441df83b924fe000c24884a106c242ec1ea81bd077a49d41d79289025217ec31891d9093e22143e887ce80070ee485d83d7077242ec944836103a20f541d783bb24de0ef493a83bf24fe000c318800f00ea3e3a001c6310bf6002c001849503ae13243e883d1267610521ebc0331f1d003e0de83d707a60f3c007879910a21f4434b43d7837a105427a883710660f5c3ed884d0d2f56bc25144f5801e20dc20a44a19a1a074224fc3b9077649bc306928687ab12fc68683b91fb604a491382e723b107461dc90bb0942074416a82e1222907461dc90bb1cda0efc1dc927f0942032434b90bb037a0ef493a83bb24de0ebc0e8967703ae1f444248ebd093e0f541eb8aa7110907461dc83bf24fe128434b90bb037a0ef493a83bb24de0ebc09491d9250e183410e81d109ea1f42250c3b921760efc93f83bd24ea0eec93783af2516128457a82ef222d2bd61dc83af077649bc1de9275077e49fc85d919b2516128434885ff037a179c01582cd059e54ac1a3897707aa4e1c8ae83b90bce466c01582cf06ae489c1d391168f9f08640e844a18d2217fc0de803710ca03143e887db1092127c25083d507ae1f3c553c40b0f3113260de85fb0c6254e40eb436187720ef41df92a3099249d493f8531154e13cc1b04aa7877e0ee493f84cb251513d644286312511132695183bb077e13d426492a107ea4b5227ac019004213d4036820b124e27b63008af4924f0eec48ed0c507ea439a27ad2a307720ef41df80b309ea42ec86693eb1e9a00d403a80890f6620a477b92f086c30ef41df89ad154e53a41b08545137206143ab85b713d913d695184f500d64ad405983b907760ef41df8e1b123a2ca41fa85f5043a49d493f85311d46249cb2c8aa70ac624da48ec06b256a0ee41df92cd250e0874279891ca59b180401d83c30432524270dc3b907760efc93792a1254e180401d84c9043a386a27ad2a307760efc09484f5254240ac45892aa89eb0eec1df81230a220ee409484f5259a2ca41fa927f099a4082966c06b123a26a41e7899d0e1e507495852b587720eec82852a387720eec94292a507ea4b7a572c2f505e6413a15ec2bd15c94a7e8c082e324254a7607c84f4a06300ac00c83bd0e3e162407f90312242413288bc3b9222b476409490209fb700ac00c8ec09def17e48744ec9877a0efc95a84d120613a6e1d392269cdb17ec9444e1f848e079219fc6cb067d37d62ea801903c5) (ReplayFast.packedGroup 6 0x340a1dec51f11d50eee7bf924b029e40321dcc1cb03921c6c1b643af87da114a1d5c8e911c62424476957311e90ea673e8b9086c7000c0cb80a9015a34bc096433b9e520abc1558a0a8613197c4ab424f8372160c600417b8a0e05eca16424d8f0216a200cc6bf06621bb2007c705035e46aa001c0190006003c98842318f2a1ed20dec5890861060e3c78a5282ff394434240c987060cd46f6402b8cbe16e200cc63f00320ee41df84f302fe0064064874f135e146c01540c9819219aa0bfc51f005700641dc83bf005613cc4d440c9877e00641dc84f2805700ac4898019077a0efc29289bf037216dc60087750eae1e3c0d389c90a8a272c4dd83890ac61a9c4009602805700ac0c180192aa2093428d80192aa2060c064402b830605fc015418380320ee41df929c805700ac04a89be82ff148c56541559dfa136c261920a81fb06c40b48099831e04b2015c9a90a4e272200cc0990baa00640f180e10056169431f946a805700ac2be863f28d602642ea801903c603861a186fa818f10041f992388057031c0158231030605542a785830ada26e44d687030266148c4db8a6d0712120c2408475037a23cc4da899d034e1e1c0bf402b8306055404c85e70056175400c8ec50b0603f416681e3067a0382118c30902a9060e28d81558c7e08c2063c3ef135d0266063851f02aa060c06384fd01320acc1dc83bb28d60fbc3c889af2836162c2b98993122a273c0858133049e0d8c4d183cf06760ff41b0c40324e10cee1dc83bb12a649b2127c59908ba11dc24289a311fe0f3c0d280970f9620fc4fd942b12d105560c180c701320cec1b0824f0b3213f4159854f28d6513c1f789af283616242c585731326277c48a89cf0d861de40998703111a23143e1882d114e14e41c481a70ef24ddc0ab8155278e00c41728d1c86c3147c063433b8306031c28f89d8849f195c32c89a30e1e25a20c1c0c70132160c159857d01fb146c291854f136e26e42c2856d283629b412780fd131e120c240847502661c0c08588f3136a26740d2877902ff025c32b8182818f18fc0bf89bf018e08c64d48529139229b424089a90a52272453689c509060abc47b417f818e14944d440c7818e15f4a3540c78b16244c04c854f06c20acc4bb80c728362642063c77d07120ef41df82b506562664aa58e59103220544dd87c3114e1c0c1a882e50e65026631f8099018e244c2c589a90b0a0fba063c099018e0c240bf858b0a3e24520bfc3bf07520cec0bf82310192136c261925687530ea428c858f12210ea62c789148677277c28c89b882ff0e0c4be851902fd0c262be8585049f146c488417f870625d207ec51b1359026604c863f289e15f433140998c7e031c04c80fd02fe15f44d4417f82960c2425f802b077200640bf824f01fe4022184c3890b06272a07ec09901fa0c241c2838906ea146c4cb89471e0226e2184c57d013103f604c80c70afa052c118824f005600644db897501fe03f2127c02b00320efc25f83088133052c31f80c7005600641df8099049a093c11880c9061305fc26180ff201d093e127838112e9093e28c838112f909361f789a882ff0ee41df84c709ba489204cc63f0a9e0ef41df8099049a26fc4dd81a91cb215d44cc89cb02fe2032126c0990a3e0932118c3b907760efc118424d8ae6273a118d22509fe488204cc0990462268c38789690e4a0a744ec4231813218fc28f899f0e1e258c1de823111ee11fc14e89c484631c3c14d8962837b0eec1df85030a0a48ca04cc4bf0c7e031c2a785890132147c4e5845f07121e240d4813322e605fe06f93fa813304cc1d783b9077626fc46989df0e06069c1c481bd02fe1f0c416898502aa055c29c843b0062031485392210132207c6a8417f87121df42f385d50bc61774460873504fa41040bf41838b2e060c3e4888d10c614020dec3bb077a0efc91784ff247d031e31f81bd018e179c01582311fb626a412689b7049e0b341a080e0849f093c19d82f9075103f62f3802b077606e405c82cd01fa0fcc70a424d8cc608c69fd823102ce09344898521061109360de824d04610d862c489ca849b059c06f836f0a9e0cd43c181a7075a205c40c87f70f860bf41a883ab0a420d8412689d4846308c409493fa87570ef41df941306a2266472c89ba86c30dbc2a7873d14a615d448a89cf06a3069c099815484a71c0c3be8732849b0ef41df8e590aee0e6a118c1bd018e0dbc2f3802b077a0efc2c58351059a0b3c72c823113921b2c9fd89bb122604cc1dc83bd01be1be4aab8775137e2d4424342318bce00ac1678357068e0ee41de83bf049a094c27f92b71f56438c8b782312505094e1dc83bb077a4a647ce92732196459c118c07500661804129863904620f0a126c3b907760ef41b0824d0bfe0bbc8f08f692286474403a92f104a618e4118c231103d09361dc83bb077a42d486190751e8e17f4978881f267209349e0436187720efc27f836105de42e47a5907726d643821b0c3b9077e0fcc8eb4351837a0eec1df836106760ea4177835087530eec1df91af09fe46921b0c1bd1392506c4c883b907760cac8bc83f322f50d468bd84ff22fd0cee1dd83bf210e13fc840424f87760efc7f584ff1fcd06f606381bd049d0c262be8914849f18fc4bb41bd8bce00ac0de82cd0a46147c0fd897d03e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c443c481af03ee00ac61042558f5a0dbc2a7859d0b4206340ca876b05fa202c4858bcb19ae54140b58ca718da1c2c0d7878904aa32544878329066a0ccc6758b6d0fc201acafb8acc921f168466b8c6d0f121c2c0d78255192a066c3b58ded1026201c9c582b30646243c193490b8a9e589a405cbc5072a339217ec7ad06de153c2ce85a1031a06542a98bc519a254140b58ca318ce037c48587e5191e0bf40f380df15ae16842ce8cd10b460f3c65842fd833616743b5832705664e2c40587f705fa192c671490f81be0c5c1db80051a3635741718d26921716743b5832b0666323c5b387e100d6308c3e3c29b15011eb62a7818d032a05ba303c59d0b42167c5e78bd5091a2f12233c59d0b42167c67b8d03091a3392189c5a3062615442a98cb708ce2a1a189c59f0b46096c23387ac84b729fc2ae8a9884ab1b0c19582b506260eb2006c2550c0e585c0068dbb04b6363a303c60704da242a12acd571a36350412a85310f8d242e6d185311b51242600d806c920f3bd417c8da8920324046c48d5f05c63592480cdc71c5e0b846de44f389f63a5c27948ff8be217d46de48fd8682341a399c6ad0ac61cca2f9ce030be523ee387883e91f3423417c8ff091ef3cdc17c8f5091eb01f4095890691e70a6c1548b3491e327bc75640ad815202b4398450f8a1e045c28848ef95b6156c63c48ed8f2a236a475d359264e223a474c2f91fc1238e388964891b306c4a2f80f9013121f62ad887c88cb12942884295a9b6119414a88d891bb0fcc7cc48d585de07ea02dc05b1cc5234e0d9858b11a320040b548cd836205b2462d0b305ca41f2460c0ad005922360d696f08ca70cc4b3a42a18e0a0a822bac4a52a2615d4329487d826650b4a22954a8a1f143c75686cd05990d761ae839a909f213c44d48638ad616dc0c395128c2f09c47cd41d58c2e0752428c3352c8255e2001c0031ebd07be00181ee907f000ca75483b80063072406c0031a5d1c560018714828b000c0a242bb80060aea402c00317f903d600180f49003000c4c347cf800630ca3e5c00317fd1f26001949c8f4b000c6f847a3800637723bac00313051d2e001954e8e93000c9c247398006555239bc00318bd1cc600195148e4b000c665470f80064f32386c00328e91c1e00193f28ddb000c468469780064d1a335c003273119a6001870c8cc7000c98e465f80064c6a32dc003263d01860018060805b000c01645eb800617aa205c3892a9631d42054659980a3d4a31fc7290c9d18e62e2850c84c3097c1308f928c6f1ef46ac87a28c6b18d4295851f138d18d64ed85231379184e356855d0e6516ee3ac85ba88ff11fc21645f383a636d410b8d9288770e2421d45e98efa37422f3c39128f90b761b782dc8bc71dfc30945dd8e2255ba184c51f061100ee01d8dd88bab1e24b5b44b58d3a12d22e5c711295916d601985b4869317f41a445c98bea36322dcc2231e9116063628dde884319a42104577802e35c22a6c0171cc914de00b8ed48a67005c7684507802e3872282c0171bf1140e00b8da48a03005c69e44f5802e3b6a268c0171d4d133e00b8ec68993005c76f44a3802e3b32250c00304fe0244a0f449f835245ca042c08519f100ae28f802a892b1ddcb2f448789be2002242c1a710f911fe219857b084511c6052933c88cb0a6c048443f867a0c7a185c30b052b0a5404843ab86e20cac723430b8616503c048806b053623621a6c0171c9d0d2e09e857728bd0c36186809104fe4642186c29701210c2e0e281c904ea3b9c04842a1826222ea048c2a1038e0724a2680908547044c5d440918542121423f8091092a1222048c2a1061a0244b1f84650696119c24a890081230c34150834d0396071c0e4963f2ae24ebc14587690caa1d8c48080910322065c151836d0f0a0c2c15388d8861706bc47688e90b2a10fc18584871212238c1d5832b1e7e154c2ae8470890f06bc1ca88e311aa0cac15a81311e7e4e042af855511ea11c6478951311f10c2e0e581c70392462c8a9830b221910fe1b7940e869b0c3423882a1069a0abc1a381c503920d2c24a892d087e0dbc13a8486887f025c0d681c7039255c414587690caa1d8c0c881970546265421f83292bf510fe3c48ded1e7e20642a78841088210fc1e684090a2a152c4e189d10d86042c299434d85420abc0e581c7039255c49d7828b0ec64c5c4cd434b890a071c0e493af13490c3623f82a1092a275cb1f82af11f90c2e1a5834d06160c349e74495838e07249d744718542071c0e493af08e1124e293915e89231cc41cb447185421214b1f8471092211944808467134912460e281c720cd11c6150963f08fe275c15688fc88cb11fc150848508e2119447e447188fe0a84242847108d22682232c46511dd123e884921b04224282243c95106e6266a242c0af0ce22e3a23fc2a12ae2071c0e4828b03121d6c2db82a12c7e55c40e394e503920a2c04881890ed20a8c23f86550bd200a40e285df039215b486c94db0976253446c8941128a250c4a4851b1f7111fe3ad94d28543536c49c82a505422374035891a8877156c12943b9828e0ee220ac003036e320c4c141b5836a16040b5440b8e721d2c39b43f1a8122d8a1f7ca6926950f5e108881c87ab407c46688fb17ed0f4e020806c87a3243c4bd855512f10efe2ac85630abe) (ReplayFast.packedGroup 6 0x251e135894584d23ec24a1c52b0a4631c24a0c1c309ed24fe58882ab174d07ae279873f03d524e607c88d2926f3fb417c82e1236924a67a0909d029e3f02493c0bf1dde037439c4925836e4ab409646f9828604fc01646c58df21b14166491f927e118c2368b5c923b255494d491b8362017c3a581a1013e1cdc0b5491588d61752489c3a302220682335c2a9055e0a6c1528b4d19122fe45d589131ca207ec6b38783190a14ac236954110f6215c48a891b06de359c642852b074a262c3f08c4f0d0e1a1423b944b262a318415e9495036231dc13e811303b2247414881f90cd524760d880ab0e1a55d248dc75928552456af483290662313ca6a942a92270abc14d8c890e3a2fe2488ced306cd243e054809f091107461a181d08c9706cc325490b874a06c46358069100123160db80a303411bc637888c51f85241e6c08a7c920324042358461142236045ae490196fa284c22f8d8116bd23fea879465285914fe1ab939a8a17142c29f854111eb13cc002945891df1e3c2c185b6912f06e4405c1130259016602c805503411f2e1958dec8f5b01f40a4479f80fa06823cec6d5023a29e4823802d0e72050c0d0477396aa2cf402dc33103f50016002805a83ab00140ea476f800a23d23b5c0051b151d9600288968b4f00142d34003800a000a337c0050cdd1d7600289cc82fb00140be4743800a37fa386c0050f951bde0028edc8d6b0014a21469b800a3cf234cc0051d651a36002935e8d13001434d464b800a549a06ac00501a91916002870c8b9300149ed45a3800a4da22d0c00527c1167e00293068b3b001434640cb800a032a279c0050ee5068600281a0801b00345b544c1836239d409641c3800a1a643224195800a016c1f540058b461684b028195000a0f043cf8e92832b070c200800481370e2479f4005832a00143b7875d0d12065404d800512c1026e0ca80051d9e070c0ca800501360fec7464499a71a00cc6e04195832a39c21dbc51f19a9096e293851d18e1066e633852118c50016002842b1c7d06560e184010931063613c8f9a801b3c0c5bf4005831a065400289d3001a3914695825b269e1f5c97d8e40801b00144e9800d038606342fa84bf043a0bb42e4881d2b061f643eb80c5276e227c074814f1aba1b8435b8729098100163b581950eba1bdc0c681c31b9a07ec06f800503360bbc6ae419b832a34aa0c6c59d076e06340ca819b0259096e0ca800d097e16842cf814f0062039c27980c504b6383a2cec1c3032a003425f8d951b7a167468d8005029e36dc1788743115113ce0ca800d097e030c07582d705ca39121eed33b10921e720cfc8ef0ac2154c56c4195832a0f740f3891f0385065609481c3032a00342a783fb13a613dc7868ed705f206540e681c311fe274c00684bf1c46351c0cf80c3029e189c6e1419587ba13cc35a8d2d0c9604a46af8dbd0a9e1d943ae818d032a1cfc6dd816b1b4e1ca4570464b89e60f74006854f0d6a34b409484f70916192a35ac00d0a9e366c1db84fa89e700341ee81e70782153c27d84f30ba656dc6a583f31b5d1ace8b693430c0d126624c85a10b46581472e468180663582325c59f0b422404b0689071ae9067e006854f09ee3b5c6bd8d47029e067a257cfa5001612ba303c5ff05c61ad22cec6910d26181c6d444c18b42167c715960d1de50f761ee8d6b0b3a1302303ced71b2116765ad81c311fe153c0c68195042a181c002814f01be05ac325825f0b39192e2a787650eba1cfc6dd867b0e522c2a303c54f0eca1d742d085a30e7e355c33d8729013633ec66683cf1a6916760e1800d097e0014019814f00920be43ec8dc30f624fa2260c1c311fe16742d18dbd04362d6c6ae8005029e097cb2c80b3016e1224770446793fa27d42a989f687bb089c2a783b7001a4ef427d43d98f7e2272189c3dd26b90bf619c95cc801b242c006831305fa2bca189c59d0b3e0efc18985510aae2c22189c59f0b3a0efc581855d15f90bf6006859d0b3e0bf45768aee85fb16742cf85610ab63362006c54f032a0634006816a84b7583471b42558a4633420cfcf0d1b5e388c27285ff006e030c34986b2801b067c1db960f01be153c3b2875d0b3e001412a800d0e7e35741ec8d5684ab583c06f84c101be00146a3419f833e153c0c6819502d5067e0cf87ad01be583c12a83950c0e0c4a12ad60f01be095412d8557033e119c189425b833e09543d6854f0b3a06340ca876b0b3e2f54a82839502d631e412d832b066632645ba87e100d630d414d8a9284b7167c2ce8c791a061ab4b0780df04b60bf4260c4c1062700146a042fd81be0bf40028d2a85fb167c2ce8c7919520d04a7d8c99056a388a12dc59d0b42167c9798f0c833f09543d6859f0aba154412d819f0b42167c67883951799096e63f83951745067e12a85190aa21eb41b7819f072a167c2d18bb90d02167c2d18bb90f1206bc3b5832b06662ebc58e87e100562e4a0cfc2550a3215442ae87ad06de167c0cf963706520ccc5bd806b04b60bf41958c9a85fb167c3b7876b298a0a6c61c419f833e11749e8831284ab1eb42a7859d0b4206342cf85a304aa33645e18caf199e54141ca8ca118ca337c0d79573191a0bf45b283330e163374325834103ce0f3c637470b835e148435e885085fb16742cf8cd90b42333c2d18caf0ed6)) (q (ReplayFast.packedGroup 6 0xe7c3258398954f2a9c292852917bd2646199899095b30e2455b4ad78f061df45f34ad587060e045634a7994f2424482f8217215d29e653c821d041e444a3cec3a30f3912ee06a84ba827f04fc3ba449189220e7a565c91300fe1dd255cc339065e2eca553cbc90a562f124a0c3a3128223c64788c5694f343f410891ca924f0c2c0b78171007a20022a3c1450a8d24760c780830cc50e1e1bf838715c1241625c83d486e70dcc1c28ad48ee74ab449343618ac221a205ac91d06c202d493783f9250d0d8648283f706c115461fe936e883f045c20f42698742068212bcb550ee509462a88b0283030604128825704d241e24a3cf4d128e3e024fbc07f028a108a065c65f005a032c09649b9808a4c84278842e928b49744a290e886132d1459e8b27168e0c245a047738ee6264619c81fa8c5718ac0fd491193722644177903c900b02541cf431389ce0c4a29ac07d0485107e2548510867f273c82a42a58a6a15842a98afe84cf120c20f41798ec22012045c1790116091c99b817901165284b2341b58f9e1bd20bcc247054a05e413381b4854b0a94488808b068608a4028833e854b091c0da89f702f2099e0358911011644b42958d67054906d6035808b2622089c4fb81b504ce44b219fc2292bee1db419f49f7844e1bea133c9e304ce0fc2488c08b048e01ac40848058c861b4a387c7610c851b8641794c0854b0a94a68459f9b564d521f8cfaf0dc23eca1f0c023016100361f8800c84c7016410041e18d7e0f820dacf7104ce4842045c1e101164ebca288d8721b1022e0da81e104fe0244131824718aa5154a26875b0ec6022c0bc859f0e1e16041cc82c31221081e1d2828d267e015410347658036201238ad0a320f60b947e0425f800a0fa20f0c1b504fe024413182470e2a50ac3c681e1050a01443b2839f0362244c3a58801007e097a0f0c667036a09fc04882470522505c05581e104bd1d961238051282a1d940da825f805e0f4c12f4765a9421c5612381b518aa028c13f8091074a1c540db89f70b1e1d2c3b249f784c6168412383968d371e2c34d4715848e06d462a8263073216860db80a300ca1c52103c5a1040d143e0d481a5142109860b9850e836b06d412389f721b106d60da8d1504c1201600888048bd7384436885ea84c306d4333827f0122098c1238261007e088c113883f268a008c00e8189032e0e7c4e6c73702590986123826307320e7c031823b04fe024439b81b504c6091c1cf81b107320d6c0b5868726a64c44215840104c124de7058c45080223767f68937274e43aa12fc9cd14ae097c46e8f8b07f63e42534d0b7080642f246ec40111b9295e52b90b507f642f252bc40107e6431a529c1ad111a1d4475449d3950a0cc452b41b5848e06d44e989f7807e088c146808b03c9278ea968ff293a701ac55c8247036a278c4e949f58f16238a4e9c6fb15a60cd44e949e39976098a29ec53d2849277ea1285790865276e2c1848893b350940de49d781aa4f724e9d65313aa099c4e949d59ee21b7c7ba45918b2210b24e9d52d2421274627384e52509273e26e84df09b24a32369c6d30d9e17aa38ac27f01220e9411d835b0cbe0682153c715028a152a0dac1b50df60d0c0dac06b048e2b4c9a981b514ca1b9c98841b580d6091c5698263044a5604988852b0a520a9c5688129030606d41cf42a7854e3d72130c2611e892736751825f1393439c85d83f5218926b61ad839684c726b41238263277d078601f81e1011620fc148801d2871098e4d6822704c60e9c4d688451391272e03c80b09393272413392672456100492e49c99f0a3dec2008f80938f46fc20091c6938b27144e392690dc6496a4e3c6e10dce497a491c75f0ee21a12063c0c724520fec91040ed924603b24e2d1cf23961b7c8e349c388561a1a1dac3b3076a48ba132cb9f0d3d098e4e1826504c63dda4e1cf6504ce47324dfc78b0e8126f63438cc6900b007440249bb832206240b649b993223f2a4dbc0531d3a3d5a4dac1b118d526be8e782f91fe925564aa9250935b5104a05476f80f21dba4d5c12b024606824d4c2f91f112696343881093470bc4859433f8f224f2419f85a10411268640081a0933f033c016499d809a45924cdc65f26e926662f082ca930b58d402d8b9c930726144c1419d8316067405f49978e2a151210cc2ed05e243aa0e7c2ed0432073a4cad3b71a3d264e97b85232d15264617682f121b5117e22f89008cd719ac52a498f837e1e9a4c5c2971475261e13b835b04f926165df84631775260eb268a2492fb481c0a78f6e92f700c403a86312b3d25e62ff80372c152126ad389f28b7b097c4bd85bd12f11e863d0863e893b4cec4248fa5001612724bdc0b70066375c4ba4979816e01d4aee897492ef196c28849758066574a24cc26d093125a6136863105a1250e4a181fa82b718c40ad4963952e331a4b0c07f00f61a324abd09b041a440a330c29b1661117e33082970556117c60c4001829a00c4af6800092ab0be480648f791ee3ef24a9c2f924bd1a2634482cc929b1184573494b9296118468b494b98ba11ac62d4949a3fa471439792008f4f18c41da85f70d221e9c447449980ea1262443c19f169a0aac64448318d1a13da2e6d39b28b65832257c5f70c620ed42988691110e1734418884d095d24ee018893b2ba5) (q (ReplayFast.packedGroup 6 0xa3434b828b0ed21d8c25080cf020932a6250933e994f1f041cd4ca3a78a1db41b24ca187420af264ec4ed278920f64f78201107a015422d4b47968e15845554c9b88da11ac5094c998b16539a460c0a9118129be6e585be876f29bc1a2416384aa0edc294851b19e9057e0b1815f0341324e543838913e1323e578846f13e119ce0a68fb4889b0b243b582cb01a61134339469d855e282a2f5c38306e2329a1b3cd6d26aa0d121b2c1130a261d642f54103abfa0d3c1b383650d3a040a4a2cb090aae2bf22f5c7610ed217aa2a1c0d90a850b7e4a28a6885b713e40b982dc847f323c16d82df047d0b6e8da82db21d5323e92f918d05c642aa610c7610ed21db42f5426984d20b3212ac3b704a91f963f28ce492ab30844aa47e5991e334465187e519b1308661090db05ee3f2a464c99111912cfe59f83751555311e53a93f6969f2d3c68281fa9147311c19a832b19250bf617e88a2992f1b8c3738fba98934d2c12b4bc9979207ec1988c48992b1e043744c4783f60cc46234c87990e0bc416c8fe2990f321c80c4c8d83f60cc4b744c8785ae464a334c6690e8132161958c96800b00140d08195015200b25e4c32b066a3272369c6d326952eb65d683311791198e331846d2d3d1e7e03c879e8e5b033c3a1422d845a487c3969216990758dc508498f8c1e263a48ec197123903d60c480f502d531fe389839698f30b7c17b8fe08c431d843104c2b8ab634020aac1551855075e2fd8d5303ad31de83f82d9218131d68bc909305c6477a638cdbf04ed2ce614d8b388f43199c41f425b8bf61e84982419b83f6096c0cd4ab9a3e61b7c8fb480995722022630c62517c50bee17d8f748d6f3a7435b4c5f98c245f262dc0450d312c565898b1107562c524dccc5f18b5066e0cd81fa8d6f092c1f38e7b0c360c92338c671015e0a4a358c9b9085916fe35b85bf0d6127564ea8f7898df0bd48e24c65a43e428417c82e3200a019c8c24c61a4060b8c84b42038ab62a4a08dca73040227bc101811b1c71317e83890ab05d643aa4d7c9af2121316e84d91c705ea484a627c0d3059d09461df855d04a130e61709188986b46c482482e121c90cfe19f89ce858b0b1493341d583aa0fb24a3c5890865243648683fd2611251620090d68127251404989469867497492d86792491308617a96ce92ab25548544c1da7360b7260cc4c509be3f32602cc0525ba131c82c4c05898a137c8214259a1ba3f3c26990ea812709bc049418184b206025fbd27d05c6465a56dc21124c11bc656d8c7910fa321218cc31906b2068216ec2dd0de1277e4ef842c83ab4ecc0ea4b2989f62fdc27c429981160a6248bd4a10726023c6bb41798ed205e214cc091122e0a644a840d381a62ca2600cc55268a4cda52bc7611d1d272652b89c897ff08348924bcd979a45625fecbc320a11016202827697f73f2486882e521052fe6147944c86bf542c167835f04f109a606b80d304d20b2a5fbc54109792f361558bcc97bf241446e4bcf811e51541c94b8f971e3a5485741b3836639a25e6c29717e91e763ce81cb18ad2f2e5a282ce97872f0c8ed83f323cd2f0e1fd840123a115c62b8821b041a444a5dfd24b1f42053481b425d84ba54925dccfad029a4122582d3dd07a92ba62738d3e8e5f1cbc0a98bfa915b4a1c82584e725cd1fe645687f892031174480499780a6516237ac7610eae1bd2351c7690ec61a8c3d245919bf6027c21984230b21151621285448a7b10b429e8432895712ac4cb494d95d225345824bb38392036c6e2823900592ebe6e4938e97472ac45bf8b8502022d62147d57d00a255ec051828e972711e423847c98da61f225c8d25f2022139492c4905897e24125c7cb8f05e60b6c7f74b8fa31e0b8480a4959a23a085494342a58b4a0a92274c56309d10dee08893ec85430dec150473387161cca309c77b0c250d8e0c4836285770c2c15d470d83621c321b9c37312b12b561bf8ad486e70dfc1b949d189be274200cc783003120feab8883e96f7022c661483b8ba220ea5bac08b1bb51a5e5b386968563022c1584b5180862d425b6c1a9277523161d288c496cf58fc14a48bb871622ea43ac4d31a3919be1d2866e8ab3528443a41158ab20452168c26d05a112de06c84b696330dec643408f8116023a510cb19055228825b1c2f305ea401a19fc4d5067d273e5b189cf1c692d960d893f913352d8e942928b09ca4082261c4c31fee131c8eb4b5d80f201f4346433f89b60cfa261c4c309ba3ff25a0ceaf16812446488956a9683282c14d8b2e884710b421185730865242600989088cc72d041c1838915b50c8619183210cc52d6e13b8b4504892d560a1877496a3358c7134b4584ee0d5c13e4b4196120e0464243e38eee0f8a3e4c3210f912cf6138961a966b08e41b648a391462daa594c0d703412c9e01a8b1daba614ec447425584aa338a581c30b0e71182e01181430c1512ce16484b305952bfe726901121560b848c646eb9d322372163c7770d521baa030c30b04720da4163806095eb196c2894af38f1a2bbeb088684876f149429583b695db1b24aac40bd817a02ec0d045eb8bd613ca0f7c79103dd2b9e39c8c6a95c31aa42958de301912b6656c8baa840b344c0db8059118a08123a2c5890f1a1d124b9c08b0f22330a3e7c7cf1bbd255e4b989568c97) (ReplayFast.packedGroup 6 0x68414c813e8da35814a5586d127891dce37393008d673bbc897400580ca001402f806b29420c3449c44ad8be212b2357c6f5181a0e6a2a2c54521e617dc87a45458bea17c42f790f6800b04a4002423f8e8e024c31a823f1a362afc9ad85448c6b1d1c5d58c2b25c24b8c39592588c332d144cc8b5a857f0afc8454569829e15a2256c6df0d5d001603593bd0009129e5f684ac800b001425381230c31126616e8bed09311866035842b04fa528477785e5918a0e4a253c06b277a129a256d2d525ce412c45890e6894f129c256459388561dca256c0050246164c2c4839f095a0e6a2c9c06b29420c32256c4eb00ca06dc67b8772894f00142c4845f873e2d141cd425f80d6097a147c5872092439496f881d2361097eabd93e5051e23142ec8534840308046ab90ec8403086c10a906a833f30d40cf810e800b0014185806b040213dc09183452b260c0c20a845f04bd10560358065036e12a475687390eea31ac0a1807d03ba307a12fc4f70616097c03593bd07a20b7413394a1110e1052087c8dd17da4b9c82590e72366181c061899511510016002806b04024ef427b806502460d14ac9830308be129c25484ad11e2315c46281c70eea043c0a18396895b06dc0e582cf06b22b9a22fc1b70fbe1c7c03593bd09ee12fca5083d1082a117c5f6894325ce412c87386b32365117e1e8806b294223747058635177e097c2c94415a77a528461a89431242161a206c02f0dd50ee69f286191a020a3a002c06b04024ef427b8065024606dc1a29593073e0e6c20a85cf0bae33dc20683b909520014756441589ee0e6c1cf806b277a099c67b83b9095210542ef81c70bca256a1dcc4f7077201aca5083d1095a117a1dcc3b904bd12b657b88dd110d117e61a8d1112850f460e5825f2c19080627b8341024608040b9806b277a0b7467e425f836e12b445c8774800b2d5400242018dea303403586f52c22561c27b81730e9e4ef402f839f0736520467b820108be097c25384a5095234441e887750472182a688c8dd1a2238ca12fc06b00be52041008173036e097c05f90671c660294184445f873e0e6cb0895870e9e01ac25f8d5d04be00bc5d4425fa90201ac0db94a1016602fc77780a504be117a6bad0ed041e44da6b8cbed1286483a583c3fb24612afe55f8b06827f050c09f4cfda94209f4045893e99ef0e844c380bc8933491493390af09323e12679c27d15f124864908bbf0c4a222a57bcb0119fa148c67b8af719d92efe2c38625177d30d661a8bed25bd2efe67985231a15164e295859295f3022c5e945938b26155457c4b5d977e2d72334c77b0b5d18863a086210cd135ae01184a915e909867568260972b022c5ca438783ee5392033c23f00ce254a1c2c385070d33e63608d9f1b9d1a2667c86889acb022caeb4d63ac6e2f126afd1df05c645e265accb503f532e62ca85990b3632e26aed0372596435489583d72351355e10691369a7f0a5c51b4ca18746328412b8e30996b293c2908a4a97c3350463781fa977f0aa48934b5d94060a5c5164b0d96ba1cc2570c28513952b6e8888adb215926be92f925309a64042173cd3f135e0bac17390f088d332d4542846919cd08be10a822e8f8b30843e241ef8bbe07ba41dcb671075267e0e5899e93670a54a5089b292a30a54a508950925b0a54a50892c88bf117422f406180c20daa565c1b7159512be26584ae93c70cd457049458652278a128cdb304a22512583cbe117aa156c5604b01977e2c1c5868553160126264c48be4977741848428a2508d22eea6a9cd5102a605447974d09900205ba615cbab156e15845d24bbf985615842aa8d0887770eec5df4d519fea47240a78f649a970abc4f34d47944a0abc5ee4d3d9c4e019c08885a696c707dc12549afa15a0bbc93249a3935e34f45b189a31f852d8e17582e91fa926be4d78b6321460bdc7e04c218eb23082637cc6f229a0bac17790a89a835b146a096c698df453463790969a831b8c37392ce820708cc0814d3fa616472269ec2ed05ce0bbc80c4d3783f6321e64395649a6b247418f4ab9957247ba697d219241a1b7c90a4d2b857a349e4e281fa95cb034c164495392a62b94b398fce98334ffc0fd44c79832438c2638fd49a3f404c85682f924c9347609c80829a37496497182f521c9254e80889532155115699e84550cda0fb2687c6a101b6343a1e9c05107a5345e924924d0dbe494241ed319049220f2688c4031c15343e46087a5267929c6541846114e1337626384df24ad0eee66e83ba945307a45148b829a1b412497184d325a5341e0568458850f07e414347499d3a4d0455642098e920822077c0d112ed031e06380ef244d341600a95c50bb6571a680d57d04020a1406a874897ef2fdc85b4cfb99f629442368c8099f711bc2358a4e99f30e841644cf5846a33521aec39b07420d72519c02f14665394013425f9bf6097a678c1dd2b590d760d0835d09e533aea80969283bb50f40ee4a898d2e520c66a41dd95123a742e781dc99c706242db4cdd82a2054c7994cd7829e054c80a4cd589420a2a143c2870e9130ae6158d0e99a306a42d743e1a7121a641f080fe954b34441578aa4999f3a046034ccd855e320234ec69d16d12ab6a6093552b590dc61b88aac999758dc6334a89a87a3a7434b8a890515330e14583a8820b)))) (q (q (ReplayFast.packedGroup 6 0x2024907407d817601aca50807d022653dc22786cd061a124203ec07d048e02ec0358065000200140db94a10d3204b4086811103364c8424185cf0ba6590c4eb82cd0df62fac93b80d48337000405d81b7000a019434c86fb036e04b4088806b01a7095c5fe407d8176071403e811329ee113c366849080fb02ec0db800100be01940e280cb000a36fc03594a10d32514c2e989d707aa01f413c82350ff101f603580bb036e001403286991b7e0f54000812d0222063ca5082710cde1fe2000c005000236fc03581b7294202ec09481230796068423c84830856174c2eb879b092204fc03e808b189e066c16e8ba1174a149431a407d8002001423c83cb0f36175c09180bb0ba612440db81a1027e10ac24181291b7e01aca50824704fa09dc03e877501a6066e22786af01aa3a640cd40d591ba129a000c06b0002048c05e8129036e0354185813f0116097c05c825484bf02ec00294a1068a0f4412f8aa7178211f460f89b71d59097e1b9925a84ab528414c825e81ab26b421140018906536c05d81b702460684000827d04ee01f43ba80d500d6034c22e813f07360d9c1b7812929420ca4002860507aa1fe411b840d0f9e066c6654001a9b602ec0db8123034204fc03594530ba61244627812907aa11741b3848328a6173cad094a129b604a41238005036e1fe429e8279046a1dd40608001017258444528d7680035284059835304aa3a8c82596130002496a29ec12906520dbc65d8005036e52843fc8bf901720d4c12a9613199512f62fd854485fb0e8c1a982fd1c7912ee9e489be8933188c377435390060d4a248c005036e1e8c25d4423a9422f3a20acbad1ac50e1669293d917550d7647c91bd21ee0b8482d42cf8e7e31fc3a3428fa94202cc24c4005800a0a3c032805f000a03e416794db11a50b3e00286b3000a048c05d805f036e03e403282bb00d6528432580f90b1a0b3a16dc06b00fd099e65e8267252217dc94742678bde17c494941c395aa0e120c9cc39214902861958335193d016e02d8c4a80ff00bc05a4005800a065c0e181930616028404f8731036e04b2002c1930616070c0db805f00ca099c00283a31226032c03e8278800b099c03581c300be064c1858005036e0b6c3798113025a03cc398807f06161cc4ae086fb0226233c12b830b097e0d7465082bd239a43f48df8f6522ee472c8e78881161a450430783b10d261a0c40f435d877232743a342db80d6070c00282db0df6514c12b85cf2b422ff216dc267032609f2133c19306160b6c1d18267082a4d52133c19306160b6c0e181b7122604fc02f80650746032c03e806b03be0604a5086fb04ce0d745e989b885b701ac9df82da873b01ac42e42db8386064c0358005036e528404582db023e03cc1ce81a10ebe1dc41d085f30d122c521cec1930e710b6e16d893e870b0e1456c435d86ba022c464435d97da0dcc8e54323863e0c8c30e947683270e740e1819300be06dc0cb809f025a536c3984193836e064c3b6875f0ee21d9c0cc8f1506b9064e0db80bf073a536c032805f0326070c002868d01963b2c653842709f50e760c98005073a0e8c08880bd08450e761ce806500be064c0e181b7017e4ab404f812d0e62267c0e48490873b01ac0328193000a06dca50937f017a0e4c5b3866f0cbe168404081bd0739108e4a3839e87a30f44a104193832601ac77794530ba2071409f806500be001423c89f7037a0e6a1e8d5f318c1064e777847900d6064c0c8818f000a5284186813f0f460e5c1cd89d904ed070e09181c3000a0f4403581b728a61744ac981a1017a37ec04f842283870f440e28129000a13e406c877500fa070c0358279277d070e13381c3073600140948eca8387070c1e8806b28a617448988129000a13e409181b707420e440d080bd0b21070e1e8806b28a604a400284f9038a017c03281450ba6036425e81910326105403581c306890f461e8827d02520f4413b8541000a13e40db80bf014a14f22a0c129000a13e41e8827709f6150409181b7017602f43b6875f0ee256fc0de835c8a8309dc4c3854101b21eb20e1c129000a13e427d806b024606dca509593034215040e1873d07360c3409f43d184ce0f420e1c4f92b26584460d81c287a3172c2f2812902460d041d1830b00d6001425f94a109f21ea420a83d105ba2fb44a1904b24b63ebc8d990e701864d922f2c5cb00d6048ca5085e50e730c2c035825f827e097c48b45cb800a0e7c0918947017620721dcc7591719043ea6082930ce2581a002c10f000a0a3a167c30d11a10a3e2c588d883d7197c398812c80ff0b3c03f87c0833f1bec2e9812d021a044c08882cd04ae00946b88c651222382c33c888b177d043e03583c528a6067c08784f100be09f413b94db161a1db43af87710ece07aa03fc05f00ca267c0e58acb00fe53ec1d0868c821f00140db812d0222044ca50806b0df6099c0cf806500be12fc956842b04ee13dc5d983b917d6043a0cfc28f01e65284035819f00ca06dc05f82990e710a3e0cf80051249043e2c3828f11ba2d1c087423f9aea257a0cfd4a100d6001425f80bb0856120c212823f031e0664089811f022220c437d817315f223740cf9311186a172c615423f890611e421580bb000a06dc37d812d01e613bc368844f103a33cc11f481d80d606dca5083970742) (ReplayFast.packedGroup 6 0x14d637f81230a6a169a2acc88f00ea56722a1c001052a19122a0c00100f2302a29ec73b2a4914d61c7957489871744ac84491934607ea241d2011eda47149018ffb14b647e21f6c2ab15350c4e0c48197025908c611881628563022c5ca852b1431090697b8241180d05e648e817906490a0e178831280e346ec03891ad080646d204fc2951a0d022600087fc80e346ec03890fb0906423c10684c3233e10948de8f63234e19ec4b44071a37612448de808900e2469c3188483211e46ec10d82d11ec501c60388425235a02dc7b140898906423c8dd821b0bea022c8cf803b0faa4dec44783f5234e46948dd83ff131a46b2038d1bb00e2467c1fa91a5056200ba038d1bb237a01440f38483211e38b4020806d044a461c7b1867b043617d404580330092046423e82d10fb21f5437286dd0c5a18bc3d887ef0eaa022404f87eb00e20a0a158c225237646f433d80510906423c10d861f07da20bcad6827f05621fb43e980491ec5129e028806c8907129c29a91bd04e244fc3198f630906461c8dd81f116ea43ec44985b92672278229ad1bb1f36467c261c4012369129e8c98483074e461a248c67b2379120e113802f236a46941fd91ba88fb27cc16887d30b82573a22ac917266d108e1c48383155510363c68c5487a31c141be9296873b01d4890853b29610e4e63c9589200d0de6111827c86e703c49d2436788ea50921b2c0331ba6066a191d5950a76384a18ac03d025908fe4af8965047d0c3672d86e70dc643d217ec5d30b9e34ca16dc1710176028a149c1732ab65432051c0a3157a0bf4560829315861e540478caa82f722cc42d882d02f5028e00089e705b625cc56288ed01450b6e1578ac281472b04051852b05b50c260dc88ee85fb1694051852505b700044f381ad05b62b1c334888310360a4c5618ac712e62b140648ab685b70a4c561878d16f50a4e0008d4a81db1a4c06180ec8147028c560428f88ea29b2051c0a308da52844f3425f84be1e147ad425f96fa1dfc5bf42058a4a2c620faca6f12f106ee52c8454836f09dc13e8239073502763be8734805752840158a0d2abe00bca7b402b8d0e1204a50809d142a28443c081b7142e1e34342942b0cca00ac50041b7a942284404e8a150e16280a04ed4a10f221a14a158a0115e6285c04e8a110ef65284332802b941206bc015409d836e52843c8942b14021a143328a09013a1954343845d2aa6282c28d884311fa28120dbd4a115e61e443428665141250ac500868708ba06dca5089e5142e557c3c8954b06521bf20dbc81910820f3c4fd41b38036004c036c00100d9067e2b584a510c616dc3b0914a833b07ec28d8c84833700cc9824199802a0074036413f87be1f12087c7290b7e356406640d58afe1d1a05fcf3113523d0a05dc0bb17b62ee205dd0111f02053c92c40a388d62b0a04fc67b056101ae27b842b09f1019679f8c8080bf2cf41cf401f8c1e07d2002ca1f0c410006035800107420e8c00f94fb000a528409480732b16095c17e95ab1c1a390c0cd81fb047a0b8c6df8d92803f00040cc81b7025a01acac9400180ca017c0008005036e02ec04f811f01e2007c493891b02ba177c2eb8dfb032a0f2c05a409f800a03541e585cf00d600042eb874b040a02542e88dbf0176028c0db94a1016602fcb10855917d635dc04f81951202043c4888315162102ee02f8001000a06dc05d813f0d1a1d740ae8926827f03540008005079610ac2eb8e75123503560db80a300d604b408886fb04ae02f60178bfc8147000405e812900d600140db94a1017e027c05180d5079636fc2e88393021f06cca3c40d585b602f6091806b0002528405e830d0e95024629481fa803f059c581815e8003007c000819c803f06dc00093ad003d01f62618cac803f007c37d801f012201ac00f81b7000a019434c812d0222044c0868001294201fc6df83cb0ba6175c0cf826927ba01f2048c06b00ca017c0008005036e52840cb809f014a04b44cf807f01fe0c8c6df83cb01a255ec12b87f917d6173c01288b50a52146c2278b7280fb164c795401f80fa048c0358001000a035413f80a3118a024409f810f0682007c05a83cb0b9e17449f296110a6a0a4a087c0d504fe024409188c5027e028c03e806b277e04a4032805f000200140db801f016a54941e585d10ba627dc627839706e60a3a00fc27f0122048c462813f014601ac000801f26824f542a18367021d03561ce807d80023bbc03e8341000206ec03581b7000a097c9d683cb0b9e51dc6df81230252017ca508dfb03420fac04f82a30c321034184894b20cd01f6000800504be36fc03283cb036e4eb403585cf28ee175c2e98247024604a402f94a1068a1e741b28191027e124462780d51a2201f21b2c06b036e0004002825f275a0f2c6df85d102525284489809f16b610345e6401fa956173c00f42998a52078200fd6052956007c2ec85db09220d920dac6050369097e00082da84ab17ec1bc89f280fb0edc4a187592c5500060008073074a0014a50806b00fa562c3fc819b047a36fc2f9848324ed066e26d84011e3d01f60359593000302ec0328001000a06dc03e811304bd01f691680bb00d606dc03e819b022631ac7568254833702ec0328001000a06dc0cd811104bf1a64096419b800201f4035800529421bec04583d11782)) (q (ReplayFast.packedGroup 6 0x405c33d85ef011611a48048001084a361c8058fd9111e08543078895266218a43e782548b43100c8084539a6724c8c1174469a02a1004808443989c209521d6c5c7144d0e961198a888747522400b438780022d0200bc45d012a2a5c0008c8f074a1174a368a97002e11bc6744017874a06941d1845d14da2a5c000801708d2339c3bb8389075a0cecb288387087111a623783a4802f0e941d1845d152e005c23783a508ba2a5c66d8de10873118c6594017902a229c40c882d0f86204c22e8a6d0002005c09987030ab6519c084838d08124d04234877708de26c46598389087610e4a8788890d761e9a1d2c00108ba2a5c29c8a7f28da2a1c04a89f1074629c453b840928d2219c40d8001150e27c464983a48a73117454b80011bc229c21d2c001034e117453693ab0676274c1c38a70813b156c3818133034e206440a87c3105a229c1a8815728ce14e404e93d3018a192449d43a388ba2a5c1d0c00115990e764108a972076305215cc001198d074e18690232135062e03180690df101ce00083a50b4e062c15c8001074a0d0c03989231695062e15c800103a61d7c0c5876d074a17941a1807312464bdc4c9852b278a56d4b3842b980020e942d385a103a60ae449183a11b7e00041d2875f0eda236c37e9671073a4bda1d0c34300020e9497b81d31b7e00041d2875f11b659c41cec52b00e50ae69de81d2847b528c31441d383a608f4200807283a708f41d181d31c0a35341d283a12b7a3adc04587710ebe3c6434285f9073a1c7c15c9329086a00044ed842c873b0e8c1d08e57057a08f41d181d31c0a3c641d283a12b7a3adc6a68e570116052c2e5839c8c03000424441d384560e8c3b3875f04f2022c3a083a303a60e841d2828117162e6c1bb8e5683fb018c034802c8233180401a93050faa4dec3e8933903fa04621d1c7710ebe1f9c6da86850746089cac943a387460e9471e958b0483000412047e79e3e1f9c6fb8e2503a6079c1d281cd041a0b8c09482290b251f9e78f823d0fce36d46bf87f381164c3a3f3c23d1a9a00d404581d3074220c41388f191c0a17e40f687e726721ec444995950fe6384a418c08b074644c471e958b13092076000951c82a3054405141fd8f760a7c0fe480f85b2563a0a9cc2115e905460a890171e6e054c82948038002280a3fcd3e901cd1fbe29089708a7709bc3188075266a14ec5c341518fde05440a68fb68fdf3e1c0a792628ce719cc0a8814f1f0919ce33992608d5f1cac3278d590b7d043e2fb810e899b10cc21884772849121e357848709ca133496c44b780021ff425b86b48fdb0cec3d08b408fd7273c4e8833f09c64b8a26ccb9109be136493247dd816e2c723e9c7fd018d1f3e36f901085ff0c0417f832929991f0622e800103f629b467d44a78082129a3d6c6df095a170c31447a38002361a3cec01d002a01b2349c0c30d26269a0adc5fb02b51dd62fc888e8e2f00546b544ab8bb612aa388c91718010dce3c7871086bf04341b9414382862cd202ac05515c1035e06b835e80c31c5c03044ab8ba612aa0e5c1cb1a1d1cbe137872e8ec71adc75647118e225aaa3aac30b036234223a5c0f913351cfe53a87dc8e7310ac27b4735808a13bca17442388462d341c08ab28e1f354c6a88f73029a4002238c7a508e10fae28985110c360faa373c1b111a11b960458a208dbb12fc58246cd85f24a42336ca97079518d63368471268226943368471268218d434383a88c6b1a1c336845307be11c49a086dd079a187c30d80e10b9e089c0948993180e18d456683cb17bd18d660392f71326176c46e89530c6a0e446758f11152e1aa436646dd8cda4cf40cb81890b9e1ac409646cdad1659c497b8a5f048233e2359c417085d1abe2438d0c8d1300c45c3814d0016039a12ad04f04aa40a420090588c87110ca55425584aa3ce2254c44f09d655a212ad05904aa1abc81e42558d1212a47ea905b04aa27cc3e8933b04da41642fa864284ab0004359415b80ea27cc12a815a8d6712a47ea9059041608441e98fdc84ab18c413683650ab60952344c42520651a0e449889d26761f6c9968e288cdf09fc5564669808201b2254d059095240a4200904e89531acc81e86832942361c337803f038a180c6df842b0d1211dc82d955f14ea1f748179605295619a401780530de64f1425482711e2223ec5d9901902e24d8c1b482bc8d67521c34146898d124162341d0590d061abe201904e8d0741640008d870d06089c81e86af200e413c07086e725ed1abe00094e50912225c39d902f0d130fec8274683a0b200bc81783f5277a40a2337d3bf0cde4164113900700021bec0458ad30c4646e2337d3bf044e401ca508d870116557c1328f11130919a679c90590cf617bc0458fdf1d3e224c99c81fd03da09fc2dc8fdc8c97109c12446438c6201d41b28255082610ac2ad90548c770b54038417f8f2a05fa31ac33d059518be0c8818902d518b63b18e8b0c750a96152880e8407158410146219ad61d843b4864318411876b668ce08c0b3234a8e45f38e1e144a2f8c0012ce25a2c29092f68bcb248c1d285df80020ea22ebc0011325172e78f872b1e31169e49183a88b43074c0f38228845b08b48e791c90e5247322c9cb5d294245620ffc1ff0da5164613084b88a6b1bec00083430a6a15fe62a879115dd) (q (ReplayFast.packedGroup 6 0x36b47628e5289c310ac270803509b622ac77244e19cde131473540878c92021c54d44978992103c26b84e10e5212fc2fb859b1cde36fc2128dad1d6209b4994440f8b36165c4218e7f0fc612fc6df8db9084a3afc78d8075092e103a2b3c0750b36165c83985668fc7210c73f84251d7e211c3018f1b0fc636e2423c075108639fc264859b0b2e103c419884d10de126c7788e211b0a159c2158f1290873c142008f1a9063109c73947fb89b637ba2b3c5970b2a159a3f3c5970b2a0d2427088de8f9f211c9b692f089933c9c6ad8f210bde022c33d84c91d0a100478547b9a6b24c9c3ba44c98992166c21288eb1d85142e9e294f703721e4c3a7850b14d9181e39484d70c0d1eb61088cdd135d136626c82108bd717ac628837718d91dc601b8cc886d7000414a84a1046a1dc2058c0010e321e54a1580b084e701b413982951b0e58b41b58d348f4f406c1fd90248f3f000414a80f7023e0b02054c1b100020a540cb804d015227323ccc001052a01a403182c08f1f000414a844b00a60b023b8c65f03410676451852903390cee000833a8edf1dbc000877106862d023b8c76f0ee209946124315822606c418a82c08f031d9c406476f800228d41ce8c1508c6309c3b78c230f0206b429585af1106206c1d082a9165e394445e8c2901922fba3b7c00129122b321cec3a108ee0e746118001146a309c236876f1eb22fba3b7c66510d61dba1cec771184a11ec21a839c8ee300041578a348edf2fbc1c18c288edb31a44e08ce68e2b1e3ca1d448780a208a210bc217090e1fec12a44cba12a4264298909c896f1c5425b825505c30b8403844b785c623a210ec1a70145085e2438d0d04aa132c81f420f842e083c10e9138842f43cc10b906e80e701cc25b476b80e626aa2a1c0730a851d9e03989608ebf01cc3cf475d80e6316a3a1c07315c91ce60398b0c82bf01cc0af43e180e60f82226c0730899075603981d4819701cc065426380e6098a396c0731369142e039850a80b301cc02c470780e623d20cac07303291bde039876a8d7701cc3ae417d80e605f235ac0730e851a6603986f68d2701cc35a468d80e61a62344c07318d51916039868c8c2301cc32245c980e617222cec0730b3913ce03984f2834301cc0d04549aa2612942a443bf80aa08a2128c2511e460efc66f856119b1138e2b081a91df64e5c308443989c610e216ac2d505da3fbc7f283f51fcd194617782548bf301cc3cf82448bdb326c508846f16f9172e00986508ae30004408445586821b2cafb800118aa304c40843b3882e09221a3c2a9055628aca508be4864352dc31442bf80260afa18cc38f046609d411081db03b20e92172c0730f3e032a160c0730362268215fc02319e9090e0dc87068137158404d421f802a0b04190421388523caa106c04101110806039803f00020a540d881ed023e1cdc3cf827883db000414a8b64809701cc1058001043e084c094812b03da17e40258e91252200fc70385d3048608345ae82e505ee46741009228841b00fc000820c848707b410582130096256410f81290bf24a4426f8e91007e04ac000807325223d3c19d83a905ca0bdc27c919d24524e6c0b980db09420c62025c20b042625bc10f81290096382c0a3804100023d3c106c1990f41051e0008b5c809701cc10f820b042604a40f685f912de4ac4025804114ba0834095802f00020a54130814705ee15c4350939b02e6036c2c8960d11f6542c18c84eb28b6172403d88c101610836105802f0b9601041fb93210e72419a0a3c20b042600bc130821f025207b42fc804112de297495884df0096090c10685cb0002051c86f84ff0552292a0a3c001052a1a8406d81468487022c000829520da22c4432803705f244cc3ec93b701d6030406190f90d42051e47d8b5c809701cc105821312de4ac410f812903da17e452e84df008204ac017808b0002012c83688b110ca00dc17c91330fb24edc07580c321f209849cd960d028e1ad2100d50b0d69012e106821312de082c6a1804b040209dc047828d08a90806039821f0426082c09481ed0bf225bc6a180310ba617449588a5d09be00043b78689057e090c0cc8bca8097087c109820b025207b42fc8031005e25bc2e5804b041a06fc77685ed2562297426f83b31c16422c061869301d61ca43dc82010f3201d42148e86857f0d1c1ab82be8d1301cc109876f1a86087c09481ed0bf204ac045857104fa05341219429014517e61059025277a59aa0f6c2130252087c1e081ed115a101e26d84dd04a907b610582130252087c01781ed205a0fcc82541ed8416087c01781ed25620fcc2e541ed8416084c01f80390782179410f802f011600041e1881f10524ce43df87b3080e1a243e98cbb0bf20fcc89a92e503da45c22fcd125255e07b48b145e58bda381c3d445cb97fe431a109c20b17d64ef42e58213041602f22e5c20b043e00bc883911f224a0fcc4b3421f842a086c10f820b005e172c10a821b041641a489183f5277a44722e5c3fb0802418c87f896f2231171e0d882ba8b4f09bc99a41e5839200b411c81e486d701cc3ac87610ed20dac39642fd84420bf40f145a18002301a108c211202911a626b87ac842308442d0900c8423169c7e184692012000480b842508563cc4805901302b6082c10883d31fb1169e80a85a1201a) (ReplayFast.packedGroup 6 0x3fe400083d30096056c9de8fc08217400c7fd84031ffd032600083730afe022c18e8b25021615cc62a857701162c8c4ff81ab0192124a18ec57318aa022c2bb831d06720d1c085808b0a4e4e84867410b81160cbc085857308ba3154045836716462c9420f85790145107e0458b25083e166458d43678216022c18e834705520d9c511841f805e3ab21b3c08b0b2a1af404580950146087431385232d1d042e0458ad70ae611744048597083e042c18e83470552288c23d8367012a028c10e86270a4658f223dc1af0e99042e20f8597011620245918b251636042c23d80a30b3302542cac3670e16433a23dc57308ba3154045809b2a960d9c40b847b10ae2b2458b441f81162024372857308ba31542ca80a3083e15e4592441f8ae63154045841f0aed165e0458b13055228722cac0f903620d14405441f8de615cc22e808b068e026c05180f903624d5c0178711089e107c0c88e668af3026c2bbc48106cd0d1e0458346863b0aa418e40c99106206c06490ce8ae71a1c62a45698a56550204cc1850131159e479898b1421159675d8fe8897312e412581728a9b17dc314889126f6387c31f4549800217b229dc64b091114de2a98b788a67000414a8113278a04b40298909101914360d593b88a173d9c2008f7487cb186c1f287170059116e026845a8a0f20ec3e4409384fa024a282cfcf09ce43aa281c3d511450f66281876f07b214ac3e345038a52149454e4091812218aa27ac4f50a3e14ac547829b1861140609282e489eb13d42918a9c89eb2a2c14d8c2c82a3022c13e817102a10f6614d8a8481d70f64075446787ba1eac6f2420388ce080c54c8555153d1386a8e846d17910bb6176865080b3016432d899f005a068441780d10d3202bc1f544d1855e5aba267c2a91671132662a83a904eb08cc13a44a5980e08cc5484371967e0e041b8409381260b6a251d09b241a48447b8815b23dd126e07c8162881b4fc42064081810255da24bc081111111ce20c84888873048c094840d93761e621e1c17700020f0c206881087870f0c2c78747081e057407880f7094219121d6c3ad08da11bc5ee440f9cea06c40b581910f3110363c68abb0d090cbe464832f08aa0ccc1958b12878705dc000837398aa10345bd4367944a0aa458f432f96222324197845517390d3608882c0867f0cfc4e787eb0872412214fc08b014509be1f583e8837b1b84678419f8d92142a043c19f0eb2021a076d33b11262dd2043c7570a9102060de80ed0102355404384c9085610946a484731a7106f60768081010e13242158d4909ae3512076c0811a6202046a284011a9d021e28080818992021c13785330102135c2514081810e132427a81bd099e09bc29987290fce1534040857709de0a7c281859b0b2e43bc43788990f7a141430b8747196e1acc66f4081853e140c39487e70a9a1654272856910de22643de850501020bdc7cd827106990206272856709a21ca42ca856910de22643de85050102190443888a9029e00c42fb88bf01da1714283850d0b4e091caf1834c853f128c0de84cf09ae43bc439886f10e21f6c44c88a90b6a1ef4303834d0a0a14fc283426f810e132427a84a304de1534200853684df06f4267842909d6134414f826e855b0344762429f8b364d6441b87db0f6606f4267803304da4bec6f284970aed06f60de854d053e13442b284290a650a7e0de854d0b364d64419884d093612fc3f1826f9b7e140a0dec0351155021e264840f04de021c01a85f70786209443790ef037a109c77c84011e1d06f62fb87cf1d6217dc3e784011d71021e137840f0992021c0de829f084a10ac75a872921de21bc438889911521ef46f982ad1d623ae436f95b10b7e386417b853f1c950ab6264840f04de021c0de842b084a3ad48778871115221bc44c8729053e35bc2778dbf1d723684758826d0c7212b214fc1bd010e09bc20784c9053e3aac24d884b10da43bc2158eb4853f10940dec0870992103c73081bd010e3984137840f0992166c2cc829f1ce61ca4877886f11321ef46f582ad06ce0dcc20b8cbf094a32da156c2ad082e166c2ca8cb9094a32c2156c0810c82165c2cc8595286633b468193fd29ed0a7e0438846837b39ac2b28830810f09bc264840f0bee166c3189359106e4cec3d987db11260a7c0438d9904da25d44f982ad0c99021e13784c9081e166c9ac883310de43bc14f8e730812165c2ca84e1037a162c2b9857d1a062bf4660872b08ee11e47248cff010e2a4c5ea8271287a46da270c59b0b2e13842b68475195d13862cd85970b2a32c466c847708f215e46708a8119ca19243958bc51c9209c4a1e861c853f10ac2cd9359106621bc877884d093617dc77484e11b6236fc2778d7d006214ec72a8f9b0b364d6499d8893106e1fa4318824704e2305c3268e01053e0702270c59b26b220dc3ed87b3006609b497d8de51afa125e0a5873484df103c264859b097e125c13787fb1ce636fc2128db10fc63ad2137c40f0992138413787b9085603444218847884e3982421c4bf0b3618c49ac933b11261f8c6cc8ec50b4e39223f1d359106e1f6c2fb826d221d1ee613787b909be10ac6b447b9885639ba137c4bf0bee166c01a84e709b635e4068826f084e3ac49ac9329182e1ee441b872b055a1f6c729803b1d8a36b2137c26d04de))))) (q (q (q (ReplayFast.packedGroup 6 0xba611780412642173c1a088a5015236fc2e982c5059a0b741a182a30e9e13645a18c63077a319a162c34303310a0e934926105f20a0a117c6fb045d0a0e39484e518d908be6df80a91346349a054c0411b7e02a409489c50df603fc0678d968153010499085d31b7e02a4036804d045d02a600080412642174c6df830b0252018c04a811f045e271437d80a900061d540fd8541085631bc13d8181130508be0948d3d138a1bec6cb41d79e6a0b12054c0a903ad0806029845a838f044c2998514832708445c78aff0802064a056c0ad062505362789590819b031414140bd8ece1cc2059c00714c2154420191da80fb349412a405985d60ba412a403b9c6607ea012c1c700a219a411180250b9e023437d842b0082001c1e28a65023e049401d8277154e2f0423a8e9d2ad100ee0e3875f05ca0644142854108ea01640b14025811a19a4105842b00824c84710842514ca12fc2a380cd004a1ce413b40258df6001c01d80252a5a47d490b92090a622f62012c9f3004a2ae49a891f280770c342658bd8804b18c40ad836705a1001e012807d000e02cc02880bd007619a4105849c8077009403e80b3017a426c00391d9241e48440458baf2cca0fd401d91e50faa26349bd877523dd039e10580c8817b00fc73b40b3816601f411480c8816701f40128d82800f001c9b891d880fb000407391d926e201f484d80e723b248441238baf00761f549bd80bd241e02cc53184a2817b02f403e8228817b02f4073c07d000e127410583d312ad001e34380068167483c03e91e507f247ec24e8bfc80fb01f40739371000e476203ecf712cca483c90885ef01ce091c0a6914904e2471c03e80b30e5e4834215842723b22c9c8f7414d8bde00943dd88930a72348c88140e7a4221a1ca508675048e00940738425011a361c8f78e21241e440c909898f2409039e07391ef08423dc2073d1d9048e19d43ba889326464ce4a508d872206039c907822f2291039e1389211238e3dc401f8247004a078c3438379241e557c88185ef2bee06fc3078e51117a039c8ec8421076200d48f78631065e1dd4744814b1126306444286a52425039e0128425011a10ac8f78e21241a484c257920480fb00fc01281e304e2471c7b881c5048e018c10091c10466079437c8ccf01821c7c9ef864f01b6033c44d810b011a4edc018814d00fa039a210d1d9084e48340e2802517fa014c22186430d6e58142ec8ca302e646043c0810b1142484a197d1d9006a18c4197920e800f3dc490791fb004a19fc05b80070002284ca298bae800f082cafd800123f60104012800712c64c82003c43523f6483c33f8f71016e022c5138041004a4c841fc91e500a619b454d800723de4d0431a85bd147a568484d813f1b0e108473c873104e20182003c0410836105c214874b152a001c90644ff807a03fa269ca6d198d128e4c691ee893b10ac21284a282ab05544f643b387661222043c56b010d120e089949a88f707dc41d8b670da6076c8b544698f161772233c27d01910d1e17c82ed068d11860b9806a84df112c13740d981b259a220fc66514f90dce177863a86471ec49db814f0ff10c863af8ca881bb005406e835f0df20e6a17bc71d18910ade10d85f5064103d60c880f4845b397c9ee41d78f3e171a030c08d03ae36fcadd868700c21c3c116920123fe252433d8747161508b63438dbf14f608b4585846108de11ac57589fd2cf62c22030cdbf2b7612fc301808b011a010408584290b1215f4275848300c23ddc7ba8f651ef2275433d82f70d5d0186343803100c23c248e791cd238617dc3ee406186160534051894d133a01b415e86630df2018423841d78116042c84b8f41212209f40a6808f014605c42c295750852000499e8982819b3dcc7b58f771ede3dc47ba86310a622dd4449933b093a0adc27e84ff086a58147b4408d811a091c7cd8a64811b10941a3810b011a3ddc8fa803108560c8c90b814f1bca1ebc3d8889f0fb22194850921b242256c48c280db0d424ef42e682cd0446092a046c42b068e042c2fb808d1ee647c40188631019a427417c81d706cf19ec90a40cd8c624854697867b16ea2c7444a80b32662361c0259147220902360668f6b011a1ecc44e8372811b053c01884e5118e0234059800b06ce425417c939c86cf01043018d8723e62ae402591010cf6183c2a640cd8e5217dc066889b113a226444a87b10fb6227c998886506ce053c1eec0311bc90d9e39485f71e823dd47b8867b0e4e11a2191c10b06463dbc904920712fa47b4045897a8647042c06284d30646485c7bb91f5011600c40a784668647042c269832314ca22c41b34323821621142fb8323242a3dcc8f8867b00622c740598d87131e4412191c5f70d221ca41918f6b019a213c68c43238e5217dc26980c50062053c1918a5b1f36107c1ee91c304e2451220fc7ab112637941b9c63f0cf647ca1b3c10b018a299484e8f41125242540188466868f042c2159219243e10947bc921d23ee00c40a7863101160cbe6f287b3113a2dd218ec4a70095042e797832f02160c747fd433980020a52085c45d021507fe00082950b9e17640ff432f9fee400c2008ffe863b400c80285ef084a10ac7fc90010c620c74105815b1f82088c7eb867b16ea183c44a93310c52095436f8ffe863b40142159001084a) (ReplayFast.packedGroup 6 0x52842358b8084eb52245bf423d8d0e23b45bf8275294228543c4954110ee20e42369637099e022c23b94a1142a2d8404b832908da19d4aaf82f71d3a53dc5b983cf254e10f422092a90bde223c304823c84eb528450a84cf11da2dfc2c3846d0d0e11dc13a8f3f0652557c17b8e9d29ed09d65bf8d152abe2e14a53853684d311b450a42498312528450a80af16c2118c064871f1042092411582331745062663e927716fe0f0c5c294a1142a02bc5b084630156065c0c48b6b019224cc3868e6904a32d6458c81fa8493528406493af1b0e09da118c00117e508be5c082af0403000450a41cb8d9215d20dfd1e70dbe47a20ddc39907860e5a0c6c2f105de3f4a0c0d4050d9e389a050d6a72d3207ea02dc0a100b505465e585e116b503ee33388bd080903b60008f4e81ab024c40840bf84ee032205ec37318bd02ee0e1839f001102de3338665275102960008ad2813f295ca53409380020324049834315a5024e0008a91013e024c00f409f81920e0c112800100e6022ca728bbb1eb1024e0008a9101161e0c03983290786028c10e83ad0a5616bc441881b156901ce0458d4680cf2d9c07d873101e60c82030c78b1dd65302027c58b0795007e045898880371aa424c4017870a460a004c0090252006a004c001002e002454b8009002e035400d896f06520104045848100d61094215848b02e2119c13e815104160894051809f003e19ec0a08be510fa2f5a004c01b12de002400b84bf00820c2c0278067091201ac215806108ce09f4049869f044a01cc6798e092689019e1088f092152494492689551a2e00dc04582b70b863582027c45d1379007e240806104fa20fc408401b8df6005c00f801b009e0c2c39c818c809f006c03193bc8037005c00f84f10e8e00244e284ef00820c2c027801b00a60144243897714f22d845c28b73079e48f491d8729246d013e00b801f138a13c4277804100da1d1c18580f900c602a439c81fb0a8e09ec0c082e701462f642ad8be6803f0c4c033801f00121adc36889c502e634da00fc001003e10ac21282110012005c045804f014a496c92e80bb1f0249042f7867b00621562052c0a5091212a44c940a591da557ca7b84f480e7022c16d881111da0ac2027c7a3268a0a449f18488803f007c9268b072491007e00480170d0e2a5c15c4009809e10ac00492610012013c2158073084a080423c8477086a005c185801f0f46499c7c2924529ca4d640458811106e09e43d987390422335c1ee401f808201b4105809e80130104027842b00e61094100875508ea10d400b80b70012007c185808b04fa028c0a7821109de29ec2a38abe803f005c0278425085611dc23a8073040211e40208435016e00241e28f870eaa0c2c045867b04fa2f7405188110aaa0924a728bd70c3e0a9a004c04100e6013c212820100da082c23c8477086a1e8c4b794e5017a17bc0528f651efa3d54318867b0c1e2dd44498895180e4c8c99d9331082218a4004832d003d02f64b78017061647344088279180e1ce410882f124d502960278479008201cc212820112de1e8ca728435085602dc3aa8477002e0c2c05291c3221619ec0f891510e7208440a789f8814b10d405240b7a4c63e0c92180a58c6203b49ac4073809e10d400b830b0ed21d6c22484450cca0ed403987a5085611d434784ab143e01843d1896f0dfa02dc64c80a524c63e0c91b9243222217bc306863126b206fca5940b78d1e0ed49338f85248a48e4889863126b206fc30a88350f9a17dc93440a5854a188c580409fa4ce3e14922926102b642ba039c3c5002d018613e808e809f1a1c00b8a97009e005c30180410616018435884ef083601cc35180a51b02027a052c017061602a41064073933e018ca294061809e25bc4e286fb0c06073400b804106160844add80611a6e01cc05b8429133a3c24685846d1542029423892ad037502de21784f70832105c06d89192c1a23041e4407394f6493c7bf92510bee00c41788875248e13ac0e5924b082e2c02027c017078a013a032c0010759013e0208065082e10a400b830b00e608340368907009e01443ad866527ce1e94b088a590b6602f405b95bb09360c3a05ed25915b6161a05bc2a515ee30ca058c5fb08f901ce0328429002e0c2c03980a980c602f2039c21102e2022c13e80730126028c201867280cb1ac4217866d0a9e022c13e80671e121a1c194808f17260eb44aa806480e705c41dd829e80cf271437d8490802f000403383d304a20ba405482111b7e01cc3a384d901620b74858895304c2058c00b848106a60a0c85740b18e8e2d0c63688d715b61ca44ae40738082019c0368251045e04ac09182e9015236fc215842900e6267428887ad002e07ec5248c5908c6345a00bc95312aa08c400b816280cf0944117812b05d202a402093210ba636fc031806708563c24343832f011609f405f8a27016e2552033c33d1b7e136421c826905ba019c05882610596022c13a8bc084d3022c13e8ba084a308bc09582e90152010499085d30b9e36fc10680532956089419e94e506f2136421c839d01620a6c52440b189b21d1c16e8d1f05260b341348acd04a2008c058437988561a1c13e881085d308bc174836786860832174c0a91b7e08bc1a080412642174c16282cd05ba0ba4215832f9e121a1c045827d174d)) (q (ReplayFast.packedGroup 6 0x3cfa160c329066a0cac07a906516a50ade0d385552b2d0ab6a3f83a88543504c9cb9418852713444fc4275a606303c14d8a6a84c700f4125c00d1a5102de16480b70e85091633d823b8116004a117d4c7046a141a0e8c45d0bda107c48f4145807a047c280404980024bbc0a292e90802100c1fd929325a24acc106805301c2074433a8623009208940948123067a07ec97b835d1eae05cc1374049a5de074431192e907f64acc20192d108024a4c21292bf041a03840298041052a051487b8fbd00921f4499d822929823a740898435089608bc09282e500ee45d2117d0f704aa0d1c0fd41d19f7a4bbc97483fb2566100c96884012526109495f8075041a051487b80490fa24cec019808b03a20a7c11482b71d3a170474141d1a5d20fec95984012526014c106840325a20a540a290f71f7a00cc04582250252048c095833d227a095430782b70a520f5c038817304de1dac0c58742828b4ba497781d1044e0a7c37d822f243e00fc3d181c50802100c1fd929325a24acc6df805308564bb46c18001028a50ec2408243262a4bda0a2cdbf11b200040e281450e7613d20a2c001049654740a28b01055e1cfc02d4145828a120a117c4012625074697492ef005e0fec95941cb8df603d209ac5fb0fe9024e3d080290e75004617e80111a09004e0648013067a15c409a8be3002603245b18bd10a46032400981f7011e0a440cb831f01262f740008a27035653143b086b9298e53545d3813517c621445f2809515f61d0209ac09317ba03240e880138192004c1a1813501262f745f18783012a028c0d3801306522e9c1498ab50306072c40c8bc70ade1f0ca8d8bd68397024c5ee8715026b2e9c09a801301262f74064834317ca0ca45d88be30d5205d404a81b9176a0874051839f2af220542db88a7189a10ec5eb41358026153c5f2832901262f74064809506860874a7c8be3174e1aa41f187032a99004e5d881cb01262f740008811026a028c0098bc7047608bc2c1809317ba04d400088110146004c5e3823b0e2a08be06f80a301262f74047895117ca53e42b1954b10321f0c117835117ae15b438d955b29b21d94406423b826a028c0498bdd000220440098bc7112e2f4428d8006845f028c5f2877d034e2ed41508ba68027024c5ee80c9011e254412181830026008c5f28ca92a9608ac11d881306aa2ed209ac093012a2f72049c135012611545d881cb86562e9a09acbe32372024e2d28245045e2f1c15680a30aaa15845eb8be50ae2024c000826304ea37a40e581352bd22f8a156c22f178e153c1e18be50aa62f5c2b885a50126000403d827584c62f4439d83b328ba478c1e78bbc84c71174a2e8bba845f157c2ae822f014509160008ba70b4a0eb479f8293070608be1e18be4817b317c05e9638840712dc10182ef045d078e13a8c8682df003446641678002153c3a78183287603d43ca852302be153ca1d8795012a00040b3855b13ca0abc55741678002285c1578b8282bf057c5bb82af141d057e0438a8c82bb18cc5ba85391125048635e850c81ef003426040f187060ab2077c02301dd0366290952928061fba03dc13d0905003616b800d01b201ec07880f7036209dc13e815d02ce150a07cc4a10751003616b80d904ee036416b80f101ee06c40068b6f06d500360af816f05b603e40d8804b001a048426185f8801b03e406c82d7001a130ca88400d80f603e404a81b10ebe044408986fb001905be16d913a82cf0dac3af811104c5057e06c8cc505ad036616d82d700f603c407c80f7012a06c40f185cf0ba204a406c815f0222344c08986fb00960036006813984ae001a06cc2d701ee01ec0f185d30ba24ef416d80f101f2059c0b7815d0272036413c8245107e5394316843082df01ec0b3804b05b62d44094940505ae03dc07880f9012a06c40b7827119aa0b0437d9277000d0b06000825704ca0ea20b3c0f700f6078c2e7800101e20a5468986ed00a20b020afc16702be09e425085f885b70b5c1c7827905ae04ec07881b100020a5411c861085af01ec06442b1aa064d2a03dc12900f506060c0832480f7038403d42ad86ee314a139c29b0edd01ee07c80f101ee02540d88001052a018c08f87370f3e1c343af807b11820ab435b8ead02c6001c1398d65066a2e52139c2951002047c139816718e210c2156c2a507b2001a153c007054b5474050c29b01410a7ea968945000d0a4e1c0837f01450a0e1b9929e84f71b1c37e427580b20e4a0e7c08b039d09a627682ac843f008c10f402980521c5a05bd4a1016d07fe19e81fe84a30054310400586160012124c3731abd083e107848e847b0aa469f41c983921ce2117c2d905e23efa101c25500e20b5c25b4201a9ca0ea20c4c20308de0a9207ac22f04ea03d40458b2281eb06245c2820116b21c1407a8ab102620df4123877b035224d4498822f0cea528450a823d16d622eca4394728403080411794a10d1508060c48b8501ea2ac4119822f071250fc11e8248831308045f880f5156206241288b5906ea08f2128c18901921c4c1c887448313169493b80f515622dac2af80c9294228540d4941910f24e540fd963116b2133c33385e681eb032411894a1142a0f0c49984cf0312162c11e80f51e2e2a8a0c4d4a1142a133c13483c3170a16945b5927703123c5c128426984d2) (q (ReplayFast.packedGroup 6 0x4b148b4912902ba4b1a09fc1030c06381c023868700021e8c09f824f05160414189413f808e180c703868700021bec6df8a970f46012c1588103038a331c33880ad058217c4379813f0f4a3e8a160c6fb004e1162081cf9b04e2180c70381030002002434380470f4636fc53d82bb857a0e9466742b183a235045f942a182b2017c1b4427b880e3f1426f90c084e70e6c15e80c682b30e6c0ac42538b1604ba127c6fb1a824bda0e3c02d0ebe33520d2c15b157102f637d8d41017a07ea0a4c129007a049408f8001033201b4028800d09fe069437d80c907220524158813882931f7c03680510ffa0e440a484650096161a0d2c0010332003453d84fe829306643498909029104f6258813d24fa137c80e41a3988a101c46e419f82fa085a0b7d08905b243aa077d09704da3db206fc033109103469cd83b6810b0cec11d80850ede000414d8a82810b02141508c1319220cac6344085810a334c0688ce704e6206443f80df00022a0c1298af1034a338429087ef0a9e071a06fc0d119ce021442a80d119ce09cc40b88af0f060214669952906121db2068c25315e231a41c0808519a6000454180d119c211b40d140d1849e0d0c04280d119c21d3c536879304f656842158bfc810b094c57880851ada122c06f8ce901a221f4670819f19b50346674825315e205bc04d408584a62bc4673878304e6206443f808503720344670408599ce09cc40c808519ce1e0c43f8ce104a62bc4068c2bb0a563342055c75f04ed021604282531366044c03480ab01de034403885bb278902166738273103221fc3c18001150631a41608ce1112e089419e8085192223bc6748175194a0a6c3b7823305190b060008569150509ce3c1825315e22ad4634425380022a0c16083c319d206ac3be809504a633842a785ad1106206c139957918d109ce1398113001a06c4194812c84e7000454181ab078633a43be809519c20b04129854f0b5a220c40d82730052599c6344273812a3384669851f00022a0c0d583c319d21df416082530a9e16b443d885705ae324439186c119660f34139853b0a790b5e00681b102220cf40964253812a338400681b107860b5c129928119b50b5e04a82ba84a733a40008a83035a55242a9887710f2220c40388a71036022c5e3950518d217ac652957929ba094a160c3a3057705bc67041c799c2071c000954115050a865718ce6838f1e243c18ce10e9e339a0b7c00108da2a0a0b3c00d0e69056615e8008827b101c25840e9801a06c403180690575037e1a18aec80e34e2434680ff01a209ba01cc00119f5008601087bf01d2037c1e083d5097e00bc2c840218fb6082c01080390f7e03a426e84e71d4a037c1e084bf00e20f548758227044612e2097c00d081d040e00680fc816f5134a72828d051612243ad8ce28157003427f409f816e1bda014c02916d2027c557809516fa02ac5bb80011426040c5c18703025e03d44468383169104be0818b83013e2abc29a8b57000202545be802916d217b42928b191691040e04f82d68157027c557813d015615ec0b740ab80522da404f8aaf012a2df4000800d03620f0c5c1836f01920ea47508b5716921c14007861301ea230c40d80b90f962d4a04fc09f16e202ac07a86bd00522da428e8001142606945a486ab07020cd49dc40ab969205640148b69013e2dc40818b7d0a320004509812f17061dec1c585ab0d5a02ac5bb841d091639643a98409082e21645af412f82b200a45b4809f16e2040c5be85190abe000450981a52832022c1c0887916424e541d493b1025e35ca0acc02916d2027c5b8810316fa14642af8b571692038c1504103820607cca4f41038e9e153c0dc802916d22d2408188ef1705040e1c080e30efa552c35688171032205420587f70f86229c18081590e661c04168409f813e06e40818b8302ce35b4364848b038e0ca443e819f16ed059e07a8167066a2d220b3c001142606940818b8300522da42b186a707120f8c3a885292771040e184809f80522da45be855f1692059c04f810701e9027e5be809f1706059c5a48d6d00522da4071855f0002022c1508b2116ae0ea41c88102813f027c5a4416796fa00a42928b68813f2df40148b690226027c07a8d6d09161494055cb6d10a613a204fc02916d21ab4071838b0abe000450981a514a6232cb788527065a21ec43c870110d22d4c3fb93950daa0bfc1688158805300a45be80ab01ea14ac04f8167170600a45be8561015603d40838b48813f2abc05580f502ce2e0c0148b7d16921aa419a870b2c2a2dc404f8b768157000401485ed00522df40b38b8301562abc5a4838305823cfc2a9834b16ed0b062c5832901ed02ae064824702ce2e0c0148b7d000224bc495809b075202ac32e8b5681570ca4064892d014f2e7ca3f80ab0626029c3984167819200a45be81670f16000453d836f072a2abc2f685dd16ee155416082b7a72e0ada0b3c3c3000200a42f680f516fa2d24557815f87023d62014c1830002284c0148b830a9e0254557855b02be1d3c0b380f52daa2d22014c5df05ba15f4795847516be0b6c5b884750afa50ecab487590eb63a740ee8029107e50941e3843085b713f416d42dd8afa021c6f08b7116be0b6e39d83cf0e9e03d429192a485af0f0c55742c1955e2d24242800116d2060c5be82c10bda) (ReplayFast.packedGroup 6 0x78c8c780770416072a0f1c32924b6271426d8d21101d01d6933808b001248a49ae882326f6209442f88290f66207c99d8ae9231e033492a84e71f0a00d422e8329084e491431880751d12379489084130e4214bc1ed960d24b6271427e852c819b078c06691ca83c700fc11381ca819b0024066922883ab17dc93341cb801203fe00087d280ef072c16c80cf0086003407f84bf121a01dc92641cba15e022c13184bf09e227b49144077a45201dc06341c1938a072a03bc03d00a6109c4cf811f248a04943af8f8522aa01dc440926680ef01dc40f417d807a014c092925b0252472c08f8f8509aa49a44e285fd0692207c412889f101e463c4cf87670ebe491403b915482a70c140008129007a0224029806f024a00344cb811f00e2019c52f4077a6764ce404581c100ee0a0421a8e9d22250516aaf806f00d205a4a508bfd028a1e8c0ed934b04e654741d280a0828b01bc5fe955f0d0e11dc034806302d2528414a822904fa09dc4e48055028a06dc202827308be00b410f82d50c09051614a814480df01bc79d86b680df1a1c23b879b03aa52ac2ed85d92c0a3a7469d806900c605a4a508295117a29d41148d8302a6078c15e86f900de07941b480cf02f9078e00489c72395075623b94ab0bb61764b0281130f363a741758d3b00d2018c04581692942261445e822914ea054c13c817d024a0724038417d9d3a34ec45e94ab2c0a0bac0be8313268905f653a861b022601a4031816926c6144c0b9836903c634aa0a9c295073609c437c836d0c160b3406d815282d305f4175808d83aa02340be82e70d0e018ca50829500d2200404581b1001a261417a8e9d2c0a52ac3cd81690e5a176c12b869705490bd6034800d0f1e112c22181130cbe53040f68d1d04e208a2173c17d03aa01a408886b70f1e1a1a0bec1d5011a018ca50829500d2003412986870dce557c2bd842b02f90a96a5082a482fb06c400694a1052a0c4cafb94f7069a05f4281408d8d0e06c40068477011a202cb02408d801a02345fe4257a94209c41df41d581ee07540d8800d05ce322c12b42e785ea52840d887910a6a00340cc82e7173e1ad2173c20303c600fc17342f58e3a051a177d4a121910756a508909001a06c4a44829501320c4c09680071336172418a94e31cea01040b1858f0af61e4429a81d517f90bae82e95f685d3023402342e782c21a4a16fc03d0a010b3e16780ba84bb557c37e4221807e1ff2008c2210021085e2bd8201801a4a020e8c2950da5067e52a8a4f0aa6293207cc045024e1bea022c6fb026e01141a193bd0e9e00040e840458df6011400681370dea30341cf8343277a000405c83a8808b000437d8343026e1d3c07c8489008a506c212883d040103e637d834300020ea437d8343277a0114a0d800104ba0b7c7198f4e817310149fe8ddf0809008e0008295004600740f540458df602e40678341059201141a193bd000203e40cf84c8817304dc05c86fb068605cc27b8217067504de37d82e70682000414a82e9036214d416482cb002a008c00e81370ba61c9499042e985ce1bec1a193bd06820ba42c082cb168a0322174c6fb05ce0d0c9de845f08cd0b9eb08869f08560b9a09ac5ff02690b9eb0883c100020b9c006806109e205340b3938905be10a42e78d6d075d0b9e00086fb06863d3cb0893bd1c660b7c214836708a508e630c82770472385a172c3c50f8908be1c789dc83b307640ed81f7045d0966263825883470f5425f859103450b7e22e84d284f709ec28290ba85bb0b7c86942db89f20cea16bc39b057a0842143c33f0675093e487808282b73e5c94a92a502b64312104c6230c4a03d208bc01d022e0faa0e2c4a110020682030c0bd00c204a40e241f185ea239a0e8c27d01a9071637d804717c102f6030810305ae04a40e284bf09e213bc6a080bd25924b0434880071f3e022c0e890d305de1a020e8c61703e1071605e92c90252001c6df8d410df6093a05ec00d000202f436c80451a8234b4093816704124c843ae85cf0d0e0a1c227816328da07440e24287a2ae1d22104c001008a13c479580f3050e113c9e2935500ba187c3b48dfd04120352143c0f309e23cac6968001008a161c34381c501aa0a1c13b40bd8dfe03d411286ff01ea011c02882db03ee0b7405e8b4529f50b7634380a485b700045ca8047008a02f412581c904ed0b5e0818061008e04a416b42d989e2098a16bc6fb1a820b0611480f4856304a4114424f91aa434a0f8d2c925864b1c7cf863722d10746202839e838b17c460884f11e55067e2ce83411205057625f819e8207082c18e80618d0e253c0ae807f00c2089c08180b503ba08cc11a823700fe09f411294e513be11fc1cd406182ba02d40ee873b00fe47545b181c504520a141d3922300c2040c05a81dd00a608cc39d8001052a242c1cd406180c2016a0e2c10304e247541d3922282bb05740008103085a09dcade8b4517ee301a0aec15d03a2488c11381c523a907460ae8001180e074411391d483a30bac93e415d816a27bc025815c838b040c2dc8271223649ec93c8f8d03e2456a0aec94f005104fe0008a90820749ec93c86870489011e00086031c0e04fc00386fb1b7e011c0e28a970f46012c08181d10d0e331c0ae87691e2213820aec0ad152e000422c83ef09c1040e3d1813f0206)))) (q (q (ReplayFast.packedGroup 6 0xabc04c402b83de025c01541ef809607bc38e9476812f1a1c38e829b08ee2cb414d82bd012e11740d58af316761e4412e8685065219549d58819108211041e683cf05462cc215ec59307020e0c55483c316750aee024825521d6145c3b842ad801e0532127c2a9049d0a9e13a822d0b4206640ba81c8833f5b5c81c40018002067a152c33905c90a860008b9883b30ce40ec41c58672071213ac00104e907f619c81fc81ab000406a40a78672029a0c4c001031101ce0008072852b0004a9141b5867206d2056c3390159007e000801e852700049d440dd86720372148c33907c90a2e00084c88503000425242738002159a134c0010d39090e19c824284c30ce437c425780020a4a128c0011451093e00083ec83d70ce40f54245800232d2120c0011ac901560008054847b000411e422d800233aa111c00107c108860008a668423000455241ed8002272a0f4c00119050796000969e81970ce406541e38002143a0efc0010cd5076e19c836280070ce400141d7867220320eac00103d1074619c8e08839f000456841cb800229f20e4c00114bd071e000968a83830004b38419980024bda0c5c3390e61061e19c872482fb00044724179800223820a9c0011461053e0008a48829b00045224149800229520a0c001148504660008a4a822f0004527410d80022832082c00113c903fe0008a1a81fb000450340f9800228e2079c00113d1036e0008a2e81af000451640d380022902066c0011475031e0008a8a816f000452340a98002294204cc0011421020e0008a8080e3000451b4067800228fa02cc00113d501360008a16808f000451e40438002293201fc001141d009e7d387a707e610048164005809a0012004c009018d001602380270086001404c87a30002022c01f8059011a52246238a750d0e557c037934b29ee13d40038985028a36fc23082a0807f011c031802700860014189803f0f463d5c1458291011e287c0f6823302b209ca02cd2f7180e271402c8007132614ac44b9670808f009c021800506261e8c025803f0002077c0e080fd08460dc46238a1f0559010e3d18005007e00041138e0712de04ac02382210332174c34983451d5a010a013c027009b1bec023c7a3000a00fc00082271c0e25bc0958123058a08842e986931752010e36e8b290fd9009e01f87a30002009c89882271c0e32ec09581230332174c66a869301ae0ea4016c3452abe0c9a013c005062600fc3d18001052a009c021802d009a061c0dc82912ce215c497b83a904e2076c2958007048233bc0e8817908e602d2021c0270f460234aaf934b0086394445e8145073d009e0028313013200fc3d18001052a0ba402386031b7e4ef47cd8425085644bc138817901060a2c12081fd004e29d445e825102820a84b06806a809b023c3b4802d030e1e8c138804d14661452026c7a3000a0c4c145876926960004038402d800a026401f87a300020a5409686930cbe00b404782bf004d00b6002812d000200fc3d1809906261a24489810d107e01c2002c03f0f46000400280cd005a01b49fa804d04e2330a016c0cd000a04a4000811f0f460a5401680470c2e10ac07c84250c0636fc27780db016e009c03380718482264c00340678be6328a016c063000a04a40928001007e0a540698067086610b41348767005a032c228811707d1019e00287a301a604a437d8a330002047c6778063019a0494006803f052a01c403380a9086209a413786d10c8a10d40c5808b04ce1bec12092f70736001c2858ab92baa0a7a069c0b501b6038406940db80c6033400281290002047c01f87a3052a58b418f818105861d641ab824b133e542c05488db049d034e002808b02522ff401f87a301a6036c138898481b704140ed898481a704a45fe8241019b0014094955f2bee1e8c9a59489001a000408f803f008601bc7288515117a0e7c13881db020a13d41534043800208849de80d2800b0334021814903b61d1c0a68001052a010c3d1803f001a04a40668c470292018c1dc8125023e09e43af880d15ea07240ed86fb000a33bc03880b30e760902002cc470df602d45fe8747077200149a585b10a760902066c043024a00fc3d18001011e3e6c6c18747188e0ee42e78811107e168c05a88ef0a75010e094800d0002010c06486fb1f36070c4e280c700de2b4a021c043019a4ef413c80630391033609480430df61e8c02580f3024a000408f803f052a03340e089c500c605140e392f6819b1e8c0258129001a000401f842303b6051415d4043808636fc0948125001a000408f803f0f464e2437d806d028a076c15d89c5121a031c0fd807105a5010e021824a811309140104077a942159a03ac333066a03d201ac5890e7d008601091cb025200d4934402180ea00849344075801200f407f83290112088c889820b001248a403a811f018e05f4677926100ee054c8c74089841600249148075061642bc7c2926703ae046411480c722aa014408f8e9d08960b7a01ac211001248a401a87f3215d00d601091cb001200fc70382270ba6022410880cd24aa48a4574918f01b60984116402184220024914935d10520bc4574918f006a49847c2814f004100d60e5803500e9072e108800924524d7441487db039e42ba03ac009121a493201ac03500ea084201ac00924523e1401a81d5007e) (q (ReplayFast.packedGroup 6 0x333408b4015802a008a010c1970041013e006840c807f0044118402d87120272015c0310645009e04f844c8043015c137401f84ee026411c400f801e0cf400b83c300120254006801f000a00842d081c103320a9c295838f12a500860048017001e0cf4010801f02461e640c8812f009e173c002809504ee00340d883c300d2018c3cb832902960c6405781c505720304015809904fa0fac0ca86eb06de13ac013402b800a06c402782770b9e174c14480990dae0d7c27984eb09690086004800f003e0cf400b83c3012a06c40068123000a1e640318069004202d477f82b92c0a0fac0b9813d1c6616840e88220804318040578e69054d003e00b83c3001d005e1a18010801f003c004809501da08c4128824f0c4e278a007c009065202540148549002203d412f83c301da025c0ea852b00be006c0f48b37116500260158009004205840068095024600143b5808b002e0f0c1c78277001e01542c5955f0096270c01f802f068a00b40689277169e54ac4e4890513da4a2a01fc009004205843b58005012a005c13b8079001e1a1c22e89c300560f0c2c5857b071e0dbc2a7800d0652052c19e81fd0182009c49b84b3120a3cfc3f24027811600140fd80910576077c3538cca801f002401081610ed6001400b827700f2048c006814b015e003ca88820b067a01a434381fd0ba208e43c780c1009e099c375802701ca2722015c3430055008612e800280130024006817080130034207800d036200840b58009007e1e4438e800504ee20ac342403f804200240068345000a00fc3ac827700ca0804266879d094e0f2c2e9837a80cb13ec2538064807f00341a28009285606c43178201007e13ec25380650ed20c6c4a0406581a213da01fc201001a18bc0d8834500120254010942b183e00140d9879d02c60574177815111b900860dd8009801a06c409d816d071e000e00b80030192007c19e812900c601a409185c70192089411386872abe023c45e808b038602ec00484772c0a144c7928173032609040498ba0802f000c064801f0d0e023c45e834302fe0cf4105808b06de0e7c0dd800d036204ec00b822702d6052c22e858b0856109c553841504f617947d983652575005e0648003003e023c45e839f037604ec1a1808b225e005a00fc0c90006035404a8343014a022c0098623003e070c1cf8020803f000c18480d480071bec046808b00060f0c051801f00e6022c052813f00ca057a00fc003014a022c05f80c90306073c01f852903ee26140034003827e022c0098003014a007c04a8ad50c46008200fc003003e029435480c900e614ac074801f0116028c56a821d01120d82001c0bf0192022c40280cd007e2f4c0fc811300060e7a066c073003e036c045801306de019405287850b5221ec45786a90c4603343a88c9481b7153c064808b0ac204bc05140cda822093205fc571011b0324047869f00de023445e839f0386002205cc5a1045a1aa40cc407d800e0a0c0b7407b84320bb47e7407793aa325c1f840719a5e1dcc97586e325bd0136176914f05e23f1201fc005045100d60028467001f051c0078297001e0aa42ef80c9006a003c1c78c7d04e60f0c00880d302a6019c3858175047a307c06d4035801e0aa42ef800f002200d403b8067066e01c406986a90eee2ad40d38817103220543ff88af10fe229c21d80f9007e013406d86bf058e0854025953f023608f2026c01100ce0cdc06986a9034e1ddc55a8817115e206443f8815114e10ec07c803f009a29cc11e403f8022019c0698777068a013411e803f29860334249838680e3003c0088067066e177c06483910f062ad40d38817103222bc43f807b00e20e1c355804d183e08f2038c01100ce307c0c18071019a148c4b8854f0e7d01ee03383370f062ad440b87ff0722054c06d86bf056a0c440f3804a80ef0a5c007404d8a4654a201fcb0f1acd00d6007829701e5003e01a801101ea0dbc064807707860e3c04a804d017e09cc354870500fa01d40d7870b001e0f8cb0a80b9070e153c03d803e80fb00d403b83c3009a03241c780bf0e0a004407a86a9012a09cc1b781ad111a0e1c03a870b07c60a6cb0a80b90a9e01ec599407795520a6c082403580ee177c1b7807d01c6078c139801101ea03f43548035009903f600880f50a56041c07e80b8820f29cc09c40fd802203d429586bd00ea4ee2071d4890bbd01f62ef814b070e038c07e871928e20e1c008804d00fa06e401e822281fb0e1c00880f504e6036629395c880ef177c0a5801101ea0ca41a28077009a1aa43bb80fd070e038c2b1807d007a049c131822311e21c6405c827303c6036207ec077009a177c476801101ea0ca49c9827280ef00442ef834501ea03241c8947100ee307c05c85210e7e153c083404d96760a6c02640bf96560a6c07e40b98cc20432008c02b0bbe00ac05c8011000a032405f8237001a04dc0da83c304a2017c0f7816102ca3c7409b816502c2032407680bf046a00bc0d18187067507be79281ef05b5017e1c180ec802302e406482870dea5844008878b0d36081c11b827103690046b0886f5050e1bec0648405073609c4a3f828d0322004402f428781920976002827c83df03b41458c1c826f13ec14340b9a77a00ac0648045026e06c405c401d85920b2c00e95de81331d0c14486f6812f) (ReplayFast.packedGroup 6 0x29a02bc0b300320164008814f002603b4011805708d20dbc02182b71ba901160598011029e06c400680450b1613ea00cc0110166053c12980708023004c0458089019a00641178019078600440fd802301660ab40a44011802200640bb80b30292019406b80730046004c07681af1f2a21e44538877100e1e1405f836f071e3cfc0a685e90e0a19dc24b80dd2716085c02140dd8d720ca41598307297e050205fc0e90033006405f801280e7008c2ae8019002601cc05fc2af00b101ce00983c300e5006600c806584fe033200cc0230352004c076855f1f2a220c40d8019013637b415780e1007300e40ef40198652004c076814b0116019405f80b301fe01c400c839b00de08ac13c4019803207ec6098141011603fc119948f016e03740ee82a281bb008c0d4801301da157c7ca887b10ae525c08c40bf803207ec3c588e31dd6008c0d4801301da157c7ca887710c20abc070808f0086046445b814c80cb004c15780d6803301c403283290032008c293801301da02cc0a080cd074e07dca639405045603dc1598bb7029902ce157801280cb004c045806501130abc07f4065804606a400980ed0abe3e54441881b00ca59d4157803880cb004c07680230136077a00cc0230a4e1b640d4801301da157c7ca8883103621ec45780190ca60abc07080650073023c1ba814c802700e4045801300be033403881270112027c1e1808b0026023c05f805f03f657a4011408f8722046a044c08b0026022405d80dd06de046c078408980e2033402f808f0112022c011809b0cba0ca402d80b301ee531a06ec071019a017c04580130046037479f8127865211ec02d40dd8aba154c06e834b00f1046e07b82788203001c01983c100a62f0a076c0ed0efe11bc01c83090292046c08c81010c46378402183a30a461af436c8d250aae12340bd9566823711bc01c83090292117454b814f0efe2e2402c81e50ac63cac3da856d0eb2010c9e28133091619f447f4117a7fa4d2a05cc6270171044e01f80bd03ee10fa087cfd105e243d2083c6cd2049041604a88db0b95040e0d8800d025902e610480288013002405c404580120112080c009054103f60048274810b00240424029801200a207dc009047503c600480f080270024009405b8012016a07bc009050103be004826881db00243e040e58012095a071c009049d0386004813e8073002401c40df801208b2011c00900450376004822081b700242eb403f801200fa06ac0090391034600483a0819b00242d040c78012071a060c009038102fe00491c0817b00240cc40bb80122b7205ac009189502ce0048c52815f00245fa40ad80123172054c009185d029600480a88147002463940a180123102023c009008d027e0048c88813b002461d409980122b3a04bc0091805024e004896c812300244b5408f801225fa044c0091301020e0048c4280f3002463d4077801230da00ecb45062e0072039c2af029101c600480ec80cb002469282110d56077a01bc2ed031a43da004c00900e600dc002806480df052408b805902020532032c0fb006900de0648009806e0014004403780de019438e8d15006d01960378d1500ca00140b4840500050026001806f1a2a0024202406580de345400480650d0e002405d878d08560b3a037c00300e201bc002869f117a557c343807702d2009413e845f291a028440e407780e2018ca44806f000a09f41b782770d3e22f4aaf8a750d0e11741948009024604ac094875f08be05640fe835b01ba1dac245842b052601e422585150dd6250cb1b86f080e301bc002827704fa1a7c45e8687028a0024091812b0ebe0e6c0fe835b0ed611dc149406f800a09dc13e866500de0994728406f8246018c095863d03da0d6c0d0403b839a09f40014037828a000a019c00b000a02cc84991db23ba2ff40178229131a3a748e984350c62086c045868316e9002e0028089004a002c01d803700e2001c214840307ee148c2958529213e479c019806f08de3cac15c80c7010610641ef82a4806f01c41058007061a01dc55c826d006d01c63438071041a001c0208213011e044c28a876903960ae2047c08f0db2058a047c20d057202b4a9284590e1210a420b80f70a9208fc6f3818880e3083400384bd037e0c3403b8ab9086e09b45f4963300e100ee0038025011200ec04780910082024c04b86650395025e6fe95f729120a52049c09308523cac15c4093841a549401a408f811200ec003808f0123100c8f9408f811219f404784290067082c003840305f63dd490a803304b64872047c08f000d00ee003803b011f100c84f403b80760186105831c8077022c00384031eea00de2fd80de8017040c04780611a8247fc84b810b006e47ac0778e290fa24cec31885ef000e02441fd91e3041a038490189110076560c458810f001647e48fe84eb2b520d3a048c4df2405023e90191ff0bde425c08180070dbe10a48fe872909ae023c05e91c504d607c2047d097021624440fa40718c62487433c826d05a21594105820d23d10096044802504521bec003842b084a023c07a830d00ee0694038408f804a012a046c2f90215022690d80892402100c0034089804a1bec14f820f058101e60d084470a9501ce007816880cb0014202405f802e1bea02bc011068612ea02ac185031e064435d812c8047))) (q (ReplayFast.packedGroup 6 0x400681cd002e000c5a2939b00360954007802901ea1edc355806b01dd003e5a2939b02560cf4007839b003e0b2c39e85d309ee0f2a00dc0110032006c09a808b0002003417c96550fb21f549bd801d25ce3eec602802b25d610ac214819f12d24af200ec67b0c9e1c7c007839a803704d40458001001a073447b804903360be43eb904d20ae411444f84c50d2212b438f800f05ad0066008800107820bb40194011800207340088129126e00440018129011600340e68b45273613e41ea808513da0004083867b204e0be40244011839a004400c811f024a000c055800106e604040eb808b000200340e6837302aa00c200cc011039a004a008c1cd0022047c00ac125002a02ac0014015819e00f412581250316150c02880568023022c000800d039a1ea41768023021600cc00182f92caa1f644138b451ef24e6c36d8880801b082c0258051001a0184036803d00220004199810b05e600fc03f80e308ba3d62008c1cd0612025410580c9080a018a006c04b0252082c0e680e70436000400e8e0a80130044000805f001a1e1c00a830900320cd4157800901be039455a8817102a22bc453843b01f2188c00d849500de036a00cc05f0179005602f801500ca30f200ac00100220cd4006878701ca2ad440c887f00d20302008c05f012a00441e18067187d004604a805f00b20302006c05f001a020c184809d0002011c050801106de40d2008c00d01060004008876f006a005404c858d009d0056050800d01060c2404e8001008e0e0481a4011801a020c184809d0022026406c805f0141004600683c30105003638f800d00ce027404a80990712004404b803500ce02740508047000200b400483350152036c090400d806a004404b833d0e3e03ec04581f300861b2c04e800d043e00140db81fc80231c7c02381ab002a019c050809d06621afc00880950ede0264aa58815114e000435488510876148c03b80870151005638f808b006a0d0c02180710f2606e4536801501fa0c0c000839b004e0eaa00ac1b90f2600d41a1830301f64f24000832b000e006412180150d8a050a00cc74f006a0d0c3b780550032146c054407181161c7c0218099008e0274236809b06560002021c535012a003404e40118e3e1b6414c80670132025404e400d801a020c15780d2801b03f40068011008e0244049809908da1972008c2af01fa03cc2358010801b03f401a800d008e094c000876f08d60812006c0fd00e21dbc006804280e30ddc0d6870508da157456f8879114e184c000406f810e1dba032c0a1055e0192033c06500b20abc041406580ce0004023877f066a01940798ab5103221fc034c52b1229019602c83c301a5016602c806700021aa419a961501f2085c9c980f280b3016415780a080b3019438f846d000201647ac406580d221ec457862300c901a62958c0880cb14ac032877b0e3e002437486ef0d7e1af419480d5018e0474081406580ca0abc04c40658002142405e4063841600d202dc07b000d015e1ac805680b30e0c0414057830253ea022c2a9055e00a2021c1b129c6003c096403985da043a01bc6d9017100c663a824918ed008e01b90a1011a487a009c2030001004685f800180220abc02f81fb002600a40008309013e025405d83890046044419e81ff005a028c2918031015a0f9c1e780390486115c2be92a90ece00140ad4039810a349495540318002025405d8309013e378423a8079152e0454042402d867a06e49aa87630b3e018c0ed806904c2244a011c0010612027c04a80bb071207ec3be8011035602d402d8653103220543e1882d114e0a6404280230146021c03c870328d2156c09981092a1e4ddc1a88157071a0314447803101d5008e00881ab00020c2404f83890ca6205c3ff88570a4654fca4a81e7015a0a6ca7280ae80270aa4008c011014a004c1a182ab1005004e00880010f26004c775811880270004008874f0ada004400081f302821b0c009814f012a0164052830902921de4021828f22c2195c05b401994da06e43c982a30d921c1a009c011127a0002008c0e103f60004184814900220164009814f00e2006419e8299028100660fd80010612016405281490a520aac0f0829d1006050406b81d90809004e008800100b207ec05280130652264440e88030222090c22b8105262a0a7406b4013800212fc05283090292552c40b802d115e010c04385e30231004604a80018166000c000832900e20334008847b103900460598019019a00041948011029e000c02280a700250066066807100020ca400880b3029e1bec194881d03ee162408b40138166052400980ed0046016477d8877100e158400c817d02f21e14045814d00de04c41be83d10c66127c3238677010200c478386952b86030c3d587f129162212000c0110166053c001801301da008c01c8149013601640d8800d069639a40008b97029900e600880b3029e000c00980ed00460f0c0478059029a0dd479f96370a9e155402189f5048a4ff42ba40198046015c0fd852b00ca008c059801900b206a4001801301da1754441881b1f8e00e4b3c4065819a01c402b8019002202cc0a7801301da0ca440e87e129aa531c3b0822b01ee3c540374057804602cc00c8059002603b402b814909c6053401180110166053c001801301da019404d80d70652) (q (ReplayFast.packedGroup 4 0x1c022803f00be000403a8009000a00bc00e83450052006475680610a460432004c011000f001413e800500160034004803d005204a408f8051000e00040928167002a02ac0f5851100be00d403e811303390036002800b0012017401e8129023e0494055899f03ae032c0de866f0035002e00282b100130014000827d001a002c004800f1a21002e00683c10016000400489110072100c02d400d802e00260048041000209dc13e8013048e00c4091812b001e1d7c375835d1c16009c212867b005a223c449933b26b210d43cd960529560a441e540098052014c0098225000209dc13e800d126e14fc27c8021003e0022009c00104ee09f401580250046004c01c853f0cf600dc035808480570004003805b007210040264017807600ac00c83ff002d00a60028028800f00740038401006500ae1fe802a801b003413d403b801a0b7201bc00d04b100d600681d2806300342a2402d801a2fea015c00d14d100a600689c8804f003432c40099eae002200fc27f01a10076006909e80370a140044019801a439a00bc00d2175004601b803e801b00ec0e68011001a00541e0800102520dcc0194015823e04a400a400d8002073409a80171c160d7433d801904aa0b8c7968001011600340cd80b10faa1aa4771401985f20b8200bc0110032) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36593 : (runProg 6 (evenMask 217) (s36593,get4 s36593 0) p36593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h68 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36593 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,Z7114,(R u1 Z4 1)⟩,⟨Z964,Z4769,(R Z7671 u118 118),Z964⟩,⟨(R u36 Z1832 36),Z5439,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2551 49),Z6335,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z7218,(R u65 Z239 65)⟩,⟨(R u24 Z1130 24),Z4885,(R Z7757 u118 118),(R u24 Z1130 24)⟩,⟨(R u102 Z2070 102),(R Z5581 u90 90),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2880,(R Z6564 u118 118),Z2880,Z2880⟩⟩,⟨⟨Z512,Z4038,Z7335,Z512⟩,⟨Z1314,Z5185,Z1314,Z1314⟩,⟨Z2192,Z5864,Z2192,Z2192⟩,⟨(R u63 Z3126 63),(R (R Z6680 u108 108) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4411 u90 90),(R Z7573 u108 108),(R u15 Z737 15)⟩,⟨(R u32 Z1512 32),Z5310,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2387,(R Z6159 u116 116),Z2387,Z2387⟩,⟨(R u63 Z3270 63),(R (R Z6987 u70 70) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7132 u108 108),(R u65 Z27 65)⟩,⟨Z998,Z4792,Z7688,Z998⟩,⟨Z1913,Z5489,Z1913,Z1913⟩,⟨(R Z2645 u116 116),(R Z6431 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,(R Z7236 u118 118),(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z4901,(R Z7782 u108 108),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2108,Z5688,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6596 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4230,Z7363,(R u76 Z594 76)⟩,⟨Z1389,Z5205,Z1389,Z1389⟩,⟨Z2248,(R Z6042 u70 70),Z2248,Z2248⟩,⟨Z3182,(R (R Z6707 u116 116) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z757 79),Z4634,Z7599,(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5333 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6203,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3322,(R Z7018 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,Z7159,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1072,Z4812,(R Z7707 u108 108),Z1072⟩,⟨Z2002,Z5506,Z2002,Z2002⟩,⟨(R u113 Z2745 113),(R Z6488 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,Z3878,(R Z7256 u122 122),Z406⟩,⟨Z1273,Z5084,(R Z7818 u108 108),Z1273⟩,⟨Z2137,Z5828,Z2137,Z2137⟩,⟨(R u63 Z3036 63),(R Z6624 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4262,Z7423,(R u79 Z657 79)⟩,⟨(R u76 Z1430 76),(R Z5227 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2328,(R Z6080 u70 70),Z2328,Z2328⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6905 u70 70),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4681,Z7634,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨(R u49 Z2514 49),Z6242,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,Z7041,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3733,Z7178,(R u68 Z173 68)⟩,⟨(R u24 Z1089 24),Z4836,(R Z7727 u116 116),(R u24 Z1089 24)⟩,⟨(R u36 Z2036 36),(R Z5565 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2834 127),Z6539,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z466,(R Z3993 u90 90),(R Z7281 u118 118),Z466⟩,⟨Z1296,(R Z5114 u90 90),(R (R Z7844 u108 108) u118 118),Z1296⟩,⟨Z2153,Z5847,Z2153,Z2153⟩,⟨Z3086,(R Z6652 u122 122),Z3086,Z3086⟩⟩,⟨⟨Z707,Z4324,Z7454,Z707⟩,⟨Z1491,Z5290,Z1491,Z1491⟩,⟨Z2364,Z6106,Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R Z6962 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z913,Z4721,Z7652,Z913⟩,⟨Z1809,Z5414,Z1809,Z1809⟩,⟨(R u113 Z2534 113),(R Z6284 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,Z7095,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z7118,(R u1 Z8 1)⟩,⟨Z969,Z4776,(R Z7676 u118 118),Z969⟩,⟨Z1871,Z5447,Z1871,Z1871⟩,⟨(R u49 Z2595 49),(R Z6342 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3771,(R Z7222 u108 108),(R Z270 u38 38)⟩,⟨Z1171,Z4889,(R (R Z7761 u108 108) u118 118),Z1171⟩,⟨(R Z2081 u100 100),(R Z5585 u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6570,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z530 15),Z4046,(R Z7341 u118 118),(R u15 Z530 15)⟩,⟨Z1351,Z5189,Z1351,Z1351⟩,⟨Z2214,Z5868,Z2214,Z2214⟩,⟨(R u63 Z3139 63),(R (R Z6686 u108 108) u122 122),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4416 u90 90),Z7578,(R u79 Z744 79)⟩,⟨(R u32 Z1516 32),Z5314,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u102 Z2391 102),(R Z6168 u122 122),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z6991 u70 70) u122 122),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R Z7136 u122 122),(R u65 Z31 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4797,(R Z7694 u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u102 Z1955 102),Z5493,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2669,(R Z6442 u118 118),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z341 79),Z3848,Z7241,(R u79 Z341 79)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5058,(R (R Z7789 u108 108) u118 118),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2113,Z5698,Z2113,Z2113⟩,⟨Z2978,Z6604,Z2978,Z2978⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4240,(R Z7378 u108 108),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1394,Z5209,Z1394,Z1394⟩,⟨(R u36 Z2256 36),(R Z6054 u70 70),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3194,(R (R Z6712 u118 118) u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z762 15),Z4652,Z7614,(R u15 Z762 15)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5338 u90 90),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2475,Z6212,Z2475,Z2475⟩,⟨Z3327,(R (R Z7022 u70 70) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3697,(R Z7163 u108 108),Z88⟩,⟨(R u24 Z1077 24),(R Z4819 u90 90),(R Z7713 u108 108),(R u24 Z1077 24)⟩,⟨Z2009,(R Z5517 u90 90),Z2009,Z2009⟩,⟨Z2768,Z6495,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R Z7263 u118 118),(R u1 Z426 1)⟩,⟨(R Z1282 u90 90),(R Z5088 u90 90),(R (R Z7826 u108 108) u122 122),(R Z1282 u90 90)⟩,⟨Z2141,Z5833,Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z6632,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,Z4290,(R Z7429 u108 108),Z669⟩,⟨Z1452,(R Z5232 u90 90),Z1452,Z1452⟩,⟨Z2344,(R Z6087 u70 70),Z2344,Z2344⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z6910 u70 70),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4688,Z7639,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1757 102),Z5401,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2520 49),Z6250,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3462,Z7045,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3742,(R Z7183 u108 108),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1093,Z4845,(R (R Z7731 u116 116) u122 122),Z1093⟩,⟨Z2040,(R Z5569 u90 90),Z2040,Z2040⟩,⟨(R u127 Z2846 127),Z6546,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z482 u12 12),Z3998,(R (R Z7285 u108 108) u118 118),(R Z482 u12 12)⟩,⟨Z1300,Z5169,(R (R (R Z7848 u108 108) u118 118) u122 122),Z1300⟩,⟨Z2159,Z5851,Z2159,Z2159⟩,⟨Z3092,Z6659,Z3092,Z3092⟩⟩,⟨⟨(R Z718 u70 70),Z4356,(R Z7469 u108 108),(R Z718 u70 70)⟩,⟨Z1496,Z5295,Z1496,Z1496⟩,⟨(R Z2374 u38 38),Z6131,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3257 127),(R Z6973 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z934,Z4753,(R Z7659 u122 122),Z934⟩,⟨(R Z1813 u100 100),(R Z5418 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2538 113),Z6310,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,Z7100,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7123 u108 108),(R u65 Z19 65)⟩,⟨Z974,Z4780,(R (R Z7680 u108 108) u118 118),Z974⟩,⟨(R Z1894 u38 38),Z5452,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2607 49),Z6410,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z300,Z3795,Z7227,Z300⟩,⟨(R Z1180 u88 88),Z4893,(R (R Z7767 u116 116) u122 122),(R Z1180 u88 88)⟩,⟨Z2089,Z5635,Z2089,Z2089⟩,⟨(R u49 Z2920 49),(R Z6583 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4164,Z7349,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1363 u31 31),(R Z5194 u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2237 u108 108),Z5872,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6692 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4448,(R Z7586 u118 118),(R u79 Z748 79)⟩,⟨Z1535,Z5321,Z1535,Z1535⟩,⟨Z2397,Z6184,Z2397,Z2397⟩,⟨(R u127 Z3295 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R Z7147 u108 108),(R u1 Z40 1)⟩,⟨Z1048,Z4801,Z7698,Z1048⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5497,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u49 Z2706 49),Z6450,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z349,Z3861,(R Z7246 u118 118),Z349⟩,⟨(R u24 Z1205 24),Z5071,(R (R Z7795 u116 116) u122 122),(R u24 Z1205 24)⟩,⟨Z2122,Z5819,Z2122,Z2122⟩,⟨Z2988,(R Z6611 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z621 15),Z4245,(R Z7382 u122 122),(R u15 Z621 15)⟩,⟨(R u32 Z1401 32),Z5216,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2300,(R Z6063 u70 70),Z2300,Z2300⟩,⟨Z3198,(R Z6890 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4661,(R Z7623 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5349,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2494,Z6219,Z2494,Z2494⟩,⟨Z3378,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3706,(R Z7167 u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,(R Z4823 u90 90),(R Z7717 u122 122),Z1081⟩,⟨Z2016,(R Z5525 u90 90),Z2016,Z2016⟩,⟨(R Z2778 u38 38),(R Z6514 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R Z7271 u122 122),(R u65 Z441 65)⟩,⟨Z1287,Z5100,(R (R Z7832 u118 118) u122 122),Z1287⟩,⟨Z2145,Z5839,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z6639,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,Z4302,Z7436,Z690⟩,⟨(R Z1469 u31 31),Z5243,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2349,(R (R Z6092 u70 70) u116 116),Z2349,Z2349⟩,⟨(R u63 Z3237 63),(R (R Z6915 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z886,Z4698,Z7643,Z886⟩,⟨(R u36 Z1771 36),Z5405,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2526 113),Z6264,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R Z7050 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3747,(R Z7187 u122 122),(R u1 Z195 1)⟩,⟨Z1107,Z4876,(R Z7738 u116 116),Z1107⟩,⟨Z2050,(R Z5573 u90 90),Z2050,Z2050⟩,⟨(R u127 Z2852 127),(R Z6552 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4022,(R Z7289 u122 122),(R u76 Z486 76)⟩,⟨Z1304,Z5175,Z1304,Z1304⟩,⟨Z2180,Z5856,Z2180,Z2180⟩,⟨Z3096,(R Z6667 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R Z722 u70 70),Z4364,(R (R Z7480 u108 108) u116 116),(R Z722 u70 70)⟩,⟨(R u32 Z1501 32),Z5300,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2378,Z6143,Z2378,Z2378⟩,⟨(R u127 Z3261 127),(R (R Z6977 u70 70) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z939,Z4761,Z7663,Z939⟩,⟨(R u36 Z1819 36),(R Z5425 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2543 49),Z6316,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3553,(R Z7105 u118 118),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7127 u122 122),(R u65 Z23 65)⟩,⟨(R u24 Z981 24),Z4784,(R Z7684 u122 122),(R u24 Z981 24)⟩,⟨(R u102 Z1900 102),Z5485,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2633 113),Z6419,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3814,Z7232,(R u15 Z315 15)⟩,⟨(R u24 Z1189 24),Z4897,(R Z7775 u122 122),(R u24 Z1189 24)⟩,⟨Z2096,Z5643,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R Z6590 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4192,Z7353,(R u79 Z555 79)⟩,⟨Z1370,Z5201,Z1370,Z1370⟩,⟨Z2243,(R Z6034 u70 70),Z2243,Z2243⟩,⟨(R u127 Z3164 127),(R (R Z6702 u116 116) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4492,Z7591,(R u79 Z752 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5325,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6195,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R (R Z7006 u70 70) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R Z7155 u116 116),(R u1 Z44 1)⟩,⟨Z1057,Z4808,(R Z7702 u116 116),Z1057⟩,⟨Z1980,Z5502,Z1980,Z1980⟩,⟨(R u49 Z2719 49),(R Z6474 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3868,Z7251,(R Z375 u4 4)⟩,⟨Z1247,Z5075,(R (R Z7809 u108 108) u116 116),Z1247⟩,⟨Z2133,Z5824,Z2133,Z2133⟩,⟨Z3018,(R Z6619 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),Z4254,(R (R Z7395 u116 116) u118 118),(R u79 Z646 79)⟩,⟨(R u32 Z1412 32),Z5220,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2318,(R Z6071 u70 70),Z2318,Z2318⟩,⟨Z3203,(R (R Z6900 u70 70) u122 122),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4672,(R (R Z7630 u116 116) u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5392,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2504,(R Z6227 u118 118),Z2504,Z2504⟩,⟨Z3412,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R (R Z7171 u116 116) u122 122),(R u65 Z128 65)⟩,⟨Z1085,Z4832,(R Z7723 u108 108),Z1085⟩,⟨Z2028,(R Z5559 u90 90),Z2028,Z2028⟩,⟨(R u63 Z2815 63),(R Z6523 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3986,(R Z7276 u118 118),(R u65 Z450 65)⟩,⟨Z1292,(R Z5110 u90 90),(R (R Z7836 u108 108) u122 122),Z1292⟩,⟨Z2149,Z5843,Z2149,Z2149⟩,⟨Z3071,(R Z6646 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z696,Z4312,(R Z7443 u122 122),Z696⟩,⟨Z1479,Z5256,Z1479,Z1479⟩,⟨Z2355,(R (R Z6098 u70 70) u122 122),Z2355,Z2355⟩,⟨(R u127 Z3249 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z902,Z4712,(R Z7647 u108 108),Z902⟩,⟨Z1782,Z5410,Z1782,Z1782⟩,⟨(R u113 Z2530 113),(R Z6276 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,Z7057,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3759,(R Z7200 u118 118),(R u65 Z232 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z4881,(R Z7751 u116 116),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u102 Z2060 102),(R Z5577 u90 90),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2871,(R Z6559 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z498 76),Z4030,(R Z7329 u116 116),(R u76 Z498 76)⟩,⟨Z1308,Z5181,Z1308,Z1308⟩,⟨(R (R Z2186 u108 108) u122 122),Z5860,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6675 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4402 u90 90),Z7568,(R u15 Z728 15)⟩,⟨Z1506,Z5305,Z1506,Z1506⟩,⟨(R u102 Z2382 102),(R Z6151 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),(R (R Z6981 u70 70) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z949,Z4765,Z7667,Z949⟩,⟨(R u36 Z1824 36),(R Z5430 u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2547 49),Z6323,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3570,Z7110,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7115 u116 116),(R u1 Z5 1)⟩,⟨Z965,(R Z4770 u90 90),(R Z7672 u122 122),Z965⟩,⟨(R u36 Z1835 36),Z5440,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2577 113),Z6336,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3764,Z7219,(R Z244 u70 70)⟩,⟨(R Z1155 u31 31),Z4886,(R Z7758 u122 122),(R Z1155 u31 31)⟩,⟨(R u102 Z2071 102),(R Z5582 u90 90),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6566 u122 122),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4040,(R Z7338 u108 108),(R u15 Z524 15)⟩,⟨Z1341,Z5186,Z1341,Z1341⟩,⟨Z2193,Z5865,Z2193,Z2193⟩,⟨(R u63 Z3127 63),(R (R Z6682 u108 108) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4413 u90 90),(R Z7575 u116 116),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1513 32),Z5311,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u102 Z2388 102),(R Z6160 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6988 u70 70),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z7133,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4793,Z7690,(R u68 Z999 68)⟩,⟨Z1923,Z5490,Z1923,Z1923⟩,⟨(R u36 Z2664 36),(R Z6432 u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3831,(R Z7237 u122 122),(R u79 Z334 79)⟩,⟨(R u24 Z1194 24),Z4902,Z7783,(R u24 Z1194 24)⟩,⟨Z2109,Z5689,Z2109,Z2109⟩,⟨(R Z2961 u122 122),(R Z6600 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4231,(R Z7365 u108 108),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1390,Z5206,Z1390,Z1390⟩,⟨(R u36 Z2250 36),(R Z6044 u70 70),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3183,(R (R Z6708 u116 116) u122 122),Z3183,Z3183⟩⟩,⟨⟨Z758,Z4636,(R Z7600 u108 108),Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5335 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6204,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R (R Z7019 u70 70) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R Z7160 u116 116),(R u65 Z69 65)⟩,⟨Z1074,(R Z4813 u90 90),Z7708,Z1074⟩,⟨Z2004,Z5507,Z2004,Z2004⟩,⟨(R Z2750 u118 118),(R Z6490 u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,Z7257,(R u1 Z414 1)⟩,⟨Z1274,Z5085,(R Z7823 u108 108),Z1274⟩,⟨Z2138,Z5830,Z2138,Z2138⟩,⟨(R u63 Z3037 63),(R Z6627 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4282,Z7425,(R u79 Z658 79)⟩,⟨(R u76 Z1440 76),(R Z5228 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2339,(R (R Z6082 u70 70) u108 108),Z2339,Z2339⟩,⟨(R Z3226 u122 122),(R Z6906 u70 70),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4682,Z7635,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1737 u38 38),Z5398,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2515 49),Z6244,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,Z7042,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3735,Z7179,(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 Z1090 24),Z4837,(R Z7728 u118 118),(R u24 Z1090 24)⟩,⟨(R u36 Z2037 36),(R Z5566 u90 90),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2837 127),Z6540,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z478,(R Z3994 u90 90),(R Z7282 u122 122),Z478⟩,⟨Z1297,Z5135,(R (R Z7845 u108 108) u122 122),Z1297⟩,⟨Z2154,Z5848,Z2154,Z2154⟩,⟨Z3087,(R Z6654 u108 108),Z3087,Z3087⟩⟩,⟨⟨Z710,Z4348,(R Z7458 u116 116),Z710⟩,⟨Z1493,Z5292,Z1493,Z1493⟩,⟨Z2367,Z6112,Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R (R Z6970 u70 70) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4728,Z7653,(R Z914 u90 90)⟩,⟨Z1810,Z5415,Z1810,Z1810⟩,⟨(R u113 Z2535 113),(R Z6286 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,Z7096,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z7120,(R u1 Z12 1)⟩,⟨Z970,Z4777,(R Z7677 u122 122),Z970⟩,⟨Z1891,Z5448,Z1891,Z1891⟩,⟨(R u49 Z2596 49),(R Z6344 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3773,(R Z7224 u116 116),(R Z271 u38 38)⟩,⟨(R Z1176 u88 88),Z4890,(R (R Z7762 u108 108) u122 122),(R Z1176 u88 88)⟩,⟨Z2083,(R Z5586 u90 90),Z2083,Z2083⟩,⟨(R (R Z2910 u88 88) u116 116),Z6572,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4048,Z7345,(R u15 Z531 15)⟩,⟨Z1355,Z5191,Z1355,Z1355⟩,⟨Z2229,Z5869,Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R (R Z6687 u108 108) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4418 u90 90),Z7581,(R u79 Z745 79)⟩,⟨Z1519,Z5315,Z1519,Z1519⟩,⟨(R u102 Z2392 102),Z6170,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3291 127),(R Z6992 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7140 u108 108),(R u65 Z32 65)⟩,⟨Z1023,Z4798,(R Z7695 u118 118),Z1023⟩,⟨(R u102 Z1961 102),Z5494,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2700,(R Z6444 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R Z7243 u108 108),(R u79 Z343 79)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5059 u90 90),(R (R Z7790 u108 108) u122 122),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2115,Z5699,Z2115,Z2115⟩,⟨Z2981,Z6607,Z2981,Z2981⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4241,Z7379,(R u76 (R u68 Z608 68) 76)⟩,⟨(R u32 Z1395 32),Z5210,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u36 Z2259 36),(R Z6056 u70 70),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3195,(R Z6884 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4654,(R Z7616 u118 118),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z5339 u90 90),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2477,(R Z6214 u108 108),Z2477,Z2477⟩,⟨Z3372,(R (R Z7026 u70 70) u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R (R Z7164 u108 108) u116 116),(R u1 Z104 1)⟩,⟨(R u24 Z1078 24),(R Z4820 u90 90),Z7714,(R u24 Z1078 24)⟩,⟨Z2010,(R Z5518 u90 90),Z2010,Z2010⟩,⟨Z2775,Z6503,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R Z7264 u122 122),(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),Z5090,(R Z7827 u116 116),(R Z1283 u90 90)⟩,⟨Z2142,Z5835,Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z6634 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,Z4298,(R Z7431 u116 116),Z671⟩,⟨Z1464,(R Z5233 u90 90),Z1464,Z1464⟩,⟨Z2345,(R Z6088 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R Z6911 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4692,(R Z7640 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1762 u100 100),Z5402,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2522 49),Z6254,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3464,Z7046,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z3743,Z7184,(R u76 (R u68 Z184 68) 76)⟩,⟨Z1094,Z4846,(R (R Z7732 u118 118) u122 122),Z1094⟩,⟨(R u36 Z2047 36),(R Z5570 u90 90),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2847 127),Z6547,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4000,(R (R Z7286 u108 108) u122 122),(R Z483 u12 12)⟩,⟨Z1301,Z5171,(R (R Z7850 u116 116) u122 122),Z1301⟩,⟨Z2167,Z5852,Z2167,Z2167⟩,⟨Z3093,Z6660,Z3093,Z3093⟩⟩,⟨⟨(R Z719 u70 70),Z4357,(R Z7471 u116 116),(R Z719 u70 70)⟩,⟨Z1497,Z5296,Z1497,Z1497⟩,⟨Z2375,Z6132,Z2375,Z2375⟩,⟨(R u127 Z3258 127),(R Z6974 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z935,(R Z4754 u90 90),Z7660,Z935⟩,⟨(R Z1814 u100 100),(R Z5419 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2540 113),Z6311,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3540,Z7101,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7124,(R u65 Z20 65)⟩,⟨(R u24 Z975 24),Z4781,(R (R Z7681 u108 108) u122 122),(R u24 Z975 24)⟩,⟨(R Z1896 u38 38),Z5453,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2609 49),Z6414,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3810,Z7228,(R u15 Z305 15)⟩,⟨Z1181,Z4894,(R (R Z7768 u118 118) u122 122),Z1181⟩,⟨Z2090,Z5636,Z2090,Z2090⟩,⟨(R u49 Z2921 49),(R Z6584 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4168,(R Z7350 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1364 u31 31),Z5195,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2238 u108 108),(R Z5935 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6695 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4456,(R Z7587 u122 122),(R u79 Z749 79)⟩,⟨Z1536,Z5322,Z1536,Z1536⟩,⟨Z2401,Z6186,Z2401,Z2401⟩,⟨(R u127 Z3296 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R Z7151 u122 122),(R u1 Z41 1)⟩,⟨Z1051,Z4805,Z7699,Z1051⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5498,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u49 Z2707 49),Z6458,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3863,(R Z7247 u122 122),Z353⟩,⟨Z1235,Z5072,(R (R Z7796 u118 118) u122 122),Z1235⟩,⟨Z2125,Z5820,Z2125,Z2125⟩,⟨Z2989,(R Z6612 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z622 15),Z4246,(R Z7385 u116 116),(R u15 Z622 15)⟩,⟨(R u32 Z1405 32),Z5217,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2303,(R Z6064 u70 70),Z2303,Z2303⟩,⟨Z3200,(R Z6894 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z786 79),Z4662,(R (R Z7624 u108 108) u116 116),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5350,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2501 u108 108),Z6220,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3380,(R (R (R Z7030 u70 70) u108 108) u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3708,(R Z7168 u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1082,(R Z4824 u90 90),(R Z7718 u108 108),Z1082⟩,⟨Z2024,(R Z5529 u90 90),Z2024,Z2024⟩,⟨(R Z2779 u38 38),(R Z6515 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3958,(R Z7273 u108 108),(R u65 Z446 65)⟩,⟨Z1289,Z5101,(R Z7833 u108 108),Z1289⟩,⟨Z2146,Z5840,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z6640,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,Z4303,Z7437,Z691⟩,⟨(R Z1470 u31 31),Z5244,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2351,(R (R Z6094 u70 70) u118 118),Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R (R Z6916 u70 70) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z887,Z4701,Z7644,Z887⟩,⟨(R u36 Z1772 36),Z5406,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2527 113),Z6270,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,(R Z7051 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3749,Z7191,(R u1 Z200 1)⟩,⟨(R (R Z1123 u70 70) u88 88),Z4877,(R Z7740 u122 122),(R (R Z1123 u70 70) u88 88)⟩,⟨(R Z2054 u38 38),(R Z5574 u90 90),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2855,Z6555,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z489 76),Z4024,(R (R Z7290 u116 116) u118 118),(R u76 Z489 76)⟩,⟨Z1305,Z5177,Z1305,Z1305⟩,⟨(R (R Z2183 u108 108) u122 122),Z5857,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3097,(R Z6668 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R Z723 u70 70),Z4368,(R (R Z7486 u116 116) u118 118),(R Z723 u70 70)⟩,⟨(R u32 Z1502 32),Z5301,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u102 Z2379 102),Z6144,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3263 127),(R Z6978 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z940,Z4762,(R Z7664 u116 116),Z940⟩,⟨(R u36 Z1820 36),(R Z5427 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2544 49),Z6319,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3560,(R Z7106 u122 122),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7128,(R u65 Z24 65)⟩,⟨(R u24 Z983 24),(R Z4785 u90 90),(R (R Z7685 u116 116) u118 118),(R u24 Z983 24)⟩,⟨(R u102 Z1901 102),Z5486,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2634 113),Z6422,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3816,(R Z7233 u108 108),(R u15 Z318 15)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z4898,(R Z7777 u108 108),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2104,Z5646,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z6591 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4194,Z7355,(R u79 Z556 79)⟩,⟨Z1371,Z5202,Z1371,Z1371⟩,⟨(R u36 Z2244 36),(R Z6036 u70 70),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3166 127),(R (R Z6703 u116 116) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4502,(R Z7592 u108 108),(R u79 Z753 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5326,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6196,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R (R Z7007 u70 70) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R Z7156 u118 118),(R u1 Z45 1)⟩,⟨Z1063,Z4809,(R Z7703 u118 118),Z1063⟩,⟨Z1990,Z5503,Z1990,Z1990⟩,⟨(R u113 Z2738 113),(R Z6476 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u68 Z386 68),Z3873,(R Z7252 u108 108),(R u68 Z386 68)⟩,⟨Z1248,Z5076,(R (R Z7811 u108 108) u122 122),Z1248⟩,⟨Z2134,Z5825,Z2134,Z2134⟩,⟨(R u63 Z3023 63),(R Z6620 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4256,(R (R Z7396 u116 116) u122 122),(R u79 Z647 79)⟩,⟨(R Z1418 u12 12),Z5221,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2319,(R Z6072 u70 70),Z2319,Z2319⟩,⟨Z3213,(R Z6901 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z793 79),Z4676,(R (R Z7631 u116 116) u122 122),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5393,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2505 u108 108),(R Z6228 u118 118),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3417,(R (R (R Z7035 u70 70) u116 116) u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R (R Z7172 u118 118) u122 122),(R u65 Z129 65)⟩,⟨Z1086,Z4833,(R (R Z7724 u108 108) u116 116),Z1086⟩,⟨Z2029,(R Z5562 u90 90),Z2029,Z2029⟩,⟨(R u63 Z2823 63),Z6535,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3988,(R Z7277 u122 122),(R u65 Z452 65)⟩,⟨Z1293,(R Z5111 u90 90),(R Z7839 u122 122),Z1293⟩,⟨Z2150,Z5844,Z2150,Z2150⟩,⟨Z3075,(R Z6647 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z697,(R Z4316 u90 90),Z7446,Z697⟩,⟨Z1481,Z5286,Z1481,Z1481⟩,⟨Z2358,(R (R Z6099 u70 70) u122 122),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z6934 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z903,Z4714,(R Z7649 u116 116),Z903⟩,⟨Z1783,Z5411,Z1783,Z1783⟩,⟨(R u113 Z2531 113),Z6278,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,(R Z7065 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3760,Z7215,(R u65 Z233 65)⟩,⟨(R (R Z1127 u70 70) u118 118),Z4882,(R Z7752 u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2064,(R Z5578 u90 90),Z2064,Z2064⟩,⟨(R u24 Z2872 24),(R Z6560 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u76 Z500 76),Z4032,(R Z7331 u122 122),(R u76 Z500 76)⟩,⟨Z1310,Z5182,Z1310,Z1310⟩,⟨(R (R Z2188 u108 108) u122 122),Z5861,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6676 u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4406 u90 90),Z7569,(R u15 Z731 15)⟩,⟨Z1507,Z5306,Z1507,Z1507⟩,⟨(R u102 Z2383 102),(R Z6152 u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3267 63),(R Z6982 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z950,Z4766,(R Z7668 u108 108),Z950⟩,⟨(R u36 Z1826 36),Z5431,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2548 49),Z6324,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,Z7111,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R Z7116 u118 118),(R u1 Z6 1)⟩,⟨Z966,Z4771,(R Z7673 u108 108),Z966⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5441,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),(R Z6338 u116 116),(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z258,Z3765,Z7220,Z258⟩,⟨Z1167,Z4887,(R Z7759 u108 108),Z1167⟩,⟨(R u102 Z2072 102),(R Z5583 u90 90),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6567 u122 122),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z525 15),Z4042,Z7339,(R u15 Z525 15)⟩,⟨Z1343,Z5187,Z1343,Z1343⟩,⟨Z2198,Z5866,Z2198,Z2198⟩,⟨(R u63 Z3128 63),(R (R Z6683 u108 108) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4414 u90 90),(R Z7576 u118 118),(R u79 Z742 79)⟩,⟨(R u32 Z1514 32),Z5312,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u102 Z2389 102),(R Z6163 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3272 63),(R (R Z6989 u70 70) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R Z7134 u116 116),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z4795,Z7691,(R u68 Z1004 68)⟩,⟨(R u102 Z1951 102),Z5491,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u36 Z2666 36),(R Z6438 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z335 79),Z3842,Z7238,(R u79 Z335 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z4903,(R Z7787 u108 108),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2110,Z5690,Z2110,Z2110⟩,⟨Z2968,Z6602,Z2968,Z2968⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4232,(R Z7367 u116 116),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1392,Z5207,Z1392,Z1392⟩,⟨(R u36 Z2253 36),(R Z6050 u70 70),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3188,(R (R Z6710 u118 118) u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z760 15),Z4638,(R Z7604 u122 122),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5336 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,Z6207,Z2454,Z2454⟩,⟨Z3325,(R (R Z7020 u70 70) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7161 u118 118),(R u65 Z70 65)⟩,⟨Z1075,(R Z4814 u90 90),(R Z7709 u116 116),Z1075⟩,⟨Z2006,Z5508,Z2006,Z2006⟩,⟨Z2755,(R Z6492 u122 122),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R Z7260 u108 108),(R u1 Z415 1)⟩,⟨Z1277,Z5086,(R (R Z7824 u108 108) u116 116),Z1277⟩,⟨Z2139,Z5831,Z2139,Z2139⟩,⟨(R u127 Z3045 127),(R Z6628 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4286,Z7426,(R u79 Z659 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5229 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2342,(R (R Z6083 u70 70) u108 108),Z2342,Z2342⟩,⟨(R Z3227 u118 118),(R Z6907 u70 70),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4684,Z7636,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1755 102),Z5399,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2518 49),Z6246,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,Z7043,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3739,Z7180,(R u76 (R u68 Z178 68) 76)⟩,⟨(R u24 Z1091 24),Z4841,(R Z7729 u122 122),(R u24 Z1091 24)⟩,⟨Z2038,(R Z5567 u90 90),Z2038,Z2038⟩,⟨(R u127 Z2840 127),Z6543,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z3995 u90 90),(R Z7283 u108 108),(R Z480 u12 12)⟩,⟨Z1298,Z5137,(R (R (R Z7846 u108 108) u116 116) u118 118),Z1298⟩,⟨Z2155,Z5849,Z2155,Z2155⟩,⟨Z3089,(R Z6655 u108 108),Z3089,Z3089⟩⟩,⟨⟨Z713,Z4353,(R Z7459 u118 118),Z713⟩,⟨Z1494,Z5293,Z1494,Z1494⟩,⟨(R Z2369 u38 38),Z6120,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3255 127),(R Z6971 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z915 u90 90),Z4751,(R Z7655 u108 108),(R Z915 u90 90)⟩,⟨Z1811,Z5416,Z1811,Z1811⟩,⟨(R u113 Z2536 113),(R Z6290 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3519,Z7097,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7121,(R u1 Z15 1)⟩,⟨(R u24 Z971 24),Z4778,(R Z7678 u108 108),(R u24 Z971 24)⟩,⟨(R Z1892 u38 38),Z5450,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2597 49),Z6402,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3774,(R Z7225 u118 118),(R Z272 u38 38)⟩,⟨(R Z1177 u88 88),Z4891,(R Z7765 u122 122),(R Z1177 u88 88)⟩,⟨Z2084,Z5633,Z2084,Z2084⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6576,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4128,Z7346,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1356,Z5192,Z1356,Z1356⟩,⟨Z2230,Z5870,Z2230,Z2230⟩,⟨(R u127 Z3151 127),(R (R Z6688 u108 108) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4419 u90 90),(R Z7583 u108 108),(R u79 Z746 79)⟩,⟨Z1520,Z5319,Z1520,Z1520⟩,⟨Z2393,Z6172,Z2393,Z2393⟩,⟨(R u127 Z3292 127),(R Z6994 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,(R Z7142 u116 116),(R u65 Z34 65)⟩,⟨Z1044,(R Z4799 u90 90),(R Z7696 u122 122),Z1044⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5495,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u49 Z2701 49),(R Z6447 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3858,Z7244,(R u79 Z344 79)⟩,⟨(R u24 Z1201 24),Z5061,(R Z7791 u116 116),(R u24 Z1201 24)⟩,⟨Z2116,Z5817,Z2116,Z2116⟩,⟨Z2984,Z6608,Z2984,Z2984⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4242,(R Z7380 u116 116),(R (R u76 Z614 76) u108 108)⟩,⟨Z1398,Z5214,Z1398,Z1398⟩,⟨(R Z2265 u12 12),(R Z6060 u70 70),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3196,(R Z6888 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z767 15),Z4656,(R Z7617 u122 122),(R u15 Z767 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5345,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2478,(R Z6215 u108 108),Z2478,Z2478⟩,⟨Z3375,(R (R Z7027 u70 70) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3703,(R (R Z7165 u108 108) u118 118),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1079 24),(R Z4821 u90 90),(R Z7715 u116 116),(R u24 Z1079 24)⟩,⟨Z2013,(R Z5519 u90 90),Z2013,Z2013⟩,⟨(R Z2776 u38 38),Z6504,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3884,(R Z7267 u108 108),(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),Z5098,(R (R Z7830 u116 116) u118 118),(R Z1285 u90 90)⟩,⟨Z2143,Z5836,Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z6635 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,Z4300,(R Z7432 u118 118),Z688⟩,⟨Z1465,(R Z5234 u90 90),Z1465,Z1465⟩,⟨Z2347,(R (R Z6090 u70 70) u116 116),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R (R Z6912 u70 70) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z864,Z4694,(R Z7641 u118 118),Z864⟩,⟨Z1765,Z5403,Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z7047,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3745,(R Z7185 u116 116),(R (R u68 Z190 68) u100 100)⟩,⟨Z1095,Z4847,Z7734,Z1095⟩,⟨(R u36 Z2048 36),(R Z5571 u90 90),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2849 127),Z6548,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z484,Z4002,(R Z7287 u116 116),Z484⟩,⟨Z1302,Z5173,(R (R Z7851 u118 118) u122 122),Z1302⟩,⟨Z2169,Z5853,Z2169,Z2169⟩,⟨Z3094,(R Z6663 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z720,Z4359,(R Z7472 u118 118),Z720⟩,⟨Z1499,Z5297,Z1499,Z1499⟩,⟨(R u102 Z2376 102),Z6136,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3259 127),(R Z6975 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z936,Z4755,Z7661,Z936⟩,⟨(R Z1815 u100 100),(R Z5423 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2541,Z6312,Z2541,Z2541⟩,⟨Z3546,(R Z7102 u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7125 u116 116),(R u65 Z21 65)⟩,⟨(R u24 Z977 24),Z4782,(R Z7682 u116 116),(R u24 Z977 24)⟩,⟨Z1897,Z5481,Z1897,Z1897⟩,⟨(R u49 Z2610 49),Z6416,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3811,Z7230,(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z4895,(R Z7771 u108 108),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2093,Z5637,Z2093,Z2093⟩,⟨(R u49 Z2927 49),Z6587,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4176,(R Z7351 u118 118),(R u79 Z550 79)⟩,⟨(R Z1366 u31 31),Z5196,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2240 u108 108),(R Z6030 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6696 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4458,Z7588,(R u79 Z750 79)⟩,⟨Z1546,Z5323,Z1546,Z1546⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6188,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7002 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R Z7153 u108 108),(R u1 Z42 1)⟩,⟨Z1052,Z4806,(R Z7700 u108 108),Z1052⟩,⟨Z1977,Z5499,Z1977,Z1977⟩,⟨(R u49 Z2712 49),Z6460,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3864,Z7248,(R u24 Z356 24)⟩,⟨Z1236,Z5073,(R Z7803 u108 108),Z1236⟩,⟨Z2130,Z5821,Z2130,Z2130⟩,⟨Z2990,Z6615,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z634 15),Z4247,(R (R Z7389 u108 108) u116 116),(R u15 Z634 15)⟩,⟨(R u32 Z1407 32),Z5218,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2304,(R Z6068 u70 70),Z2304,Z2304⟩,⟨Z3201,(R (R Z6896 u70 70) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z788 79),Z4664,(R (R Z7626 u108 108) u122 122),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5360,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2502 u108 108),(R Z6222 u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3395,(R (R Z7031 u70 70) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7169 u122 122),(R u65 Z126 65)⟩,⟨Z1083,(R Z4825 u90 90),(R Z7720 u116 116),Z1083⟩,⟨Z2025,(R Z5530 u90 90),Z2025,Z2025⟩,⟨Z2806,Z6519,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),Z3978,Z7274,(R u65 Z447 65)⟩,⟨Z1290,(R Z5103 u90 90),(R (R Z7834 u108 108) u116 116),Z1290⟩,⟨Z2147,Z5841,Z2147,Z2147⟩,⟨(R u127 Z3063 127),(R Z6643 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,Z4304,(R Z7441 u116 116),Z694⟩,⟨(R Z1471 u31 31),Z5245,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2352,(R (R Z6095 u70 70) u118 118),Z2352,Z2352⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6921 u70 70),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z888,Z4708,Z7645,Z888⟩,⟨(R u36 Z1773 36),Z5408,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2528 113),Z6272,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,(R Z7052 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3756,Z7193,(R u1 Z201 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4879,(R Z7743 u108 108),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u102 Z2058 102),(R Z5575 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2859,Z6556,Z2859,Z2859⟩⟩,⟨⟨Z492,Z4026,(R (R Z7291 u116 116) u122 122),Z492⟩,⟨Z1306,Z5178,Z1306,Z1306⟩,⟨(R Z2184 u108 108),Z5858,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6672 u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4396 u90 90),(R (R Z7488 u118 118) u122 122),(R u15 Z726 15)⟩,⟨(R u32 Z1503 32),Z5303,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2380,Z6148,Z2380,Z2380⟩,⟨Z3264,(R (R Z6979 u70 70) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z941,Z4763,(R Z7665 u118 118),Z941⟩,⟨(R u36 Z1821 36),(R Z5428 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2545 49),Z6320,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3564,Z7107,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7130,(R u65 Z25 65)⟩,⟨Z985,Z4786,(R (R Z7686 u116 116) u122 122),Z985⟩,⟨(R u102 Z1905 102),Z5487,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2635 113),Z6423,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3817,Z7234,(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z4899,(R Z7779 u116 116),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2105,Z5648,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z6592 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4228,(R Z7357 u108 108),(R u79 Z557 79)⟩,⟨Z1381,Z5203,Z1381,Z1381⟩,⟨Z2245,(R Z6038 u70 70),Z2245,Z2245⟩,⟨Z3175,(R (R Z6704 u116 116) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z754 79),Z4624,(R Z7594 u116 116),(R u79 Z754 79)⟩,⟨(R Z1550 u96 96),(R Z5327 u90 90),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6198,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,(R (R Z7008 u70 70) u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,(R Z7157 u122 122),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1070,Z4810,(R Z7704 u122 122),Z1070⟩,⟨Z1999,Z5504,Z1999,Z1999⟩,⟨(R u113 Z2739 113),(R Z6482 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u68 Z397 68),Z3874,(R Z7254 u116 116),(R u68 Z397 68)⟩,⟨Z1259,Z5081,(R (R Z7816 u116 116) u122 122),Z1259⟩,⟨Z2135,Z5826,Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z6622 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4258 u90 90),(R (R Z7397 u118 118) u122 122),(R u79 Z648 79)⟩,⟨(R u76 Z1428 76),(R Z5222 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2326,(R Z6075 u70 70),Z2326,Z2326⟩,⟨Z3219,(R Z6902 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4678,(R (R Z7632 u118 118) u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5394,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6232 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R (R (R Z7036 u70 70) u118 118) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,Z7176,(R u65 Z130 65)⟩,⟨(R u24 Z1087 24),Z4834,(R (R Z7725 u108 108) u118 118),(R u24 Z1087 24)⟩,⟨Z2030,(R Z5563 u90 90),Z2030,Z2030⟩,⟨(R u63 Z2824 63),Z6536,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z455,Z3990,(R Z7278 u108 108),Z455⟩,⟨Z1294,(R Z5112 u90 90),(R (R Z7841 u116 116) u122 122),Z1294⟩,⟨Z2151,Z5845,Z2151,Z2151⟩,⟨Z3080,(R Z6648 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z703,Z4320,(R Z7448 u108 108),Z703⟩,⟨Z1483,Z5288,Z1483,Z1483⟩,⟨Z2360,(R (R Z6100 u70 70) u122 122),Z2360,Z2360⟩,⟨(R u127 Z3251 127),(R (R Z6943 u70 70) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z906,Z4716,(R Z7650 u118 118),Z906⟩,⟨Z1785,Z5412,Z1785,Z1785⟩,⟨(R u113 Z2532 113),Z6280,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,(R Z7067 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3761,Z7216,(R u65 Z237 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z4883,(R Z7753 u122 122),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2065,(R Z5579 u90 90),Z2065,Z2065⟩,⟨(R u24 Z2875 24),(R Z6562 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z503,Z4034,Z7332,Z503⟩,⟨Z1311,Z5183,Z1311,Z1311⟩,⟨Z2189,Z5862,Z2189,Z2189⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6678 u108 108) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4408 u90 90),Z7571,(R u15 Z734 15)⟩,⟨Z1510,Z5307,Z1510,Z1510⟩,⟨(R u102 Z2385 102),Z6155,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6984 u70 70),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z951,Z4767,Z7669,Z951⟩,⟨(R u36 Z1829 36),Z5436,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2549 49),(R Z6330 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3574,Z7112,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R Z7117 u122 122),(R u1 Z7 1)⟩,⟨Z967,Z4772,Z7674,Z967⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5442,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨Z2594,(R Z6340 u116 116),Z2594,Z2594⟩⟩,⟨⟨Z261,Z3769,Z7221,Z261⟩,⟨Z1168,Z4888,(R (R Z7760 u108 108) u116 116),Z1168⟩,⟨Z2076,(R Z5584 u90 90),Z2076,Z2076⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6568 u122 122),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z529 15),Z4044,(R Z7340 u116 116),(R u15 Z529 15)⟩,⟨Z1345,Z5188,Z1345,Z1345⟩,⟨Z2212,Z5867,Z2212,Z2212⟩,⟨(R u63 Z3136 63),(R (R Z6684 u108 108) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4415 u90 90),(R Z7577 u122 122),(R u79 Z743 79)⟩,⟨(R u32 Z1515 32),(R Z5313 u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2390,(R Z6164 u118 118),Z2390,Z2390⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z6990 u70 70) u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R Z7135 u118 118),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z4796,(R Z7692 u108 108),(R u68 Z1010 68)⟩,⟨(R u102 Z1952 102),Z5492,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u36 Z2667 36),(R Z6440 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3847,Z7239,(R u79 Z340 79)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5057,(R (R Z7788 u108 108) u116 116),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2112,Z5692,Z2112,Z2112⟩,⟨Z2977,Z6603,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z603 76),Z4236,(R Z7374 u116 116),(R u76 Z603 76)⟩,⟨Z1393,(R Z5208 u90 90),Z1393,Z1393⟩,⟨Z2254,(R Z6052 u70 70),Z2254,Z2254⟩,⟨Z3189,(R (R Z6711 u118 118) u122 122),Z3189,Z3189⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4651,(R Z7611 u122 122),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5337 u90 90),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2465,Z6208,Z2465,Z2465⟩,⟨Z3326,(R (R Z7021 u70 70) u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3692,(R Z7162 u122 122),(R u65 Z71 65)⟩,⟨Z1076,(R Z4818 u90 90),Z7712,Z1076⟩,⟨Z2007,(R Z5514 u90 90),Z2007,Z2007⟩,⟨Z2764,Z6494,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R Z7262 u116 116),(R u1 Z424 1)⟩,⟨Z1280,Z5087,(R (R Z7825 u108 108) u118 118),Z1280⟩,⟨Z2140,Z5832,Z2140,Z2140⟩,⟨(R u127 Z3049 127),Z6631,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4288,Z7427,(R u79 Z660 79)⟩,⟨Z1447,(R Z5231 u90 90),Z1447,Z1447⟩,⟨Z2343,(R (R Z6084 u70 70) u108 108),Z2343,Z2343⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z6908 u70 70),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4686,(R Z7638 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1756 102),Z5400,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2519 49),Z6248,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3460,Z7044,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3741,Z7181,(R u68 Z179 68)⟩,⟨(R u24 Z1092 24),Z4843,(R (R Z7730 u116 116) u118 118),(R u24 Z1092 24)⟩,⟨Z2039,(R Z5568 u90 90),Z2039,Z2039⟩,⟨(R u127 Z2841 127),Z6544,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z3996 u90 90),(R (R Z7284 u108 108) u116 116),(R Z481 u12 12)⟩,⟨Z1299,Z5168,(R (R (R Z7847 u108 108) u116 116) u122 122),Z1299⟩,⟨Z2156,Z5850,Z2156,Z2156⟩,⟨Z3091,(R Z6656 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z716,Z4355,(R Z7460 u122 122),Z716⟩,⟨Z1495,Z5294,Z1495,Z1495⟩,⟨(R Z2370 u38 38),Z6130,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3256 127),(R Z6972 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z917,Z4752,(R Z7657 u116 116),Z917⟩,⟨(R Z1812 u100 100),Z5417,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2537 113),(R Z6292 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,Z7098,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7122,(R u1 Z18 1)⟩,⟨Z972,Z4779,(R (R Z7679 u108 108) u116 116),Z972⟩,⟨(R Z1893 u38 38),Z5451,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2598 49),Z6404,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3794,(R Z7226 u122 122),(R Z273 u38 38)⟩,⟨(R Z1179 u88 88),Z4892,(R (R Z7766 u116 116) u118 118),(R Z1179 u88 88)⟩,⟨Z2087,Z5634,Z2087,Z2087⟩,⟨Z2912,Z6580,Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4134 u90 90),(R Z7348 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1362 u31 31),Z5193,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2236 u108 108),Z5871,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6691 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4444,(R Z7585 u116 116),(R u79 Z747 79)⟩,⟨Z1534,Z5320,Z1534,Z1534⟩,⟨(R u102 Z2394 102),Z6176,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3293 127),(R (R Z6996 u70 70) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R Z7144 u122 122),Z35⟩,⟨Z1046,Z4800,Z7697,Z1046⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5496,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u49 Z2705 49),(R Z6448 u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3860,(R Z7245 u116 116),(R u79 Z346 79)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5070,(R (R Z7794 u116 116) u118 118),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2121,Z5818,Z2121,Z2121⟩,⟨Z2986,(R Z6610 u108 108),Z2986,Z2986⟩⟩,⟨⟨Z618,Z4243,(R Z7381 u118 118),Z618⟩,⟨(R u32 Z1399 32),Z5215,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2295,(R Z6062 u70 70),Z2295,Z2295⟩,⟨Z3197,(R Z6889 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4660,(R Z7622 u122 122),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1659,Z5347,Z1659,Z1659⟩,⟨Z2479,(R Z6216 u108 108),Z2479,Z2479⟩,⟨Z3376,(R (R (R Z7028 u70 70) u108 108) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3704,(R (R Z7166 u108 108) u122 122),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1080 24),(R Z4822 u90 90),(R Z7716 u118 118),(R u24 Z1080 24)⟩,⟨Z2015,(R Z5520 u90 90),Z2015,Z2015⟩,⟨(R Z2777 u38 38),Z6507,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R Z7269 u116 116),(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),Z5099,(R (R Z7831 u116 116) u122 122),(R Z1286 u90 90)⟩,⟨Z2144,Z5838,Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z6636 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4301,(R Z7433 u122 122),Z689⟩,⟨(R Z1468 u31 31),Z5240,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2348,(R (R Z6091 u70 70) u116 116),Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R (R Z6914 u70 70) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z885,Z4696,(R Z7642 u122 122),Z885⟩,⟨(R u36 Z1770 36),Z5404,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2525 113),Z6260,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,(R Z7048 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z194,Z3746,(R Z7186 u118 118),Z194⟩,⟨Z1096,Z4848,(R Z7736 u108 108),Z1096⟩,⟨(R u36 Z2049 36),(R Z5572 u90 90),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2850 127),(R Z6551 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4018,(R Z7288 u118 118),(R Z485 u12 12)⟩,⟨Z1303,Z5174,(R (R (R Z7852 u116 116) u118 118) u122 122),Z1303⟩,⟨Z2171,Z5855,Z2171,Z2171⟩,⟨Z3095,(R Z6664 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R Z721 u70 70),Z4360,(R Z7478 u122 122),(R Z721 u70 70)⟩,⟨Z1500,Z5299,Z1500,Z1500⟩,⟨Z2377,Z6139,Z2377,Z2377⟩,⟨(R u127 Z3260 127),(R Z6976 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z937,Z4756,(R Z7662 u108 108),Z937⟩,⟨Z1817,(R Z5424 u90 90),Z1817,Z1817⟩,⟨(R u49 Z2542 49),Z6314,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3547,(R Z7104 u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7126 u118 118),(R u65 Z22 65)⟩,⟨Z979,Z4783,(R Z7683 u118 118),Z979⟩,⟨(R u102 Z1899 102),Z5484,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2632 113),Z6418,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3813,Z7231,(R u15 Z309 15)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z4896,(R Z7773 u116 116),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2095,Z5641,Z2095,Z2095⟩,⟨(R u49 Z2932 49),Z6588,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4190,(R Z7352 u122 122),(R u79 Z551 79)⟩,⟨Z1369,Z5200,Z1369,Z1369⟩,⟨Z2241,(R Z6032 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z6700 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4488,Z7590,(R u79 Z751 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5324,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6194,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3316 u96 96),(R (R Z7004 u70 70) u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,Z7154,(R u1 Z43 1)⟩,⟨Z1053,Z4807,Z7701,Z1053⟩,⟨Z1978,Z5500,Z1978,Z1978⟩,⟨(R u49 Z2717 49),Z6472,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3866,Z7250,(R u24 Z369 24)⟩,⟨Z1242,(R Z5074 u90 90),(R Z7807 u122 122),Z1242⟩,⟨Z2131,Z5822,Z2131,Z2131⟩,⟨Z2991,(R Z6618 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z645 79),Z4252,(R Z7392 u116 116),(R u79 Z645 79)⟩,⟨Z1409,Z5219,Z1409,Z1409⟩,⟨Z2313,(R Z6070 u70 70),Z2313,Z2313⟩,⟨Z3202,(R (R Z6899 u70 70) u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4668,(R Z7627 u116 116),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5362,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2503 u108 108),(R Z6223 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3397,(R (R Z7032 u70 70) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R (R Z7170 u116 116) u118 118),(R u65 Z127 65)⟩,⟨Z1084,Z4831,(R Z7722 u122 122),Z1084⟩,⟨Z2027,(R Z5531 u90 90),Z2027,Z2027⟩,⟨(R u63 Z2814 63),(R Z6522 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3980,(R Z7275 u116 116),(R u65 Z449 65)⟩,⟨Z1291,(R Z5109 u90 90),(R (R Z7835 u108 108) u118 118),Z1291⟩,⟨Z2148,Z5842,Z2148,Z2148⟩,⟨Z3068,(R Z6644 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z695,Z4310,(R Z7442 u118 118),Z695⟩,⟨Z1478,Z5255,Z1478,Z1478⟩,⟨Z2354,(R (R Z6096 u70 70) u118 118),Z2354,Z2354⟩,⟨(R u127 Z3248 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z889,Z4710,Z7646,Z889⟩,⟨(R u36 Z1774 36),Z5409,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2529 113),(R Z6274 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3493,Z7056,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3758,Z7196,(R u1 Z213 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z4880,(R Z7749 u108 108),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u102 Z2059 102),(R Z5576 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u24 Z2863 24),(R Z6558 u116 116),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u76 Z496 76),Z4028,(R (R Z7292 u118 118) u122 122),(R u76 Z496 76)⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨(R (R Z2185 u108 108) u122 122),Z5859,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6674 u108 108),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4400 u90 90),Z7567,(R u15 Z727 15)⟩,⟨(R u32 Z1504 32),Z5304,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2381,(R Z6150 u108 108),Z2381,Z2381⟩,⟨(R u63 Z3265 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z948,Z4764,(R Z7666 u122 122),Z948⟩,⟨(R u36 Z1823 36),(R Z5429 u90 90),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2546 49),Z6322,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3566,Z7108,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7131,(R u65 Z26 65)⟩,⟨(R u24 Z988 24),Z4791,(R (R Z7687 u118 118) u122 122),(R u24 Z988 24)⟩,⟨(R u102 Z1906 102),Z5488,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2636 113),(R Z6430 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R Z7235 u116 116),(R u79 Z328 79)⟩,⟨(R u24 Z1192 24),Z4900,(R Z7780 u118 118),(R u24 Z1192 24)⟩,⟨Z2107,Z5650,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6594 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4229,(R Z7359 u116 116),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1388,Z5204,Z1388,Z1388⟩,⟨(R u36 Z2247 36),(R Z6040 u70 70),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3177,(R (R Z6706 u116 116) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z755 79),Z4628,(R Z7596 u122 122),(R u79 Z755 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5328 u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6200,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,(R (R Z7017 u70 70) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,(R Z7158 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1071,Z4811,Z7706,Z1071⟩,⟨Z2001,Z5505,Z2001,Z2001⟩,⟨(R u113 Z2744 113),(R Z6484 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3875,(R Z7255 u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨Z1260,Z5083,(R (R Z7817 u118 118) u122 122),Z1260⟩,⟨Z2136,Z5827,Z2136,Z2136⟩,⟨(R u63 Z3025 63),(R Z6623 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4260 u90 90),(R Z7422 u122 122),(R u79 Z656 79)⟩,⟨Z1429,(R Z5223 u90 90),Z1429,Z1429⟩,⟨Z2327,(R Z6078 u70 70),Z2327,Z2327⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6904 u70 70),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4680,Z7633,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5396,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2511 49),Z6234,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,Z7040,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3729,Z7177,(R u76 (R u68 Z172 68) 76)⟩,⟨(R u24 Z1088 24),Z4835,(R (R Z7726 u108 108) u122 122),(R u24 Z1088 24)⟩,⟨(R u36 Z2035 36),(R Z5564 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2826 63),Z6538,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,Z3992,(R Z7280 u116 116),Z459⟩,⟨Z1295,(R Z5113 u90 90),(R (R Z7843 u108 108) u116 116),Z1295⟩,⟨Z2152,Z5846,Z2152,Z2152⟩,⟨Z3085,(R Z6651 u122 122),Z3085,Z3085⟩⟩,⟨⟨Z704,Z4322,(R Z7451 u118 118),Z704⟩,⟨Z1490,Z5289,Z1490,Z1490⟩,⟨Z2361,Z6104,Z2361,Z2361⟩,⟨(R u127 Z3252 127),(R (R Z6944 u70 70) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4720,(R Z7651 u122 122),(R Z911 u90 90)⟩,⟨Z1808,Z5413,Z1808,Z1808⟩,⟨(R u113 Z2533 113),(R Z6282 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,(R Z7081 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3762,Z7217,(R u65 Z238 65)⟩,⟨Z1129,Z4884,(R Z7754 u108 108),Z1129⟩,⟨Z2066,(R Z5580 u90 90),Z2066,Z2066⟩,⟨(R u24 Z2878 24),(R Z6563 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z510 u90 90),Z4036,Z7334,(R Z510 u90 90)⟩,⟨Z1313,Z5184,Z1313,Z1313⟩,⟨Z2191,Z5863,Z2191,Z2191⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z6679 u108 108) u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4409 u90 90),Z7572,(R u15 Z735 15)⟩,⟨(R u32 Z1511 32),Z5308,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2386,(R Z6158 u116 116),Z2386,Z2386⟩,⟨(R u63 Z3269 63),(R Z6985 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z952,Z4768,(R Z7670 u116 116),Z952⟩,⟨(R u36 Z1830 36),Z5437,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2550 49),(R Z6332 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,(R Z7113 u108 108),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36593 ok36593)
