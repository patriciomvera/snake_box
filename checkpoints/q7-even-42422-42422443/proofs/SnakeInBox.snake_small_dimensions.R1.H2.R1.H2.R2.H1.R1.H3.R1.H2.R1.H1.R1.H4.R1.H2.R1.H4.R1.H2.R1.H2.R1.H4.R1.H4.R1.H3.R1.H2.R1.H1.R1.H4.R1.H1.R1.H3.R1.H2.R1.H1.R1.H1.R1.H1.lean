import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 990883183660941348) (lf 57349)) (node (lf 1826971) (lf 9297969744653746339864) (lf 1826971) (lf 1826971)) (node (lf 11953940561512599404548) (lf 131956428636256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642281) (lf 1099000916034355242) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9597722763) (lf 3490145) (lf 828755795293700138) (lf 9597722763)) (node (lf 7046766601) (lf 981870486714220572) (lf 7046766601) (lf 7046766601)) (node (lf 131405532684431) (lf 9298167939321234718810) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 1098986074036666436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 1597486) (lf 945863680867319876) (lf 5570453523)) (node (lf 133603213631667) (lf 119858310889516) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040023) (lf 860288693293219852) (lf 2040023) (lf 2040023)) (node (lf 16980599003) (lf 93461307228168) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416393367) (lf 98965710602256) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119913) (lf 927840484922605620) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 122606955348004) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 882782498147827724) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3227973) (lf 101159096746020) (lf 1597579)) (node (lf 15100813465) (lf 1134990677303197720) (lf 15100813465) (lf 15100813465)) (node (lf 15503777927) (lf 136347495596108) (lf 15503777927) (lf 15503777927)) (node (lf 16040943787) (lf 1098976173398679602) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 1098976173398392882) (lf 81000834017453136196747268)) (node (lf 837764100167843978) (lf 98967321215016) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396644407632502292496) (lf 115461539487826) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 139104933028069) (lf 122609103142986) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46732801155093) (lf 14631329882) (lf 9003002015344788996178) (lf 46732801155093)) (node (lf 64324987412501) (lf 1116987273641623596) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072629275) (lf 945832893937762316) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025498824769596) (lf 101160438923272) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14698111123) (lf 927820693310636048) (lf 14698111123) (lf 14698111123)) (node (lf 1116994424628641944) (lf 131953610063926) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 17248821469) (lf 14965932068) (lf 17248821469) (lf 17248821469)) (node (lf 3457297) (lf 81369229459476) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 1098986069003108388) (lf 13221601413)) (node (lf 30239724216359) (lf 756690504405811228) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 981897974504915022) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554573095084) (lf 107758515421244) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 5301723147) (lf 3506557) (lf 8117450199120411656248) (lf 5301723147)) (node (lf 11611234445) (lf 131952670539816) (lf 11611234445) (lf 11611234445)) (node (lf 981902380672499858) (lf 14965768200) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 990907379560972370) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733705035423890) (lf 16913031292) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702591025331) (lf 622638) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555817037) (lf 860280997248581652) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105591) (lf 1098999263142838280) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 8043744265628499492880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126004372998013082) (lf 963872580610719802) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 1004400584578973734) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 7231952420594004721684) (lf 3408159) (lf 3408159)))) (node (node (node (lf 891803995751956615) (lf 3359063) (lf 9002812839971183280166) (lf 891803995751956615)) (node (lf 31338833174565) (lf 102265050841116) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688525) (lf 1117010363385823316) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 134155384815676) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 13087506460) (lf 990900775847247932) (lf 44531361882121)) (node (lf 7583637521) (lf 8855446054063609479208) (lf 7583637521) (lf 7583637521)) (node (lf 12544308438262509764628) (lf 134153237331976) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710125199416) (lf 134155384815720) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642899) (lf 8043483056850111528976) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669479) (lf 837768492375031860) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995575837) (lf 105013293219860) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067569) (lf 76972793561100) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 6641584554839210524696) (lf 270363) (lf 270363)) (node (lf 516151) (lf 136353267253326) (lf 516151) (lf 516151)) (node (lf 1876165) (lf 1098969576328912934) (lf 1876165) (lf 1876165)) (node (lf 3244331) (lf 9002893894868871446548) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 882798990016725028) (lf 155659)) (node (lf 1826959) (lf 837753099212242968) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 122607492366386) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476787339) (lf 3195235) (lf 909820588183748650) (lf 11476787339)) (node (lf 1384614) (lf 8043744272225569259548) (lf 1384614) (lf 1384614)) (node (lf 1071978770998018190) (lf 14965792804) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 909835982755938374) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 13087719478) (lf 1098986069003403332) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 138550008840236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843353) (lf 122604942229516) (lf 1843353) (lf 1843353)) (node (lf 16846250203) (lf 107756703219720) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302635278484) (lf 100065222246416) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107974313) (lf 1135006070466052148) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843423) (lf 122607894986788) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 8117477196528920117260) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3162439) (lf 107756703416356) (lf 1089541)) (node (lf 319523) (lf 963853888913047576) (lf 319523) (lf 319523)) (node (lf 1630405) (lf 1080981565829988428) (lf 1630405) (lf 1630405)) (node (lf 16980517099) (lf 1004410481391730744) (lf 16980517099) (lf 16980517099))) (node (node (lf 86321394720901) (lf 3252619) (lf 945853783786258482) (lf 86321394720901)) (node (lf 1053944578863022218) (lf 8264952085320225423400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63227757764691) (lf 76972189384712) (lf 63227757764691) (lf 63227757764691)) (node (lf 9298276040563618513076) (lf 1004423676739420234) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 83418980840614172431630340) (lf 15033983072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 8855446056262632734764) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825607806998102042) (lf 1004423672578670604) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719069) (lf 5369200648) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 1116971880478769168) (lf 1286173) (lf 1286173)) (node (lf 33539064487963) (lf 927841584434233398) (lf 33539064487963) (lf 33539064487963)) (node (lf 942181) (lf 120959097602084) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 6789149498030877360148) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 120952453726244) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 9297915703657241051164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439435) (lf 8265105228598277226574) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960527) (lf 111057050353724) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956875) (lf 3408255) (lf 9002920936257845018680) (lf 9731956875)) (node (lf 3154436111) (lf 92364614500392) (lf 3154436111) (lf 3154436111)) (node (lf 51132995625029) (lf 122608834625544) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 115455701016658) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 123158389325908) (lf 1237015) (lf 1237015)) (node (lf 134152768102578) (lf 14630469678) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718605909) (lf 1004403881905946644) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 666609716033650700) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 8855419019271705673744) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 13825065036) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 122606687060006) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 828743702276407316) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9739988966106397196292) (lf 3539287) (lf 828753597881057318) (lf 9739988966106397196292)) (node (lf 7046766631) (lf 117658213859356) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 1135026961187029076) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332435) (lf 909834883244310596) (lf 8255332435) (lf 8255332435))) (node (node (lf 82209907356971112272592904) (lf 107213926809644) (lf 120952453726268) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 11543101484) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 666609717040283660) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018101) (lf 828739301008310280) (lf 17249018101) (lf 17249018101))) (node (node (lf 7896026202252887867526) (lf 756683907336044560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 117659824472116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105181121517887267174711324) (lf 1004418175557320724) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8657969249) (lf 8117333081340843999244) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 774702704428941336) (lf 221207) (lf 221207)) (node (lf 565315) (lf 16107044948) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 882810541734133802) (lf 7986815079) (lf 7986815079)) (node (lf 3522863) (lf 945837291111841812) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 990885382684229668) (lf 1138821)) (node (lf 6509830173) (lf 119856968712216) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 981897974504865868) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255266891) (lf 909832140035276850) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624500363) (lf 3211625) (lf 1098971775351881770) (lf 13624500363)) (node (lf 1400875) (lf 9298140883638609985564) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 105015306608690) (lf 62128917192783) (lf 62128917192783)) (node (lf 112434676557187077582389332) (lf 945864779774967878) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7748434236364146507923) (lf 1597516) (lf 990902974870585418) (lf 7748434236364146507923)) (node (lf 33538930286643) (lf 981879282807177260) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 891817738975625228) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 134148203511816) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 113259361976336) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297257) (lf 9298167918430513791028) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 107758515421220) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1098955282677628940) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 115454224334884) (lf 4630585349)) (node (lf 1400995) (lf 8043744270026546003992) (lf 1400995) (lf 1400995)) (node (lf 58829174317131) (lf 1080983764853276748) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175112365) (lf 945860937456959544) (lf 16175112365) (lf 16175112365))) (node (node (lf 702640716170477700) (lf 3449251) (lf 9003001997752602951730) (lf 702640716170477700)) (node (lf 3020251149) (lf 102265856147496) (lf 3020251149) (lf 3020251149)) (node (lf 102157552558725185994768402) (lf 12818087944) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982748852) (lf 1098989367538212938) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 99516071190675) (lf 16107724912) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325524299813) (lf 837768490630152238) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855819) (lf 1098983321835044876) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 990899676335603720) (lf 1056891) (lf 1056891))) (node (node (lf 51129505521677) (lf 8265069165716397735952) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665770) (lf 113262180548666) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843811) (lf 6980100132) (lf 843811) (lf 843811)) (node (lf 3195163) (lf 9002758786880050085908) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2617368583) (lf 3162451) (lf 1098993765584617508) (lf 2617368583)) (node (lf 127005875298439) (lf 8855211860285916020764) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053955576127045770) (lf 8265123242996786741326) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 115455096930364) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 10939924496) (lf 1098979471933440056) (lf 13892706439)) (node (lf 3154485265) (lf 8265069178910537269288) (lf 3154485265) (lf 3154485265)) (node (lf 46734814781461) (lf 12818448392) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1099000918718709842) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 6641512492847125954576) (lf 5838675991) (lf 5838675991)) (node (lf 31339772796967) (lf 16912449582) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 882810540257738772) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 765688905285795852) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 6346382606463792283672) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661785629) (lf 15033172044) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 909832139229970470) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 909808493555843092) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061028098951421956) (lf 3490139) (lf 9002893904764476096550) (lf 9740061028098951421956)) (node (lf 3825541157) (lf 138548935098396) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 8855419057754612645974) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846332147) (lf 945863680263340100) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170764) (lf 11544059948) (lf 120953259130940) (lf 87970662170764)) (node (lf 92487031319405306755432466) (lf 9297969755648862617644) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16577650899) (lf 122604942032908) (lf 16577650899) (lf 16577650899)) (node (lf 1153058410315284664) (lf 81366276538376) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759285257) (lf 6641602564839673528336) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 136351522422836) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 81370840555540) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018097) (lf 828739302619283468) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319067) (lf 837753097467314200) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 909820589593149482) (lf 6912794663) (lf 6912794663)) (node (lf 3326257) (lf 945837292588253204) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 97860561813540) (lf 1138823)) (node (lf 10805813401) (lf 138548666662936) (lf 10805813401) (lf 10805813401)) (node (lf 15503843527) (lf 1135020364117164108) (lf 15503843527) (lf 15503843527)) (node (lf 2056427) (lf 1004423675128807474) (lf 2056427) (lf 2056427))) (node (node (lf 42334217707533) (lf 3285391) (lf 828760191998033970) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 837761893560336424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395921) (lf 122608834625599) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187076642734132) (lf 108858631249990) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29139004497941) (lf 688195) (lf 1098993765584617552) (lf 29139004497941)) (node (lf 33538661834773) (lf 8043708252224643252268) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398212635) (lf 909804096918732812) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227619420) (lf 91266444738568) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361547) (lf 123154966773776) (lf 10537361547) (lf 10537361547)) (node (lf 136901614182553) (lf 12214501430) (lf 136901614182553) (lf 136901614182553)) (node (lf 12986944728738600452128) (lf 111063492804644) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244301) (lf 801722100888141844) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 909834881834975268) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 9298140881439586730008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979639883) (lf 1135030259721961548) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063198040236) (lf 122607895380024) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 774704907479523460) (lf 3219847) (lf 101162049568824) (lf 774704907479523460)) (node (lf 4094009381) (lf 11274977320) (lf 4094009381) (lf 4094009381)) (node (lf 133605361377491) (lf 122606686879752) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 122610311200848) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 16644595832) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 12482723886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029609626) (lf 81370236092436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 134148203872264) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569869) (lf 1008885487811330064) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260109995) (lf 131953878499386) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 134155384815652) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 801722101559345172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 765703200144965670) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 98966515908636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140427) (lf 9150666037728258162766) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974385) (lf 122610311200828) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 810737553325326360) (lf 107757508788284) (lf 1140973581)) (node (lf 7583686673) (lf 1116985074618368040) (lf 7583686673) (lf 7583686673)) (node (lf 64327672045589) (lf 122610311200776) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 1098999263142862940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893319) (lf 6198808649475800924176) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 138546787287086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057741) (lf 1004411578487455764) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958079) (lf 891789696731217932) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489084564) (lf 8043483061248158040088) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11658617006051033448476) (lf 13825114190) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7852564549) (lf 1004418176765280294) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 1098959680723976212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885804043) (lf 3375457) (lf 990883184466690086) (lf 2885804043)) (node (lf 57728185999397) (lf 981870486714155036) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644899552838074382) (lf 9150593984532266614870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880243) (lf 1004423676336767044) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 927848737165393964) (lf 945863679390908484) (lf 1812111379)) (node (lf 102816485367955) (lf 11543347244) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 765688908842614796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255266907) (lf 81369229328392) (lf 8255266907) (lf 8255266907))) (node (node (lf 10330428896601853558792) (lf 8264916043329066860560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 981883680853688372) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135030266232520860) (lf 1099000914557960212) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162371) (lf 76971183144972) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 810731500911099928) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 123159932829786) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 990885382885965866) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 1098959680724336660) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 91266444738596) (lf 90117)) (node (lf 1237135) (lf 100065759117336) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 136354475212896) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 860288695843356722) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3514795) (lf 8117396148228301717546) (lf 10403029131)) (node (lf 57728185999369) (lf 1008892084881096732) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998051014) (lf 9150666047623862812768) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 1098986069003329604) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 12080930868) (lf 9002956971651933814852) (lf 10134659219)) (node (lf 133602945163411) (lf 123156845821996) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761433) (lf 1004403881369075724) (lf 1761433) (lf 1761433)) (node (lf 16980598971) (lf 97859890610184) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805780629) (lf 810727103401459728) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119897) (lf 8265069185507607035956) (lf 66524279119897) (lf 66524279119897)) (node (lf 778331) (lf 105015306240036) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 8117450174931155845132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3260741) (lf 101160438923300) (lf 1335443)) (node (lf 15100813457) (lf 927825091759816728) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 138546787287116) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 1099000916571226162) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3277173) (lf 882803388868755506) (lf 86321394720907)) (node (lf 1053944578930204834) (lf 7600869298665473605672) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12396716473473078771728) (lf 14966128703) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028021) (lf 945866978798223434) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004465157) (lf 15033172003) (lf 1098993765584797778) (lf 29139004465157)) (node (lf 33538930286629) (lf 1135001672419541036) (lf 33538930286629) (lf 33538930286629)) (node (lf 104575551798932480008470554) (lf 1004418175020449804) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599029) (lf 990893079265738760) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627467) (lf 981863889644388368) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424494424216) (lf 136351656640566) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101304993) (lf 115461539381284) (lf 15101304993) (lf 15101304993)) (node (lf 3277077) (lf 945837291111481364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 990900775847247908) (lf 13221666949)) (node (lf 30239724199943) (lf 756690504942682140) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 1008919572671791182) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 122608700391484) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 3539325) (lf 9002893914660080746552) (lf 3154239495)) (node (lf 11611226252) (lf 136350717116456) (lf 11611226252) (lf 11611226252)) (node (lf 1089988771729391762) (lf 107758515421192) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 990907373118521426) (lf 16712130743) (lf 16712130743))) (node (node (lf 810731505810817156) (lf 5637767203) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573461) (lf 13825065006) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057755) (lf 1004396185324437524) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 666609713080860684) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 8265105194513416765456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 1008908577555513402) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 860288695038050342) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 7305739396888977145876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271623) (lf 3408215) (lf 828753594928267302) (lf 13745036271623)) (node (lf 22542605918217) (lf 10469605404) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 1135024762163740756) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679251) (lf 891820484734795844) (lf 7852679251) (lf 7852679251))) (node (node (lf 5435957261) (lf 11275624488) (lf 111056043720764) (lf 5435957261)) (node (lf 1369119578441187344) (lf 9298167911833444024360) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1761367) (lf 134148203995144) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 666609712007053320) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159239) (lf 6641584550441164013584) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 12080218164) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 122605479264276) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 1098955282677268492) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 92369177608216) (lf 270359) (lf 270359)) (node (lf 516143) (lf 138552290541646) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1099000915765919782) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 891794095449096212) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3522871) (lf 909820588183601188) (lf 286739)) (node (lf 8191210140627507527822) (lf 10201169944) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 138555109113976) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860028456) (lf 882810542271004722) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624270987) (lf 3309923) (lf 93463857561642) (lf 13624270987)) (node (lf 12349415590) (lf 8265105201110486532124) (lf 12349415590) (lf 12349415590)) (node (lf 53331750412365) (lf 122606687084582) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528306045013) (lf 1004413780866187334) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161207443) (lf 12483584058) (lf 990900775847329862) (lf 14161207443)) (node (lf 8929061900174174208146) (lf 927836086473424940) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2039961) (lf 882810539720867852) (lf 2039961) (lf 2039961)) (node (lf 16846250171) (lf 5369004040) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 102264245534736) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 8855401024664405458996) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827035) (lf 12818284580) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 9002920912068589207564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3211591) (lf 108856349261860) (lf 872488965)) (node (lf 352291) (lf 981868287690965016) (lf 352291) (lf 352291)) (node (lf 1622212) (lf 1117010363385823308) (lf 1622212) (lf 1622212)) (node (lf 16175161517) (lf 1004411580903374904) (lf 16175161517) (lf 16175161517))) (node (node (lf 95117487743109) (lf 3375481) (lf 990889780731052082) (lf 95117487743109)) (node (lf 1417261) (lf 8855247895680004816936) (lf 1417261) (lf 1417261)) (node (lf 63228026216531) (lf 122604941836296) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863540) (lf 111057654505546) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 83418980840616371454885892) (lf 16107044899) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325255864357) (lf 9298167914032467279916) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439179) (lf 105012756545548) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050845) (lf 120952453562376) (lf 17249050845) (lf 17249050845))) (node (node (lf 33537051025429) (lf 927820693713305616) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064422427) (lf 1008906378532257846) (lf 33539064422427) (lf 33539064422427)) (node (lf 876647) (lf 120952655151140) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 747678906030800916) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3244369) (lf 6979977252) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 6641602571436743295004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509461643) (lf 8855401038958056620110) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449731119) (lf 122609103093820) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3441023) (lf 945857082321141816) (lf 9731956871)) (node (lf 7449468967) (lf 1008898681950797864) (lf 7449468967) (lf 7449468967)) (node (lf 64327672045651) (lf 111063492804616) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 122609640210514) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910035) (lf 1080987066810892384) (lf 1677910035) (lf 1677910035)) (node (lf 134152566751380) (lf 15033172014) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398294557) (lf 105013293056020) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 8117234002149041668108) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 8855446040869469945872) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064438813) (lf 688204) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 882810541465698342) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 9002839851673342902292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 91266444918822) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 123155772080156) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 1080987063388209236) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 1004413780731969604) (lf 8255332403) (lf 8255332403))) (node (node (lf 87970662170764) (lf 810742501865848876) (lf 6979977276) (lf 87970662170764)) (node (lf 32439284441139) (lf 98967589650476) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248672278) (lf 1004384090159480844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 76969840574472) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1253401) (lf 7600815242275805528080) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 119858847760436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 990873288258060308) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050873) (lf 828739301277106188) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 8043555118842196099096) (lf 188431) (lf 188431)) (node (lf 581699) (lf 16643981396) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 882798991828877354) (lf 7047274567) (lf 7047274567)) (node (lf 3178801) (lf 990873288056635412) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 93465468026916) (lf 1204357)) (node (lf 2214797329) (lf 123155503644696) (lf 2214797329) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 1008919572671742028) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 909824987639660594) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3309929) (lf 882798990822244394) (lf 1155085)) (node (lf 32438747504683) (lf 9298167905236374257692) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750412305) (lf 12818571324) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389300) (lf 1004418178912763974) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1220629) (lf 13825761358) (lf 1098989367538090058) (lf 1220629)) (node (lf 31339638579237) (lf 1008900880974053420) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978131) (lf 891789698409218060) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732084829) (lf 828753594659684360) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6107389979) (lf 9664364560) (lf 6107389979) (lf 6107389979)) (node (lf 101716973658265) (lf 102266795671606) (lf 101716973658265) (lf 101716973658265)) (node (lf 70925010313297) (lf 122608700391460) (lf 70925010313297) (lf 70925010313297)) (node (lf 3293449) (lf 8117513225325939146764) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 120952453562404) (lf 1409392645)) (node (lf 1466531) (lf 9298122867041077215256) (lf 1466531) (lf 1466531)) (node (lf 58829979623499) (lf 1135026961187029068) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980517037) (lf 1004418177973239864) (lf 16980517037) (lf 16980517037))) (node (node (lf 774698310208405636) (lf 3506553) (lf 1098976173398753330) (lf 774698310208405636)) (node (lf 33538124898341) (lf 837761894768394280) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438002440724053245970) (lf 6375637000) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147507) (lf 1099000918181838922) (lf 8121147507) (lf 8121147507))) (node (node (lf 99516339626131) (lf 16643981347) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325524299797) (lf 12080021550) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675210) (lf 1098955282677751820) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 1098986069003108360) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 8855364976076177129488) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 12482936890) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 14966128676) (lf 942187) (lf 942187)) (node (lf 3244315) (lf 765693304540315668) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4764917767) (lf 3195219) (lf 120953259130916) (lf 4764917767)) (node (lf 819747502366670982) (lf 837755296490569756) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1053962173196812426) (lf 8855446074954330406990) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 122609640030268) (lf 16040943823) (lf 16040943823))) (node (node (lf 927820697673220230) (lf 9664225296) (lf 990893080071340088) (lf 927820697673220230)) (node (lf 7583686701) (lf 8855364989270316662824) (lf 7583686701) (lf 7583686701)) (node (lf 64327135158293) (lf 115461539381256) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 120953259155548) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838659603) (lf 83572547584016) (lf 5838659603) (lf 5838659603)) (node (lf 30239992635415) (lf 1008919572671741998) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555767885) (lf 882786897200971796) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023647) (lf 828739301008506892) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 85772107743256) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810925) (lf 16107044940) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 1004413778718703654) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 81369229656084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138699) (lf 3539291) (lf 8117477210822571278374) (lf 1138699)) (node (lf 2751766537) (lf 927827290380402716) (lf 2751766537) (lf 2751766537)) (node (lf 61028197556295) (lf 9150566962934502342742) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 1004418178778546244) (lf 16443662547) (lf 16443662547))) (node (node (lf 10738606222) (lf 11543273516) (lf 1098999263142838332) (lf 10738606222)) (node (lf 102816619602099) (lf 100067101294636) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134423) (lf 860278797688422412) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 828743699054886920) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 94567664025616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772813353) (lf 138550545711156) (lf 31339772813353) (lf 31339772813353)) (node (lf 138553499295962) (lf 122605479460884) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249018081) (lf 9002839847275296391180) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319063) (lf 10200924184) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 131955757547606) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 93464864358442) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 9002956945263654748180) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 97861903990820) (lf 1204359)) (node (lf 10805813393) (lf 83568521478168) (lf 10805813393) (lf 10805813393)) (node (lf 13893165191) (lf 117653516222540) (lf 13893165191) (lf 13893165191)) (node (lf 1925323) (lf 105015306682418) (lf 1925323) (lf 1925323))) (node (node (lf 42334217805837) (lf 3457393) (lf 828760193340211250) (lf 42334217805837)) (node (lf 90068884532266470469812234) (lf 11274666024) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843418129) (lf 122609103093823) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104933028083) (lf 122608834904134) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190542357) (lf 1597524) (lf 120953259130960) (lf 46731190542357)) (node (lf 64325524299827) (lf 8265069181109560524844) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626072694859) (lf 1004413776973873164) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619388) (lf 93462515236872) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12550643867) (lf 131951059927056) (lf 12550643867) (lf 12550643867)) (node (lf 833265998702641304) (lf 117659958689846) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12987084341976450695200) (lf 111057050353700) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260685) (lf 828743699055018004) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 107757508788260) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 9298167903037351002136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829174300683) (lf 1117024657037197388) (lf 58829174300683) (lf 58829174300683)) (node (lf 131957100675244) (lf 1098983324787834936) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 3154255887) (lf 3375485) (lf 1098979471933276216) (lf 3154255887)) (node (lf 3020201997) (lf 117659019165736) (lf 3020201997) (lf 3020201997)) (node (lf 133605092909203) (lf 122607492284424) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 14966128720) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 16912449571) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568007182266614972436) (lf 102259682132014) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956382669815962) (lf 122605478903828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 990907372917112840) (lf 974943) (lf 974943))) (node (node (lf 85835946946058649289785356) (lf 1080943082922999824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 855786745484361882) (lf 136351925076026) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 860280998456541222) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 801722102901522452) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 8117333095634495160358) (lf 11208417415)) (node (lf 1035927981061849222) (lf 810733699934355484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 981902372551442516) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161873) (lf 6980100156) (lf 7584161873) (lf 7584161873))) (node (node (lf 1140973577) (lf 10939990040) (lf 990899676335603772) (lf 1140973577)) (node (lf 3020234769) (lf 1134999473396285480) (lf 3020234769) (lf 3020234769)) (node (lf 64327135043605) (lf 12818645000) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 1099000919389798492) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282175639) (lf 6641530507245635469328) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730988573316399126) (lf 1008926169741606958) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555702301) (lf 909832138022010900) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445859000902036996286) (lf 909804095509135372) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990879889489084556) (lf 8264843990133075312664) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 95509714816837451367415836) (lf 117661569302606) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852564517) (lf 1004423674323501094) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 7748515297854340235284) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5033385995) (lf 3408225) (lf 801734196187250730) (lf 5033385995)) (node (lf 57727112224777) (lf 1008892084881031196) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717255) (lf 9298167937122211463254) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 107764958167108) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 1135001675037114412) (lf 990899676335702084) (lf 3422724115)) (node (lf 133603213615283) (lf 113261241024556) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843415) (lf 860285394758287372) (lf 1843415) (lf 1843415)) (node (lf 8255135803) (lf 945837291111350280) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598984) (lf 9297933711458680799248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279136297) (lf 1008905279020564532) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553297944732) (lf 105014500835364) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 990868890009960460) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 810731501447970840) (lf 1269911) (lf 1269911)) (node (lf 46734412128261) (lf 131956025983066) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 93465468461098) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 765703198936973348) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 828755793682972708) (lf 155653)) (node (lf 1826967) (lf 819738700702728216) (lf 1826967) (lf 1826967)) (node (lf 97926681115943859833552900) (lf 138553498501216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040680) (lf 1004403883919212594) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476770955) (lf 3539297) (lf 882798990016872490) (lf 11476770955)) (node (lf 12349415590) (lf 1116978477548601372) (lf 12349415590) (lf 12349415590)) (node (lf 999912930287337614) (lf 105012756471820) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867109) (lf 1099000917779185732) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 13087703092) (lf 990899677141106756) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 131952938975276) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711868569) (lf 105012756185100) (lf 16711868569) (lf 16711868569)) (node (lf 16846315739) (lf 101158828146696) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416393365) (lf 8264952072126085890064) (lf 12416393365) (lf 12416393365)) (node (lf 66524279021593) (lf 8855364995867386429492) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 122607492284452) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 909804095912099852) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3293509) (lf 101162049536036) (lf 1597587)) (node (lf 1008894837687255184) (lf 8043708241229526974488) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127007486173319) (lf 981902372551442508) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250155) (lf 122607895019576) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743115) (lf 3309941) (lf 9002893911361545863218) (lf 95117487743115)) (node (lf 1053936882281627786) (lf 810740297540993064) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728595) (lf 12818645087) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 1004418179181199434) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801187861) (lf 15033720928) (lf 1098999263142936668) (lf 46732801187861)) (node (lf 33538930286613) (lf 8265105209906579554348) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 990896930777956364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 101162049536008) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111115) (lf 1008885487811264528) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 138550679928886) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 115455096930340) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 990873288056274964) (lf 3293461) (lf 3293461)))) (node (node (node (lf 107762072780933) (lf 3490127) (lf 111056043720740) (lf 107762072780933)) (node (lf 56628540203047) (lf 8043537106642709839900) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1117005965339295822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 122608834625596) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 3359103) (lf 8117459206319666413624) (lf 5301723143)) (node (lf 3154468903) (lf 138549740404776) (lf 3154468903) (lf 3154468903)) (node (lf 1089990970752647314) (lf 122608700391432) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 1004423677276291154) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 123156241842252) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702591025301) (lf 688174) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555816989) (lf 860285395295158292) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 666609714691473420) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 8855401004873196158992) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 8265105217603160948794) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 1004403883113906214) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 7453313349478921994260) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 828753596270444582) (lf 13745036271621)) (node (lf 57727112241189) (lf 113260167282716) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 1008926169741606996) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679219) (lf 1004411581708681284) (lf 7852679219) (lf 7852679219))) (node (node (lf 5435957257) (lf 13087604776) (lf 990902974870536252) (lf 5435957257)) (node (lf 1369155862459154472) (lf 9298275998224501112872) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 65426781003847) (lf 134155384815624) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 76968229961736) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 6862945479326081286160) (lf 14429642887) (lf 14429642887)) (node (lf 135801968418983) (lf 113261777895476) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 945860935041040404) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034801) (lf 747674509326467084) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 6641602569237720039448) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 14362001492) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 860285396771553322) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 9002902902068126203924) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 93463857414180) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 113259898847256) (lf 2214830105) (lf 2214830105)) (node (lf 47834057990151) (lf 113255335444556) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 1004410480989077554) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3342691) (lf 990885382684377130) (lf 11476885643)) (node (lf 12349415590) (lf 9150548916650155622428) (lf 12349415590) (lf 12349415590)) (node (lf 62127843434573) (lf 105014501302310) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528305913909) (lf 108864469598278) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161240211) (lf 13087752250) (lf 990900776652734534) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 94563637755948) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354475983000) (lf 882782499154460684) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846119099) (lf 120952453365768) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378251) (lf 8855274904083629555728) (lf 1946378251) (lf 1946378251)) (node (lf 136901614297269) (lf 8265123228703135580212) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827031) (lf 14965768228) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 990868890010124300) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 111055640952868) (lf 1409359877)) (node (lf 417827) (lf 1008889885857841176) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 1135024762163740748) (lf 1663051) (lf 1663051)) (node (lf 16980467885) (lf 1004413779926663224) (lf 16980467885) (lf 16980467885))) (node (node (lf 95118293082253) (lf 3408249) (lf 1098976173398556722) (lf 95118293082253)) (node (lf 3020251173) (lf 9297969753449839362088) (lf 3020251173) (lf 3020251173)) (node (lf 50033618214931) (lf 81370235961352) (lf 50033618214931) (lf 50033618214931)) (node (lf 1117027414004498612) (lf 122609103339594) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980840616371656237060) (lf 16107462768) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864341) (lf 9150666019036560490540) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 76972794044428) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549853) (lf 6979813384) (lf 16980549853) (lf 16980549853))) (node (node (lf 51129237069845) (lf 7896134284241535614992) (lf 51129237069845) (lf 51129237069845)) (node (lf 67623924949019) (lf 8265123229802647207990) (lf 67623924949019) (lf 67623924949019)) (node (lf 942183) (lf 122610311200804) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 7231871355800711905300) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 134148203872292) (lf 2617319431)) (node (lf 100616656707719) (lf 94568469331996) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173398212802) (lf 9150548944137946316878) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 14965932092) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3506559) (lf 990893079265935416) (lf 13892722831)) (node (lf 91277957943849737030778894) (lf 1080956277062467624) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995624981) (lf 111057050353672) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 1098993770618060882) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910023) (lf 5756068777307456864272) (lf 1677910023) (lf 1677910023)) (node (lf 134152768102548) (lf 16107044910) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725718605901) (lf 81370236289044) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056415) (lf 666609717644263436) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 9150593946049359642640) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860077) (lf 14362001484) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990819) (lf 1004410480183771174) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 882786895388966932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061028098481635332) (lf 3391835) (lf 1098969576328626214) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 131951865233436) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 1117015860944044116) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 107764957970500) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170764) (lf 878300894926897196) (lf 134148203872316) (lf 87970662170764)) (node (lf 63225878470707) (lf 810742496564248620) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248573974) (lf 105012755988492) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114361) (lf 990868890009567240) (lf 16712114361) (lf 16712114361))) (node (node (lf 13745439023113) (lf 8264898028930557345808) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 123157382692916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 1004423673115541524) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050865) (lf 7231952416195958210572) (lf 17249050865) (lf 17249050865))) (node (node (lf 778263) (lf 8264916047727113371672) (lf 778263) (lf 778263)) (node (lf 614467) (lf 16912449620) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1004411579963850794) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 1098959680724140052) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1098971775351734308) (lf 1335429)) (node (lf 6509830169) (lf 131951596797976) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504384708614) (lf 1080977167783411788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13355992209000575352874) (lf 945860937054306354) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 24740957921293) (lf 3342697) (lf 909820588586516522) (lf 24740957921293)) (node (lf 90067113590792198824411146) (lf 94569274638376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434513) (lf 122608700391487) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434528969722038816768052) (lf 990900776048754758) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29139004465171) (lf 13826023502) (lf 9002956974950468698186) (lf 29139004465171)) (node (lf 64325255864371) (lf 1080958476085723180) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278171) (lf 1004411577950584844) (lf 51133398278171) (lf 51133398278171)) (node (lf 70926889558109) (lf 91263491948552) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85232590957988797898440714) (lf 117657408552976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136901614280873) (lf 12214435894) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332555735073) (lf 108858027065380) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 9003001976861882023948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 6979813412) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 8265123213309972791320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 50032947060747) (lf 1080987063388209228) (lf 50032947060747) (lf 50032947060747)) (node (lf 16980418733) (lf 1004423675531460664) (lf 16980418733) (lf 16980418733))) (node (node (lf 774704907479523466) (lf 3539321) (lf 891813885987225656) (lf 774704907479523466)) (node (lf 24741897609229) (lf 11274911784) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 14965571592) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147495) (lf 115461539381328) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657349) (lf 16644333688) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 98961684070446) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 1099000914021089292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 120952453726216) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 963849490866536464) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 119859250413626) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 134153237332004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 765693305882492948) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 1098999263142838308) (lf 4765048839)) (node (lf 1035927981128999074) (lf 10469359644) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8634058124478159274122) (lf 9150593980134220103758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 120959097602108) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 13087408144) (lf 1098979471933636664) (lf 1187857)) (node (lf 3154452497) (lf 9150512894450206359592) (lf 3154452497) (lf 3154452497)) (node (lf 64327672045637) (lf 122609640030216) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 122610311299164) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838921751) (lf 7600743184681767469072) (lf 5838921751) (lf 5838921751)) (node (lf 65424633258023) (lf 1117005965339246638) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057749) (lf 1004410478975811604) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 76969840771084) (lf 2023615) (lf 2023615))) (node (node (lf 720662262378037388) (lf 702645109854011416) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570810909) (lf 16643981388) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 122606687223846) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 945837291111677972) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2885787659) (lf 3277149) (lf 91266445082662) (lf 2885787659)) (node (lf 7046766629) (lf 85767544733724) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465358) (lf 9298140915524447191126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 990899682979577924) (lf 16443662515) (lf 16443662515))) (node (node (lf 10738606220) (lf 13087637548) (lf 909834882237677636) (lf 10738606220)) (node (lf 100617462112403) (lf 7896026213243641315372) (lf 100617462112403) (lf 100617462112403)) (node (lf 16577650887) (lf 1004393985764278284) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 81367887151112) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330320810210796666888) (lf 774698305845559312) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339772813337) (lf 927840484519936052) (lf 31339772813337) (lf 31339772813337)) (node (lf 123160135155868) (lf 1098983322371915796) (lf 123160135155868) (lf 123160135155868)) (node (lf 17248952545) (lf 882782497342455820) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319055) (lf 963853888912736280) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 136353804124246) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 945860936517435434) (lf 16040911015) (lf 16040911015)) (node (lf 3195187) (lf 990873288862040084) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 990889780730806308) (lf 1204363)) (node (lf 15100813469) (lf 981868287690899480) (lf 15100813469) (lf 15100813469)) (node (lf 15503909063) (lf 119852807913548) (lf 15503909063) (lf 15503909063)) (node (lf 1925291) (lf 122607492726834) (lf 1925291) (lf 1925291))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 9002839868166017318962) (lf 81000833945388945089052676)) (node (lf 102815948431499) (lf 6715425583125804515368) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192721) (lf 111063492976714) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641320629) (lf 1098987168514957382) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29138736029701) (lf 14362632278) (lf 1098999263142838352) (lf 29138736029701)) (node (lf 29140480991253) (lf 8855364991469339918380) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 122604942393356) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 1098976173398310920) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 136349106503696) (lf 14698127515) (lf 14698127515)) (node (lf 1116994424628740264) (lf 119858981978166) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 106390194929471084095471648) (lf 122609103093796) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293453) (lf 81367887282196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 945863679390810148) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 6641584557038233780252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99740291233317385855918146) (lf 1135043453861691468) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 138554573144236) (lf 1099000916973879352) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 5301739535) (lf 3391869) (lf 7453367412465659838520) (lf 5301739535)) (node (lf 4094009357) (lf 119858042454056) (lf 4094009357) (lf 4094009357)) (node (lf 133605361344659) (lf 105015708942344) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 134148203995216) (lf 16712130803) (lf 16712130803))) (node (node (lf 6641530511650192507012) (lf 16912769148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 927843783054671918) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810525) (lf 860278798225293332) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 1098993765584617480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127537679366701088780) (lf 1116971880478834704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126004372998078634) (lf 138550948364346) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 1004396186532397094) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 9002812830075578630164) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 801731997163995174) (lf 13355901063)) (node (lf 1384489) (lf 8264952078723155656732) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 1008923970718318676) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323209296) (lf 14966128700) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 18143082815497) (lf 13087473688) (lf 1098986069003108412) (lf 18143082815497)) (node (lf 7583670313) (lf 8265123222106065813544) (lf 7583670313) (lf 7583670313)) (node (lf 12544308438262509879364) (lf 6980100104) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872496543863466164280) (lf 134153237332072) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429659287) (lf 85771570872336) (lf 14429659287) (lf 14429659287)) (node (lf 101717107957927) (lf 100067638165556) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 909808494965243924) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 76971182948364) (lf 2105473) (lf 2105473))) (node (node (lf 990878240020267148) (lf 9150287705672744402968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 123159127523406) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 105014501376038) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 8117450179329202356244) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5033517067) (lf 3440993) (lf 8117369126630537445418) (lf 5033517067)) (node (lf 3825541129) (lf 1134992876326453276) (lf 3825541129) (lf 3825541129)) (node (lf 113813078204559) (lf 8855446081551400173658) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 107759119622212) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 1135014320024813612) (lf 1098986069003206724) (lf 5570207763)) (node (lf 133602810945683) (lf 11543412780) (lf 133602810945683) (lf 133602810945683)) (node (lf 16711950551) (lf 801717705861644300) (lf 16711950551) (lf 16711950551)) (node (lf 16980599027) (lf 1098959680723648520) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345582600) (lf 9664053264) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279136281) (lf 1080962874132234292) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499295900) (lf 122606686879780) (lf 138553499295900) (lf 138553499295900)) (node (lf 3195139) (lf 76972793757708) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 8043591147639215128600) (lf 1269903) (lf 1269903)) (node (lf 11953940565911115702338) (lf 136354072559706) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1108016365720617126) (lf 1098983323848310826) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326259) (lf 91263491948580) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 93462515236900) (lf 155655)) (node (lf 1564815) (lf 102264782405656) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 136355548954736) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196222757368004648) (lf 105015306321970) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624254603) (lf 3162467) (lf 891806189405831210) (lf 13624254603)) (node (lf 12349415590) (lf 1134992876326518812) (lf 12349415590) (lf 12349415590)) (node (lf 1071978770998050958) (lf 122605479125012) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867093) (lf 909835989198389318) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 12215148598) (lf 9003002007648207601732) (lf 12013707411)) (node (lf 8929061901273753084066) (lf 136350985551916) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2040033) (lf 76972189777932) (lf 2040033) (lf 2040033)) (node (lf 16846315707) (lf 4026826760) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458905) (lf 9297969740255699828752) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 1008905279020630068) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 778319) (lf 105015708942372) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 7748542315054057996300) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1098979471933243428) (lf 7158066364012550996100)) (node (lf 303139) (lf 9298086838244058185752) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 1008923970718318668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 882810542673657912) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049483) (lf 3342709) (lf 9002902918560800620594) (lf 95118293049483)) (node (lf 8633913990596238000266) (lf 7896017203845363302440) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618231379) (lf 105012755791880) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 990902975072010314) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980732527781374738436) (lf 15033172035) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325524332597) (lf 8855401020266358947884) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 990868890211549196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050869) (lf 1098979471933243400) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698373275) (lf 1080943082922934288) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 1008906378532192310) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 122609640030244) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 1098959680723779604) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3178833) (lf 115454224498724) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 8264898035527627112476) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129207314800843) (lf 8043744299713359953998) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 111063492804668) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3383707) (lf 909828285167910968) (lf 5301985295)) (node (lf 3154468879) (lf 927833887450169384) (lf 3154468879) (lf 3154468879)) (node (lf 8929206034056095482002) (lf 108858027065352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 115461539561554) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733705035423876) (lf 123156241842260) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101167217918100) (lf 14362001454) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133398294605) (lf 1004400583371014164) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105535) (lf 7305577262904345001996) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 8265123208911926280208) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 8855419042361449857082) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 105014501015590) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 828743700665794580) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666230281) (lf 3490135) (lf 8117396146029278461990) (lf 22541666230281)) (node (lf 2751782921) (lf 10469670940) (lf 2751782921) (lf 2751782921)) (node (lf 51132727140365) (lf 1117012562409111636) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986896947) (lf 909834889686761540) (lf 7986896947) (lf 7986896947))) (node (node (lf 5436088337) (lf 94568939110444) (lf 115454224498748) (lf 5436088337)) (node (lf 1369155862324903952) (lf 819749693805674540) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 47834326425623) (lf 860268902083624972) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130745) (lf 801717702841434120) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429905047) (lf 92368640737296) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 12080283700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105181121531399715726983244) (lf 945837291984273428) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658034785) (lf 765688906493804556) (lf 8658034785) (lf 8658034785))) (node (node (lf 778273) (lf 94568200896536) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 15033172052) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 105014769451050) (lf 7449944167) (lf 7449944167)) (node (lf 3440943) (lf 909808493958610964) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 945849385739436068) (lf 1106053)) (node (lf 2214830097) (lf 10201235480) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 963883575726948428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960523) (lf 1004411580500721714) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624369291) (lf 3178857) (lf 93465468174378) (lf 13624369291)) (node (lf 1507497) (lf 8265123215508996046876) (lf 1507497) (lf 1507497)) (node (lf 44535523155985) (lf 105014769737770) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329169461) (lf 122608834707526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161436819) (lf 1335372) (lf 9003002008747719229510) (lf 14161436819)) (node (lf 1482805) (lf 963864884029259820) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1004410478438940684) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 6979616776) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 9664299024) (lf 3959660571) (lf 3959660571)) (node (lf 101717107875993) (lf 8855446060660679245876) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827023) (lf 107764957872164) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 76972793921548) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 5369200676) (lf 2483101701)) (node (lf 1368227) (lf 1134990677303263256) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 1008926169741606988) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980517093) (lf 122607895183416) (lf 16980517093) (lf 16980517093))) (node (node (lf 95118293049477) (lf 3424633) (lf 9002956961756329164850) (lf 95118293049477)) (node (lf 4094009387) (lf 100066832859176) (lf 4094009387) (lf 4094009387)) (node (lf 102158438020456222141603906) (lf 122605478772744) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980596) (lf 1098989372571549770) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 86321931657363) (lf 16107044931) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538661720085) (lf 9298276000423524368428) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 122604942589964) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 945863679390810120) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537319477269) (lf 8043708236831480463376) (lf 33537319477269) (lf 33537319477269)) (node (lf 67623924883483) (lf 12482871354) (lf 67623924883483) (lf 67623924883483)) (node (lf 843843) (lf 12818645028) (lf 843843) (lf 843843)) (node (lf 3490073) (lf 7748380189865518874644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 990907372917112868) (lf 4764803079)) (node (lf 127005875314855) (lf 774704903452196892) (lf 127005875314855) (lf 127005875314855)) (node (lf 981897982089117834) (lf 9298122896727891165262) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 115461539381308) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3539327) (lf 101162049732664) (lf 13892706443)) (node (lf 3154485289) (lf 1134999473396219944) (lf 3154485289) (lf 3154485289)) (node (lf 64327135158341) (lf 122609103093768) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 1098993765584724050) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 6346364587667236257808) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 16643981358) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 122605479100436) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 9002677717688710758412) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 9150666003643397701648) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 14630469708) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 1004411579695415334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 891794094777925652) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740061028098951421958) (lf 3440987) (lf 7748515307749944885286) (lf 9740061028098951421958)) (node (lf 57727112241161) (lf 136349911810076) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806791) (lf 8265123247394833252438) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 122608700489796) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731948684) (lf 11543085091) (lf 990907372917112892) (lf 9731948684)) (node (lf 92487031301390908245950482) (lf 8855247897879028072492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134471) (lf 76972189581324) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 1098955282677071880) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143619751945) (lf 9297915697060171284496) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 131953475846196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 105013293416468) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050849) (lf 7453313345080875483148) (lf 17249050849) (lf 17249050849))) (node (node (lf 86441664369572614215221262) (lf 8855211858086892765208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 119861129461846) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 909832139498405930) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 8117513229723985657876) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 828760191729549348) (lf 1597573)) (node (lf 6509830161) (lf 136349643374616) (lf 6509830161) (lf 6509830161)) (node (lf 14430101703) (lf 1117005965339246668) (lf 14430101703) (lf 14430101703)) (node (lf 1958123) (lf 990896933328093234) (lf 1958123) (lf 1958123))) (node (node (lf 42333143965709) (lf 3441003) (lf 990885382684540970) (lf 42333143965709)) (node (lf 90068884532267570048622626) (lf 8855211866882985787432) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62128917192781) (lf 107764958093380) (lf 62128917192781) (lf 62128917192781)) (node (lf 112434676543674628493180980) (lf 1004423676470984774) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801122323) (lf 1335380) (lf 990907372917112912) (lf 46732801122323)) (node (lf 33538661834789) (lf 1135001672419475500) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626206978123) (lf 909832137485139980) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329235005) (lf 990883183660941320) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 119856431841296) (lf 10537361555) (lf 10537361555)) (node (lf 136901614280857) (lf 113261912113206) (lf 136901614280857) (lf 136901614280857)) (node (lf 12987084341976450695248) (lf 122608834625572) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3457291) (lf 765693303332306964) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 134148203708452) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 9150566928849641881624) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 58829040082955) (lf 1117015860944044108) (lf 58829040082955) (lf 58829040082955)) (node (lf 138554573144292) (lf 105015709335608) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 774704907278172292) (lf 3187075) (lf 101160438956088) (lf 774704907278172292)) (node (lf 33538124898317) (lf 113260972589096) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020456222074355730) (lf 105014500835336) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 122609640030288) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339658901) (lf 16643981379) (lf 99516339658901) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 12214255662) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9224371956933029675162) (lf 105013292859412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 6979977224) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 981863889644453904) (lf 51131384569877) (lf 51131384569877)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 134148203995172) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 9002776801278559600660) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 134148204068900) (lf 11208351879)) (node (lf 1035920284480454790) (lf 85767544487964) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 9298167932724164952142) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913796814) (lf 120952655151164) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9346855575561) (lf 1008895936393117712) (lf 909834881834975292) (lf 9346855575561)) (node (lf 7583686697) (lf 1008898681950863400) (lf 7583686697) (lf 7583686697)) (node (lf 51132995510293) (lf 120952655151112) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122665) (lf 1098999268176199772) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893331) (lf 684626313834856464) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 123151745450030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 891794096455729172) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958111) (lf 882782497342259212) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 7600761203478323494936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 16912449612) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 945860936248999974) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 990873288056471572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033271307) (lf 3318163) (lf 9002956955159259398182) (lf 5033271307)) (node (lf 31338833158153) (lf 963856087936237596) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 8855446079352376918102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 990899676537126980) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 927836092177694764) (lf 8117477227315245695044) (lf 1204243)) (node (lf 133602945179827) (lf 102266124582956) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430036119) (lf 860280996711710732) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 882786895388639240) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345598996) (lf 7600833256674315042832) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136309) (lf 98961684267060) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266232520860) (lf 1098959680724262932) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1157563659344281824) (lf 891789696731414540) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1564833) (lf 98966247473176) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 138552827412566) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 990896932791222314) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 9003001981259928535060) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 1098976173398310948) (lf 1335435)) (node (lf 10805780625) (lf 1008889885857775640) (lf 10805780625) (lf 10805780625)) (node (lf 14430036103) (lf 123151745450060) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 1098983324385181746) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017446539126980612) (lf 3178869) (lf 97861904072754) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 6862999535715749363752) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396716473473078771788) (lf 122609640030271) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104664576181) (lf 1099000917913403462) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46730922074117) (lf 14631067738) (lf 134148204068944) (lf 46730922074117)) (node (lf 64324987412517) (lf 1008900880974118956) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694811) (lf 945860934504169484) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227422780) (lf 101159096745992) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627475) (lf 138548129792016) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424628740248) (lf 123157516910646) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12987084341976450596896) (lf 12818448420) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326221) (lf 882786895388770324) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 990899676335603748) (lf 10000375941)) (node (lf 1368103) (lf 92369446043676) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 963883575726997582) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554170441900) (lf 107764957872188) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 3154239499) (lf 3416479) (lf 882806687403638840) (lf 3154239499)) (node (lf 33538124849165) (lf 123156577386536) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970954113218) (lf 122607894986760) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 134155384815696) (lf 16712130791) (lf 16712130791))) (node (node (lf 702645114753925252) (lf 16912449603) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101716973740181) (lf 102260219002926) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555817045) (lf 1004393986301149204) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 120953259130888) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 1134986279256752144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126004372998078618) (lf 8265069188806141919290) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 860285396503117862) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 828743699323617300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 8117369124431514189862) (lf 13356032135)) (node (lf 2751782949) (lf 100066027552796) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 1080981565829988436) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181843694) (lf 134148203995196) (lf 17181843694) (lf 17181843694))) (node (node (lf 1140957193) (lf 10940022812) (lf 108857020432444) (lf 1140957193)) (node (lf 7583670289) (lf 9150566937645734903848) (lf 7583670289) (lf 7583670289)) (node (lf 12544308438262509879316) (lf 14966128648) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259417144) (lf 134148204068959) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159251) (lf 702640712344371216) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 102266661453876) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556749) (lf 1004413777510744084) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067577) (lf 990868890009763852) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489035404) (lf 9297861658262689251352) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516155) (lf 131955220676686) (lf 516155) (lf 516155)) (node (lf 2007269) (lf 1098983323579875366) (lf 2007269) (lf 2007269)) (node (lf 3162411) (lf 882786897804951572) (lf 3162411) (lf 3162411)))) (node (node (node (lf 80396297311661228071944203) (lf 3473761) (lf 828755793951522858) (lf 80396297311661228071944203)) (node (lf 7046897705) (lf 7896134290838605381660) (lf 7046897705) (lf 7046897705)) (node (lf 131405532717199) (lf 9150593986731289870426) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 122608700686404) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570256915) (lf 1335342) (lf 8117513256112264724548) (lf 5570256915)) (node (lf 102816619585683) (lf 117659287601196) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101255833) (lf 1004400582834143244) (lf 15101255833) (lf 15101255833)) (node (lf 16980599019) (lf 91262015537160) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893333) (lf 6862999522521609830416) (lf 10268893333) (lf 10268893333)) (node (lf 31339638497305) (lf 1135006070465986612) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826911) (lf 105014769303588) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 8264952076524132401176) (lf 1564827) (lf 1564827)) (node (lf 11953868503918561476612) (lf 138553095848026) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66527500754985) (lf 1098971775352168490) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391797) (lf 91264834125860) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p31600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x163c24244838b1e120a244c58f09110da61f3836886db0f9c1b6436f87ce0dba25fc3f7097d0f0e1f283c2877b0f941de43bb87ca0eea12cc22f04b10956117825484b708bc12d42a784620a9a182c23306090c261198308898f0fdc26344c187ee1302129c22f04a513e62c684f886cf0f9c1b3436b87ce0daa186c23306190c1e1198306861708cc18542a984620aa2213c3f3084d11461fa845088a70fd422944c587ee131229dc58b0a7514de2c585368a6b162c29a45398b1614e22d2c5890b4947961f991e4a3830fdc8e05175846645d28acc3e722b120f6021883ca3d347a407951fb82ee47e643e87ad91621eb23e0c7c103dd467e095919f080547de40488679106219a403c8b1100d47d602b820aa3e7087c07951f18d2a47be201882511493ec607d91ca9f5b3eb47d851ed83aa06742b951eb8f4a22928f4c05704ad479e2f084068c5318a431785cea3cb017c2fd8426a31708cc38186fd0619100e1f48402a0df125c8c54faf8e0215bc39744c387ee130a7d6cfad1f5e136c8374fad89a6133c7d650ff89a643fa880c4db09a644028f1c7670aae475c1088885037e1ef640d87bca3c3064c37d84a70a49477e10f8188a07f1c0c1de4fa59f4a40f47cf84cd207d167e2c0859ea3bb193c32685cea3b70f9c0ad8366a3b321f4457c8b1115d475e2c082110aae166a8ead1d513c60df455751d5870a0dec50151d395722aec2538abca2432fa45f984a717f5441e7fb910709a244828e5c3e9007604a48cf8402898719fc26151b9a396285a83bd1b914dd41c60cc80a703a93ec67d8907709a241c28e8cd791da2134474244c3821e130a291c191094e148a8e7c3f50c4e173a8dcd1b9160d0efe1f283bea39b07c40fd81888fc720643f151cb95860de45d151c983f208140c451c7a37a08640fd81d8a38b042426251c38b1a162428651c18b16163425f51bf8bf217d43ad42ef845a0bba8dec219031146ee4ce8c0705b22d3a8dcc3cb177546de1fb8109098546d638183be9f4b46d47d184c91f4946d626b84d1209d45e63b69178a3670fdc26147938bd6013c303806d0ccf224c2f7c8770f250d562f7866706aa16d4125878b11190f061f283c0a3630f9438183c0a35f066c0ed51ad8ebe1a2438e51ab843602b407851a98baa181a1ffc3e907fd469e2ea8402a1ef119c232845b21ed3ba607180e51dd144f689e91a716ba0df45b851a7a27a27da8d2c3e50ce219d41de51a3845601f414d482590ee20923d2c8770f4946861f48469036a455c8b9919f904e1e9e40c87a69e773cec7a084cf1e6146762df85c10e1d45062fd9140890f16240668486a33702b4053912b00ae009a3f9c3f30b1e1634213429980fa0a6207ac8b70fe503be07a81f501dd466616b897ca32f03340765195821e131a1abc3e106ad464e3c7881ea32300c4200518f804e0564181836aa31b16343208027032e082a8c5c49d092226823f2c8c70fc946260fb820701d9461e2c0859d037a461643d9183917e1eda05cc6ff0dfa173a05ac0b5002202e212bc22f04ad46060438450a28308bc8a0517f8322149a8bec08708a522064418880a2f71bec0c983b2a2f319343ad51778b160f94386875aa2eb19fc087830883bf19bc2e786bf0d5907760ee81f103bd45ce19084db01f604aa8b8c5d7047545be2f88055082945b6131916b847245a603591678f9a1e3e45c878ea2cb013c0b5806ca2c705dc8b0c861118e1ea28afc27b0471457613a82ad0471456e1138331056608f28acc6cd02ce0daa41ac835116e20728abc5d90076136c202515589a603f40955153842207bc2cd87bf118e21e28a8c12b229f1f443d1c8990f4545363d788831165452e1f0814f0d720d6436f8805118e22aa0a3c7010a6d05060a38013028144de1fa86270122114242ac70b0779040e082810304151f5e42a87d6a257071c0e680a70416040c11780b1004e071c0e6912a912308cc1a191368fbb163c243478b8f161f72418c877106120a645b88348ef71dec4144855916e223a41ec3f110791f7e45b87de8f071e0c42a477f8efe22423fcc7830ff120ae3bf882a8fb322e43ec483d8bc6101a3c3c78710791fde45b87d68fc31fdc45487e0a29317b43035147821205128a2c87f0f4322743d0464182c20594013463d8c8216e431e415982c6057c013415782b2055c01351438e02067429b514180be0962358c33f020e0c22355c6b10b761aaa89fd13f17460dcc561513f86ee0e04557513da27a0e0c1bb8a02a27b2e8c1ba8a16a27744ec89e83c5160214fc581513d976e14fc5da513b95fa44e61e28bb2a26f041c33a8308a26b07cc0fd81daa1371d1c3a281c9039e082a18ac315226a426c18d90d0a26b0c9c18890ac862b427c85b831521d944ce0fa81fd03b544c61ae839e8473089c11c5099845e1704180825aa02f405c8989098a25f44bc89983110646406a899d09f062640ba898d131206e0c4c8505017a02e0c9c1888323203d44c618a832b203124c649888d505b2240284cd0172131427608380270b960c2a80bd09d06360cc480b509da04e0c5c84e5099a042426418f90baa25f426c8118317216d44b602b912b80b6082a894c7450e7e069c29b51278082101a7a1c03f02893b8e8938ee3005600bc7a14ee3a24e3bc401a8ee2a24f00b401980391dc9) (ReplayFast.packedGroup 6 0x273e1528089010a03c24e6cc3b091631624d4d1af139a273c24b89a8a553066c8da51afa35e126424e8c3aa35f320c24d8c36a2e319d435651298ae208748d747b982aa1aec0f7880906ad05ce39f912881b716040a891710b3d03660c783df041e036c0dd80d901be1ec43d6817281b71ee43da87ad0f2e036c0b952a78bbe1aa2952c04d04950ed60f483b4a547046410681bea5431bd438f529f82f61ebc4045211a4220712942d285037d4a7623a8843908621fa94dc555042a4a5a94cc10706094a5e8ff9295a2fe1c72949c80b0e792d5605e80bb16a94a461fb83f50a694a3e0cd81d8a51b1aec1ab519ba33606ea945c73f0e8614e4944c1fd0fb94a1e3de81c0a50b1eec409520d831e1bdc90681c0a50706140a047b78aba1eda940c3df101e1e5c1d9814905d20daa93fc1fd0a7145d63bf85b4a253069c8ba9128a4fb027c3cf8826a4f7181c3bf881ea4f308fc1465133a26603b291dc21d247549de04882a48e1701048f3429f8e160a7c1e05275882e120a939d17f23fd49c60fe80f2a4df18cc05a526d88361212935c29321194946108811b24a2475a934c19d0ada076a933c1a7077d49962dc85c50d59498e20d8488a4c3046c0de525fa45a100a903c76f240d49763ba865ea4b71024215525990c221e42cf518d8152463291ec18f247906660cb8199004d48f61e7923ca4af21b44205255833646c2929c59f24a347e40be524f8d561a02926c6c50eb5492e217864b8c9611d2924c6790eb5491e30392458efe1f32921c20f2482461e1e79186a48315743b1859ca47f063c91ec6f7076945d68ba83bea4771dd42d252398c3a0a8a91bc135025e009a91ac88710ca13b2919c59f23f205ea918c23f051148be11d922d8faa209a915c21f2432080c0c452298df610bc2935227815603ba912c15906d9488e0638476a4431c3429d521f8c62173a90ec0ab014a009a90dc57d0a71461e37b855d0ec6461a90cc21f01d5485e0ad836aa42b00fc0585213819603ca908c7b90f5a05da907d1830f81483638f87bd8f7a230a905c0cd01e548260ad836ca40f08742b885a4a40b067429c520383fa03b28f0c1a70e1a14e28eac417090946e60c781c0a34f021c05b51a1838246142ce519ba3061eaa8ccc17f041546460c886f5094e14928c7c783104540ee22f903aa30f1c7c8bfc89710f545e6067820aa2e71f2443c51718f2e21e28b6c1ef111145763288488a2b7194432f51538ec6452e2ae91fea13b203c1d948cf821e19fc18548cd801e006c0a248cb807e466a464c3e7231d231e2c0915286ab08a41aa48c58422461a45fc02f22d9148e2c185228b371d9c2cd48bd86fa452a45cc233213922de2c191e0916300c48d346ff8dfe45e2454d1d523710b86170919891470fa48c8489d8076468214cc6130531226e2c1917e9107176c8ad4877844e45c2438c03b22e5206e2eb915c846b089c11a429784560a5a14dc22b053511161f684448b3b16042ce440f87d6103a20ac3eb08290d661f08358849708a412542478452091a124c229049111061f6844086b70f841ad43b187be0ec2166c3e3059908ee113823a846f089c11b429584560a5211ec22704790bc611682f088030fa420043fd87d20ff2202c3e9080912ce1f784b288230fac208441387d6104a257c3ef095d12de1f784b689630fbc25845278b06149a23ac58708e91ece40d87b2902b206c40a480b9036202a3f4c81b0fd107be44181ee90bf220c42f47bb91061eea422c8831089206644188708f5f220c3d7400d903200323f8c8190fe11f5640c87d48f3f20643cf479590321e523fec8190ff91e1643b8784909b21dc426479d90ee1e7242bc87710ad01fe44e807e9133227444d4843913a210a42ec8b110b92006458880090cb22c44324897917e22f2436c8bf10d9216e45f885a902322fc40847ff917e1ffa3e4c8c70f911e5e463879690d7231c4354861918e218241fc8c7107d203e463880e900b231c402488d9132228a43ac89910e9205e44c8816901b2264406478991521e22425c8a9109520e645488388fdf22a43f7479991521e62424c8b910911fb645c87ec8f8f22dc3e34779916e1de2428c8b710a11cf6467873c9117232439e4889919a1cf2443c8cb0e791f26462873c8c2b225c30a45b5911216d23e3c8870b691f1644685b48f87222c2da41ef8f8e07ba3dfc7c503dd1ece3e481ee8f631f0c0f747978f7e07ba0cac7b103291e263d9819480ff1e5c03f400d8f1200323c2c78500191e063c0800c8efb1df400647798ef200323dbc2110b02167443d88bf0f6e063c0df88bd0dee1c7443c88c7101e0c841d952018086101a1d9c3df07650ed61ef83b48a53160c29445258b061492274c58509d113ae2c284ea89db161427644798b0e11e223bc58708ed10fe1f6843e88870fb4221443d87da10f225ac3ef096947fe2c0859a8b2f16042cb45998b0216628f3c3f123cd40fe1f2903e828f162c0a3512787e2449a8e7c231239d46d61f291b4a38b0fdc8e251a38c26468a8cac67f232945f61fa917ca2af0fa48ab517b87be45ea8c0c3f5230145be1f5916e90ab0f9442a51438ade450a150c23105410a9611882a4854708c415151fd87ea449a299c58b0a65101e1f8840688ab0fd422a444f87ea113a226c3f508991ac611986b0890b)) (q (ReplayFast.packedGroup 6 0x4c2034d5b8a2229e2688c075018637441f28759040e0f9c203800f0022004c01480430082094c12d8489231209742df85c108a20aa41868d1101be263a03ac075018520be3c1882e9a57175c92388769a2f459c0364ccba2ce08e23c2c587018e07ba03ac7851ba20f943ac820707ce101c0078011002600a4021804104a6096c12e85bf0b82179415480750912114203ac3e507ce0c34688807507da01dc6b08cd11d1a367c02783e507ce0c341138ccb0ef61de420a80fd01f6138c8d98e1499971e343e5806b01324b9c11c831d0bae386a3c2cdd107ca1d6410383e70912101c0078011002600a4021804104a6096c12e85bf0b820aa4228830d1a22116c03acd5b1d0e37bc6658d991c220fac11582b500ea013c18e80fb0f0a4b9a688cd2b19ce344467d8d17194e33b467b83eb045a0c7407d804f00fa21dc3c2c7850fa5375e24589b29ba30f9c6e5c5fb00be096a6e3c039065205c48a74dc38c3645f26dfc019016136ee02191e68f3b1f4c3ce80a09af7497c11e4cf38bd6103a646c52b22f92a9e03e86130885246639685058bbe1a9a075c66105e1030e6e38d7b1bba175c282830f123203ac01c823d0fa61e7408983e503ee07fc6468ddf018636fc5538cf303aa06cc53083a71b761874154801100e6024405085df1ba2101c9904cb787ca18748f3801105512a9e0618dbf12322a9c65b83a7058236ea65bc0eb0226141406183471af637742eb830f123200e411e87d1102e0f941ec8bb30236281c1c98cb71561030e6468ddf1bba35ec28283e506824c5c6e18dd704f2372c061931c9b9735ec6ee8c8d1bbe14141a08dc304f203ac08981f703fe33cc0ea81b3051628fa061cc8d1bbe35ec6ee85d70a0a0c3c48c80eb007208f43e987a52632030c6e5812a818732346ef8d7b1bba175c282830f123203ac01c823d0fa60f3c0618dcb89a2372c988c5e3224d32366bd8ddd0bae1414187891901d600e411e87d1111a1f4c3d287cb10a24c640898c8d07ca0f741f3868326220d341a5837105d24c5c6eb915509a612cc0d981ab035e1a5c67983cf15ee2e4c59c82c10f720b1c6dd530f901234f63d7817681d70a242828d3d01d60d146ef9311067e36fc6e389191af637742eb830f07ca4c3c98f8237152a2ac43e987d1074e1e744468dbb0d26187416083cf055233cc0088073012200d48f380a11ba24c8622f8dcaa63f377413a8d7a996f09ec65b530f87ce1b440c283a081d724646bd8ddd0a0a0f946e18279261e0d0c6e38dbf050e2a5455883a71b760b04075531d850e2ac2987cd7b1bba370c13c87470eaa377c37886d9050e2b0a48ccd7b261e0aac91c40c38f4a4c646bd8039044e14141878c8d07ca0f741f38129025608345f68bb3168a2e6448c86a3031e053c5f592bf101207bc06180bf0f094c6e33986a6a62319949888dbea63303f407d8dd71b7e4c5e1f283e7262b043c33f830ca627186c31b531187ca0f9c3308663061a043c6eb530f855a36ea075cdc3050a03aa002c003000a0a6c3f082f0a61b301c1be8ba0954f0f9457b82a1154d4c2e4ce82d1169d0a861f282a0a4730f9491c40eb99e6081c0fb8cb701d6037c13e8966a61319d41835307874e2d7a982c7990f9d4c0e1f381850dda0e7a7a1c1d31e854c0639686aaa3ef47dc96652ff8ce61cb4357450585121412150c0850541453e094914f10ed4bf6368839ea5f717ac0278414a5f300e497ac129229e08ea979c5eb23514bc627791b6940327fc4fe8543140114166bd92f107ce14145ae4aa7874e36ea282c3e725f20e6c0b583711af64bcc36892f5030a141469e8ddd196e00e42eb827b0f262a9c35d8155259a47dc27652f9a5ea370c97b850b25e54bde550837913ed4bce97a83e716e20e746e1837b15414bc69788dbf07ce4bca97ad2f11b7e0f9c6bd92f386260c7c6e18ddf0dda0e72978c3e507ce0c1c94c86751a7a377c19a8d7aa5df0f7c37b87c8a5db48b411c5249897613e233ec67d24914bae37b871ea5d33f1c868833520454b9e01c8234a5cb025c10781c0a5c71dd4970c2230b494b7e30e86368c97031c32552dd8d6e054427652958a861bd43b1821124820f5494a52db842e02f494e859ea5b301b48b3823a87ff0134018806d23260ffa96bc6b702a208540bb87a910c24b5692d84eca5a7069c3868536a52f1d8c94b40c98192032c01352d1831e1bdc1d952cf8a8210bc2459110a59b1aec0aa8358a59715740e052c982a21adc27552c78aca4832962c2e90d060d2a961c55d15b54b062ee8402a2ff45fc390520d879e4832812d2c1050209cc81252c19e4a09d478248858b3e4afc4058884821b0df408652bf86fa053c35c8358a57b059c27c49df8a86277a95ac6b70db52bd60a7815115e904360a792b482170434085820aa57715642ad854115214ae695c85590aba275295cca210ab6277a95bc5590ab6154c54352b58ece48ce10a9232978f1bdc37a8bc6a567003c00c80b6a5630f940cd820aa55b15b42d2526381a219449314c8383360f02622c73f0cbd26f66228493137931664ce8c5589262f824e6d207255a273462c8c55091a30da62cc9cd092e124460b49cda40e31644e68c82a51b055494652af810a46ba956cc59240e26a4955c21b241546be30e82a498b31db48ad920718772f54601848b17c1) (ReplayFast.packedGroup 6 0x20940958405035e06ac5b08b99168a0d4c176824504861f1c3bc860d086e02fc669807f191e1efa5b0c3e517652cd603a83e526ba2cd46a0450f87ca143c6708d45062e2d841d388a699c30cbc5b3450f8a1e351426d8e1f09a2385433984d71c2e1cb4658c5df0d5d143e28788a709a2136c26b935d1bfa37d46fb85df25fd1fee37686aa8a1f0c5c98342e38186360c6c78ced05c6143c3fd8d371b160c6403a83e526ba35fc4f8c3a713e11fee0618d8f19da0b8c2878d8b1b0e360c658831b0ff532c61f28d8b0186360c6c78ced05c6143c9ae8d7f074e01d44f8c2c516611fee9818db48a1f360c3fd8d370a1e361c1a28db513e2362c03cc3a700ea0f9403c49f1807e133c26a8da31b5204240c292f68ff70c3c6c58d871b0607dc0ff8113069627c40d481d90dda1cb401d80fb26ba177c6bf86a7074e198433982f11b461fec2688dee93e3362c670850f00ea0f941d389f114a70b1452949f1874e361c03a83e5023635844f883931532099c6584d61858a01d2670cd8b00ea0f949ae8d7f166b0e9c03cc2c5167d01468f78696801b08a403c805100190b8e1718cec8fdf03d4177430787ce2d72171cd8326ba35fc03a835107ca0f9c6c583a71725030e98b80c31b1e33b46d1830705c636d41a18d3709a24d7459a474f879e2eca171c0c319da0b8c287d35d1afd0b8e06193171b46198c1718ced060e0c3c6c784cf0fde4cd469b83e507ce0c3407b8ce10d2e1a543af803b00ea1d3c0ff8d611b86143c29b84b50a7a21643d3812b0252083490682c5167135866d184cf0cc6338434b803b0e9e07fc29d8d611046100a6b0c71100761e8c3c1812b096a06a42a8857b1b51338601d84cf23dd2cd66b08d7e8fdf4c5c2e28cd31afe368c2678d60860f4c5c1f283e7060a4a64183801d0cea0f942e282a91afe36d46d18d8f1a6e134403a8d8b06660b1459a42e582e2472a171c0c31b1e17546d740c3a6720b9417180c3262e01d46b78ec70fde097c19a84d126891fbe98b8ec709a200f403a8edd0fde38dc70d8ce09c6300640594e27802600740584e1b87ca0f9c1878329060e19d471d4e03879e2ac2698c04d04c64b6265ec4cf0805229e9ae8d408fdf0f941f3867506820c1a172c0c31cf50b8e03a83e507ce224499a92990b8a16ec187833f114e342c7138e3f007e334c1308de9056608dc3e587cf0fbe1fbc6698de900ea0b9406a82c505c50b966698de900ea08a43a382c505320b9473386591b86021c31b8faf0161229e1f383e525320c3c03a803d197a229c3ea8d0184be08ea65ec03d07ce0f9494c833f061e224498b8075197a347c6988d01099e33826b0c075058a2d12670c26126110b9616282e499a70f9470d4cbd807e00f41f383e525320cfc187810711224c5c65e823b19a61f444068ce11ac238c426784d51c063b02718cd61007a32f411d87d1101a00fc76684c91dae380e0e9813f02d60e1a6b0c03d197a4c22670c3e707ca4a6419f830f266a19841748e031ac21a5265ec07504c2098c65e4cd38da200f41f383e525320cfc1878891262e01d411f823b0fa617bc41284031ac2334c026806d02d60a144544cd399a6133c6704d6187ce0f9494c833f262e0ba470184cf1c61030e98b807507ca0f9c13285ed018600f46b08891266a4a64330830f067e21dc3e587d30fa21f343fb85ef111a1dfc740804d00d64d6c1244e8199a6338499184cf0d29359636c86949ac3030c01e807504ca4c5c1f283e71d02359475784cf1aea19d4183830f10ee1f343bf80750bda35843024eaf807a0f941f38eaf061e0c14183801d0b8a0aa46a08403104e3ad63ea881a9d5f00f403a826524be21da740c0c31d0200f403a826510ee4c5c8a787cd0efe01d42f686050cb63ad2740c0c3007a01d42f6931707ca0f9c1878335060a0c1c07b801d0cc2171433a82a91a6237f476684d110360fa403a82290f9621443e384b50c26143c6e18eae81870ba41f283e701860c3c94c8e81066a3542061cd0b00ea0994061823705560a8499440c38f9a1dfc03a85ed04ca030c302535d87ca187470d535b85b218129acc51108854d5e2f59352a6ab01ac3338604a6a7196c302535185a22d329a7c5eb0c094d3616c89f29c070f9c71d88911c054d2e1f293429c23384411d5349807a497c11c53478062100c8c9806aa68b00f49845343858618741545341850600c4413881f0f2a1dfc036837d23514cfe583933d86fa2bca99dc5bf0c7d4ce699c85d70baa363a99cce7b0bba36ba99bc5bf0c6d4ca66f482b31c7d39b62ef86a70b8a18da061c65b1cd901d606180752651358632d8d60a66b0f941f39333820e0c32998c151256a4cbe8a68176a65b0b645a2532b8cb21812994cdd108554c9e30d9180a5ef074c09f4a9da5ee2a727d8c4db1f614c96027806ca647338436c8cbca6431bb4980530787ca4c1a98fc5c10d5d4c762e286a8a5fb05ac97e5319801e006c0a15309a4be08ea923c04f02e201b28a7c4d124bd3a3618383050b823a1e00d825a9d030f941f38e812612382a70dc085055138463e98825080134461f28cdb8c4e02441544cd190ce222203ac5e100e9329e017831f10ed01d6688807519b633443ac8747080e01048c48ca70cbe196c07189a69bdf1e940954ddf8c2611026eec00f080d367e16c8b409b33))) (q (q (ReplayFast.packedGroup 6 0x276e2c4858b0ae52766070895e92ab0384236895493af37a476547998b16276c2c487990e2215ca4eac58b0b1e113c22680110b72101a062c0c1018a1de23ccc5890b16163c3cc8a35144a28742458eba8f33352c75689d50f32163c6f489d7094e3b2a4eac58b0b1e352c75689d51472289c2178a2093ab35cc6a58ead13b6162c2c7872d1dc227543858e7f09b628ac4ebca1b085e288a4eace5d1ae607e4100858b0b1e34bc0ea81b313aa276421789d693b716242c58ed513b627f476a89ed13d627fc2c4858b13b6277c517874d03f2080472e81db03b20d1450082c107920f0450349ed93fe3b542c4858b13b6277c51781f9040239740ec83d3068a27e24f5c5890b1627ac2a189ec93fb28e44fe8a3a940316242c58a009bcf16342c58d829b47010c0a14d4588d210124edcd4503f2080472e89f913b6368c0ed803f1b660c5c70e81070285368e4ed8d450281276e72e8ed50b1207e4100858b1ae607640db89db1b4627626a2c74d0e8a35143974dafa3d61a5a6d1c54113a935fe1b5836d05ee348e12785ce945f28bc4ffc9ff1a463b824ffced50b1227fc76a85890b1628d451c85591439277e4ef8d7f146a157451c4d7f8a8a154451d4d458b1216346bf4a2f9a8a27e476a85890b1a28bc6bfc6a30a1928be2c58a110b1227fe4ff8a3b0a9228b24ffc54313fb14fc51749f99daa16242c589ff13fa15044fc4d61864639726a2ce391cba0c8c6d94d238e9a1d14341872e8f331e643ab87450cbd312e41e8e7e8f331e646918eba8f3316242c6858f0f3231246a28c268f33312c2c6858f1d76124424b8c0e8f231e643c84c4b8b1a162c2c78c4b185231c46a2c42f1a53352c7564d238b1216342c5858f18de31c42488c46999700ac06f82bb199601c267fcd2f0baa34246bf8da31ac233ac01d8daf0806207c3bf8d450da200ec6d78403104e1e543d391c302d633fc69a83332396001c0368caa99ff177c35586ad0e5a19cc33a8d291a4633fc0db80fd063204aa6b0cda31a5e37d46f38de91a4635fc2ea8df71ac21e5441388950806351426486d1260234a26fbc58903f208042c5814103b61cb42b94df59bd2348c6978d7f0baa16242c68d351bce133c2018827103e1e543bf8d611a8a37be368850c9bd316342c58d869b47368c6f3c03d19e1379637891c29b4734bc6bf8da29b6b03ec8e5816b2385368e1878d2f0baa368c8e186d11a8a225467887d50475368e6d18cf09b5f136c2688d351a4636a633991c09b470c3c11d87d30bde35826c7c1d50ae9361e08484c09b070fdc8ca4d7f84ea33c26b7c81f0efe209c3ca85eb009e181416f806a9aa3354468a4d618b1a163c0b58cab264a01b468a804d1aa3479467a4d4b8b16163c30d844c9a8b17542c6858f25e634548f2914919e935063b18720950f2a1c2a18a809a6f1c340d383c09a4b0f3c503466b8cd61bdc1784d1f8ab21b6c8ec91fe9a1708bc1434d058b021554343859b1a03476436d49df93b2277c4ed4cfb871e0db267bc1f1240533b6155863e80ab01541244ce780ee11849ac4b35857e2cd2670c4b3000e1052669c35d077d2d86252853d16c11e762ed8331057e1e7411e4b618a6614442308c1c96b3144460e4b3f8d92173a59ac32f0366454411e4b318c36114254cc62708a5295e922823894a7061c0c0820a93e315cc0ce857c914f15cc2be87bf833a14ea3c2c3310d2d143e2f5804f082510de1ae825887bb17b495243db8bd6181a183c35d06110bb636692bc85c700f411e42a1853a068c1dd40eb82020c5c17880eb04790a661a19170852f00fc0a28295803a02da114c52b238906be00e80b281d703d43e54079820219b425a407385c6030c0398e3f00f2341205fc2c5053101fe3c2888880f3352c01e85dd1c0e0c7403f87cb0fa620949ae8de70fbe01d411482ad058a0a64723861b0806134426b8e4f191a3952039c2e3018601e46858cfb19ce00f42ee831701f603ac11e87cb0fa61f443ea80f50f4a205c0398347069602fc17886610dda177c48c86a71a4a1c440db83da817f03ec0d7812b09a2135c68f80bf1a4906be1d38cf701f60fa41f381b7079e34943968ba516a20bb403a822907ca06ba039c0fb07d20c1c5758073074e0a5467b407387d201d411483e51662090c3bc807326950a5603a822907ca0bb459981af848a090c3e287790c1a01cc15440eb85560acc91c8cf680f30b8c061807901d6030c705831700ea0f949ae89f11bd103ae6a88e0b068e0d2c0d7831726ba177c6f482b3074e03ec03a83e504be0b149738a990f960e5407a80eb0d4d06be6a8807507ca07dc0ff935d0e5a37a473a81d9074e06dc5294079807a1774287830f068e0d2c03f87d30f4a01e46a281af052a134426b8e15017e385a14acd4500ea0f9437685df052a1cb435386731c2a03f4162812b167e0f3c5ac42959a8a01d40fb81ff1c2e07640db82c514ad06be9ae8de480f300f42ee830f00fe1f2c07a87df00f206bc14a82ab05660a846a04295914e0e9c6b08297052a16cc00482f086a7186c31f41af807a1774187807f0f9603d43ef807501f606bc15983a705e216cc1628296835f4d7426b84d11bea37dc05fc5df0ce61cb437686a680ff340403a4079861e177401e8075166a01e468080fb061e0fa403a822907ba0f9c3e587d30f4a) (ReplayFast.packedGroup 6 0x9ec29288590faa0aec11c45258c1e15fc308888910ce144425784b502a64b5228dc1b101ba149404e45199d0a37a473984cb0cc600342e98c950afe364c113851b0b561464450877f04ea181a28dc4cb0a22198c2e983ed19ce20ec3c3888d0f061f0c34884af096a179c2f485eb0e261c540a992348a331a4438b8e42895b146428b916c895716342c78de323ca3a7a206c0a1081a00d46d6440d9db637a47628663001a174c7548077095636ec73c84cf08be16342c5858f183630746068405095a10e4206881c8957089c6d643438b1a163c2f685eb1bb6479474b40a1801a258441e89ad01420d0c73c440d90520fb420684408687117c01b800d0baa36a4762807707da16342c5858f0686306c60e8c0d1286101425584ad08722074206c7790f8e011c20687a28687117c01b800d0baa36a4762887313421a0c04989d70a360d0c6d6451b8b1216340fc82010a36129c6138c2d0ec61c64460888123ae076c53b434390e6024c2c6858b184a30cc25481f90402162c0ed8e5914f20f3c1ea80eb16f20d0c70c49d79b523b142c4858b0b1e18cc4ed84a7185e30444eb8c3093b716242c6858f184e303c61489d789223ae24d0c58d0b162c442538b0e90e736b415f8e58814326b403b8da90e9a11844eb85d5006e276c4d08401104e1e7c43980a11b4e0afc72948738b12162c2a588729343118404989a093b713245b049d788c236a4049874d0b1207e4100858b1ce614445b08c2f0aae076c53c49ad9b52024c7528ea91cd611a426489a18b1207e4100858b183a307c2a281db14e925866d48093041207e4100858b1ada357c0eb8d690a2226846578d6301da03844b049a19abe35b46d48d690a2211843a68b610b12162c439c557185d21c628880788f4717943f98e968f3719d4083834306150b8e2ee82e28f23162c2c78c108cd722bc443446f842a1ecc23745938b12162c39685788a4b1e44035412da62216240fc82010b1620f46c7400d8a4a39fc006812d107a35ca096c00d025a05ac2c4858d0a1a337c37681711c7114960068da91d961494264866a8a4b1e6c29285928f3717746d94593801a04b40b585890b1a100c41387d50a1a1bb471c8cdf1b661e8c6b0823a88df11bc2c9873c8cd71e6476a400d8b1216342c58ee1001a19ac73f8d4b0bb23ab422e845f1daa34bc4eb85750ae606a40e987111ae600ec4f588711d960fdc8ca91c11c3a19843cd48718cc636bc8aa466b9d7600343858d2f08b634a2006c00d1cfe1c2c0068e7f0cd62754756466b8cd6003473f8ebb08da10a474d486f8982470400d85c10fe519ae66f8d2f041207e42c78ebb01da03844d045678b1a162c2c789ad094e26ba006cee113ae0034292c03d1b6506b60b58a24801b04b40b58a251dc2003433181ad0bb21014411888d0d22149438889db1da914962888d28801b06b477085d9080a208c446881d01ea209c0968ca30b1a15fc2c58ecb07ee465470e800d1bd235ca006c6650f4e17641f4832110e203ec34b8695041a064433582f105de154429283cf029e21bc4398807102a1ecc95f800d247d06b677085d9080a208c44688270f4e207407a83e9025a328c2c6858b0ace3b2c1fb91951c3a08b43328a1b1daa37a46b9832110e203ec34a820d035a0bbc513855d0d2d289e2c4858d0afe162c2c78c6f18a2055496480c5144321943d84a1b9dc2208c44688270f4e176450d87110b1a162c1fb91951c3a16246f485771ae606a44384a1b9dc216342c583f7232a3874332812d02d616246f786908acf3b842ec84051046223440e8851025a05ac33184af096a03f42b38a2114361a44512c6d123852886096816b0e8a1d4c1b88de4943704b42c4858b18ca054410a876313ff47ec8ff45679dc217642028663104622342b38a1b0d2d159e2ec8405103a214433184b501fa04b4257882313fe159c50dc7171cb9159e43a888d0bb20fe42b392d70d21275e26d84cf13ae35ca3d1c2771b6508f62db933a825b08f4697858d0b1604b476583f7232a37a426091c11b5238746b9801301ee19842dd8ee106421e6c76a84d9080e39fc2ec91ca8f370c842c4858b0e161e8c2b985751cfe1c440d485d90d2e47ac438412d847a34bc2c4858b14363b84331879b1daa1c2c2b985751cfe1c440d481d31cba17642678d73066600ec6d7812c8f37286c7708d4b1d5a1444265879a94371e6476a8d4b1d5a14443cd84cd0992312c6b9479b841216240fc858b0b1e31946208ebb092603cc4db423d9a963ab42c5823d0f323b54230879b1cfe36a47658511099230723cdc7990bbe352c3cd8eac9403038423689ae836b024c0fc82010b16044c0da81d70a221334540479b9daa1184049858d03f208042c58407107a004c6b981d7098206d46ad8eca8f331cb44ed423d8f323b843cd8ed513f208f44ff8a1a847b37a47658dbb1cfe133c6a58ead1b66176c01a823d08be101211ec0350bb6209c3ea82bb047927fe1938e5c93f3024c4f6c58903f208042c58d8e8f4716342c584db09a639fc76591e7002613023cdcee11a963ab403b8461140227e44ff8d73036a02843cd87a313d9286e0c28e38940300cc6b989ff9a963b846f48ecb09963ab44fec74d16c127e615d8db293db00cc0da84d9025a27ae1998e5c93bf16342c5858f089e113400e85c5098d)) (q (ReplayFast.packedGroup 6 0x246758dc31abe0fb40068d3b0bae089c07f8d6307fe35542f084050b6a1dfc220c5d704ea4d4a206c5d701fe18741608275265618ea202c58b001233ac6e18d5f0eae1d1430686131a860b0432f863a87ff162c6e18d5f0bae00f422b8401104e1f5413a823b0662353a0ebc58d0b16198c3328d691b06351a078c1d30b12162c2ba405399fe36ec687400b809a22fa004cd4b0012002c0eb8dbb006a00342eb8de904921f4c41283ff00a603c473940539bd21e640298ea5197a3aca1ffc00d04921f4444687d3104a36ec01a85d71bd216242c587990aea15cc0d487110c660ffc0298ea51d66392c33184cf0f090ffe12487cb057600d42eb82270b16163c7358e730f463a1472183ed00ee198c3e3879d086610c458c4337820e04f2124c0350bae0aec13a823883af002c1248037081903c6049820903f239bc078865b01c616342c581d684930ffc0058dbb066e364c124846508be3a82124c00d0ba637a46d38d9d099e01dc20282491b41104e5dc82d9167110366dd8d92866f002400583ff066e1e6475943ff857a363219bc3ff08be0cda1ffcdbb0f323a1219bc077001a17543cc8ebf08020926071927c845b024c104858d03f2162c75080f101c6075a0f2c5ed009a09bc12441d79376272425389c48373175c8af41538c261f1a050c5ed0bd601e66be91e51b2d014e22f8400801727e4004c00d014200246b68d5f001635e46b68d55012607e410081d700a635e46b68d5509aa11842c58c1c80a703fc26a85d3006e3514411888d103a1dec1f68c870b1a15fc2c585110a2e35a41fb91951a8e08b433280790da61b5c3e3860f08722224433815309d213ac029841282a716242c6858f1892151453f40ff8b1a163c2f685eb1a7e47946ac40798cca1a4438b8d4e801700340058d690a22358c049820903f2162c2c784291ab232bc0768a0080170fc403b83ed0b1a162c8ca8d472382130411685c101ee006c3f98caf1ab2358c015846d009e1df4415850e8013028404982090b1207e42c5858f081a00246f4800b085203b403c8eb71d26335423680e1135626c429f89ae80f302842068009001601e42658ebf012608240fc84291d3e03b467280d788da03842b340798142103400489fd00170034759800b01ae01e436c8e2d01bb06148e140d79d6637a475284cb1936024c10487450b1216340fc857f0ea6162c2c786f1030a3a842148e8b199e03b407089ab12ae26e44db89b508e2054437c851509ca11ba03cceb31bd23a942658093041216240fc858f18da3a8407689bc801737a47528eb30cc600342e984cb07de0274750846712861f0c41885ef1d42326c04982090b1216340fc857f0b1610a466780ed1d1600ac07089b5009e143c27384e508e201a44dc89b70a2a144c2374009881a02840068de900160fa42ea803708d2002403c8ea51d6613243318405103a02743e382271b3902762c6858f0bda17ac6e991e51d1501e62348037001a17541f48de90b1a15fc2c7807701fe327c768809d09aa22c403c881d104e207c3bd87f710521e543cf877f0886110406e85170502035c74991e51bb217b402683dd04920ffc30386050d72191c0a786d70959035e2f5804f08e6035c20a40ff88d200dc2648ce7106a101204ecde919a9002620680a1001600346f480091d4a3b4403b8cd51bd2037c04e40d78c0e01b436986d719a24b2204ec46909aa00dc2ea8405104e1e7c04e81b91ca501e62ea804901ae4d1c13d8da6801316cc2d5840d0142002c2348037001a17542c6857f0b1e1324202881d10a2054c64d8eb3199e079403c84af096a002400380ff0f220cdc6e981b1a3ca10aa06ec469006e06c406e809c866f20743fb8469006e09bc1ee82490a364d0406387b883cb326c23480370baa1324202881f0efe20743fb877b0b5616342bf858f0df214540f2850f1d1647946e9804d04de0f7412483ff0c0e4d1c30286b90c8e053c36b80d701ba45b20f2cc9b08d213242bf86030c92145437c8469006e1754264840510462234413879f103a21443bd85b30a861a4436986d70f92222443c884503ca11e42ca84e70a3107960f280c1066e167a2cac84503de165423a46038b12307a28cc5b30b56338219bc469006e1514249809c82a71034050800b08d200dc00685d50992101440e88510b6616ac03b8511095e12d400381531b72339440f877f104e1f543ca8469006e175413d851910ee181428d806d0eca0e0c99841538b660284206800b099211a401b800d0baa101440e88510a2212d42578007103e1dfc411888d0b56054c19b86910e2e330428cc5d504f6181a19bc5d5080a209c3ca86d9066e05ac0c28cbf04f601b219bc6d90b12162c61792d71439054e050840d001613242d98469006e00342ea8405103a214428884af096a054c4148077087e21c440f877f10462234413879f0b561d142c487530b1614648f886910c06181c38b87150c221e1c37883711456319419b82151a7a200a3c3c5890b1631fc51b855d09220dfc9198067013918462858c668a4b06146c44519801a1b5c36985b319121492005cde9001a39ac7428e730ba6198c26585190f46002c3088d92801714441f68ce710761e1c3c187c3001612d23d1c58d0b1e17b42f587139b9a47947324611992a003436986d7006a132c33185d3198a) (ReplayFast.packedGroup 6 0x231a04ec5eb0bda10a404e81530a2b03042f580a106463912172c0c10656028204ec09d0852030418785eb0bda0b9425586ed0bc61ab433a8e0f06323912172c0c10bd60ccc72241298b121634376850c818317ac2f680c10f460fb409480090e1602fa094c5eb0bda145425585e501821e8c2148dcf05ca14642f485e70b4e16b42c6857f0b1600b405085170f961f4c3e880f510a21e944468567025213a474384c0825303f426984b3025212d434a869702a21b5c37a92348a2f09ec11d45158bd603043d185ed05ca1bb42148e8f238605ac1f685150a2709ec05040c18bd617b428b80c109b613442558da909d1030628b803b0bd617b417285190bd2169c2d685af0b6217942c6857f0b1e146c25586ed0806207441388510f4e16548f287f3008e0fb46da8dc11bce0d0427480fd096a12cc8e5812b0ef206440a884ed02de144c0608a208b2b145c01d85a705ca17ac2f6851b09561bb420188270faa36d4707834116e217fc11d80a08acf0d3c1ae8e0f01f60bba28dc51700760fbc05045198b1a163c64c91e519150fbe2d385ad07dd145e2f585ed05ca169c2d681d7014237a4206803d09d212ac26783efa3e2100c2ff922e870f074c2ba43439c1e47946e042e58bda17ac0a985a7070e379c1f6828306860fbc0b884e905ca1e8c2148e8f0a2b10a42f685eb07da00b42d380a1262208ec68a87d301c217bc03842e581fa134417244e98b1a163c6ec91e51d250fbe14c83438bda17ac0a983ed05060e1c6f385a70bca12ac28a800903ae02fc0508343005e05ac11d87d30fa217bc446870b07de13a43d184cf1d2514563a287530de216242c6811323921432289c58f170113a62d385ad1ac90e1e27480ff070e00e40504387814217b42f5815304f2169c11d87d1101a13a48e480ff07da05c48e186d1070d13a6102875306d617b42f581530b4e17940508279068605ac1f6802f04761f4c2f783ef1b9e01b4023828f04b10fbe3f9804700d90fb62c6858f1992479465c4343822602841a182a78e8a16242c6875305371bc4286422b8b1a163c8f28dc882a716342c78e2b23ca3712029c58b1b86027402982990e9a080414d800d0956174c2c6858f02a647946cb8e8b1c1e37b411383ed0cca184c2da877f08823a3a0a9c00d0956174c6be8dd31b8236f411383ed0cca184c3e287d5197209ec653409d80a60a640eb8009001a162c2f285b10b5e17b42f580a1095602fc6e1809d02a6373c6e087f3008e00641258cb9005e329c3e5822b1b7a01f43bc81011bd23762115c74d04021874160822a82a700343a6858d0402163c8f2815305371874160808504570efc15341538bd6383c18f858b1b8602742d685ab1bda01f472283a705660a6c00287df0f96220a05fc58d0b1e3542029c009001a16342c780530bda17ac6a8800d00a617b414c85eb0956179405f81d7007e11e42eb833f020e1d3410083c125320d746e78dbd1b921fcc1598331008e092c65c8237005e1f4c2f7806d02d6050a029c00d017e075c19f8107053200240298d35007e08ac6f1814304ca162c6e18eb31bce3b441f785d7044e05ac672802f009a01b43c6878f0fee1f341ee8239069e0aac35892af0cc2054c700422b867e1d34100835d08f20f0494c40538456075c19f835d253200243a68201078211e4029422b83ae061411544e78fee1e32125c26504f632e2115c00d017e175c0eb833f020e0a643a687450402139c01f813d03a61cbc11582ab0582029c13a83c111724a641858047069e17142dd86370cb2181444788950fee1f541258237095b0cc46e4422b83ae041c2738299045612b2273c1d7001233fc6d18d0e895b041c3a68745040200fc09e81d307821cbc18582478b8a16ec31f422b83ae00249578052817f075c6f38299001200346788db91b4e174c331824701424abc05f40a18b1a163c05040bf8b16370c6ce8d810c2608ac2e98de71b4e198c1f787c50fc636042c58dc31b3a0cfc3a682011b1a0f0494c835d1afa08ac15780be848f162c6e18d9d1bce369c1f7833f0e9a080416083c11b024a641158613069e0d746be85ed04d20b143e2878b048d0a660eb8009001a162c6f482991b4e33c46e1883d0f3236746c98dad0baa117426483fd103a21444388d8503ae1e6c0048cf10e9a08041e084798c3a0b04239c0850549103637680dc853310141a181d70012103401f830f05321bb42858143020e11c623883130646382214cc1d70bbe08142c687530b1e0a6406e836b08564794145913f08e3389418b8e0488871e54419434383ae003422183430da2175c41e87a304ea181c44a87d5046e0ae4721434388861b44004800d0b1633fc6e18275068511be22e8b58868700f42eb823b0fa61f34412877f0802181c04e879908ba0d0a221c00d0bae075c6f480090b160ffc237803d19fe08ec6e187d3104a100420187990886132475484571d7111be23783ff03ae003441e85d71bd208143a987a31ce6373406e836d1c522244706866d02020d4417787f50ff21f643e8824b000208ea237c58f0b1a47940eb883d0855110e762845d1d49103667f8d0e880b20f40eb43ff84ea00320ebc009001a33ac69d81d70bae1c2c6aa803d07fe207c3bf88270faa177c206881b1a850ffe2c58dc31abe100422e87991ad9075e6bc81d70b16)))) (q (q (q (ReplayFast.packedGroup 6 0x209c3ca881d10a21dec09380fd0d0615fc6448cb5009e143c9928415268e19140b6816f09ca4ad405e88ab116a1ecc3e4851f0cd212d2113c66b256906de43088aa835b0ca411d40f781ee049e14c803b0baa0274201881f0efe36a40248da708823ada07bc299013a03dc09387991b59049e2c58dc308de367207bc12704ea00ec02585d5013a100c40f877f104621d441387d50f4e01242c586070da2370c2ef81ad01ae19d435487110e5a03dc11c832f1ade330207bcd9d1b5a03dc288845d0ad106b607e812b047606a42c980f6824f0a6418785d5013a00ec07e8403104e1e9c3ea812b0352164c093823b01ed04a613a823a824f09d407bcdad036e363206bc0d71b0a0cbc70440d7863a0c646c640c584ea3622060c0c50012075c67a8de91bb2030414c8de3099e1c2c6e640c1818a075c0048cf51afa035c6f48dd90bae049c6f180f70cc605ac3858dcd018228948f84127818a075c6be80d70bae10346e28279024e37340609308824f0314004870b19e903de06281d71afa035c2eb822700960fac02487450ea6378c07b86f11b8a09e436c828b15b103de6f48dd91bc6198c3a6858d0402162c2c78371030a28a48e18a2b144627ec368833f071a1a546e48dc1077e281444f8a09259a1f1c37d83a7100e10e4324861481af035c2568de281af08143a9840d1b8a0db4189851a818b012c04e80f71b9a17540608403104e1e540628d7d1972092c99240c5818a378c04e804b01ee373406085d50806207c3bf816b23861b4437692f31b8a09e46be40c5813a03dc6e680c10baa100c411888d01ae37640628663024e472c0d68694824f0ccc6e440f781ae376404e81130096162c2c78dd513aa374c2368c410a22376c38589ec81af0274089804b040a16343a9858b0b1e0fdc252919506de37546d491c10982014c2e2801d06e211546e9846d187e2ea435d815523ee13aa062c58d0b1603f407d8dd91b063702060c03d1af9027604e80d701ee03041978e431b52134472940c181ee36a406b809d0096030473984cd018903066d480390bae16242c684d119aa030413d85170dda1f4c28685ef22c9045e2468ad081ef035c01c809d009601242c6858b0b1e049c742833509a639cc26091c101ee007433085c508aa39ac08b8cc4824f035c01c809d0226012c024858d0b16163c26d91d107ee465426091c11c4603dc00e86610b8a0c7422a8eb319ca045e2eb822707d6013c28b87cb0ef61de43e3843b0a1d035e04e80d71b26136c6dc40d781ae36a46d340c19c66044c66a91c90181035e04e84d1099a134c74280c58f3239e2060d1c3050605c43688792813b1784025858d0b16027489380c11b321302060c0c119aa134c0968ce48183044c77189d507f208240fc80c119e236746d380ed01ae3682060c04f0a7a0fac02482270bae09ec06093250f261e343ca878f0ef622543e6850f082a181428b86b70eca0cd41978329022e1b6c3bc88b310be137425487c70876392a060c27b0bae01240b5812104761f343bf8a250c0d027606080c5013a13346d38cd51d6e09ec017804f024e01b40b58171025238ca093c78d0ef6143c23689d51d49027606280490b12162c6d68ec519b23ae42eb827b005e013c04e878d0f2a1dec44a850f082a18142538491091a30ba04eccd9009e0274093806c818b031476d84d31d89031626c84cd1da103061f8858d0b16163c8ca8da90982470400e85c508aa031426c8db919ca388c7598ebf0bae09ec017831d08da030411d40c59b5a3b6c66c8eb91d52386413d846d194e030628780bf90621f4a04ece3519b200b492340538e8a16242c6875323920a6a025c04b00a501e62c6858b10dd014e2c6858f00f1012e1f687450ea6175c13d804b09d2027425580c1001208ac05f805302a61bc414786d915b10306331802f018a0cd4269823b25ea1f440b5888d144a1a5204ec3ed04f602740eb822b081a0a3c55c409d809613a404e84d1099a12cc21482e4813b0fb413d80c51b8e054c09383ed04f6031401785d725ea0cbc04e404b809636a4255404b8b1a162c1fb919500960fb40178049063e13048e0801b0b821fcc06044b38b1a163c3894343820e0512115c009017e075c2c4858d0b16163c6f484e9045647941a18e6509920e1c74b4343801202fc0eb8de909d2163c2c6822b23ca20f425584cf0e163992115c1d71bd213a46e783430956133c115434383ae37a42748009017e16242c593111b9a13241c38dda85cb39940968e96818b03f407d80c509d219fc025422b88523732093c16b025103fe1ae839c818b16342c580f701fa131c27440c19d1e02862eb82750882491411d40498bda17ac1f680c10bd617b402484ab01420cc404ec22b1c89012e2c6858f068501262f585ed018a103407f86ed013a1e8c01885190bd2169c2d685890b1a15fc6d4850d09d205ac26880fd0806207441388510f4e1e5425984b5024e0644289807100da083c0258049144213b2062c5eb0bda0304102858d0ea6163c0a982e5095603140eb80a1062614548f2836d0a3722446e040c58bd617b40a98113239205c42f585ed05ca12ac141809d0f4600c428c85a70b5e16c42c4858b0b1e36a48e184e90da2134407e8403145a288c515881d104e207c06287a70f2a1dfc093806d0c1606442a2804b0ed2) (ReplayFast.packedGroup 6 0x3cc20d84170436096c1c8838905a630045b78c0717e61f1c53642d385a61e145a58871166527761b880cd01e6086c4ee89ef16522944215841b082e096c593839107122cb43e38aee93bb08fc1b88b030ed210ac20d841704b60e441c48b0713ba293457587c715fd282606687590e961d0c1c7821f2432096c31e800f0032016c05b82ef03961cba502ca1505a627ca500c6b906fa1b7a32ec7690cba167a4fecb230ab22c324eec9dd06e2279c5838af30726140c5758aff15fa4b34346880513f322ac95a49eb819a47ca4eec38f13cd276e20b865693b3069c0cf84c493af00bc0dc804f22d1272e0bd914d0db527160b3836c937b00f411d47b791121eda4dbc539132d1fb601e89b68f6f1edc58245f1a28a03a202ac5f100a908e63f687cd047126de976851e93674c1411c49af83224a1c950478b85ba1e2a0e1c1c303c207123b0c6890ec205f63dd88c10e4105e60be81e302f126b609291e2935707a40df49a1831e1bdc41a49618aba164c8c281c4928726241bb898085bf0b7c4ce488991120b7c169897c919728541c18c0691432b4c4508ae09193016c12c48bf916a3c941348f12916b0a0413390689107021c05942dd85ba220a458cbd31802122c5ef48a189162b32441c8831581227e02f825691333bfc1348f0e8faf010405b47898bda07943eb86048f0326cc4e5848b134d04763468d010b3d03e635c861480c71a243af80bd0b0e084c36d88b311561ebc42281ef25de1f240bb817b08ea03e403d86f50232047403187890f0121d610a887491134d444cd48758d72053c3b3887491070b3c5a648758b3e21f4439c7ad100e22bc1ab817706421b6a438ca550f8e2d1a437cfdf07da3fe242fc12113252146090868d067920f63af86890db520ee3af88358d72053c8b648319eba037c78547db8fb620c48b7481b8a12141c1cf480d8e861d4435286f0882b1dec20a47f1844616e42db87f090070ddc57947f9a3f6167a3fac6b90db51fce08383088fe303cc06686568fc71fc444a860a8ccf199c03547d9a3fe1bec8b947c782324b5a3e1caed16461a2459047b9841a48423dbcae905b225ca3d3caeb0d1e2bf23d1c121149d1e7e35c86de8f3b0cfc0ea479180621e423c9c1a70a751e46035919311451e3e0cd83be8f171e2c582465d90fe226432e478b952a0b5c57447878f0a301a16ec2d305ba2a6a3c2c2d3169d1df6575874d95ee0f24584471786ba3a1c184429783a60a5a38ac68f0d1a2cba273c031009a0794273806a8e27086c0ea46f9958a0f5c51f46d78f9222ac36d46d3877a0efc04682a48d2b006c1864691845e232a075c66d01d519ae10a92528cd31d2c62240db842a036a324c5cb11910fbe01e83ee8c8f09cc66546158ebe3412308c49325b5183e10892ca8c071d8c94d45ff87921eda28bc5d70a2d06b601c81ac8bd3031c92545e7832648a22dac54b2321148e2a585228b3716042cd451f8bba147a21dc163087506e601781b887bb09bc1ee45b382b633ea2d8c6c5249116be1e792d08b5708749564595843a49a22c9c21124810fa61f488b08ad303348ae45678b16450a28fc03d0801146e485893d079e237a28cc2b9055a422a28ac8e3059e23c2289c015002e4772287d02504e209fc78744e5958e124c56544dd8a56114a0a2c1030289131e10d9132896b19d41a086ac86af1ae41ab44b38ada48ea256c59d108611da254c19d0a6d11be3a8874b0d02477222ac059041510ee126836c887309f481244058436032c10543ed89aa136c7fa43eb87d60c7419a90ac87d73fb418f8fba86270cfc0ec42ef8b1e033410542e5845e0fcc2fd80b8853716042c28c78853327740908a8485170a2c14c8b670232283a14cc125023627da145c9d314b20484533424b894e152c7f7422d8cbe0a24327825a84570ab49578fb48403194c2e741b58cea1a9a0d9c219245602a40518157031105be10881be825b1d9c95a41278cca0bba07fc767042a496496440f7866a0c846c240d7858202ca062c3410611027633a86a8806700cc92d804a80671014062802d013a178c0198da901ae3adc6d080fd0bae1c2c68e8b351c99035e04e804b041207e489380ed01ae11b44ea87570e8a162468d8ea501c226e4248865f0459035e02485890b1e143c62189ab0ef6038424e888f19e2175c30240c5880a36a466a85e3080e0104655812d13aa33640da8cce81832a1c5414033818200cc0eb840d018900ce019809d01ae09d49888d9281af035c2eb827b007236a466a80fd0515035e0fc8201022607541048d8d19e206cc65a80ed13b23682060c279050632d2019c5d501ee049c06080d704f236346788009006606cc04e80fd064a467a06bc0c1024e03dc14c85d5013a00ec07e8403104e1e9c3ea81ad1b1a33c4192822a8183049c125840d03ae03f404e86ed02de097407b80c101ae0d0407f40d78076175420188270f4e09d406b428b99822cd465540d799e2363406b822a8497362413a816f81ee17540b7803d0496340c004809d0806209c3ea8248849705bc01e80f70baa10340eb809d0806209c3ea824b049232aa125c16f007a1754025840d03ae027420188270faa012440f877f0c0a08e402782df268d05be07b816f19e108ae0d9812a82df012c02485d5001200cc04e8403103e1dfc30386050eca)) (q (ReplayFast.packedGroup 6 0x27be29d81fb09f105f6343868913f5047e0be82d313de047c3288c6715d91ace3de81be82fb27bc283811f0d660b4c4f785e10ca2289416782d30bbe19442dd85b9101a1d7c55b8ab509f62ae4343817d147e12cc22684bf157a474c21791148d6727bc28382d30d6627bc2f0811f0ca228946254c45988a2d3a625c5e10bbe4b8c29e82230b6e47a44068b4509f62a6c5a3838504ce312a64cc68f16e125de3af89770dc1289e344868715491f0640887c093df047c169865113de2bb450985e1175232245134ba9941a122c5054a2785a6047c4f78aed0bc2284c35986510e86190c147842b192a10241c489f3141a282c50b89f724462ea444b884093df047c169865113de17846448a26992b03bc1168c791917003c00c821b016d32262808aef83620a22513c5e10ca2190c6208763042a289c1678ab7156a031c245855924b612b24f7c11f0d6616e42db8aef0bbe17845e88c030ebe3104077828f051210ac5f3847300be096c343855f071205f45b68a6b07a604844f781d321e531065a582cf157d2bbe08f82d30ca216dc3218215188217846448c8b0ab21d8c14782890856017c12d840923fe0e2443d889715de2d94063848b09592bbe3b183d317522bbc5f54c8b8bc216dc5ea828f051210ac1b8805f04b60e245e58b6307a6180a644c5e10e862d042ac82150ec60a3c144842b00be47fc116887b0712225c5998ba9169d310610a876305a619443218a27059e2adc0638ab50ab2122c62084ac944f19445a08a9b1686122c5134c87a4e64baa63cc0f3019608b2477c68911dd2bbe2af868f0e410d561aa82cc95db278c16789f2901b2b0c1678b4e8fc70e0c550411f8fc6047c406425f84ea097c78c47e3823e0b4c32885e10fc610ac14491e50a022c1a3d3c9e707062baa134cd010b2d08e61348c78823f1acc06a82d30ca21d0c2f0811f08562894147828900be08b41c4823888171a243438aec84730b4c3288b030f4e2bec57c848b0471047e16986b30bbe16dc2f08b1115de13ec3af80d50ca22a544f38afb15fe2bf4133838502a21adc34386db047222cc43387af09da4b240bc840b09a2048408f9109014241023f1caef0d66035416986510cb217442db85e116222a545818afb15f2122c63c82690fc60b9a577c2d30ca2177c54a8b0315f62be42458aef0d0e2bf263cd04b04be41d2477c75f0ab2085458642398bbe19642e88aef11de4134173803d047109a613a82691ffd099e140826704e6400a359cb270d660b4c3288c678bc228920bec09b07ae046c0be4c4b8d0e1d7c95a88b3115a219c3d78897259205e439084d105724102512ca2505112a1e3448a86988b1a1c5a248ef8bbe178487e480d8a0e2c1a359c6b313320b4c35988ef0ca223cc4c082d30ca226444be80c70c86254c10a8b27101a26745c08879107e11dc620c4090c2b17842154603842a185434387370c0523be35982d30ca225cc4cc88ef11e72644245898e91df26644a9898f042a18bc4cf83d30ec615642ce887b112e350434789928d670b4c5938651188a1acc16889f316962d0c5998493101a2d3c3b3828f05120e2411f8885166d1ace62282d3164e310462582d316062be457480bb0d660dc414746b38ca22bec5bc8217170221e441f864308ea10c423b88f311de21f4457876704ba19642e88afd0d0e185437086b30d6a45d49a74c4b960e2bac406c395101931161698651188a0b444f98b4b16862d04625862f16a1312e249821307a61d8c2ac859d10f6225c390868f1689311616986510e962c0c4f38af916f22cb4620c62f16112cb610b830f0ec62cb42ac859d10fa21e442e883f15d22bec52685e90c962c04216819d0a76129457e87a71863048426f4c298ade4812608c7670d12156436d8a1d8e6e1c624bbca1d0e4125d64bb8975091625e2607d32f0db505f62b2817d03852f7e08c896097531d9c1e986890ab21c82566c3830ece2b325c0c7670b3d2de6249849916152d863bc878d26490ec616283b096b31bdc94b4b0f962613ec5874b35a3f616620b7c0df02dd2cbe2ab821307061d9c51d80df24a128ee08c83830ece28ec3fc4b2d8426046404b8960964f0b6c5908b2392e60b3c4be4b2192ce0b6e59082db05aa2ba2590ca9505a22a6a58cc2f322b105d60b3836e82df04641ea85930aba21f443d87ad230605d40f4816e92c30f544b044e58b2212642724b11913e10aa586d2731a812bbe88f82752099292e3b3868914951fd645787f495c346145144ad382aa13aa525c55d0b260f548bf47a395a61e8c5254ad38232046c5764ad1a5260d5a566c3d1042a167c43d918302321fe433581e901be06ea1f5c3eb209a3e84190901a8887013c97d844300d52a1e38d87370db51f6e7c786d91f2101563ed8054853305ac08c8298950b0e241a64a7f8922085432e4a5187120a1a527c4fb15fd28ee0f488c49473156c5144a3785e628bc8da4a27944e0a0413a8f0a945f07ec1b74a2b829e0d5a514c211079646e2513d04b04e63cda512c42b09f64792511d30f259928863b38884941304645044a1d912e22b2442c2151109286e3b4859e941308348cd817693df3edc1568fa693bb10bc84448718ad614e23e3c5750e5d1e162b8872e85a71e2c3db85b90b6e195c3f880cd0bc2177c147828906e228244ee8a050856) (ReplayFast.packedGroup 6 0x1a1c3af8ceb02ce2bfc35b85b491d729346de874b023e3584326864f00aa23ac3a888e7041a047c5848afd0ebe046c343933111ea2bfc47c91dc9b7b29343a5811f00423584326864f00aa36f41118dc111d723ac08d8afc91d72c2457e875f041a23aa6e0cdbd041a193c08f875111ce0e2463391e90ebe2bf434388f523ba0bdc1b7811b2662059c57f4dbd841a2c9c1c48b090ebe2bf408d88eb8d0e36d457941a38c9a1d2c17d81a280ab1e9c0a087a30d56102c7ec8fcb0efa0e7c29088eb1a7e01523dec1bf0f7a46b26dac14f0d72303a010c9e700422c1a421c47319ed00860108b028a5310bc0c986fb22f614a425282e908dd1f1e43685e6844f45849644021844e1f1c0108d610c9e1944326811f0e86210a68ac15f0981210e57488f111ea2bec57c85cf09161a7c7d7884295cf1d2c3a1872e8043008411387c70f4e03546b1811f160a23c447a8aeb0ca2477457d8afd0ece0854346812126622bfc47e8b010a7e47fc43e88790f5a2174457886b02ee05e427086db0dba07a40a685d50e6e0a04293842f0f2123f625c85668f8f089c47e87c7267e2b9a680c2fb24cd2b9e3b38db514991f1e6b1811f0ea2239c3b3874b0ea22c1447a8a4d23ba1a7c17b8681094a2bf43e391d706e221f48ac886525922bfa3e3ca4d0e961d0c57e89e902a22bfc25c87c691fb358c3d388fd160a2bac579865110ea27464748afa91fb358c3b387a7023e1d2c58288f111ea2bac526864d23ba046447d89ab0ab62be247dc3c70a422bda47cc16719d523a62458af891cf239c6c083890a291e7e3a690ba8da70dac1b4816304ad148618086d28a3b066c6de43ad8e6e21ec44b8718834736f41de81a30549089e6b18b05032b047c326863e825b080c079410d87c61bdc35b822680ab23ec47e85ce804325cc58389e700aa2c0c5938d63160a194457d8493004223e4579402193ce2c0c10a8d63160a194457d8493170221e43b386430c2210b405e8581023e1d2c3a88d8100421e9c57488f507c64774675814903f6059c3cb8aff01fe129428e8d008043279c5818d63160a194457d8493023e00843a88d81042a2e0443e88af0e9623d457591dd19d60bdc0b38aff01fe04b403dc4a51a2901564b98b030ece08541b88581164e09746b1811f0c862c143288afb017a124c3088b8110fa21e43d68807115e20fc23b89d100aa0f8c47888f515e647740a786b9021a23b41ab879f1b6a05dc3cb87c925f603ec03d83ad0a4220ac0ca4055842a2e0443e876711d2239c57391dd110a23b402a4db595fa36d457949d186e22c9c1c48aeb00432c0c6e08a4d1ac62c143288afb0926047c0108d63160a19443b382150e96190c5c0887d10f22174457883f1b8a1d3457480bb15fa2bec090868d13a2184423b8aff085a10241768c29094a44ec26f4dc5842a2e0443c883f10fa22bc400876715d22bf457d80bb02421a344e8885108ee19ac36e81b9017e4bea010c64d0e96066c64183bf04620a9418080209b83358c582865115fa2bec2498b2e81b30f1c06c48f98ece23e26dec64d0e960efc1e0823305f60a94010c02123b936d60a789e89b5f1d7c6d74db38d6e4bba6d7c2111af9171e2e3865693ff0854090855513fd32f68fc91fe8817102c65e8af09b4700fc09e4d998be610aa6c7c19b05e60efa6c0c22f04660da26bec3d51af926ae10691ff10fa21ec3d69183135605da6bec55d0d12326e64d91fe9ae7085408c81bf03d22cd242dd2c909be216c43145b58b0a1d2c32185630b6a2c046b98af705e6499a6b9d2ef0dee0f3c45d871c8b6b16142da86f51adf21b44454d6d8b5e0f3c0c79284943b1da43438555143a350219dc1210d1a19ac3fc86dd067635960a6802f22d206e26b1c6591ac3047c6afc6170c75080632a82009ab7063c3d94d51882e0bb26a2c59f11da21f26a1c2fb077d35063af86870db5005e00b8021016d34fe1ea8a4c9a7b049404b8f4e91db22bc3708683256923ae47688eb0b9d34be090868d181d34a601f813e9a2b1a0c3404d0f8062110a682c2f706d1340629d8b0099ff1d0c3a883950d3a1bc267dc8f111ea173a67ac23307ee19fc2e748f9a4f2221247bc8f711f2173a675c2f706d51b8635d81550e961d4443288070dc1339e17b921693d3085408d91fb23ad279618083be93a3054407f92b509a61fe2399c7a313ca27a409289d08dc313ac94684a505d21a0236ec6e10e661b72287c6b70dbd10e621c850e988b31145a84b23968a0b3c55c4b21801e096a16dc99905a22d2a169c393051d047e08f82d30ca22c8412e82db19962c8a670c0d30415337e108895c84d31d9c346855304d125d62c8897499a321f443d88af112e3042590c11f05a619445908ccb8b6e140c2f091f30856032c2134b2185a62c8408f828f071e1d0c2f08289045a017c21541e19176078484e4cc98d1a1a2456d4cbd8d1a1f0a65cc559194f1d9c3448ca6962f154c2aa8b16994f165c64dc87d10f622bc44b86db16f31cdc8d6497596f225d208fcc9b023e0b4c3178a189947129429d484396062bec57c8b01042a2e0442185e8993f46cc29d4c9b823e0b4c32886430bc218bc633842b081232245128b5117c6302c5f68bd7180a1d9c10a80c70916154c2564c6796122d441678ac4987b30f43468b7e9897179c4fdd2570bd1))) (q (q (ReplayFast.packedGroup 6 0x4cbc36f47e78dee1bd45db8d0117f11ec63438b668f471d7c106811b0f3f1a1c6da477d9156350238eca3d02362a92370c55b118916d64f481e90b691b5e17d878e80f708545c0887d115e1d2c3a880ff00f64ad21dac215170221e4407887d115e20041c1868d0242214436d87f9055a1cdc1da45b58236478a2cbc14f0d7221ca11cc6b904d107861ab8809100a22043d788ab0b3605dc26c86da80430784285802083c3165c01081e1047216d432880ef0e1632222dac02103c208e4328874b0e861d444f38afd0b6a1b5c67f86f115d61a6c5848afb12e6124c5968af88daf08e401083910dae053c57946d7847200841ca8aeb02420dc410a81e10ca225d459a855315f116d60f0864f0c9a047c67d42398042142c11c8597804214862838b02875f0bdc369423993ce07840108b270c9e193408f874b0e861d4410a82390de22bf467d86830cea1a6c34e8c670ec615548ff887b112e1c843be83bf1086469211ccb27047208540f080210b02193c328864d023e190c1b88afd19f60e6c34e850115fe2bd457483e30a42147454a8afb15e62bdc06386bb0dc209043d887e7259a0b340c9880910160ebc58088670e7a13ac3b184a50ace319a290c215152a2934579811b0482288a19cc76313fd08e60f080210c9e193408f87430ea208e437886d30cea33ea11cc11f03c21934327802119f60e341b886510e96140457f815106720784327821b23d2194457d8a9511d208e219ccafd042a1e8c0bb87ab23062bac5268afb11f6155c4748d7283c3358c582410d871e0a3a02ac72d0c7d008602a8509004101565838b0300aa00846b08afd023e04320d9c131031104363b385810c9e1944326874b0c861d4457488f111ea2bec1f185cf021a2bcc35c833906e20784526851d026e06cc57b89730c22102c21688790f924bbc37d8b0918522c020f0c75111e2193c32688f50b9e04345798ae90ca22bec06383e30ece155c0d18af7031e231c0aa81e086731d44478864f0c9a23d42e7810d15e61ae457483e30ca22bec3b385810e961d0c32183390a3a2bdc2908b090d3e3ebc3978b010a7a239c57c45218d0e16d219cc75111e2193c32688f50b9e04345798767149a475c43e88ed03c3140c57f410d8716339a02acb0315d604340108d6115fa193c328864d023e1d4402a83711006360490b8ae911ea2bec1748cf50b9e0c0457b81e10ace2c0457c853f0bce122c4fd41e195ee1a34584874d0aaa1bdc8d681e1252d015602a80211ac22bf4086811f0d1a194457d833915e61ae457c848b04d1102e10b84930b3d0ce6478864f0c9a23d42e786510ea2056c1c7836b19ea19d4180879f0ace113447590c880ab358457e810d0ca20ce402a8af313a21ae41348af886732bf402a87670c9e1944326811f0e962ba447888f515f6173c4e8833915f2154c13485970d6e21e457f883f11fa17a4580433980aa319c2aa8ca70a421d32086c0211ac22bf408f810d06722baa1d5cd370ae90ce6327864d0e961d4419c83711006485c6c0843b11ea29342d985cf11f642644d6818f15ed0ce619c8a4d0d1a1d9c1d591d68673193c326874b0ea2056c1c7836b1b020ba4526868d0ece04948eb887d11ea20042e788fb0671043657587670d1a015454a8a4d23ae04341d5c87d0fea2bca086c68d0ece193408f874b024a475c43e88f111ea200445791dd0dba23ec13a833c80ab0e0454a402193ce2c1c02a80211ac6047c3a586430ea204341b8838306fa2c145798ae911e223d457e8aeb0ca2363c1f191dd15f62be457b8ceb05ee161c063814902ce0da457f823f0d6e481c584875f0abe0eac4738213160225cc2b692e287570f8c3af86870abe1bdc977873d11761fa43d9871d07560b32086c02100aa3584086811f0c9a4b8c2b8863e821b008402a8d610ca2047c205851d240e2bf4593864316121a1c4b98afb0b0e04342dac75f15d22bdc57983e30dee1ae436b410d87121a1c08f864315f62be42c3848f21a21a9c33a91590ebe2ba457f810d15ed102e0108055240e2bac57e840b161225cc109875f02424cc452742278b82171432b40d98e6e225c8d64055823e1d2c3a88d610ca2015406c822706e24cf46c08ae911ea293457d91dd07c6031c10685870d3e0bdc67591590d0205240fd8aff094a46d49648af71ab621a2113c0551ac2089c2da8a4c91cf161c2f386fb1add16d63288afd023623e2113cd6100aa03642da8a4d00422bf43a888e725c615ac111811f041a046c327874b0ea223d411391dd07121a7c17b91e90d020dbc0b38d148b6b35843288afd149a046c2da88f9841a2ba457d8af307c6031c2c3814f02ee1ea4402879706ae062c0c782e9236a2bda2dacb2707121d444738afd023e083408d82278e961d4447a91dd0d3e33ac17b814902ce1a040bb8aff094a089a06cca4d0f4605043d3805500423584328864d01b20e7c2da92e30ad611347e288eb95f62be42178b008b6b03641cf87a302821e9c4b98fc701ca3bca06cc1410f4e01540108d61023e03643d192e30ad61934328844d0e9623c447a8afb15d62be458091dd085e23ec7e840d98f46358457589730e96193408f88f111ea47743288afb0b0e148457b80d902a2293a02acd610c9e193408f874b0ea201544758371267a2ba447888f5149a2bf458483e323ba) (ReplayFast.packedGroup 6 0x8cc2e78303243904b60f9812c80f71d9c03d48e594aa488c532486796ca488c599433d90ce27ac19e48b1859e195a44dc8b111362f742468bd09137124424b8bc890cf087c3a1828f071e31e22e3c5650aa230ba11ccbed174a08e45eb45c38b86171a2dac7590e961d5c3a185b48a3b1d643a587570e86147230fc61f08a11e4e6008bd3197230222dac28f05120e3c28e45238eb21d5c272c0830102082a116c4e512d6122c4b44017845a2c9c116878b0a46005a294c55b1591148e077821f13d6193c07980cb0e160ebe2158503084d08b6010822d075e222228ed1bf04b506ce0ab81b3004d0ed61088960875f005c4f5822d067b0b3c30b8656859f17d4144422d802e142400b8021045a4c2c08682d3059d0b6e203842a859f008416782db051e0dc4328897d16862ccc59b84930d722d041348b44859f194401082d1133226044c4837705331ae4479898f052709a44c9422d802e043400b821f0e8631e2115c1370726471a04cc1c7016d005e0108017140a005c0108aed11ce026204dc743083e0a3c1c4822c8133008400b8a170c9a194404c879314262ea404d821b139e146204dc0210ca22ea43b389f713a6282c1e882110136156c2ce887b23060a2c0e141a383e249c20cac1fb06d5005e6b08021002e20340d180170c9a1944010833d023e1d0c0ca851d12722f8449a8bbb10ce4774149863f139a1a7c7d78bd5089a23b45fe4195834606541d7833c8347005c3268021067a026408f822b14de24e449a8beb02364774077847303462eec83b87bd05263eca115c0170ca2008404c8b7102820a6440680ef04561c2c5128c3a802f02640ca80170a52086c326865100420cf416789cf076a226c55b8c41156a122c28c43b5802e065404c821b0c9a273c92a85290ca2008419e82cf075e2c8c55b8c4115422ad4558876709160f141da43af8132086c32689cf24aa14a43288021023e1d2c0778289051e1c2c8c0822f226210ac614850d07e613bc237872d0a320ebc2da848b17b22d945d885530a4516d65e58b63179e2ebc29f8523878a49aa1d7cbdd16da2f445db8bf9078a0a4c4ee4017832a193c3288021067a0b3c04c811f0ea2005c28a8b23147e2adc47291dd0a4631042da8371070622a41d78aa08a47046c10682cf25c615ac29e8ab5157a026c0c8842f037a1ed4435852309f62aea00bc01711cf026444dc743051e0e2464a47bd807e02dc3c2c01d027d146628c902f055e403200bc64d0ca2008404c828b0282005c97180ef051e11cc115837123021ef444d87851fa211647eb489b97a216d45e547bd94c629942458a6a802f047c04c81950f2614340778289051e449c11791310e5a10ac00b84ef08dd1e4e08f80990ca203bc8938a248f0b0abc15c8f96845708ac7d04731842a0e0c47346ff82321ef22cdc3f707ea24843c9890c8b2f1d7c2ac91fe867b0cf46b18b4c87f7046c2b1876313550cf65a7819501320cf406a8a5507f62d2c294c57125c50fee5a08b45042a19445a1848b170221e4435887d115e21743d68767023e190c2a9852916660e0c09085970fd21a340bc8b370dba0a041fd4529920223fc8ee865116861d0c28e869f16723ebc2f38b48867b08343288021023e23fc4808b431682477404d852916964b8c29e856b168a2d2408d8191085e06f43da886b0bce226c59c87310e6e068c599838307a21a3419e45298136240447f91dd0ca22d0c106848b0ab62e0451d887b1666460c0d18a291671026601080990377254c16889f281330264010819511110266010811f0e96190c44486512616166c37f8b4311fe24048ee81bb05b61d9c205861110f6460c2948b3303462ce45a0842d013210bc5a48c2914722952294c7670c8619445a18611085a124c3a58acd14aa30a45a4842f168106ee47f890123ba19445a180bd04261d2c3a188eb16661a7c5a0848f013206ec3c28a54837723fc48091dd03462ce41ef869f168219445a185870e96190c1e5818f168a046c0dd87b5101e20fc43587970a5211d40a88b49085a2d1c2b584b90a6523ae475920714a923ae5a08099061e06a41e88119016a05047a246ff92fa166e010930b1112047c3a5874305a2234446a91dd0b36266437f89810d3e068c4c58867052623ac3c2895c91d7263c01081a9079602d404d8f668dff1bfc903895c8dff04641e881a9061e05040d4898f016a026c7a2459b823e008416888d1111223548ee86511322031c593825d0ea21d643ab86ff0e86166c4c0869f0346262c433829311d625747d7898f11e6265c22688ed885e4252475c2150ca2263c479855b01362b845c0459b8ca2264432188eb12ba264c1c182150ece1a3409087e9132a23f44cb853f0b3621f443c87ad10ba22bc41f886b02ee05e427086db0dba07a40a680310e6e175422185270f22115c23b48eb87061d9c1e88119135623a62ad898e8fff0464106875f0d1236d23dec6f50aa206443de433d8232083436d8c0f116622b40f487bb0ffe06ec15d833c91cf1a243b38c9a90e7156c8d04869829e2b422dac7670b690fee5a38553042a1a340908b350cd6138426f81eb07f6129422182ed095a105c5a148678c420a8a421c62124ed16d610a85570b6a046c8eb89e9057a200e43d81e9230606f23fad2c9094a051c89047e982a21adc1c18d2e8dbf)) (q (ReplayFast.packedGroup 6 0x219e08a807b076a005c4338a1b0ca2085c3b3859f051221e441f864d23021604321838911f6243402b863311ca2d841f086b9031a1f2450c86f514212d865ca8b37172e17a45ce48e58eb21d2c3ab819d0a7207441054867822a01ec32883b506e2085c3b3859f10f220fc00b864303c62d8402086330856102463c88e510ce488c6be8be298f31d9c52a8b511afa2cca5b0c5910136089414481e3073e0d7c29180b0966b04fc1a343b5851e026c03d865111e60ed251dcdcf05110ed61da838f07260dc408a809b1312263c4c086b9052527264be8991131e17a44cb43b593920ed450dc39f002e029c03d86510c9e19342c8809b051244c41af824d01a618c44e683f187e60fc421549cd845e029c05787590eae009c89585cf032e044425dc4bb0a19272608a809b0712144e4a9818d13110ed60f1809b002e01ec1cf8591044a19443a58751051244c41af85230162010431986310856144c8f284ef249d078e04d8b2280f7078c04d807b1262005c4e480af1a16029c0ab87590eae0ed20f1c07b022a0dc41c9838f03c632245d086b9042e1d9c643859f10fa22bc36d868d13774cb45f441e38136300403d8115013627241c789890d720e4c4c0837103c6269c13489ba83c70e3c4c4839313020dc43b3874b139a22cc4558881100a286c0f183570f1f0ba4175878f1315273610c8743071e262435c839313020dc43a5883d0db61a0c4cf872f05120b3c0e58dd89393026c03d85b5960a16d249bc3c9177124ce30b88858c6a173a03dc07b051d1e4e21d88fa80f7026c50a8215022a24c400b8371110a02bc0538933190e2e0443e887b115e225c49b838918f205643c986170c6a0b3c14485cf0cae44c4126807b004e2d1c20b85b08f270e246448c87014e0dc42c8874b181227243c983c91772066c4e68c8293930b646088b40926f06345d04933802e22141b8809b142a085408a87670e961d0c499838913020eb46008b8110fa22bc31a89370e5e1a0c95a89950d5a089c3398d50926f074c39689930d1a04847f643ad842a1d9c4cf898f0d12165c2ac83ad1a3d24ce04d8a15022a23a64c48c0103191f6629e87d91391221608a809b142a024c44288e9071232245368c87042a2cbc51d855b179523a6442809b022a28545d08c870319221604d8093022a285444283891802260410a895d11d228ea442c09b16460e7a2f8c76714da35f4604418d8ece48c44424115802e1d643ab8b351272045405780a7031a342c0ab83b59ae646f4146801b0d21063600b809b237618cc59a838f022a026c8dd86510432193c4ce821718aa302c5ea87630ab2167443c883f169e2f842f48bfd033a048e6ec8288822b005c04d91bb0c66026c59a91bb05a62dc4328816b01260974321899d042e2d5462a8a6f18160ed42c9876307aa157408a812310f221ec2f8883f2306183c0c68933169e24dc5f09223009e2d8259aca171ba62dc404d80170e96372459a8bd5237612643268651230237543198c0a9bb31d643ab890d23ea096a6eac2150ec615645a78be10b3a21f443c885d107e17a45fe819d0a7612945f581210d1e137a59acdd316e2026c8dd86510126005c3198dd4900708542cc8803166937565378215181631645ef4dd3851223ec6e7c05f147137361f187c917461aec5fa45f18be216726e4c09b1339371e16290649b8b14245c54dc18a062d1a6dfc4fb168d36f67138da29b67140c4ca4d73814e48dc8de4d6f89f626526b1c10f098934564c0899d0706254a5d0cd151741250e4a1899c9ab704dc1a64a6d94da0b6452a41958e961d441798195077d302660482d916a134be1be89889a2b0b6459b4cff8ec612b24dfc6890d1a26fa67dcb7316da03e45b347a39312267c4c987a312b932e60f885a4994f1e8c5a24c9b83e215ec2d24c958eca266a644cb6f05b22cca643c499093a2f4a63cc92d05b223fa4fac6b713e930ee5a3899498032ea44cd4b8b9716266232ec49d0cb92d1e5a382d917e52ea624b898e97172e2c6004a15942a4d344a94b8b85b22d2a596c015003e02c2591cb0511f500963a8864906d600948ee4b05801e36fa4f7c74b0ea227ba57fc75f18092bd62ae8c8695d30bcc1504ae1859a0a44161479d83361e741df4ad18bbe18da502c69f05ee0d222e1c223232d0cf6046862085b70fcc2e1409b867a005c50286510c6203bc913812d034602b4052828f0512026c8f282da813708bc385842b07e6107c277809b004e05048988110959b29ac5db83cf1809293e2a28bce940b185c16786572416088c0778a05082e28e6385842a93ff27fc4964a29a1da288e856831720992826817909f063e43b2502c33d0a1927fe4928497121d0c2e084813e804b009418547f1834604b4077875904461fc427d80f305de449c065842b13f717cc21349cd939a0d7414445c387ea170c4eec0cd090923d65b78bb9078e29b23dcc7b903d2054447a8b8a939f1d9c60049cd8e960efc3104975809e25ae017916a92d34c3450a4961805e45a411a490d80b61472480c211042a274a47ec5851b65188631082a8919744c4144416391962dba030c0cb02c6018247dc289051e0e2428e48f9981229b41e78bb891eb28240a88bf291db27dc4e983d514311bfe5b68c0514d6284c37f8bf88c9310ec32448eb920a24e41c188dc91cf) (ReplayFast.packedGroup 6 0x9404d80170e8646ec4988a1501b206fc3b08c89058e05045f48a6d102604645e98097037a3d22409c3831716273c92880e5165d0b1e04d8a1501b2005c01285b5126206fc3b08c8914da04640a082d916822f1c04b8f48837f026c50a80d9237616d401281bf19120b1c604868914da05043558be91a7a2f4a163d1bb19120b646048a6d0d120504355932d1a7a2d020dfc389032a06fc60488f914da2ee404d91bb04261d7c5a682c710261eec428856517a521460c792e517a512b63af914a837f0e240ca8213013646ec321876505b230245368b39265a158c08d818f079e35b40df82e90f6a456447e8c3a81b3026c4cd809b002e00942da893101b21d8412e84ac8f571a343d68801115e05dc0bc88511aca1b72256ca15130234546b991bb192a35bc4ae81191ae646ec64a86431716264c928855723ae27a434687e910fa21ec0f581e9132a2174457918324c2137c36e802b094a196c22182ed095a105c4c847618ea20e241618d81032a185c31a82a90022007459a40d9813628548dd85b5133e289468a898113361a246b98c9512ba04641ea88f50ec206fc0f48177181e03643d54a258136257404d8389032a262c3d48d73237632540c7897d144a0b1c40987bb11ea06fa163c18f0dee0f7c32187510b5e48f417482c722b20dac61d81490b0a1adc8b64a258136046c4c949b7a47a203c45d92eb0a7a15444db47a992ba0f3c4c547a3900a203c95f82c5247916d62da809b2376285403d87a3144a084c0a7837d0e9629b45e98be9012e158408d81770f521eac402918314564984174818b031e0efc5dc4a2594da0b643b28213029e0df43a58743144a2d0499680970ac2046c0bb8db50f561a0c8c1872f24c215ac0c88b48944b0df465347a3813616d48dd8c9500f628541be8a250f4625746b9814f06fa0f843a587431326046c0bb8db50f521a0c402872f257e15ac164885f132e160c3cb4a25813625f24e6c41709f116d604d91bb1716285403d8767031a2de432d8c871335039e34f834a80f72e844c44025804a142401285b50432005c05380af01ce01ec4948925051e286c0cb8a3b004d16d6012809b0b69148e1e383c914e1078e2a68c4a8247026c4a9402583c6039c3288025043a026c091923b039627345128522939b093414448e58ada4812091c1e3004a0874073864f2476072c09147b997ae2f8c5a8848f11c91bfe1e48bba804b1bfc00b81e3015e029c04d807b12521df449280e70c6205643a582c119060094328864f0c9a0a24126835d01a627323bec389051d1bfe1448dcf0a39092e05e80bb16a5078e07380170c66026c71381e31b461df407386510496282c50688ed091e0a2c7e9424b80f6039c12587b914d5092e03d80e70ca2078c04d8e271b4619348c0874b0e861bfc29e8dbf0b4a13ec0f8828b0a7213046298bcf1796092c5e64dbf97a231a62b28c048dff026c03d80e70ca21df40f18e271b4631a4109864d2302024c3a587b9038b30145b683d502321bfc0e287bb1182486c8d681a70dee2eda634ca6f17aa285c6058b7102320f545f0848f1fa5314e2b2854f0ac231a2512c28f06be0a22291c7590eae148c670477d8136039c328807b0efa266247ac98f0aca257242fc997032225723dcc6510efb1c2c51240e780f6026c6e2877d00f6026c3a187b923762e2c50a821d240e16940e9885f01ca039c5e38c090ebe23d46228c8891eb0a3c5ce85df06e20e241a58ba105d2053c94f8a2a90bf1ee43a1809b00f62e2c3be821d0b4a074c9038a15237623d43558981137e266c32d885f1ff123d64cf88f514291fd62478c52837b2f1c1c180e5042629b408c81790f521eac4309183037a169427d81f10fea30ea0dec53d0ad606f40c88bfa978f0b6424d8b4096f348c445e4b2396f220f23bec09b0efa01ec6e2477d80f6026c3dc8b8b240e026c50a8b230efa01ec5c58bc71912084c8dd8c090ebe31166df8be8978f026c50a91bb16461df4644821300f62e2c434c7651bb11df659187b9013601ec00b8b8b142a1d2c147837107120b045ce8ba11906177c3a191bb0d720f8410e86430efa30243af85ab0b4a2f1c27d81d318760d2c2c282e910d11df635c83e10c861d9416c8c0916721bdc9968c451d7a1f243be4b238f72026c03d8b8b142a46ec59187432376267c4c08689043a1aac2d290ed209a074c6e9c32f1fd92c8e4cf88f5851e0dc41c48b9d0bbe262435c821d0e8616940e9834b05d228ac40288ab1a82264a42dc39f051d1ee600b809b00f646ec5918dd3191228540498a6d0232376c5e9838317160b045f4868d0ac213ec61d87b910b623d469b9120859f0b3c4994ddb813601ec8dd8b23142a374c6448b8b0eca084c6ecd32d1b7f1fa46df4dd3813601ec8dd8b231716325450a89811ae635be4c987e91add2cd61c48a51049e173c17b8b349ae708344ae4d51827e0d2a68fc8ab1079329e16c8c09194e29b25dac41b08552e7630b8636876b2dcc1bb8ba4822b1f2497786f5176901ee03d8651076a219c08a828e90cf126411cc493179104561da807b022a026c00b88670c66085c3b3859f10f221f445786510b6a08641c7839306e216043218239143620fc0ce8b610d7220f4977819b16bd286e1c7864f024508e611c8b72921b29648c38b5e91cb2f5c5f185e917fd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52664d83be81eb01943288be11b92052c60580f516e20f543288be1029600940a4414b891e2f5207ac0650ca22f8449c802501ea05267bc809717a903d649a8651002e1d2c1e782c3177618c45ea913723ba025c6808f85085e2ff2031c3830d6e054403140e982821aac7ec40db8932124c60c40d9919e0bb203fc0db1426026c032865100fe1d2c06c80db18062bfc5b68c050d12084c1c18a6b02324cc45f882250eb21d5c3ff8b9f02ce36fc5e88097038a187c047808b0415036e3a5809b00ca194403f80d90c86036c3b380e9143228344e989f7017a124c34485ff0b264a545038879142220fc0d38475085a486a074c09b00ca194403f80d901b603d40748a590d12298c0a086ab051615f42ac8ff681d30194328807f0e96026c06c864301b603d43b38901095a03a41c18b65121a18442168b63085e2dac093c1a7243503a604d80650ca201fc06c80db120203d4256887f0f4221e42ae876718f235f41f180bb16ca124c074828b135503a62c08b63012e03a440181ab02da1e5a07acb7317c629c42498b2f17d9036e4808b71142e29bc6058c5902de2f7a06cc9991a2a25744cf899d1b5e260203fc0db142603d406d8c0500ca194412580d915fe005c012807f0c861d441098bb714d62f741ef83cf031e1bdc2c38835173e0e2494087b51b7e4b945e840db802e009403280d901ea01fc32880db143228344e98a070926490a06dc90101b21d9c00b802500ca03d403f80db00ca240409386510c861df41f187670b0205245308a5f14ca1bdc35c917308150526256887902921e8c5d88493031905268c38b92824f29540de8b3881b71604328864f0c9a190c3a88be3177a29c405e849308160f7c0c780db10f22fdc41f879708ee05240a78409174a13e41c491590c6233d203fc6510c9e19343a58115058618c4118812715fe24a45cf85cf0d72340417d83bf0316284c60283e10e96190c109814f16962fe45ee87e70b0601fa093c7671202219c09392b90b3a21e441f8a0d11ba282c4f985cf0bd2340450841279702063443c883f12122d8468085ce81eb026c4cc814d01b2005c18780650ca2026c48089530ece1964155825d133e1ea44ae897d05ce26444c584ad0aba0f8c3f580c7031e1bdc43c88c701ea4a5c40787a30296049c2d7414d81b20194328809b022a26644798512822b0e240ca40d980ca19446018dc914de302c06c811518aa164a08ad187177503666018a6f1816157449a8939002e1944327864d004a1d2c318886717aa173c04b8d010af23e32032c0250136005c06c91bb142a04540b181db042624c412e87510ece321c5c0887d10f22174457886b037e32241c1887500f607ac163892f12562f4c5f4868d024209a42a986dd0ff219ac39b86b509c2137c0f4814b029a01942ea84a50c0a159c4478bfb0ef210d429342c78706084c6438b8110f221ac43e885d0ece0b649968b3916821a3409087e90aa61fe45a384df029212942b384f91692105c2f38b4283d71d2c0cd8c83077e08c418082ce837f24c41618231058e063403d4163822a026c50a91bb02c606fc64481eb18121d7c1098c4483d732241098869237506fe06c8163043a005c01287590eae0d8c16186170b6a0aa419e8019003a022410584fb02d1058e04d80d9142a04548dd8b8b037e30240f58c8902c6127449b860317d1127606c81eb08671d2c0cd83bf11960a3a0f5c09b002e036401291bb142a04545c581bf03d60eb616183558c2e0cee154801911f507ae06c809b142a46ec08a82130e96066c6c783bf00f625a4174814f031a28ac072929e837f084c24e8c09170221f443d88af112e07ac6448383037d07ae109849d170221ec44b887d115e21e416c87670b021d2c321865d031a01ec6c78b3925de1b540dfca1d2659045600b80d9004a026c0df811503b72e2c10e91290ae2076c19e82c2822b026c4cd809b131e026c3a1801701b200948dd81151a2a06fc3b0898b142a32544c083ad00f60854155825d0e96190c3a88497170221e44be88d30fca0cec0ee872f226a044c3cd836f0ff208fc0f58ae08677085424b8b8110f221ac3f2887d115e217429e856f0676264c4cb868d0242138413481930df61b743fc87ab0baa149c0f5814d074e10cc1aa4761942a32544c082ab04ba1d2c0cd83bf131e0ba424b833b842a2e0443e88af10020cec4c943ad975221d20dfc09b1336009406c809b2376045468a83ad171616544c0899f037e262c1e4899f132e1a244c7854d12ee196c5ce85df21d906fe06c809b2376045468a8a15130206fc03d874b03360efc144835d051d0eb64c083ad142906fe4cf874b0d7220f445588050f1e28aa08ac09b002e036450a8931237600941618231022a18d4163807b037e2e2c10e91290ae20cf40ed42c78eb21d2c3ab87430712281449991bf14a106fe10a8581192a24c43a587430c860f8435c81bf134e0b1c34f86d71f5e1cbc3ec898c858f08046eb818c822b036404d8a1523760b1c5c5811506c7087400b80250c2e0b0c3ac874b0eae0e246c782a9067a02241058e6d06920d8c5284115813603648dd8a15004a0b1c5c58595043a267c64a864300f634bc1f086b90b6a264c4cb8d410b06045445545b58e961e7414742c791d21d441c48792837f263c24b818c837b461c25640d98b6a) (ReplayFast.packedGroup 6 0x7a41d940ff8e961d5c3a882190336320c0ea83bf053a04d4097923702ae03fc958412392ba0f1c0c789ad1325045604d8063131626045c591bb07921bdc08a88bb235a15544c9411593161d9c2c0864325de1adc6d940ff80ae03442d98227061103d610b80f480ff1a1c032c555252d018e012801700ca194403f80630c6603fc08a8a19142e283446e875f0c6248ec259853d024627dc0d5817d140e0f2439088c11032282c2f38a108247194450680bd0b0e18cc50c875f11ba0874327864d0eb21d2c3ab8643058605bc14885cf0dae281c154833d07be1bdc27d8019003a0224260820b02d2294417b823f08de1a0c38c88bb0fca1f2416689f4822b03fc03f806500c6005c31986510c9a009410984b3089a06340de811517ae2f545b18bcb0ebe1fa427d8bcc822b1aac0918163022906f60c6843300fd058e10981bd091e058c3448f9101be3ce20b1c163166506f63af8b6517b21fa40a5c4fb17b504565b98be317da04545ff41238d56302c5f0814b16e22fac5fe868f0245063603f8065002e18c4012818d1222076a0c6c74b002e0194326864f0ca201fc03180ff0c6212cc91d853d004a05bc0c6844d0c6606f40ed85cb122a246c4908919091e1a1c09141db82de0b0c327864d0e96173c36b833a837b2f8c4a087b917fe173c42086d710da179c5de418d92722f840a58bd5169e2ff42e785e90dae21043e38bba82c72d7c0f18b6a824710bc8894115891e10bc346911281ff01fc0328063002e18cc328864f0c9a026c3a5899f132223544ce898f11a21d7c318923b0966173c29e8993132e1a1c37a8719118220642f3898b0dae06aa031c01700fe0194328864f0c9a1d2c319863101fe018c50c8a17141a23743af88db13e6284c50585cf042e219c2ac859d10f220fc2f4864b142210b40de406381fe005c03286310c6601fc328864f0c9a00943a58643022a300c4948925180a2bfc5e88b4b1246249c5ee85cf07c6123c0918b6d03561a240318bb717e20f2437b871b118221142f4864b17f210b425c87be82471d2c36b83ac822b03fc109801700ca18cc03f865110ce063408a8767170221f443c887b10ba22bc41f889703b606ac091816316c62d7c2ac86f70f621c620b1c38304262e0443d889710fa22bc3b38163150e0f245d7412382462dca0edc8eb128224146088910831b005c07f80650ca201fc4338631004a0b0c0b781db031a0d543a586d71b1e24248ee41db802e0194328807f004a0b0c89b829102de03fc4338581042618c4319864f0c9a1d2c321893918162f845aa8bd5169e173c3b185590dae16745dd88790dee1f9441f82cd0bd208fc5fe8a510f7e12e46e641c5912e4baa07fc09b01fe254a0dec7bf0972143207fc01700ca18c403f86510c9e193404d874b133225f44c888d5133a234410a88f31702173c43c883f1392192c21687bf094a12e407f89948357005c032863100fe193c32680250e96066c1df816f0b9e0c0442d41958abe2f9a0b1c21319a22e02091c7670e96190c3dc8be3033a1844216853b0a72129429e8bed0d1a30c208ac21300fe0194328874b0c86300c62a8c0b17c22d545ea81150ec61564216929d0b3904566018c5518162dc46ea8bd480ff005c03f863300c903d604b8872818f4bec7a6407f80ca194401280c701ea01fc50689d311da05b4505407f81ea031c03f80650ca2009400b87510c62286450b8a0d0b0e02f44e9820f11ba04545038d250dee063c0b183892502048a0b1ca190dee274c3af864302c504560b7811482c7048c97786b91405048e50c875f11761c7c2b28a0a81eb031c09140e9812e4832063c0650ca2026c06380e912ba29bc5388a6514b2298c344848f02821aac1458fec81d3031c03f8065004a005c31888e111be06f416140c780ca194401280f5018e0654074838316ca2d8c04b848f0d561f6a074c06502c603d40d5875f032a031c10686510c9e1934012874b038a1a2408c83d501d107165b2890512062d8c2e780970aca123c7b88f8d241a0e7c5af8301077e069c2bd41bf9dd23dc406f8f208357065406380650ca200945b98be302322f5c04b848f02823d220cac0c700fe019401280170c6206540df816f0356194448a816d122106ae00b802500ca01fc07a80c70c6206540df875f041a19443268643058604541548011003a2cd40d583e3017607142c3816d175e26845ca41c58ebe2e5c5d88bc90dee1e8c2b288bb0e3d06ae08a820d0ca22ce45a18b3703560f7c0c78587017a053c3e041bf8ca21d2c1e782c3226e06fc48a89110b36025c247842f1f0906fe1618231037b193408a833a835719441618291022a48f459e816d1675065631889410c9e193449e85cf0cc22d4449f893b0ca22f8c18782ab04ba0b0c89b811517ae188404b848f0022006400e8f8f1eba3e1459a85d7046e10c45d2851d0faa1f141228f6482db025c2478f78818f03d404d80c7029a260408c816c82df08c4161416d937e03a20b1c0650c62005a0a6c99f07aa2602063c0f500fe0194012809b002e18c40b1875f018e235446886510e960b0c1489137022a262c19e89b6822b193c326874b0e8605342e740c78ebe0834328864f0c9a1d2c32187a9022a23444be899111aa26242e783e3018e161c680885f132e1bd441a41638136267a0a6cd0105f6)) (q (ReplayFast.packedGroup 6 0xb644b3466b88624404437465d96e22b643478ae48c97056c0c4464395fa44e45b344318862442216fcb0705be301a308d207138e125c4d145ff82b60e8a2f8c033001917a63b8865e8b6b177426880fd25f113861f984e08b6728fc7018ac48b632b745718551148d0cf62ab833c8523074c14845af8e0221c22cdc6c719d5164e1be8a2a8a2f00bc28b45718e0e1b5a293c7011851144e36689c489d717ec44f416182c216c2273cab517aa0dec5ca44e18be6173a26fcab517aa0e1450544ad8a2a23fa24ecb0b1626124458a44778e961d4427c81fb0a6d11d622e8f848877153c2ad8c64886b177401e8e1088673d7422b8f5a8863448c2688ff8875b0eb47aa43df807a35ea149c3df05263e9a1efc4cf09b63e8a1adc5d90076136c8f78698822f22841ef8497022d0bf61ad82fd04f6098c83c44138bea0952032c06501dd102e2eb804f03890f7e5658491158d0ed61088a3e86ab0d5478643b380fa377a0f5c01503d503ae1d380ea8763405480484cf201d0eb6814845f20590d8e26a84c91e790d6e78b8f0d04ca3cfa1aacf111e123b94778889d1e050cf629f8a44867717846af42fda0a609bc8004065855218cc03242a980ca04b40d18651002e1c2c280842b055227ea14cc2c50531099e0ab91de84bf099c12f889885cf0b8c2ee803d24bd04562ec905680cb1c2c032409b84e62582032c09b05ce0194351811480cb01946b042db85ae23fa166c04d1f590aa63ac8757080a4aca14dc0fd09a2472a112c2e3245a147a08ac6170fe20aa410f811480cb01941124283869a05541a44065815602b428581eb0e16029403286550535019616d86170cae2ed4032422585b61c2c05680ab044a0d341a48107046603248f9813e844b089410f82a8844b02b405280ab01361d440f583a102b2089417b82f5126648742f9806084d70d341ae834a84c309ac1308f0f1dfe09b47824261850609e41308f1885070b34792426b916a0a0c135827720050b9e2fa8b10859f17d412b42cd84ca3c4a163c2651a550aa63ac81a3025a0bbc14dc6171b32195a14cc26f09cd0a5614a8ef71df6133c77e4295852a136c2688f3c852b3ccc2698f2e8527134482841e984c607a2148c03f06150a16009829484d309a47968f0704ca3c52134c269206a09bc7fe426984c609ec835424ba07a3e7c2699040848b175c005422586920dbc1d041eb804608cc6a841e9809a07120edc5d7038b00bc8b4823a824f19fc6b1409b824e026a0ded33f13cd06ae1e58bae82171d643ab810b098105f600a801f016d05b67f784cf1fb905a62ee87ec82ab041c09f41278e861d441ca811d8d461bc208ac42b021b078c28640ff871236046bf40f9871236040b389c519d6348a07ac0f508c6116486b40f5a1ca115c86d40db81260b0a05ec6b30e3d01fe186834a80cb1d2c3a8802712661a7c17e834b02121a02031c1a124350096031850900c6043407f807f00c6009400b82d3022a019405e8b6d06ee2e7a05ec63305a601941da875f0ca2085c43380bd06ee292c5ca8a5f0ab203d42ce8b9310f60f240e240bd8a0602f2032c2d30c661944321806515fe30145b68b9f17ba161c06d8169176d036e3288bdd17a203d453583d502d9019616986330ca2190c10b8867023a036c52580f901ea019207cca5f01f2299a08ec21719f62d7208ac07f0ca2018c5f080ff002e2f545aa8643180631543198c0b0ec6156410b859d10f220fc23a842f085a24d4318893923ba0b4c3a58bfd022a055407a8126822b057425c81bc81ff018c0868dc9023a01fc04d894301fe26643288299131103fe04d811d130103d610c819b14360a3a03fc61700c6026c00b8751237624c45c5876701fe05f41c785b302b6485c21d8d81049e195c08a811d191201fc4998c870cea076c2098a6d031e0f1c07a8d9f17a501fe6448b8b042e46ec03f8c08813b177c04e412388be431a08ac61702fa018c3a885b3049e195c1c78d810876485c0ad80ff013646ec5c58931002e262c0d581151302267c49986750246076e3ac874b0eae1d0c10c91bd0e5e04d445c81c922f106ae04d806301fe262c0be87510b66093c1c78d8123762e2c3b389310c2e005c67389330b9e267c2ef8d5b19be25743d48af482fb03fc04d8063171646ec03d817d0356322464381da83c717cc4ed41db86ee085c3b3859f082621f41758807251a37020d5c063004a005c1c982850a3a006431082c281ff018c08686171162005c0128063013624c45c5811d01fe01ec8dd817d19120ddc10b86170caa06ac31a816f190e173c6e087671a8906ae1bb81aa81ff1d2c07f8231190506ae10b85f082fb026c8dd807b0d722e2c08e89811286263c6008292823b0b4c03140658d1204745c98b9907921bdc032411d8ece160407c81691765036e3b382170ca22e9406d83b50d7204745f6415583562fd40aa8ba2817b085c3b385810ca21d2c3218b6916ba2d940be86b702aa0f8405e842d08162d8c43e8879085e21943cb8b6b09d6062c65141bd8c861d4427c840917d6155467f4169879205a20d5cc0318162dc437f829b0ec62eec5a78bf517460f7c37b82eb0d76221c445880710220ec41ad41698dee05a20c6c7a9133d05f65b6861116c901fe20983c90dee01fc4dd416987be1ae41bb82eb0e7a202c40a816386ae) (ReplayFast.packedGroup 6 0x1dec414881f0f6a1004451915707fa000c01b84cf087e111431d8ccd1952121e25e9180888b171430d8ea31d124bc46ae43cd80d6174c09485870b06160431f863d0c1a171430d8659093e211c424877b1052207c3da843d22ae0ff47448d5d099e4bc4751407d80fa34341248d9080fb01f41558d910cb61b74661407d825201ac24383cd0c7618fc3b6807d22b6161c2c185812302149c628407d8cb2161c2c080b501aa128c423884f10521f5423c8deb00fa39a48d3803f198636443e08d5280fb161c2c1807d0c2611121e6c5870b06160430686190c3618747348deb00fa111441b882b10921ed473183cd0f8e02d21e6c7a90a4e0f323d4c5870b0616142c08c6f082e31421e6c5870b02390464187a9082e2c6c62b83cd177d1ea62c28581178a2c941e68c7a890f04a403585870b0616143d4860d0b7e186430b861b0c3a39a46f5807d088a20dc41587b51cc6121c90388e50f4213ec2838c750d0e31ca243c0b52566121c3dcc4fb084d1ea62c385830b0a18ec31f9207016a4b8c27d856b188e370c32884868d8b18ec31f86510eda1c043ad86c5167d1e5e06a84a28f2316fc31d46fb8852331a36ec5870b0203943c881b88daf006c09f44c58f961dec3da84291a2504a62f0806b02521312124c5870b02196c12480e30f2113162628e408ba3161c2c0865b04ea0ae42e884a2898b36441988cc301ca39f46c885170fa621342c385810989174636e823687df16142c08b0e817f02fc3da41e98b021ea427d8c1e825301ac36b81290b7617440f4846508c636ac693803d0f063b0c37d92f11ad6136c19a83ee8df700f474a87b508f220cc75a8df883d3174428f881d0ef61ed40f4451f8a3e0ff426a8daa83d31bec0f48d948df717443cb81e90df63694257918f07f91e5e2e885870b021e5c451881f10921ee23e0c3350a2d1ea62c28c1a8f2f13bc2c28c1b09aa335a094c6d700d616ec2e881290f2e119401b8783080220743bd88290f6a1ea46d28d951b3614ac27784be8f2f04a403585d10f2e1e0c0188cb28f2f01ac36b812919de16ec2dc85d10b0e160c6d28c8d1b36115c3cb8d950f6a20b43bd8839103a10fc00184008f2f161497884ef1a72136c60d42298f6a455c1fe84cf0f8104a636b806b0b7616e42e8803d0f061e5c0f4845702520cc419a8229052f39246468e50825304a431a82ab03d2115c2e8803d0f0616ec2dc85870b020b8c1ef87cb0fa6136c3bd884d0f6a1f043e281d30afa168c14b87c781aa131632d84a2852f00fc2bf80b11c4e021c0408083027e32748cc412983d2115c2e8803d0f0616e43e3863d02520a5c05a81d30f8a0cd401e84db07df0fbc05042978ba200f43c185bb0b72348468c84dd0a56007426241298cb2174401e87830b76161c2c080d50946211c42788490ef61f5440f87b50806136c3e085d1007a04a41878331052e35323e3c1e908ae00f42e885870b021f1c06a865b04ea128c4278849109a1f5440f889310ee100c346860a8f8f174401e87830b761f1c68c8ea3016a06bc2b784c48f8f174401e87830b7616e43e38d211a0e14ac19891c50ec233a467c82b309b60f7a3e3cc8d22fa159c05a41e98cb607a23cbc46501c61e5a3d4c5870b061ea236bc6d700d508a6690822919d11f166ae8c8d1acd08a61148d188f83348467492f11a251b5e2e88cdd0f823b4c23184d501ca1b5a3e0c5d100621e0c76485bb0f4647146b884db0f411e8e2c385830b0214ac75584571146207440f8829109210fc250849f00ee01f406a86591a5a37ec16080b50ade18f23d0c5830b0a160462d84fb18c91e0e2678403231e12be2c185850cc612ba36bc5870b02128436b83fc8963073c185406b8f4601ac6bb85830b0a1e84741803b08ca118c22b8d331db23ac430d8c8d1d9e03f426884b10f06208c20185dd1b6d1e866718edf08521e8474e88330bc2013c3ca8407008236dc699827b01c200aa3d8c61b09b91e8e3d887a31dbd1ec676f88470ef61ed474e87b108523a0a3dcc0e509411ed62c3858519e51e8e2c085870f451ec63d8851f1b6d1ec62c38581103e212424f865b1dbd1eae200881f04f321243d141ad84f206b23d4c077087d1e8e32d849e8f4316142148ce325f63a723c9c7d5037101ae0358dbb1d0501ae2c385851b6e1774671806b1d3a013c208877b103a228c232846308ae34cc76c8eb1007e074c04382730f2501ae6db8ce300d603943cb406b9b6e338c0358de100be0fcc117803d0bba119423184571a663b64758803f03a6021c6e191a7004e14ac15582c1020e3b3c72f8dff01d638823cbc5870b02147c36b84a08f23128c36ec84b0f9d07a62c385810db901ae2ee8263009a03940f4800b0f220c3c15582bb08c634cc14b8ed8805700ac0354793805e02dc05882ab01aa45aa2cec7690b391e3e1f386c30eb51df6315921e8ef3187431f476181222a623abc6c10de11cf608f865e835f004c0d74737a25a096a390c68719311bfe33d86770eb51bee26a84cf209d1bd66118b770d12308236ec51f093e1b5e42588208d7f19c4337875a8d7b1afc35e85ce8dab18b444246b5872a0a3a314c7710c521af434d86f0897b1944038c76d0cbd01be25e853a800301c4000806e8cff19fc56046b39376264a34cc5f70eb51976664865c8d1f32244c0467f9536))) (q (q (ReplayFast.packedGroup 6 0xf7a05ec037017a03ac1488e6908c63a9a148c45708b239da075c037000604a420040bd8a1213ec01b8003025201ac2b580eb052202f4200d1271a5a116c75543fd8ca22e72075c06b01d600dc2c28c6318c21a14200842907f9100624189dd0ca226d424d8c5e87fb000c03580951cfa1e8c66e43ef985630b43438c1a87bf15ac65c85ae8523118c267846508ae136c7538d191aba0a4475143cd89061f74277842303fa092429d429793de120a124c7050e12173a081c6510fb900de08184fb006e000c03585811da6092473e846309aa307a124c0030252092401b80031da604a4035858108ce307c20384d9008635c2081c0370b0a16040818c27000604a4769846308ce39f4124d1fd1a59040e2c28bcd0a0e0924094806b0b06161408187750ede0f341ef829718e50f7e2c2868717ed0f362c1858518b60a5e2238636820716145f280370b4a087428485070492000c094806b0b0a0a5c0818a8d0ac23b4a081c5a503e6160c2c286870d1a040c51882791465040e1fa85830b0a040c1b8838506fa24745b48bef17362aec223859b01fe1b2c2e7429789b23b4a124c03700d6161c2c185850b02311c6248249189a30fc3438c4f0ede09e6380872e849316142c085870a0e3122081c73b03ce07b439a86de817f03342444037800604a403580370a5602fa075c5870b0a160462485070ad630fc6268687189d02fe76480951d32161c2c2842b19ba02fc02784af105e104204ac42919ba39f476480310bb21e0a01bc095000601ac2c385830afe16142c08c25188e31bc01b85a30a0e14246398a310d0e31d49038a89023603ac638849b138203342e18ca51ae2040c69440eb812a16142c1806b006e1604637850718e61a1c63a868b184a14f42168003025209242148e7d0c66370c23280ea849316142c18587188e457404582438c36114a04ac06b0c36025422684530116160c2c084fb0a02105c8ae8c650aea30bc2b98c7f091231f4346849b0c2201945c642298ea211ec27c40b186fa45645d6409589f601ac00180b10a5602542678ec8812b025403581290006186c05883f90a560fd42bf8581183e251c23282291d9212bc362885905561f546d88e5b06620b8a114c58107ca32149ae80c303d3323c6488bc3074e324a04ac06b0006186c0589181012a1194696417b80221e12058c06b0252000c29580b1017a02fe9008ec909a635c205ec0031cf902c629584fb0a02161c2c08c43000604a403581e703da1cd46368503082e28b41768bab16ae22f4500837d0482090c45988ab0f5e20140bb817b06ae0c8405891271b6234b42ed80e1038902c62c28e711cc612bc417916e812b161c2c08c130ad613f46068c190d0e305a01bc5830b0a316a001c0370005023e08d80bc80fb186c2e74037825201ac01b84070e1636ec0148429012a023c26984d900f902566748ca91a2633bc05f87c080fb10a4094840700221c2c2c3858100fa09246598d9501c21ed4250884b1059023e2c28cad1a72355c13d80e1088501f61248094806f04a40358037080e0044020804303d210a403e84af011e17ac3da877b111e110404accef1b4a36ac22d87b11b35023e74a8d131d22116c3d88e8880fb216442987d510561ed437d8d570f82365201bc129080e01ac0208043006e07a42338cef195213143e0403799d2119c0f4400380fa01ac2e98095000608a401b846508c6023c0438279079a136c2e980030452021c13c861b05560f7c64682970f8a369401f81d3066202c406a85d087bf36ac32d86dd19ad0f3615583df1b560f3472b43df8c360aac64682971b4a0f3619883de84f3174c2c38581099e1e0c2578029007a00ec4298dab1a7221240e9865b0f2e02c2047c0030452186c2e98d27011e34843c180311951023e29584dd00220074045808f190a15fc3d084c109b613cc674820b030612c201bc06b000608a430d8279007a00dc2e985870b0233bc32d849f1092207c1fe851f099e32346d2427980d6174c2c385810f55000e2e985870b02115c3d584570b0e160c2c08003087e09e441b42298556366c32d86dd1999025603585d3025215fc04a846508c6115c07582291d4e32741e685c50c32185c30e8e4908020fbc21e8ea309b61cac6ae875b09e246da21ec5c50ba6100475183ef09b635740e98291236e13fc2be43ef8ba61004751843d07de100c40e877b09861ed42778e88887b37c47098855074e16142c08bc309f62f02200c78307df00f46cd43cd993a174c2bf863b0c7e1db43888e4907de198420086ff0cfa3a8c1e68e12880311e42008df087df18ec2c383ef0ca2193c23c88f7055e37c21f7c63f00e218ea114c61b0c76121c31f40eb8afe34646428d270c3618ec31f876d0e221c94683822901d60fbc3ad884319f21006157802087df198433b86791a4233f41e6c4cf063612bc34b8857114908a63b68c850afe16142c0864f0eb617dc36482290912022c22984dd0ad634842678c5c8453161c2c28581089a15ac62440eb87ea473c2e78cf9003e08cc26e8cef19fa348401e82b301d50256094806b0b0e16142c083ef079a1004250849f01aa196431d8d5f0c1a171430d843d016a08a404a8a7324ea29da21ec5830b02481c2938c2e8453174c2c385831a3210f441b88291056207411444018ba6161c2c188471092) (ReplayFast.packedGroup 6 0x11362dc85c50d5d111e13d89d6887f29642918a6083cb0b140f2442d841a20ea211c5f10d7d104e2c6924c882316ec31b44018bbe18ea1ffd2a9077e1c1c35743fd843607621fbc3e1029e1eca1fac1fb077d0fce363836d06de0bdc1d143df8e0e350a1edc4130cbd0f362db931e81d70f2407543778a5a12fa154c6f50e4230f214bc2972076411214bc45b08ca40e2148c5c90b7a18fa091c1231eda3dc422b8f6e8247048c85f845b2179048e232812284532ad45a082d717a5080e2168348822b175408a41ff8b9216f431b41f185ea0d9a0f6c3cf175d07a653a8c230aba307a0b2cdad001a175c1ff81650cb63ae20f3c497163505960b280490c0a22543ea81b919b1059615c8e5882c7125c2ce41618ec62c320aec5e12625052e0d081108253175c13d81b9248a0f6a075c37705d61ae437b8d1f100a203c0b140e9833a08742b681d8817b21b443140b19dce3bbc18f8ee480fb477432f400380fa000c2c38585029501f6001829080cf069405e4037849201f429c40038006019c37480e9006e1db428240378006019c37480b1006e1ca43bb406b80d6143201bc03700ce000c94585df0e4e4c4a058c03700ce000c3ba876f0b424a2c2238ad0806f04a403380eb02ba160c2c0858518de0dc43a18741082e140c01b8a35024e02c20aec0eb00ce1d0c00186830e76160c0f381ed0e6a16142c0812918de105c2818489146a03344e580e5138d04a607580670ede1b440748505000503ae03380eb0b0616142c08c6f0ee631ca075c4fb00ce000c2c185810dd231fa074c0670e861d04001867301d201ac21140e982ba04a4033873f0e86000c33980eb25a612a429b81f103fa12240f387350b0a1604393841701e6317463d8a8b178a270c2b080e882bb04a4033873f0e86000c33980eb0a6e07f424485850b02105c613412980ce1cfc3a180030ce604a42dd87750ede4c4a075c5850b0203ac5f885a100cd04a624180950fb903ae03380030ce61d0c3a0806b882e00de01b848880cf000c09480eb0ce6019c20b806a80cf0ff403385830b023194224800301d619cc2e685cb03fe04a41fe80670d06079c39a8581183e07a43ac865108f611fc1148c6b05da05840f9816502ba126c5d58a2d1372140463680ed06fa463490e8db50afa2a0c1548119170d07a633786750afe160435f91771a2207a2075c12907fa019c2c08401052e251c0758201079a111c2e786c904060f7a14bc3f707ea0fcc14b440187fa019c2c1858118c907fe2c183fd0b0207fc0338c6483ff04a40ff840109de10420ffc12903fe07f423f82030e9213c429b41ff825207fc3a58417091107fe2bf8003025207fc1ef83fd00ce16044a3807c83ff19cc29b81fb03fe08a435f43fd89f604a6033858517c9019e033843f00060ff43a581290b4a07c421192910a6e19cc8d9802301d60802211c5830b0a2fba1fec067087e161409492e10cbe30ea094c1290e5a000a094c5850252019c5fb4129887e019c21181290b5616145344129800604a436880eb0d4e19bc33986710cc206d4355830f0b0615fc2c283fd0eb632846488101096e21643fe82f1079e324a211c00302521b4407586a70b8a10fc03385830b0a309421184070022010421484530b86120c4e08651093631c2211c58300ce1614612800302521b4407586a70cde19c42bf844d0ca21d6c1038c970846370c2328c84889b39b40014445834e1c341df4129825210fe03385850b022fc2094c0670a0e16145fa4067887e019c27d85830b02140463f40678b02160c0018129087e13ec20b844d019a271c28180030d061cec2c181e703da1cd42c08a3500ce2eb41be80e51395019e368868305da19cc09386ad22b20dc41c489cb00ce2b7221fc129087e080c278843f0252080c3608749040e15fc00186bf03fa246429b4203840e080c2bf875b082e13e42988482887f1d440948203090213e4001867307ee033427d86530caa000c2c0843f0ca2160407582011296126c46b443f928a11da094c0030d061cec39c81e70e6a16041ef812909f610fc2818501082e121424483f5088e251450f8c37088a19cc23bc5cf089b178c215444585da11dc5d3853d06fa36d436d811b115a29ec44b85670e3230e221fc501087e13ec09483df0006160420b848522ba122422285bd0b9a252c356849b00ca235a222c003088a08a4339807c888b1c0400181fb09e61cb429b443f8006140420b915d1cd910f60f981d4885b16f42e686a688471f741fec0eb07f90f7e32a8423091104a62c1858109f6140420b915d09122d6c63e82d7004a2b7203ec3f50bbe01f2075c5df000502f60d08026812b07f423e853a8007160c2c080bd00062fe2035c483090a1d4401bc20309f1000e01b800300d60f7c0758095090612143a581fd0a7503ae1ef803701d6120c01b83df01d627741fb80bd02521604328842d097208044a588d709362512216c5850b0210b463b40eb81d6000c03584291cfa33742ec84d50f463b4a216c5850b0227744e1849b184d104624184850e9649fa200c5330a6a1d2c94443ef834e48821efc0bd052316042c38bdc81d702f401b812901d6161c2c185811886251c6328949082e0f344f784b9040103ae05e85850b02317205ec50709f6160c2c28bef09f600dc035858501d602f41f740eb8ede)) (q (ReplayFast.packedGroup 6 0x8e2b0843a803f09ec205400593d6332a001c0050006007c90389ff124a243c25e848b1225007e0118005046608c4001903f003e1724903818b097a1144293890b11fe243c4928913090e247a011c0230d0a001205dc0cd0fb9008e468802311fe064c16888f0804723fc46882d91259001646f817d0caa000c0b1876f046608c481f92e10e5a00140b781ef06910016001817d02c61dbc970872d03820aac3888023002a03ac05d813d0bb6036c33282370fa2223434b8509027e07ac002811b11b107060e0817c83df08cc1a5818503d505f60be88f0831716f42e4863a82fb000c0be8233046240fc0c5890a838716940f9836e82df242c1e3890282c7058c0b786c111c5058e0c98162838305bc0c9c6330005058e0b188f1055e0ab405d416f85b624b20b1c9250386000c1198231032605bc049863311be24b4487818f04221da42ad849702c6231443d8113230607041e3909712061cb41a54193832623c20e1c2330462000c81f890a832708cc1188003207e242c11888df0796401c155817d0d5d062e1e586ba8007000c1558290817723fc1178231017504f647f822f04620b2a06dc0eb11fe08bc118831f0177401c1628ffc800b23fc11782311f660b147d5400381b608cc118893d11e2000c002890b07860eec3628541123e062c48388df0b06090468580bb07260e5446d8935041a1d7c22940bb91be23fc011822f002a240c16a839911b604f4106811907c20b247d5400581d624f4101890705d6240c002875f03de24d2002c93d02de001448f824101d6080c48382eb1206064c2c1809304664a8446088c30f7602ec46f84530386083408988db07260d1a05dc16f11fe02b44688d0b01760e4c1fb88da8483153448742038466090416a838904050906119822f06a10016119822f000a241c12082d506a30e4417842d5920624f447f85cd0b7a08bc11889350d521a24165d06d058a4242120c233045e241c1c482f104050016075800505d6240c0f7c3951a1503ae47f8233045e08c483d82c520b9001649e8233126a03ac4818203127a03ac481816f0726236c0028213041a234405688de800b24f43af816f0126001446880ad121e4b1c46f400582de24f406a8005165a07fc120890e800b1d7c37b88c10e361a1c48b4003846223c40b7893d01b623fc1f180051216146c37b83c9015a07fc48188d11a16243c05d837107260e541c488db126a241c0a782130ebe1ae40f7891f048220241ac835705960b141d48835000637ca120c2131102165c259892483df1ae40a783e30b06064c0f7883510120b2c1ac4005927a036c12e88ff07c608cc11883a507860ef41dd86c50a82370c48f86f30316241c46f85830aa20f54481857b000a0b2c16282c920fa0d448418393072a236c2168934800b08cc117823120e6400482d861323461f7c3e58237046a16a4002905e81b723fc28a80db11fe238c46f82d502de02b446840db8482036c0c7890a81b709040d4851b127a10bc06d88c11216249437b87630cb9036e3dd82410352146c49e842f095a08c449280db0c1d10be47f8515127a0904485849f0d1610ba24fc20d0a12236a217c90f258e1d7c2838934848324f411982310776066c46f88ff046608c41dd819b11c61b144838241078623c448f855105860f0c48f88ff045e370c2bd907305aa0b5c468892d093e243c21789128d8b08cc1178231077a0eec3a48a2e8d8308bc14440bd817a22da35dc2310d5e3d5415890068d5f0ab415d8f6688a708c4161809308a51a2e049816e8a8308cc11885408d0b02b40b74625864240621e1c1a70785164e1f880ef23e6032c90e450f87e233dc054819882ef1ae40a787ad100e22bc0bb85930db6044c9624473877e0eec3128472836f143c0db92dc8cff0f1455846798dc61ba43ad4677810e4852336c54b0ac6155c6404661879e2dca1e1c23304621c341e1465d8aba1c7a32acb2d02dd0b86170867e8c2314ec29a87010af918362ec8402894f1aec253411d8ed604721d9c8290765078610a87670d72053c0f045f788ca133c7c545eba1b6133c87743f784260fda253c4a715a50e9e1bf838516e10406336810086d317744de42f18d860da2080c101074e0bc43f091a28a83066c1dd43f585e60da41b3874907e914462888aa6890f1504625447f890e11fa1f0c14f07c2483c95145d19f2a037c7a045cb83f607cc0ec45c3843204dc0ec4197832e04cc0ec45b9a1a2413419190ec8b6316c4198847e8b6316c47d3831b1f3116c618c8333203d0cf619e85b08b5f1cac392875a8b572d0416a898e8b3b07540cd93428b371db411e45878a82156c2a98a808b0b15642a98ada86eb0dd455745818c2e18643ad457f8aaa2b3a2b6c4e519c1159e2db93368a6317749a4452d8b724c72225c0cf089514ae34d86a10b9d147e1ea8bbc8a0b2d1416b8be889ff1dc403e44fd968a0b544c9409f80c615e203bc077013d123e2478bdc85c30b845a682d5133513ce2ec85d521a9137600b80710c7d1316053817a896f177c0da44b18e821d4432f444b88961f72257c271094717749a244a18ca227ea24fc0cd02050dee1bd8b5c82eb1b340ba4489882e02fa243c31f06620cd47dc447f88fe0c7419790a088ff3f6418b8fbc88fb0c3c32e4477a1e6136c86d44538aa226ba06cc0d922b1) (ReplayFast.packedGroup 6 0x2cc2006d2bb0a290026006803d00660024138800d009633140248033005a10d4251845f0076277c667404b8096003400483710e16470c655851b2391012e024800906e21d143a986f0807b00f4655400d809200241b8800d1b76014a006c049001200cc13b802f06e200b400683690fa617bc02582a702d64c94034404b805a002401982770946162c2c4848702ca15cc388804906e21d143a9804b09b601440b58de480a300b41b487d30bde1774017826d264a13a46f480791ab100362c58589090e05942b98711009200240198277005e00b474284550bb608ec3e8888d0d261b64006404b8cc60142024c4870f320592019ccb500120dc4104820503f2163c190811302e2062401984290e1627546cb8cf101da36744aa8da08067038400640098066012467880f1001100ce0248033090e0594025806d01ba27b2078c1130819012e024848702ca012c08989ec809703dc024c049007b1c2c66280f1195e012c65a802d198200f43e982b905c500f601e88252581012e26d84d119ca36a466a404980660034024870b005a16242c6804b01e215040eb815304f614343688d2a82a7364c016848702ca16242c6858b0a1a15cc36886ed0e220d6c6dc404b801a012c019802d02d606142a081d701c209ec68b851681c300b46c985d50536369c6d48de71b720e1c6c24069805a12ac74285dd04d900ce0348cbf1b1203847148113001a00cc02940e1805a10a4385800d1c5638bc68180e1003d01a66c48cbf0b1216346a4806d0a1a05ac0a98e2900d2098c71e426d805e34c2131c02d001a17c418c851682a71c2c0048d0280d3121c0b28de91c66198c017802d0b12162c267860d00a2098c413871102a61e542bb804f03a6150c034406d8da200bc016800d009209ec695403b99ca33542678cc4806707e41028189006601246d485890b1a00ec2ea806d197e335413684d106221432036c03b03f208140c480490b121634025826f0a1a1b448d488930bde209403683e902e21344719440d890e27b40b2440384a2009a1c3c5d90a890c762e086ac84c700bc960919304c50c668b3826286231b4493d8402805b0c64187848702ca00b46608cb519760cbc65781071e8603de0048caa805b0c742f8800d062200b407b840d03ad03de18e80f706220c6418785890b1a0cbc72986ed0a1a11c40b585e304c60e1c721402d801a0c742f8826f009603dc18883190b1216346c28da7064200b4376850d096a05ac2f1806d1b260e1e3ca84d1104e0fa218ec31d1b72398419783191c4635e4083830f090e05947a180091a690c7618e838684c700bc026826300d90e1e6c683351a9e0c44187848702ca002468481d325050c76243816506620ccc69d800919e2074c29240f7894a36a46f480f686230c4418e8e3d1c4a0cc46c4431d86220c6470282050ea617c411f836d112214aa18cc31d06320c5c190c48702ca16242c581d700120e1c678431d86220c3c18e83211c4a3984243932102c9153650a81210d650c76174831c8a4b0c44187852502810c762a6831d1b1915366a78311081a3892078c48701e20592238c6ad0cea3822188c4710be20c441b8852a86230dc43a98205047e0db4188847188e236e41938d8c88e30cac1918e6086230dc444884711b0a0c446c6454586423ec22a1cd0301c238ba2a0c541007600c465745419aaa00b4662452b8a5615046a483231a9d1506194832f1c4914ae6c48d3b064a363218ec31d1cc20c5c711431d863e0cc470440f78b16163407b8d83063a35a2163c039058d14962928d3a8a37044c0044487890e146c295853f179514ae243858b183a121c2c5853f179d146e2c48bd08a2b13fc53e854314f113fe2a2855d18650c7676883351b4d03de07b8d791a760c7c6a340f781ee388c18e8db8895b293c53c853f14e9129e2e285bb0c75121e6a5848708b211747378d4b090e118422c870b1a39121e2438ea108ce1c2c68d449f8bc218ea025c04d009e012a243ce6b08c63a82237c00f1c6107963fb81e488ab198c3328e731bce3832229c56b25c1112e8f48c8b04ad10ee352869d035901462ee803d099e0142217c5ff06dd10b6119822f071e476a1eec1b9005e1f2c3e987cd0fee17bc3bf83dd069e181c97e806c8847017422a440b834e1c3496984c3077d0a96048862705490fde10c91cd03a90fc6312903687c7034401343e181521c4a1e4c21903f607541e1c0a30152055a1d4c0af014e070206bc08501ad0e6613a85d7005e0dde02780e50cce4d5a1acc5e10c3618fc25e863a8133020c04c43578ea21d0c37843518c16169c30442eb8be61a6205ec0bd094d0b6e1f884fe85b30fc4295403787e200da16ac3f10da909261f8824880cf0fc4033407d87e201f20ccc3f103310b2e1f8862885930fc435e429187e24892133c3f10ef909061f8826681ff0fc407f40f987e203e20d9c3f1036508de1f888e684030fc4100420387e211ba064c3f1019107ce1f8923683e30fc490e41ef87e247720f5c3f10d21077e1f881de81730fc405c415987e205620abc3f102ad07061f88640804f0fc401341ad87e2173a0d0c175074104f6108813c832701d421140eb8b9a03aa0bec67b06ed04562ee811482df175c0d6416382be07c2037c1a100dd04fe329844a827b1d8c57a40eb8d8e192206dc64514fd)))) (q (q (q (ReplayFast.packedGroup 6 0x81c07942a58112034a0eac21903a90a8e31f86fd03590a6616486f082ff05fc0c1803284ff04cc06442778a261432131c4f7085507ae67b8712837710ac277850c81eb3de407180df1e51012e11f807500960d9407881ac803b03d400e90d882431d2439f86f0823f07440e58032818b2fb41eb8a6680ab177c02a40b3a1760cd47df401d81ea0072018c26321d90076874845d21c5005e3938078800f02cc3858031051206ec09082af003a068c0598479000e047c155842b1b960e441c4835d002e11cc32f876d018a4794905821b087e0f5c1e88b72818b13bc32186ab076100c60dd80b308f2001c09082af20263c0428c865b003a000c15581eb08963fec01880c483d716dc2df85c105b613720ddc0b308f214640038121055e404c32d801d023e0aac16e82890c7a2f4c062847907f2115c231842b201606ec8084121816611e428c801d000e047c15581eb04fe09dc14490351e0e0a0423c90070242372c1c88389071e005c32f876d0eea0a94816845705521aac81b427f83d6001c81a8f07016611e428c801d04ee0a0423c900701aa0a6409084eb1ff907ae05984790a32001c81a865b003a047c15582dd051218f45e981eb04ef1c2c81441eb87f2115c231842b205a40cc0ddcdcb264e186c6e18c8d0e560e441c7836108f6114c03540b381de0072018c04d0bda0a0401885d5037502362db825a803b0aac593825d0f6e02cc15e82af000e047c144801d08f20234062c70b201102361578479201a3c0407282ab164e0a243db83f90856372c1c8838f06c2005c32f8775131e115c231900b20224c9c30d8c8d00d500767b08f511eba3b948d7861d0032007404682a305d6197c39f83bf21320d7435880c51b963b8c7b18f590ba60dda059c2ab164e001c13b8d8b023e40bc783828901ca09fc8148041110602d4059898f205a020422c81eb2066372c0e8835f01b909fe003902f0556047c13b8b270f6e3c1c14483f90856372c1c8838f002e197c3ba827f205a0a96993829b882e143213fc0e508ae263a13bc8890556001c7aa82b1200e187415191af011a02241558b27000e0ac480382a5023e40bc07181eb0512372c3348cd283d7001c817902d20561214236899083771e2430282d10ccd001e0f582770376035400341c586ba372a003c289047e01d412e82ad0572047c15584790a32423c78d85d7005e0e648438dcb069e0e441c4836106ba005c83d827f10ee02840e287cb0b5a001c3f7427f863e09fc84887230e4e00ea0ddc1eb04ee0a2412e82ad0572047c1b882ab0f6e11e428c908f1e360e6407290871b960e441c4838f06ba005c98581bb20f6197c3b68775053610a4842429b84fe128c4c28603130d09fe18f86ab212109de15682b905562c9c16e80d50cb211e428c908f1e3609d42eb802f0732421c2759059009a17b49aa41eb85760ae408f82ab0d5e3de47be91af0c3a006404682a301de3bac59387b707320a241758f770cbe372c39f8cd2823f047c171816188f203ba092c32d206d0486815856902424c9c816412188ae17549ab846d0766223a08fc28f04ee047c803811f206a0ac47aa82dd0cb2049400182ab02421b443b8850706a21cf432f807d1882223c328864f06ae19cc414850b264e0b2c34190310e162bb48168c67205208540f5816084ef0ab408f908f05ba000c15581210ee21cf432f864f0c9a0b2c31f412185360b7408f812502420aac00b880d04ee197c36c8a3f0eda1dd46338c410aba0ed40b0411f851e0c6416e82af0572047c090901304fe1dc400182ab0e7a0b6c32f85c10b8a0d5c21d91a50cfe2a8218cc2af0572047c80982e3101a0b7415c82af023e048413f86d904ee405451f86f90e5a2ad497190110ab63102188c04904b50b8e147829a823f000c15592390c3a0a8c08f82e306221dc4381862f059200ec32782ca86231dc4155873d19d90b8e08f861d08f2048414782ab002e0af415c880d05c601c4676411f8556187415191af00320b7418883190e061dac31d85b7023e0a1c034825a86330aac31e431188f20aac30e82bd02420ae43c382e30c750bae001874b023e07bc4f2851c85c7177c7b086d91ec50a6e1558b268243048415c82af057a401423c8f5284ef09dc14d8003101a086c07780a9014605641b380f30192041c17a864b0fc62bb2153c107004d0a6e10d82ab05ba47a42db85bf09b909de0018165115204dc1e491bc824b0484138827f2069048681082ad057641fc23c8f6a823709dc08d8951024a253208dc11b0242256a13bc957130604644af426d87ca0be406e802680ef092429940358576038c01a89b3006a01da131c3351fa508ee1988317215d082e124853882bf0144959411182be0442104cd37024d016e23f83f11f39015e02d80570065081613d84a283cf12340f341f9803a050a029c053038e00ca0f5c45d0a2105b60b681eb1fe613547ed41eb8992132c7f0416d82da3fda0ebc451089e188c29b41a7834e0f041df913719ea0fba0b2d13f15410026004842282a700241754145801219e207bc0090ad903c6004858081db00242d740e18012294a06ec00909c9021e00486fe80f3002435f406d80121cda034c0090f1d014e004814480a30024202404b801219f2024c009237d00f600481ea807700243ad40338012082a016c08706b2) (ReplayFast.packedGroup 6 0x11c32880cd23e617a41c38631000a08cc31582b901de0294055815901d6011c2b484eb06da0fcc1d1826705ea10940f84047808e018400283870c5603bc05282330156056431882b901d601241b64061870e03bc0568047000a0d7499380eb0c6208cc315863305b61704180823704be018455a85b30afa0792023c005070e03bc05282330156056404e809f008e477a04fc09d01de4c9c002835d070e03bc11980eb015a18c431582b90c66164c334801b06060bfc04f823703de17f412f85b3156a0796214801c813b03bc1c38005046618c431582b9013a0bd417b81f104ce07bc12884210bf902761c380ef015603ac1d181a3058202b419b8633013a4c9c33481e50872233c29d85790b660a445628aa109be2afc4f188ef08190e0e8118531217d0a4655a84710809056e5f683d514cd03ae002838701de02ac052800302b202b407583890722056c0d184b105220dbc127824d04ce07c41bbc4bb02820442148c3890722232a075c005070e18ac31880ef01560294075800304ce0ae4127829085bb3604148418987062faa0adc005070e056c10f838f085a0624315863106ee011e0838592800b011c002828e808f0b7402343b397aa1a245eb4047808e03bc1c382c103cb19a41fd41b980060322037c7710de1011e0028387000e035403780ef015a011c0b284390b66408485c8f1f0bae111c85a91410016418a023c30f070e03bc05580a5015a01bc002800701aa0b0400184390b6606e44548abf02ae0ecc2be800d008e40cc04d8f2a8373408485c907f07e23c7c0dc8dcb0f960794831413d8b662b1451f8abf027a2ac203bd137058501be3b88005070e18ac31880ef015a029400182990d06000c3b883db0cbe01f4130864f0ca2187c33985b30afa1c2c00e807715962b3c559846d076a2d62002c3870c6600140378533051101be00292e3070e03bc05280ad24ba19a4328861f0c62000c0f784a30b2601bc2bd44a3897a00121fdc1a30781001600283fb01dd0be617c83ba800b0014251821f03460ab419a825f157d128e334838701de0b040018631014a02b400283a10ee20b6c32f86510c3e128c566857d0e1600745e844a389460ef225ec507074105ee0bd9342800b03bc00283fb897a0a221e7c66116bd0bf6291851e800b001416ec633070d076e5d78a63079e2f5a002c0030009018e88382dd21fe05b2006c591256e1462002c3fb043e482c29b8591070e03540778005242619a42c980ad0e164c9c0318579001a0ebc0c28253073a140c2e082fd061e12fc35381da8a6f142c1fdc3fb074114660f485550aae29f2252c28104e6414a1fdc77106e20e1c33483db01de068c12f80ad05820f044f18ac5157228fc2d983fa86b7129487b835a8a1f1e9c5834387870e112e003850e870f0e1c147844a8a2b2744581444b8a3203bc11e844a809308fc03a822f0ee20f6c33484b108e6012437886750da50b2e165803a88a714ac57543878a3208fc03a8387043e14dc229838f034619a4188859b00d9114e28c83870a2a114c11e4537847e01d40d18056870f14642998007070e143e3b6850e8a67088c27d920b01de1c2c0d843878a3214cc29b80ef0cd20e1c8988479077a001c4f38b03160e2bac5848af90e9a23ba1c3c5190cd204b40d180ef047e01d43b88391070d14de28c83a30ee2197c327844b01dd14ce28d851901de0e2425ecdcb1471114e156821f242603bc25e876d0cd21c2c229452b9a7e2c2228cc519000e0a2454a4529879e04f2292d01b208e41148068101205d146e28c80071529146612f825d09d6145e51c80ee8a2b087c8f44511814602a40134021800e0082287c0210cbd13de58c907689d313ac2154139826604ec0134131827204c40134385960e0e144f3443b8c9a193c21d835689cb08fc12a84dd80ea012226acb03160e279c584860315f912ae58b89fc894b43ec87b8f8289470bec180839a857f40cc795827b21e10ade7af82b720210ace15f82b31ed1121e9618a4288ff0e6452c41d98006143c0ec43cb87962962209c55908250b3637282cc87e342d478f9021003e42e215ad08d1ef60ad48194297852e0fc47ab44738ee212c416d85df0de10b36078843a83b72ae40ed82cd05290d4667b9189232e0d42238cab709162afa22cc46708b2118c7bf41db95720a547d281db0cd511b622a8c2f183e152c53d44558b0e12b2219c45508662b2a22ac4551482154c52144558aae14a2229c42b02a60eba219cadd0a9e291a211c019084d104e2b28a46880b4ba455043a7819a109a1c0c3a7080a0e0450b4405880a2dc2206cad5259e2b7a202c38513ed0fc614b843282cb44fc0b243ef80120c621f4c53f15210dee2db85c10d4d05960b2837b16e10f260b386cd05e60dba1d9c21f0366477a1d8c3d716e50e661e883d314e10e1e0af831086ef0ae490b4369829e4c3c95f41b3827206ca1b2c0f10c75026601f809886b7115c7c4435981ba02da1a8c009084d021e04391b2869f16dc036433580ae094a196c04900d90c8615c803a863310ac28089fa823b1b0c1c6811c85d70a146d142e389ae05b216ec16d09b6441a168c6190e0e06b2165c4130d9206b215ec999131226745108952857708544a942b98d961b1c0d642b1a0de12643c040b181c6039405842af8dce1bbc01d42ad83ee)) (q (ReplayFast.packedGroup 6 0x5641b74169855205a208ac1150bb6175c8844487a05e0b9c86c4169a06e05a486e446988d207a60f4847c884b109412b447d857e40cc29890da88ef11dc2b18561159d11de524855f148111b62f590f286c70d8c79784cb1e6511662438ad680471154011846c884734dc0938422886310c42a9855714b510c652e856116f5108e1de83bb0cf62762209c4771fad104623685470ac22a3a1fdd117223a133c87d43f788220e8216dca930a922a3a0f4c2db03d10c6e00786d685c71d243a882ca851b049c69b88ce84ef054c16a426fa126428c87a810121f1092618d8a22808f011c82a8317216108263a487510eaa0b2a09ec209262900c601882e3209a0ccc7d040f783a2072c07b4123886244047f884cf1fbd035e124853a812f048c28581230006025c2a8828d084604f40018123012e1544211828d02d6035c31986ab04c22a8423e8f7321863c9c81384f30c8d035e091809704ee04d40028551051a19640e988bf0c66035c148826f03e6157c56242778aa2025c091800304ee0fda1ebcacb0afe2b220d5c1ab14c504f609e8164812f0a3404b4221a17e133c8654097812e18cc1ad413d80060fec904409782461424130828d024604f400284b1241215742738967158a2afc51f84130932025c2be8f8c83232c0c60283d714d504f6002926f04c213140498123000a000c146852b0c5618c42a0843b158a28fc09e84e7022619dc291856512ce083c3b18499241a1b84558819108b104f62a08261051a048c29582c1239a088433483c10279150632c84c50a560b04130828d04de048c0028291256e148a22cd1e115790886110864b08b20592262c1230a5618cc2a04423898a108a2a2d3150e1a049a07ac0f501c6039477545418a1215f2291c509157d131609b827688770ae49044423826e0fda13bc0af014e055c8de42379fa640bc86c85b521cd048e13b8507046e18c4146812304ee1dd400184b100fa22a46828380846f09dc283828d046d021e0098086846f08dc091432f89ea145a091c54504ee1dd419781230cbe193c328861f09f6108c215432f84ee1dd4002865f0eb2193c32884fb0856109c582821d0a4648ea09fc13f08450bc6262854b028207342d24299800e279a13bc00304ee1dc414685510c6218cc315829908760cbc1b982f10cea32c2197c2770aa210ec45f862b000a000c3b8863105320a3432f84730ca219d41978aa088771dc4001843b0cbd09de2a0828d04ee22a22a0c5410abb22fc1468005037e259a2a8c28d06b5150623c86590aa242046e385408aa30a3445f842b000a0a6c11642c592da25644b7852912c909be1379067058a420a29cc539269d152e0e992148a8b0a342a1414d829a25722a1c005052109be86090d31e4609bc8334541a19e42fc8328f2104df1754137453f960a095a29cc793112914de05780a705b914ce1a493330699092e099803c8473092c11c437584960a421b9c37306e914b60e980b48787000c1e1407980f21ab2295c0050169148e0e580088a2f00ec0a986ce86f30cc485b437386e627dc1bc8b5c8403080405d40b381664082247d1ed03b90fa6336855507d1056e0ad8b6688d3299c3a78bec88c3111426042e38662374a018c031205d0a4e24d87f48497092c24c82e28497123c4cc409d8526092a030c061013a11a4230402380462a0a24bc497091a2e0a22dcf4508b63f4226cd117212e444408090aa80b716c402d40c5818a2bf2245d0d721b2116c7ba40e785ee039a23ac7270e460c82234c46908e910f60fd843c86eb2a741ba89e282db122c58e406386ca18f2024c06302da1364024437f953e145c55442d785ae2a821bac37f06e9147e2ef80f10e4618e21b9c37f06e6280a138c00704e10b5e5b782d7166509c61388168885b1dac37843ed90de0fb42164495844e01e2249c49309291466376852d15a1145e5568529147911867c0846121e9124e83789a709263052248cb7516fa12445bd431b86360cc480d417982f2085465e45058bae295a27fcaa91546124455544fd971e122c5c2444d889a2b421c0c38113c61f8c56144dfa5be0b0a26bc63505310fb643783ed09ae449226ec76b0531136e3b5872e86430f9c19044bd8c5a0ae425bc06501d9128e2828ab8892b26946098495186911c63b0844519b5117e37186e901e22b42166c6eb059911661a684b7068d10b688484d922090d962ef872706c910968ce83da882305d4286440d8b6e1e42202c5c508210ffe5ea8bd30c022ad21fdc6c70d96099a01ac45b006907861be81e0870f1d7c1c3409b800e026a1ccc3990a550fc62ad84fe81f31b3407c42118422454a1edc23f09b90ed622b85f6870f0df43cf438583360ffa137c26f0f1108e64c7823917a10db60038af886b700145934237800e08da163c30f067e3eb47d2866b02da17b4163432fa25e08b61168abe860718c4001826703de17f2171c48b13210b6e0068c6915050a462d58ab484a30cbc1988fca81a7034c0194237870a2a520f9c4fd157103ae87690d909b63f4a002c005044613ec909925d0ca227ec28b404786620c6c80e400581d603bc1c38005015602940018159008e18ac31882b906de13ac51c4195980a06545e841e59e6a09cc824409f800607cc0ea409d80c244447c6845f21f5018622c835a809313341719102808f) (ReplayFast.packedGroup 6 0x1ee144807b226208ec16b407b804e1784385807b09bd07867f69119099a447203dc389004e17842038289047e004c007823b06960ba48c5820b0ede0d544d486b3142a2e2c0f0807a841708fc03a8310833b361c0ce820a847736ec01342318eee143417184f883f3019c06b41e98ede4b820f1c33d08b10736160879d268500ae027896b0056169c20a878c836330e42a78c80833326144c3895b0a5225fa036c06d051105a60b48aa882fb3fac05c811a82033f4c7da8fbb1fce04047f44169954a258c5568a270aaa17420a8d14106f61a9c286931b119219bc27c41059e620b9c78640b99f1a037c79a4057876e0cd2013c0270a1202e401380570ace088c909842b09f60e9c079405785c20a24082823f00ea02e40ff8057089904160138105044613ec90581b0820b009c082816906e2141c27d91310856102434791bb142a1acc61d805b0d1a1adc0a884ed05e221843ae89f882d3009c0b4810501720b0c2ca84050ec20dc428384fb085644c425f84090d1e46ec50a854d0d6607240be81f9131d05a608280270a0e44c40a082d68217111c87040b98172009c08585070745042e00180b9004e1dbc28383a107ce10ac08587230331042e215800309f61dbc08592e105c1042e316863505720f9c3b785a30e4a03b411d810b02a6138417b83ac8173009c28380030ede18d4144823f00ea017c40d824f06c202e4012803a80bf04141444027804e0b04077805e828712dc395820881231064786405f80be02440b482e10a161bb4144839507221474007801b080a050c183416985c20094048c42b00be009c160816919b602446888761226e1c3420b841b055e102c0a3850c82d3017c013861d05820aac2158ad105c20a240b483911b9505a6215825d051201340e28dcb071e143420b829302d21a3a0a3c9f1013e15f202fc0270c3a10ac0a382e10eb21d2c3a1828900be372c0f183dd0561051e013823105c210ac31a82891ba20b942fd82af05aa005c6e581c5071e1314286410780660c6a073c5f909f1015e2b382cd1cd9009e01382c301ce015c05681070512097c0e6857d157211dc0a386ed1cd9051e024814708250736056825f051202ac1a2833f030a15f418581a3077616cc55c847708d9051e21185b281cf009c1618003012618d4316805700ca051c039842b01ce1bb439187270d3e11d427340e78586009c083828900ae051c21580d505560d2c073813d048a128a073c00301ce0bd416a842103e1051e013805700ca0b0c05680ab020e097c144830f00060aac0c28345067e0c2c15681a3085e051c6e180bb022e10cc1fd848683331a7c13b4057820e015a0c9c7230e4e1a7c1244111847e01d41254107804e0416026842a81a70b4c1c58252809b0cc42754027858601340138289015a0b8202bc28905c100f60c283a307361b9c0834027858601340568027007a159c202844d0e2e0b5a01ec23f00ea02b4053803d039a061402b40278586013405680af014e000c31a819301a610ac2fd805f09d6372c0e282d50332009c1c884bb0221034e161804d015a18d40c9823f00ea029c01e81cd00af041421584eb1b96034c02b41938a16061492a823f03d21c9c3568193004a0b820f4c2e10d1e0e3c746805a809b01340f4828904be0cdc1d186ed0afa4a0c1464337830a15f4226828d95720ed423b841283d30b0c026828d089a07a417e8d370af20ed401f8da3066e04141dd41e9809a10142b3871705560134226928300b615f420881e8860f0c1c16bc05b0d1d0a36281856708622c1412d838f04ad056639384950d59013614682c3088602ac052800305560b5c144825f07460e6c37686e702b20dbc941804c85af4a0c16b842b0006017c6e581c50bf6068c0f8839106ee0b5216bc3a307361bb41ae805b05ad0a360c282c30006110c05280ab02ae18b431a82ab0a161154144825f073a0ae41b784b5009b0a3402684a288ab140c221843193d606c2208c4310825008e22a8022852f0a5c23e40238822008a221c62d0c6a0b0c2218dbd000610ac34782e1051207142fd8dcb00b60b640128474888710ac170843f85120e3c6e5442f897a12dc37383a08833410c221905287c70abc28643dd85120e3c18843cf890a120c06882ce86ab2e2c50a91bb144201ea140c27505020d521afc0df1ec5082e8db8d870b82082a158c3910a190a6e6e5842a81a70a2411f80750856106408a829a80af015c1af80d28527124c1588292876b056c17e842300910eb616a80b90d010cc61c48dca822b0a241c8806c8117022c5984107822a050c0ac810706dd0bf619882fd087d0cc61e7843e85270a4c4d8848d0f01033e06783e2863f10bc1ce4297a1de3f5c26890da84930f6c16a41758bbe05d4176867326360b5431685f508e907562be89f103a907e60e482970492122c19881f88493119422b84ca83ab06140ea41c984922822019c1cf039200ca11dc72501da054c32b417d842608ec0a8916325b9042e0be86350c5a15ac1908481021508ee5e6849b17e507e618b823b076a42920b4c249145205a41d6831f213d045600881f8809b3eb40918295013a17b4026811507b909167d68123052a091404e44e78596145a243c4870a4a14c413744bd87ce18d425e41a1867e04dc0d044cb876a3e1a262c4f509de107434082d48553))) (q (q (ReplayFast.packedGroup 6 0x8e415e80f510624b9c3e8881707b1015e11c8ee31f423be47f1804f01350116318862b0006082402b843d008a10a427c40578c6218ac00182090752071427c40458586077421e80450ae6273427c9137083a107c0fc4033820236ec019850909f64974215875909420c6c02c805d020e48ea019cdbb002600cc02b80931c4e485404180811a5205fc0c280c30691015e08080330afa36ec009803d0586022405c83e500c206140c18349012e0bcc02b4061858636ec286831b01be0cfc238806081bf025c58c8252817302242be82ab08d205ec2818185069210e426182f48113017c14740339b76004c01e82ab026e143405c8033074222a4094403381720404318862b000600f400981370a1a08240198111034214da019c003020218c4009813b026600f409b850d0066363c1e48ae908060b42019c2c3007a004c09b850d02ce0f9c05c8dbb2686336c044803300c3018414840b98202004c01e81370a1a18c43158dbb01f20a6a04ac41d04cd01be4a9899d0e62267a01ac2790171004e01a810102d21424318803d0a0602543858dbb080e10a400780110026051c0ee80f7073a037c08f805b061601bc07182bf0982102c17e411f89620d7412f830306020b12071c1dd061601bc0f082e701c60afa07bc0b3087201ba04ac003020218c43158035029a00f40b48187073a0ae40c081850a061424334842b012a0b040ea817d01be01241f684c30502016c0374095873a0f9c16184eb063e097c26180090afa0742004c1cf13e215cc08f8009012a03da0a6c10105e200d60b4810104ba14243188503033a1c2c6dd840708520a3c161800f0022004c1c781d5269600d4328817322b500d60be80df03aa44dc15280e1006a016c1db8304806b0c2c01a84c123c20bf407a8198806b0784173803501c7038c0a641738586120c9a181730ec106760b4828f071e0a6a0cdc185051d05f60c281d503b905a60b4803d07460404001803d02d218c4144817d09f6206c92e9131049a1284101842b0e16101c161801100261184310417d800600f408081690c6214340ce870b1b76101c214801105860404144866902d200f4001839f2262093c176805b04ce4d0c238830b09720efc2b981fd033605f48ea8238833b0a2433484b1056e10ac13384ef22621a020b4c101007a0a3c1c082f10e1636ec0df80b30872258a094c439085613bc20b822d01f501ee012925c80df05a45b8403d807a01bc319807a807b1b441558003048a0c24318862b0ee2141c01e870b1b76101c21482c3001e004403e865f0b821944167862104be069c1168573025207740f1403d848a0c24315863100061dc428582c90a0201bc368803d033a197c2158651063213ac02e81f3071a0d2c15a84c3058e2ae20f9c39b06de097c26181d180922ae20e7c04903e50676184862b0c62000c3b885070afa27c42b9807d0cbe0b6c2e08651063207440d38019268500f6184862b0c62000c3b8850b0592140403781cf007a0cfc03e86690cbe1a04328831900320c6c228819c807b091418480030ee201bc32f842b0ca20c64275800f0079073e18485070afa27c40e782db8ee2197c215865105b50c2611d806e848b01bc11d86310ee20c24334824486170c2c5c38b910abe2dea185c30b16ee15545bf430b8aa615645c4430980de08ec3b8850122b62bba158c391053501be00182b10c6218ac164806e860f42ac87483172091070e1d081c307ed0bd623b85b308d90bc621584eb012d0b9622f8e6c8253442c79a90490252446a137c5530a8e157c640422f8c5a1cac26b42258a4a0b94112826e82bf057c237407f87e201fa0c9c22f03250b5e16b874c81a3034493642a784660a9a16dc75907dd05de1be817683b3086c0ec426d846609b2025c2330095069e38681a680a700fc02940378bbe00da060c0c107d20b6a0cec19d0b7646da174c0b30fe6405a15bc42b0bf60a2214dc29b05110ad6215914104bd04ae09582b705690b162d980f505890b9e7a58f9509a63e4a172d0d9086a40ba171c3d1078a2982159c453056611fa16bc3c507a62ef2159c3b108a5046e0df811b029a3efa13cc0e501c63bb20d5c1ab15f109de12d8288835f06bc05a9255061908865af83cb15d506c63b7856b04f104ae15982b4820306c43db40fd8b821b1c36940fb8706088486840398a4a040401c92e70fa61e9409580fd01f642a2128d0710b3902ce059812584ee09440928f9c84a30c9c1928fa6816702cc128902706663e6a104c74104110ac614782e085270a4c2dc8327065640ba157c4e904c106c60d882e0852716e41bc9022851b0b441e0427786520c8c1958fd884970d8c79d41b184760a3a07fc2b901fd01fe2e381b08087004c021807e8493320c1d5424587220a2420383db164108ee01385e100f618dc30e815b8e160b0a03dc07b004e1c2c283824504760774013807b0ed61cbc3808ae702b60b0c3b080230852142c0be848305250916013870b004e178426f80270e16009c2f0807b000618b416484070586003c65b80ed05c20e4428e828882b701ec1ca82e081bf056c07a8992818f13ac1e74035a0663dec87990e50bb600d204dc23501361f2c06f877b018e3d1a03dc07b05c107860f0911709a63faa03dc027047601ec1c9838f0bc2101c1448013001e096c2e0830905ad) (ReplayFast.packedGroup 6 0xc4c1f085a104da1c3c196409f825a03bc1ac8041053501ae1c48005051203bc0d182c1080a159c04f825b00d61a52049c007012502860038060813f1784013409393ce2c1c0c88a2115e50206144802b226200e203bc07100ee088203dc0070056279a02cc05910f1019e076857509e21842015c2ad0055014e0d1806c805700ac10f8067026e04d409780ef078606e4029406780f600ac056851b051e0e3c015821f01de068c054829b00ce101a03dc1eb00550166435805880cf0d3c144402b855a029c4f5809f012603bc0558003014a090410f80af013e024c07780ab0006029412081570142019c2858509043e00148a38343055e01ec08b816500562ae2033c0030a12024c10f80ef014a02ac2ba815701020bbc29780d100cd0206050809f055e024c04f800301de02ac0528241043e0204057d2130365020604980a1013e000c07785090156029412085030a160aac00288cd228e02bc001842b075e47942db85bf010210ec0b282e909fe03ea057c5c1075d029e38580ee81430a3c04fc093013703bc04bc005004e0b040ad40958e5a08ba018c0310111024e28d828f0512087c0c080ef047e01d406e838f05361f5c07740918e421c54578401fa2363cd4885801f2091022e03f805b207e0882044d02f21d63ca400f90de8107000c14640818b6e0c7203fc399056501ee1b3836b0bf247a203bcaf7078e2932039c7490e7e147a038c2e3044101be248849709f901ae00183df23620a7c2b381ac80c312740f3816d1651017602e8213133101760128a1280b32bdc57d85e71601015e0038b06801b0034024c0090f6d011e57989e7160e0e1c5844025842e0aea006c029056200a401280710012091c01480570eea10ac02e92a705120034030850309de44c40038033008a0db4024824b07f6011c02c400d8052002439f842b00ba0a2412392a70afa01842818263082e13bc89888a7264e022c84d8007006600344b94061887e143202fc57313e2229c2778c9e80bb017c014405981ca01bc4bc40578012091c001873d00f90126255855f165501160038afc8087075c29a403d8c320cbc078403980b600ce0038aea80530024593400d81620faa004c009051e00a2004c0090dda00343198027006600242ef802907260e3c35684070b82003c13b40359642101a019c029051e0024376800d001218cc01385df006600d41cf83e70e16101c0ad84b502b200442389343236a07f42148484806b064c1444033801a18cc01380090c5a177c00183a105720e8c2ef8193146e0162015d0cd217e13248654029801a004e31982e0801b004c004800d0899004e00680091cda1ad4170800d802600341474013801a00242ef80130d5632c43b8850b0ce219d407e84e506e6025c2038dbb0e16004408d83852685004e0018009001a004c2ef8dbb068e19d423981b480270bc4006c0090dda002400683450d55003600486ed002601ec00980090d560e4c28684e30056177c353866f2636097415580330852101c38584f9005207740fd800d07be00d40c6809121e2042c79540338026002402f86aa8057000c00480130bbe4c6c25a862b00f6010c2be40138012004c1a287fa8027004c3fd8008802700241a0862b0bbe000c01587750a124974258807d0ca219cc34e8013074200cc10e84b30ae241c41288039015e0aa2019c6690eea00cc2228148806714241d0925d0c9e1dd4001807d096200cc2bd81c3007313ac01e84248067000c06b81fb034a0fcc29f9342805700ac33481a900120d04187862b0bbe0aac00186ed2636010c0ee84a90582029c3858243085613ac12f803302d6170c0fe8103045a00e4112823704de1362021c669096215cc4f887bf0026498c32884490cbe01ac04f874701c20604057814b019d00ae00483410056111415085790486010c33483bd077e0b040fe80350206259c1ba81e4808701fc060402b8012177c155802b07160e5c2be931b06f6010c12f85b312ce03d455c870b08ee0a5a021d14104b200f66ee842a805700241a0802b00671bb41fb402b8afa00241a085df0556000c37681510a1a003498d817508520a5c0c685b3159a076c24c81e48027460403b4009801218cc0804009802600cc1a5834d020218c401e800300121dd4284925d0cd201f43ac82f707420a2414d8ddd062100260098033069a0d2c18781010c6200f4155800300560114281838b098600242be804305f6102c0118049080e10a400784b101a60c0a024c04915721294082404386960d3402b870b080e003c02182c50b8210dc12f4009802600cc1a58003007a040401580450a06130c1a68181043205f4385809300e619a4004842a808b0d2c1a6862b0c6214341d0820904d60bdc04a83028057004c019834b0202196401e800304ba0b4c28684e3008a017417d82670bca10740068a390afa0d2c18782ab05863b8c1db83b900560184093846b226e486a006c00d0329018601a8091046a1f2c3e6877b0efe103c886910f0ba61812015cee30afa4b4c0118035132602440f082e701423cfc015910c80bb04040228631002600cc542834b05564c5402b8059880e0044385934280af15f40248468808b00f400982d30a1a138c144823f00662a1412e834b069a040415581a9008a13bc98a8545027a0e9414e81cd058207d48ae830f00ae)) (q (ReplayFast.packedGroup 6 0x166056851b000e02c406580750006028c054803100b20a9c09c831515d501660b080ad0162481c026807b042a00b4003925503fa4aac03a83fd0a7a01642cc40b1843603ca03ac21b2416481c07780ad01f1014600180fd00a21a6c391807480a302c407e85df0ee21b8c028863e81fb1c2c00285e9001a0d5a05ec0bd04a903e6003851481e336ec0ee40ed949a083c4b940e78232009a03ac075021502f603a80bc810f01d4043409f80ea027a018c0750061019e03a8066807b01d401e40dd80ea0b92069c075028502be03a810480f301d403c407380ea01ca046c075096d018e03a806280cb01d4165405d80ea0b3200bc075002d016e03a815280ab01d40a2405180ea03c201dc075007500b61b6802d01c22f5a016c05b0e221014069805506da00b4953805114c602b402d80ef01a50146388805516c60ecc02d80d30056282c0d4811902820372016c05b01a61c440ff816100aa2f541b6802d015e2f4402d80d30056282c1b6808d14c61c440ff816100aa2f543af80f901ce01745d7805100ca2f2a073c0ab0446032407940af8056282c0468a63041a1d7c108852910fa2ebc07c805d02ee07c45ca824d07120fd202ac05500b702c41b6405580ea034c02a836d005a038422680bc80ab1ad4016c5430451009e013802d06d9009e0738fcd005a002400280271f7e09c47ce404f82c2056a016c02d001203e4016800901aa3bd402a8f9d000e0fe42ee805b015e002c0278fab1f9e037e14784ea805b037c7e9802d1fa2115c02ac70b1f9900b606f861b005a3f3402d84631f7e3f5c64680551faa037426780b3095e3e7206fc07500423d147e9810708ca119c7e68fd700d6037c25880ec80b7003477a805b1f9e013c06a8fcd1f3a1774057405b80b60034002802706d9016e03a800d000a009c7e6863d022a3f4422e80fd00b5045603a80050c7a00ac7e9846508c63d147eb93271b8615ac392841708f60f8a088c0750e5a0b92087c6d901b901d603a823f0512081c0fb80a101e60022085c5df03de0512083c45b1fa501c6155807080bb067c17c4025804a0172082c115051d01e62f1807882070df41b440fd8e5a3f5a07cc161058503de38e89e081d30a241d140e18c66038401380e78e16038e077800881c30a3c319822881bf17841a940dd9fda3fe406e80df01c2009c7e580e30cb604941a6828f155503867fc80e101c6001c06e828f152e196c7f640e39f4e09d47fc40e181ba1e2c6ba8031001a037e77e80df01ca3fb206fcff9000e10a47f284471f4d037606e80b106b503767fc80071dfa001432c8fa7051e03047f284290019012e8ac804b0a25036e385800c81a316fc2db8009000a18da05fd11b1e6a412410290fa817b00c4147408f8056001489e8227064100e6002803880d7186c24f40658dee08340c78563011d01460d58009017a03445eb81ab14c62ebc1e38b6301b60194144823f032601d40284065835603445eb80db06e200ac5318baf078e2d8c032862d0c6a02f400183a1017e0f9c15c806a81b70a3c21c8ab4817f03445eb81ab0c6602f41ff802b1416298c5d783c716c601945ea8bd30eca2f4406d8bc9017e10240db8489179902f65318baf078e2d8c0688bd70356000c351850717a202f431984db0c6a18b416486a3085a08ec01384b70e16462205ec0d117ae1c0425680d117ae1c045e78a63175e0f1c5b18501179604745e680bd1729034e5e98d9f131d03460f68a62819f0d341a4803f0a5a074c0158154810f021c20340c38c320a8a057c00704e625aa000c27b02de05c48b38000805f407c0579061215a42cc13285ed1e3a00bc0038505088102be05790ad01ca3c72057d01f2166001c0578f1d088e13ac85340af815e387c1478031001902be78e901f2166001c22380ae8183175c13d853881731b0c21640b780560022058c005001101860308026815f10a485340a18a362c9a04fc03b028a49940ef4099941e06245b34097855e045a049c009011b02b4077408b8ea21d641b28ae681131bb425a40858ac2156c58f40818c361002036c0270c7901ae07681e880c30014006405b8062146a029c02b0a1900c6077803100a20e440028053043602b40e3840d00d9014e0158395028101460778051006200ac002805305d6026431e821b03a607a4096828905de44c405081c90065014e0288031005602b40a0405180620144001802b00a6086c3de4053807e04b4079827f06b101460188389007e00ac056828906360a6c0468406809b001c58140418446482a01cc63b0c360802018c0ef006202a410d803900a616dc030403980620a24056804d06ba00e2018c05100d60e4404b804d05620a14959812d03460a2400280d5008202dc1ac8085044646c4182805b0116372c28e80bf006101ae04b804d010100c6037803080c3101c14d4051800a025c31e404d800a0e241a5806100d6086c0f580ad009a065c94784a70619013605180a9240e08cc1ca83890056072c2b781270a1a07040288289009a039c12d406b81de01841c4806b000a1034959827680d700149138635080e009a030c34b00d60014119839507120c3c01580d5051203bc0d1812d047e01340af851d04b602fc2db85bf000e027c0308089012614440878230813f0a241c480ef025a068c0af825b0b8216fc111809f01d2) (q (ReplayFast.packedGroup 6 0x4015800508560444007800301ba1c9c391862d03d2016c16a82d9021a005a007c001000a029c088842b0bbe00ac039863d00c6357c02a81e909ea1432000c01f000a004400085e1051e159c0b0802b1b76101c38581eb01660d340078cf704ae020c17e80268023000400285670022006c00e8021003e006414780970c6e10ac149804509d6109c00a800f00d5007600e842a8043014c00dc501000a007c14784fb000200645ce85670036095413084e30c6e1864989802b01aa1ddc454802d0076019401884f1114e008a00dc4fb009614043bb4019803e004400280010ace00ac215801d0036008421391e5001e0064035850c804310ac147841f04ae144a00dc021000a00042b380110856007400f828f055600ac017914104c2045c00a850109de22a407d40158022001400f828f0856450413080010ace007408b8405084e014c00c801b02422cc402f91b30152005200ec223019100460028001080a007c0b081a3051e004401b8417003a00e4989802f00820984029812115420f042994039882e007c01580bb0e861d2c1ab80cb0a1900de00289dd02ba10aa00ec01f00420004147800503fe106c00f8011019a46ac071812d04be010405580a503e20d9c15382ff02c602cc1bf4011800a031c0ae84e8800300840088003003e000457384890c6a18b426e801f000207a40294011804218b4070802b0126007c000816101c6068c385918123620a3c21c801100f60072010c01f000a062c010863d00020162010c037003e00ac0108007015900de00f80050c7a129c00081e90056143401c889b000a18f400f800103d200ac286800706da00dc526808521d2433488d911d037a1b6427b4037843601442638197008e10aa011d0d31e46431468790c0803f026c03a816100c20174001872d03d2004c2ef8161000a0354376840d0c76022c25380810176013c214870b24ca33dc18780370046007c0958514809f017400280810e5a022c2ef863b0dda02840b080790e460ef40098727085600c41c48077009d0176002863d000a39b4033800301a20172033c0050a3101860ad8060805f16ec0174065800a2b142af84a2809f00740164047883e1442022c5bf027d00fe05b819b014100960268007004a167c43e887b115e225c58484ab164500f664182d68063171401e402f861e0ba2008c34d00220a0a010c005013d00561fd80be8023004401f80e28023001c01f8113016200c40c2804f00224a0c009801513ce02841c88371000e2bcc5758afd1612053c19c8520802b004c1b88021000e01a403287b7053200cc0228057005e25cc584875f24ba2c0c301855502f20c5c1af4011814202c41ca800f002a004409c818500620dc4010800702260a2411f80670cbe011c3b6877509a9019e05080b1072a0e2401882df00da019a023c00701da02841ca83890042197c3b68047018901b600380150022003c089813102720a640768102806302c4050803f005633dc01883450282086c00983cd015e1aaa035c6c305b9019e0038af280cb02443e1404f830a0d140a080130ff5002e051800501de1c2c0364001800200ac00580030e561c94033862d0c6a0254286804f04c6019410480d300d606ec4e6808f09c101ae0b087250002092431a862d0056002c001850101a6036489e40678002001400980030e5615d4206806f0e161784035833b19ee035c033808680df03bc2158005094e05843928001049200ac005801300061cac39687bd016602743ab84f50072023403780ad013201c4075409d805600140058013050a103425381610e4a0004124872d0a1a02e41868349017a0a1c1b940018056002c00980d50e5a141c0d884fb044602d42db85bb0bc218d425f842b06a21ef406780b301322dc414a8123013a000408740b58e561cb439280b50c5a004c01580ef0f7a02cc0678032816b001431d80cb009e10aa005c72b0e4a02c405a816100160304065c22300b60104064d2130f71002e058862d0c6a000c04a80b50056024c28680d3001503060ad842a816b002405840398072105c30a400b82820a2c00540b1851e0282056c1410e66143c00540a987ae1614571855f15ad027e009863c804f009c13480f68113002405a400b9f8e027c0038f9b0bba3bcc0728089001625d47d480df1f85027e7e08ef3000e3f247e3865b08523f0c0608f9a811309cc13e8f9a80f72a8451f83c7156101e61a0802b01121a84034d13101d1014638580f08087000c0f74013802601e403480ad00f6010c0288021002d01462ef87b700a21ab203cc069015211e4056872d00f6010c903870b00f2172c00687270bbe1a7c3518003068e06bc07f85bf0c2e012c286407980f202b2034c043000602b439687270e46177c0ee80b10ea2027c0348079868a0a3a034c66f0ea2177c391872700f21ab498c828700d2082a03cc7510e4e1b9403c800c813f08ac04f40b1815a1c8c393807b004200ea054c0ad0e5a02a40cd91c6815b010c0808633089502a602180da814736ec00640138026010c59340138086004a03dc043001101d6018851a80b3048426d404381de02c406581fd01524aac00180c900b2028c227856f008604240ec4059815a00b40589207009a058492a80cb00ea000c051852700b201ec39681d880f7001c3cd81d3027201145758553060d) (ReplayFast.packedGroup 3 0x1001202c2000c0090016004c00080150ef1000600b800d0bc2002c0098009048e00040028003002201f43ae804324ba17a4003823d0032030c0168371001e0e3c14c8057009a00cc01e802511de12644bd400f800217a4007839e8033002c0098009047a00441c480190511005e385800c801f002c0098219007e1424247400b8012004414480170016000400280890022006c1c4838f00fe03d40038a4d12e2253c007897a8037005c11e8019801a178401a40178896000200ac5e100190006000804880230004014400f87aa039a004c001001100360068001814e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31600 : (runProg 6 (evenMask 217) (s31600,get4 s31600 0) p31600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h68 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R Z7184 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),Z4978,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1735 u36 36),(R (R Z5747 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2665,Z6348,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R Z7427 u104 104),(R u65 Z221 65)⟩,⟨(R u24 Z989 24),(R Z5173 u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2022,Z5865,Z2022,Z2022⟩,⟨Z2961,Z6566,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4328 u32 32) u87 87) u96 96),(R Z7756 u116 116),(R u1 Z426 1)⟩,⟨Z1274,(R (R Z5368 u32 32) u96 96),Z1274,Z1274⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6054,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3153 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4815 u32 32) u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1409,(R Z5559 u106 106),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6176 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3321,(R Z6994 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R (R Z7227 u82 82) u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z791 79),(R Z5028 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1801 100),(R (R Z5800 u102 102) u106 106),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2739 113),Z6447,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z272,Z3843,(R Z7587 u94 94),Z272⟩,⟨(R Z1070 u87 87),(R (R Z5224 u32 32) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2052 u36 36),Z5931,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3002,(R Z6604 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z475,(R (R Z4536 u32 32) u96 96),Z7839,Z475⟩,⟨Z1298,(R Z5401 u106 106),Z1298,Z1298⟩,⟨Z2315,Z6079,Z2315,Z2315⟩,⟨(R Z3203 u54 54),(R (R Z6822 u68 68) u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4868 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1445 u96 96),(R (R Z5605 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u108 Z2492 108),(R (R Z6208 u82 82) u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3395,(R (R Z7046 u82 82) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R Z7256 u82 82),(R u65 Z68 65)⟩,⟨Z922,(R Z5064 u102 102),Z922,Z922⟩,⟨Z1894,(R Z5818 u106 106),Z1894,Z1894⟩,⟨(R u118 (R Z2805 u102 102) 118),(R Z6495 u94 94),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3878,Z7648,(R u15 Z315 15)⟩,⟨(R u118 Z1112 118),(R (R Z5265 u32 32) u96 96),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2131 u106 106),(R (R Z5988 u68 68) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),Z6658,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4552 u32 32) u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1318,(R (R (R (R Z5455 u32 32) u87 87) u96 96) u102 102),Z1318,Z1318⟩,⟨Z2350,Z6110,Z2350,Z2350⟩,⟨(R u127 Z3249 127),(R Z6880 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,Z4889,Z695,Z695⟩,⟨(R Z1497 u94 94),(R Z5687 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2531 113),Z6244,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z7108,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3716,Z7331,(R Z139 u68 68)⟩,⟨Z972,(R (R Z5127 u32 32) u96 96),Z972,Z972⟩,⟨Z1933,(R Z5841 u106 106),Z1933,Z1933⟩,⟨Z2912,(R Z6532 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z366,(R (R Z4148 u32 32) u96 96),(R Z7701 u94 94),Z366⟩,⟨(R u24 Z1201 24),Z5307,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2162 u44 44),(R Z6026 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6708 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4763,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1376,(R Z5525 u106 106),Z1376,Z1376⟩,⟨Z2366,(R Z6142 u104 104),Z2366,Z2366⟩,⟨(R u63 Z3266 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4923,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5730 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6291,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3521,Z7136,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R Z7192 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R Z4995 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,(R (R Z5751 u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2672 u36 36),(R Z6408 u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R Z7436 u94 94),(R u65 Z232 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5178,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R Z2028 u104 104),(R Z5886 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,Z6571,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4428 u32 32) u96 96),(R Z7767 u116 116),(R u65 Z441 65)⟩,⟨Z1285,(R (R Z5372 u32 32) u96 96),Z1285,Z1285⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6060 u94 94),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3164 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4827 u32 32) u96 96),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1422,(R Z5571 u106 106),Z1422,Z1422⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6188 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,Z7012,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7238 u82 82) u94 94),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5036 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5804 u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u118 Z2781 118),Z6456,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z284,Z3854,(R Z7612 u104 104),Z284⟩,⟨(R Z1075 u87 87),Z5231,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2086,(R Z5955 u68 68),Z2086,Z2086⟩,⟨Z3013,Z6616,Z3013,Z3013⟩⟩,⟨⟨Z483,(R (R Z4540 u32 32) u96 96),Z483,Z483⟩,⟨Z1302,Z5412,Z1302,Z1302⟩,⟨Z2321,Z6088,Z2321,Z2321⟩,⟨Z3215,(R (R (R Z6832 u68 68) u94 94) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z671,(R Z4874 u102 102),Z671,Z671⟩,⟨Z1453,(R Z5625 u106 106),Z1453,Z1453⟩,⟨(R u49 Z2511 49),(R Z6218 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,Z7056,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R (R Z7274 u82 82) u104 104),(R u1 Z89 1)⟩,⟨Z940,Z5072,Z940,Z940⟩,⟨Z1912,Z5824,Z1912,Z1912⟩,⟨(R u63 Z2820 63),(R Z6503 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,Z7666,(R u79 Z328 79)⟩,⟨(R u24 Z1135 24),(R (R Z5278 u102 102) u106 106),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2141,(R Z5996 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3061 127),(R Z6663 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,(R Z4660 u106 106),Z512,Z512⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5459 u32 32) u87 87) u96 96),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2354,Z6124,Z2354,Z2354⟩,⟨(R u127 Z3253 127),(R Z6894 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4895,Z704,Z704⟩,⟨Z1507,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1507,Z1507⟩,⟨(R u113 Z2536 113),(R Z6252 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z7115 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3724,(R Z7340 u116 116),(R Z163 u36 36)⟩,⟨(R u24 Z977 24),(R (R Z5142 u32 32) u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1942,(R Z5846 u106 106),Z1942,Z1942⟩,⟨(R u49 Z2929 49),Z6539,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z375,(R Z4256 u87 87),(R (R Z7714 u94 94) u104 104),Z375⟩,⟨Z1235,(R (R (R Z5316 u32 32) u87 87) u96 96),Z1235,Z1235⟩,⟨(R Z2210 u44 44),Z6031,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3109 108),(R Z6719 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z562,(R Z4775 u102 102),Z562,Z562⟩,⟨Z1389,(R (R Z5536 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2373,Z6148,Z2373,Z2373⟩,⟨(R u63 Z3272 63),Z6942,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4945 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5735 u32 32) u96 96) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),Z6310,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3543,(R Z7152 u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7198 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R (R Z5007 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R Z5791 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2717 49),Z6418,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R Z7443 u94 94),(R u65 Z239 65)⟩,⟨Z1023,Z5186,Z1023,Z1023⟩,⟨Z2038,Z5903,Z2038,Z2038⟩,⟨Z2986,Z6579,Z2986,Z2986⟩⟩,⟨⟨Z455,(R (R (R Z4520 u32 32) u96 96) u102 102),(R Z7799 u104 104),Z455⟩,⟨Z1289,(R Z5385 u102 102),Z1289,Z1289⟩,⟨Z2300,Z6066,Z2300,Z2300⟩,⟨Z3177,(R (R Z6763 u68 68) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4851 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1429,Z5583,Z1429,Z1429⟩,⟨Z2454,(R Z6195 u82 82),Z2454,Z2454⟩,⟨Z3353,(R Z7021 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R (R Z7242 u82 82) u94 94),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5042,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1874,(R Z5808 u102 102),Z1874,Z1874⟩,⟨(R u118 Z2792 118),Z6470,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3861,Z7629,(R Z295 u102 102)⟩,⟨(R u24 Z1079 24),(R (R Z5247 u32 32) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2105,(R (R Z5962 u68 68) u82 82),Z2105,Z2105⟩,⟨(R Z3017 u106 106),Z6627,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z488,(R (R Z4544 u32 32) u96 96),Z488,Z488⟩,⟨Z1306,(R Z5419 u87 87),Z1306,Z1306⟩,⟨Z2338,Z6098,Z2338,Z2338⟩,⟨(R u63 Z3232 63),(R Z6844 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z686,Z4879,Z686,Z686⟩,⟨Z1469,(R (R Z5655 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u49 Z2517 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3443,Z7067,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,(R Z7282 u82 82),(R u1 Z100 1)⟩,⟨Z963,Z5085,Z963,Z963⟩,⟨(R Z1920 u102 102),Z5828,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6511 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4006 u32 32) u96 96),(R Z7672 u104 104),(R u79 Z344 79)⟩,⟨(R u24 Z1185 24),Z5288,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2145,(R (R Z6002 u68 68) u104 104),Z2145,Z2145⟩,⟨Z3071,Z6672,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),Z4737,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1343,(R (R (R Z5463 u32 32) u87 87) u96 96),Z1343,Z1343⟩,⟨Z2358,Z6130,Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z6902 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,Z4905,Z712,Z712⟩,⟨Z1517,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1517,Z1517⟩,⟨Z2541,Z6262,Z2541,Z2541⟩,⟨Z3493,(R Z7120 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3739,Z7361,(R Z167 u36 36)⟩,⟨(R u24 Z981 24),(R (R Z5147 u32 32) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1984,Z5854,Z1984,Z1984⟩,⟨(R u113 Z2943 113),Z6547,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4270 u32 32) u96 96),(R (R Z7727 u94 94) u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨Z1260,Z5339,Z1260,Z1260⟩,⟨(R u108 Z2218 108),(R Z6036 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3119 u116 116),(R (R Z6731 u68 68) u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z579,Z4785,Z579,Z579⟩,⟨Z1394,(R (R Z5540 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2390,(R Z6159 u116 116),Z2390,Z2390⟩,⟨(R u127 Z3295 127),(R Z6975 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4954 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5739 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6319,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3551,(R Z7160 u116 116),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R (R Z7216 u82 82) u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R (R Z5011 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1797 100),(R Z5795 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6436,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z263,Z3823,(R Z7567 u94 94),Z263⟩,⟨Z1046,(R Z5210 u87 87),Z1046,Z1046⟩,⟨Z2045,Z5918,Z2045,Z2045⟩,⟨Z2991,(R Z6591 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z471,(R (R (R Z4527 u32 32) u96 96) u106 106),(R Z7822 u104 104),Z471⟩,⟨Z1294,Z5392,Z1294,Z1294⟩,⟨Z2304,Z6071,Z2304,Z2304⟩,⟨(R Z3198 u54 54),(R (R Z6776 u68 68) u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4855 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1440,(R (R (R Z5601 u32 32) u96 96) u106 106),Z1440,Z1440⟩,⟨(R Z2476 u44 44),(R Z6202 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3375,(R Z7040 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R Z7249 u82 82),(R u1 Z43 1)⟩,⟨Z887,Z5050,Z887,Z887⟩,⟨Z1885,(R Z5813 u102 102),Z1885,Z1885⟩,⟨(R u118 Z2801 118),(R Z6484 u116 116),(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R Z299 u102 102),Z3868,(R (R Z7640 u94 94) u116 116),(R Z299 u102 102)⟩,⟨(R u24 Z1087 24),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2121,(R Z5968 u68 68),Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z6640 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z499,(R (R Z4548 u32 32) u96 96),Z499,Z499⟩,⟨Z1311,(R (R (R Z5443 u32 32) u87 87) u96 96),Z1311,Z1311⟩,⟨Z2345,(R Z6103 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R (R Z6868 u68 68) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z691,(R Z4885 u106 106),Z691,Z691⟩,⟨Z1491,(R (R Z5660 u32 32) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R Z6232 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,(R Z7096 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,(R Z7296 u94 94),(R u65 Z127 65)⟩,⟨Z967,(R (R Z5104 u32 32) u96 96),Z967,Z967⟩,⟨Z1926,Z5835,Z1926,Z1926⟩,⟨Z2859,(R Z6520 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u24 Z356 24),Z4066,(R (R Z7690 u94 94) u104 104),(R u24 Z356 24)⟩,⟨(R u24 Z1192 24),(R Z5296 u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2155,(R Z6016 u68 68),Z2155,Z2155⟩,⟨Z3086,Z6699,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z543 79),Z4751,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1366,(R (R Z5493 u87 87) u106 106),Z1366,Z1366⟩,⟨Z2362,Z6136,Z2362,Z2362⟩,⟨(R u127 Z3261 127),(R Z6908 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4916,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1521 u32 32),(R (R (R Z5725 u32 32) u96 96) u106 106),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2549 49),Z6272,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R Z7127 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3758,(R Z7392 u116 116),(R u1 Z206 1)⟩,⟨Z985,(R Z5160 u102 102),Z985,Z985⟩,⟨Z2003,Z5858,Z2003,Z2003⟩,⟨(R u113 Z2953 113),Z6556,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4284,(R Z7748 u104 104),(R u1 Z411 1)⟩,⟨Z1267,(R (R (R Z5364 u32 32) u96 96) u102 102),Z1267,Z1267⟩,⟨Z2241,Z6043,Z2241,Z2241⟩,⟨(R u63 Z3138 63),(R (R Z6741 u68 68) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4795,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1402,(R Z5554 u102 102),Z1402,Z1402⟩,⟨(R Z2398 u102 102),Z6168,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3317,(R (R Z6985 u94 94) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),(R Z4970 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,(R (R Z5743 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6335,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,(R Z7171 u116 116),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R (R Z7185 u82 82) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R Z4980 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),(R (R Z5748 u32 32) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2668 u36 36),Z6402,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,Z7430,(R u65 Z225 65)⟩,⟨Z990,(R Z5174 u106 106),Z990,Z990⟩,⟨(R Z2024 u104 104),Z5869,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,Z6567,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4378 u32 32) u96 96),Z7758,(R u65 Z434 65)⟩,⟨Z1277,(R (R Z5369 u32 32) u96 96),Z1277,Z1277⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6056,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3154 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4819 u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1410,Z5562,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z6997,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R (R Z7231 u82 82) u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z793 79),(R Z5029 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1808,(R (R Z5801 u102 102) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6448,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3847,(R Z7590 u104 104),Z275⟩,⟨(R Z1071 u87 87),Z5227,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R Z2055 u36 36),(R Z5942 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3004,Z6607,Z3004,Z3004⟩⟩,⟨⟨Z476,(R (R Z4537 u32 32) u96 96),(R Z7841 u116 116),Z476⟩,⟨Z1299,(R Z5402 u106 106),Z1299,Z1299⟩,⟨Z2317,Z6080,Z2317,Z2317⟩,⟨(R u118 Z3208 118),(R Z6825 u68 68),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4871 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1446 u96 96),(R (R Z5606 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u108 Z2493 108),(R Z6210 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3417,(R Z7047 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R Z7261 u82 82),(R u65 Z70 65)⟩,⟨Z934,(R Z5066 u106 106),Z934,Z934⟩,⟨Z1896,(R Z5819 u106 106),Z1896,Z1896⟩,⟨Z2806,(R Z6496 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z317 15),Z3879,Z7651,(R u15 Z317 15)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z5266 u32 32) u96 96),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R Z2133 u106 106),(R Z5991 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),Z6659,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4593 u102 102) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1324,(R (R (R Z5456 u32 32) u87 87) u96 96),Z1324,Z1324⟩,⟨Z2351,Z6112,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z6884 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,Z4890,Z696,Z696⟩,⟨Z1499,(R Z5689 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6246,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,Z7109,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z146,Z3718,(R Z7332 u94 94),Z146⟩,⟨Z973,(R (R (R Z5139 u32 32) u96 96) u102 102),Z973,Z973⟩,⟨Z1935,(R Z5842 u106 106),Z1935,Z1935⟩,⟨(R u49 Z2920 49),Z6535,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4210 u32 32) u96 96),(R (R Z7705 u94 94) u104 104),(R u24 Z369 24)⟩,⟨(R (R u24 Z1203 24) u32 32),Z5309,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2189,(R Z6027 u68 68),Z2189,Z2189⟩,⟨(R u108 Z3100 108),(R Z6713 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4770,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1381,(R (R (R Z5533 u32 32) u96 96) u102 102),Z1381,Z1381⟩,⟨Z2367,(R Z6144 u104 104),Z2367,Z2367⟩,⟨(R u63 Z3267 63),(R Z6916 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4926 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5731 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z6292,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R Z7138 u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R Z7194 u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z757 79),(R (R (R Z5003 u32 32) u96 96) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1782,(R (R Z5752 u32 32) u96 96),Z1782,Z1782⟩,⟨(R Z2673 u36 36),Z6410,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R (R Z7437 u94 94) u104 104),(R u65 Z233 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),Z5179,(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2032,Z5890,Z2032,Z2032⟩,⟨Z2979,Z6572,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4470 u32 32) u96 96),(R Z7778 u104 104),(R u65 Z447 65)⟩,⟨Z1286,(R Z5382 u102 102),Z1286,Z1286⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6062,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3165 127),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,(R (R Z4838 u32 32) u96 96),Z618,Z618⟩,⟨Z1423,Z5574,Z1423,Z1423⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6190 u82 82) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,Z7015,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R (R Z7239 u82 82) u94 94),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5037 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R Z5805 u102 102),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,⟨(R u118 Z2783 118),Z6460,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z285,Z3858,(R Z7614 u104 104),Z285⟩,⟨Z1076,Z5232,Z1076,Z1076⟩,⟨Z2095,(R Z5956 u68 68),Z2095,Z2095⟩,⟨(R Z3014 u106 106),(R Z6619 u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z484,(R (R Z4541 u32 32) u96 96),Z484,Z484⟩,⟨Z1303,Z5414,Z1303,Z1303⟩,⟨Z2326,(R Z6090 u116 116),Z2326,Z2326⟩,⟨(R u118 Z3217 118),(R (R Z6835 u68 68) u94 94),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z677,(R Z4876 u106 106),Z677,Z677⟩,⟨Z1455,(R Z5634 u106 106),Z1455,Z1455⟩,⟨(R u49 Z2514 49),(R Z6219 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3433,(R Z7057 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u1 Z90 1)⟩,⟨Z941,Z5074,Z941,Z941⟩,⟨Z1913,Z5825,Z1913,Z1913⟩,⟨(R u63 Z2826 63),(R Z6504 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R Z7667 u104 104),(R u79 Z331 79)⟩,⟨(R u24 Z1136 24),(R Z5281 u102 102),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2142,(R Z5998 u68 68),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z6664 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4710,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5460 u32 32) u87 87) u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2355,(R Z6126 u94 94),Z2355,Z2355⟩,⟨(R u127 Z3254 127),Z6897,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,Z4898,Z706,Z706⟩,⟨Z1508,(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),Z1508,Z1508⟩,⟨(R u113 Z2537 113),Z6254,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,Z7117,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3733,(R (R Z7350 u94 94) u116 116),(R Z164 u36 36)⟩,⟨Z978,(R (R Z5144 u32 32) u96 96),Z978,Z978⟩,⟨Z1977,(R Z5847 u106 106),Z1977,Z1977⟩,⟨(R u49 Z2930 49),Z6540,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4258,(R (R (R Z7715 u94 94) u104 104) u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨Z1236,(R (R Z5329 u32 32) u96 96),Z1236,Z1236⟩,⟨(R Z2212 u44 44),Z6032,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,(R (R Z6720 u68 68) u94 94),Z3110,Z3110⟩⟩,⟨⟨Z565,Z4776,Z565,Z565⟩,⟨Z1390,(R (R Z5537 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2377,Z6155,Z2377,Z2377⟩,⟨(R u127 Z3291 127),(R Z6971 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4947,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5736 u32 32) u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6311,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3545,(R Z7154 u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R (R Z7199 u82 82) u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R (R Z5008 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),(R Z5792 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),Z6419,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3799,(R Z7446 u104 104),Z247⟩,⟨Z1025,Z5189,Z1025,Z1025⟩,⟨Z2039,(R Z5911 u94 94),Z2039,Z2039⟩,⟨Z2987,Z6580,Z2987,Z2987⟩⟩,⟨⟨Z459,(R (R Z4522 u32 32) u96 96),(R Z7802 u104 104),Z459⟩,⟨Z1290,(R Z5386 u102 102),Z1290,Z1290⟩,⟨Z2301,Z6067,Z2301,Z2301⟩,⟨Z3183,(R Z6767 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1434,(R (R Z5587 u32 32) u96 96),Z1434,Z1434⟩,⟨Z2468,(R Z6196 u82 82),Z2468,Z2468⟩,⟨Z3357,Z7023,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R (R Z7244 u82 82) u94 94),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5046,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1879,(R Z5810 u102 102),Z1879,Z1879⟩,⟨(R u118 Z2794 118),Z6472,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R Z296 u102 102),Z3863,(R Z7631 u116 116),(R Z296 u102 102)⟩,⟨Z1081,(R Z5249 u102 102),Z1081,Z1081⟩,⟨Z2107,(R (R Z5963 u68 68) u82 82),Z2107,Z2107⟩,⟨(R u63 Z3019 63),Z6628,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z491,(R (R Z4545 u32 32) u96 96),Z491,Z491⟩,⟨Z1307,(R (R (R Z5420 u32 32) u87 87) u96 96),Z1307,Z1307⟩,⟨Z2342,Z6099,Z2342,Z2342⟩,⟨(R u63 Z3233 63),(R Z6847 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,Z4880,Z688,Z688⟩,⟨Z1470,(R (R (R Z5656 u32 32) u96 96) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3445,(R Z7071 u94 94),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3699,(R (R Z7287 u82 82) u116 116),(R u1 Z103 1)⟩,⟨(R Z964 u87 87),(R Z5090 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1922 u102 102),Z5832,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6512 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4007 u32 32) u96 96),(R Z7682 u116 116),(R Z349 u87 87)⟩,⟨(R u24 Z1186 24),Z5289,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2146,(R Z6006 u68 68),Z2146,Z2146⟩,⟨Z3073,(R Z6691 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4740 u32 32) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1355,(R Z5484 u87 87),Z1355,Z1355⟩,⟨Z2359,Z6131,Z2359,Z2359⟩,⟨(R u127 Z3258 127),(R Z6905 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,(R (R Z4910 u32 32) u96 96),Z715,Z715⟩,⟨Z1518,(R (R (R Z5722 u32 32) u96 96) u102 102),Z1518,Z1518⟩,⟨(R u49 Z2543 49),Z6264,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,(R (R Z7121 u94 94) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z194,Z3741,Z7373,Z194⟩,⟨(R u24 Z982 24),(R Z5157 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1989,Z5855,Z1989,Z1989⟩,⟨(R u113 Z2946 113),Z6548,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R Z4271 u32 32) u96 96),(R Z7729 u94 94),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1262,(R (R Z5341 u32 32) u96 96),Z1262,Z1262⟩,⟨(R u108 Z2219 108),Z6038,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3124,(R Z6736 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z586,(R (R Z4788 u32 32) u96 96),Z586,Z586⟩,⟨Z1396,(R (R Z5541 u32 32) u96 96),Z1396,Z1396⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6160 u116 116),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3296 127),Z6981,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4955 u32 32) u87 87) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5740 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6323 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7162,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7220 u82 82) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R (R Z5022 u102 102) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1798 100),(R (R Z5796 u102 102) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6438 u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z267,Z3829,(R Z7571 u104 104),Z267⟩,⟨Z1048,(R (R (R Z5211 u32 32) u87 87) u96 96),Z1048,Z1048⟩,⟨Z2046,Z5922,Z2046,Z2046⟩,⟨Z2992,(R Z6592 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z472,(R (R (R Z4528 u32 32) u96 96) u106 106),(R (R Z7827 u104 104) u116 116),Z472⟩,⟨Z1295,Z5393,Z1295,Z1295⟩,⟨Z2312,Z6072,Z2312,Z2312⟩,⟨(R Z3199 u54 54),(R (R Z6782 u68 68) u94 94),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4856 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1441 u96 96),(R (R Z5602 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2477 u44 44),(R Z6203 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3376,(R Z7041 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R (R Z7250 u82 82) u104 104),(R u1 Z44 1)⟩,⟨Z888,Z5053,Z888,Z888⟩,⟨Z1887,(R Z5814 u102 102),Z1887,Z1887⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6490,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R Z7642 u94 94),(R u15 Z308 15)⟩,⟨(R u24 Z1088 24),(R (R Z5262 u32 32) u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2125,(R Z5980 u68 68),Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R (R Z6644 u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,(R (R Z4549 u32 32) u96 96),Z502,Z502⟩,⟨Z1312,(R (R Z5445 u87 87) u102 102),Z1312,Z1312⟩,⟨Z2347,(R Z6104 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R Z6870 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z692,(R Z4886 u106 106),Z692,Z692⟩,⟨(R Z1494 u94 94),(R (R Z5661 u32 32) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),Z6234,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7100 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,Z7303,(R u65 Z128 65)⟩,⟨(R Z969 u87 87),(R Z5106 u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1928,(R Z5838 u106 106),Z1928,Z1928⟩,⟨(R u24 Z2878 24),(R (R Z6523 u94 94) u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4078 u32 32) u96 96),(R Z7693 u94 94),(R u24 Z359 24)⟩,⟨(R u24 Z1194 24),(R Z5297 u106 106),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2156,(R (R Z6018 u68 68) u116 116),Z2156,Z2156⟩,⟨(R Z3094 u44 44),Z6700,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4754,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1367,(R Z5499 u87 87),Z1367,Z1367⟩,⟨Z2363,Z6138,Z2363,Z2363⟩,⟨(R u127 Z3263 127),(R Z6909 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4917,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1525,(R (R Z5726 u32 32) u96 96),Z1525,Z1525⟩,⟨(R u49 Z2550 49),Z6280,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z7131,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3759,(R Z7412 u94 94),(R u1 Z212 1)⟩,⟨Z986,(R Z5161 u102 102),Z986,Z986⟩,⟨Z2015,Z5859,Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R Z6558 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4310,(R Z7750 u104 104),(R u1 Z414 1)⟩,⟨Z1268,(R (R Z5365 u32 32) u96 96),Z1268,Z1268⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6050,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3140 63),(R Z6742 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4798,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1403,(R Z5555 u102 102),Z1403,Z1403⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6170 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3318,(R Z6988 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),(R Z4972 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1730,(R (R Z5744 u32 32) u96 96),Z1730,Z1730⟩,⟨(R u113 Z2636 113),(R Z6339 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,(R Z7173 u82 82),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7190 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R Z4984 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1737,(R (R Z5749 u32 32) u96 96),Z1737,Z1737⟩,⟨(R Z2670 u36 36),Z6404,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R Z7434 u94 94),(R u65 Z226 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5176 u106 106),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z2025 u104 104),Z5879,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2976,Z6568,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4380 u32 32) u96 96),(R Z7763 u116 116),(R u65 Z437 65)⟩,⟨Z1282,(R (R Z5370 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u108 Z2278 108),(R Z6058 u94 94),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3162 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4822,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1414,Z5563,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6184 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R Z7009 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R (R Z7235 u82 82) u116 116),(R u65 Z32 65)⟩,⟨(R Z810 u96 96),Z5031,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1810,(R Z5802 u102 102),Z1810,Z1810⟩,⟨(R u113 Z2744 113),(R Z6452 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z276,Z3848,Z7596,Z276⟩,⟨(R Z1072 u87 87),(R Z5228 u106 106),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2083,(R Z5943 u116 116),Z2083,Z2083⟩,⟨Z3006,Z6608,Z3006,Z3006⟩⟩,⟨⟨Z478,(R (R Z4538 u32 32) u96 96),(R Z7850 u116 116),Z478⟩,⟨Z1300,Z5404,Z1300,Z1300⟩,⟨Z2318,Z6086,Z2318,Z2318⟩,⟨(R u118 Z3211 118),(R (R Z6826 u68 68) u116 116),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4872 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,(R (R Z5607 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2504 u104 104),(R Z6211 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3418,(R Z7049 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3686,(R (R Z7265 u82 82) u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨Z935,Z5068,Z935,Z935⟩,⟨Z1897,(R Z5821 u106 106),Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z6500 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3880,Z7656,(R u15 Z318 15)⟩,⟨(R u24 Z1130 24),(R (R Z5267 u32 32) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2134 u106 106),(R Z5992 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),Z6660,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4606 u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1330,(R (R (R (R Z5457 u32 32) u87 87) u96 96) u106 106),Z1330,Z1330⟩,⟨Z2352,Z6118,Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R Z6890 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,Z4891,Z697,Z697⟩,⟨Z1505,Z5694,Z1505,Z1505⟩,⟨(R u113 Z2534 113),Z6248,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3464,Z7110,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z152,Z3719,(R Z7336 u104 104),Z152⟩,⟨Z974,(R (R Z5140 u32 32) u96 96),Z974,Z974⟩,⟨Z1937,(R Z5843 u106 106),Z1937,Z1937⟩,⟨(R u49 Z2921 49),Z6536,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4212 u32 32) u96 96),(R Z7708 u94 94),(R u24 Z372 24)⟩,⟨(R (R u24 Z1204 24) u32 32),Z5312,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2203,(R Z6028 u68 68),Z2203,Z2203⟩,⟨Z3101,(R (R Z6714 u68 68) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),Z4772,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1382,(R (R Z5534 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2368,Z6146,Z2368,Z2368⟩,⟨(R u63 Z3269 63),(R Z6925 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4938,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5732 u32 32) u96 96) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6298,Z2594,Z2594⟩,⟨Z3536,Z7144,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R (R Z7195 u82 82) u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R (R Z5004 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1783,(R (R Z5789 u102 102) u106 106),Z1783,Z1783⟩,⟨Z2700,Z6412,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z3774,(R Z7440 u94 94),(R u65 Z237 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5181,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2033,Z5891,Z2033,Z2033⟩,⟨Z2981,(R Z6574 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4472 u32 32) u96 96),(R Z7791 u116 116),(R u65 Z450 65)⟩,⟨Z1287,(R (R Z5383 u102 102) u106 106),Z1287,Z1287⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6063,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3166 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4846,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1424,Z5577,Z1424,Z1424⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6192 u82 82) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R Z7018 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R (R Z7240 u82 82) u94 94),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5038 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z5806 u102 102),Z1871,Z1871⟩,⟨(R u118 Z2788 118),Z6464,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z287,Z3859,(R Z7617 u104 104),Z287⟩,⟨(R u24 Z1077 24),Z5234,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2096,(R Z5959 u68 68),Z2096,Z2096⟩,⟨(R Z3015 u106 106),(R Z6620 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z485,(R (R Z4542 u32 32) u96 96),Z485,Z485⟩,⟨Z1304,Z5415,Z1304,Z1304⟩,⟨Z2327,(R Z6091 u116 116),Z2327,Z2327⟩,⟨(R u118 Z3220 118),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z678,Z4877,Z678,Z678⟩,⟨Z1466,Z5643,Z1466,Z1466⟩,⟨(R u49 Z2515 49),(R Z6220 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,Z7058,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,(R (R Z7277 u82 82) u104 104),(R u1 Z91 1)⟩,⟨Z951,(R (R Z5077 u32 32) u96 96),Z951,Z951⟩,⟨(R Z1918 u102 102),Z5826,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),(R (R Z6508 u94 94) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R Z7669 u104 104),(R u79 Z335 79)⟩,⟨Z1155,(R Z5282 u102 102),Z1155,Z1155⟩,⟨Z2143,(R Z5999 u68 68),Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z6670,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4733,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5461 u32 32) u87 87) u96 96),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2356,(R Z6127 u94 94),Z2356,Z2356⟩,⟨(R u127 Z3255 127),(R Z6898 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,Z4899,Z708,Z708⟩,⟨Z1509,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2538 113),Z6256,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R Z7118 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3735,(R Z7352 u94 94),(R Z165 u36 36)⟩,⟨Z979,(R (R Z5145 u32 32) u96 96),Z979,Z979⟩,⟨Z1978,(R Z5848 u106 106),Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R Z6542 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4260,(R (R Z7717 u94 94) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1248,(R Z5333 u106 106),Z1248,Z1248⟩,⟨(R Z2214 u44 44),(R Z6034 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3113 108),(R Z6727 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z567,Z4780,Z567,Z567⟩,⟨Z1392,(R (R Z5538 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2378,Z6156,Z2378,Z2378⟩,⟨(R u127 Z3292 127),Z6972,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4948,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5737 u32 32) u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6316,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3546,(R Z7157 u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7201 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R (R Z5009 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1789 u36 36),(R Z5793 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2724 u54 54),Z6426,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨Z261,Z3800,(R Z7461 u104 104),Z261⟩,⟨Z1044,(R (R Z5197 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2040,Z5914,Z2040,Z2040⟩,⟨Z2989,Z6587,Z2989,Z2989⟩⟩,⟨⟨Z465,(R (R Z4524 u32 32) u96 96),Z7807,Z465⟩,⟨Z1292,(R Z5387 u102 102),Z1292,Z1292⟩,⟨Z2302,Z6068,Z2302,Z2302⟩,⟨Z3189,(R (R Z6768 u68 68) u94 94),Z3189,Z3189⟩⟩,⟨⟨Z643,(R (R Z4853 u32 32) u96 96),Z643,Z643⟩,⟨Z1435,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1435,Z1435⟩,⟨Z2469,(R Z6199 u82 82),Z2469,Z2469⟩,⟨Z3359,Z7033,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u1 Z41 1)⟩,⟨Z885,Z5047,Z885,Z885⟩,⟨Z1880,(R Z5811 u102 102),Z1880,Z1880⟩,⟨(R u118 Z2797 118),Z6480,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R Z297 u102 102),Z3864,(R Z7634 u94 94),(R Z297 u102 102)⟩,⟨Z1082,(R (R (R Z5259 u32 32) u96 96) u102 102),Z1082,Z1082⟩,⟨Z2108,(R (R Z5964 u68 68) u82 82),Z2108,Z2108⟩,⟨(R u63 Z3023 63),(R Z6630 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z496,(R (R Z4546 u32 32) u96 96),Z496,Z496⟩,⟨Z1308,(R (R Z5424 u87 87) u106 106),Z1308,Z1308⟩,⟨Z2343,Z6100,Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R (R Z6865 u68 68) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,(R Z4883 u106 106),Z689,Z689⟩,⟨Z1471,(R (R Z5658 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z6230 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R Z7075 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z7289 u82 82),(R u1 Z104 1)⟩,⟨(R Z965 u87 87),(R (R (R Z5091 u32 32) u87 87) u96 96),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1923,Z5833,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6518 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,(R (R Z4008 u32 32) u96 96),(R Z7686 u116 116),Z353⟩,⟨(R u24 Z1188 24),Z5290,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2153,(R Z6008 u68 68),Z2153,Z2153⟩,⟨Z3080,(R Z6692 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z531 15),Z4743,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1356,(R Z5486 u87 87),Z1356,Z1356⟩,⟨Z2360,Z6132,Z2360,Z2360⟩,⟨(R u127 Z3259 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4912 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1519,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1519,Z1519⟩,⟨(R u49 Z2544 49),(R Z6268 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,(R Z7122 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3746,(R (R Z7380 u104 104) u116 116),(R u1 Z200 1)⟩,⟨(R u24 Z983 24),(R (R Z5158 u102 102) u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2001,Z5856,Z2001,Z2001⟩,⟨(R u113 Z2947 113),Z6554,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R Z4272 u32 32) u96 96),(R Z7741 u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1264,Z5346,Z1264,Z1264⟩,⟨(R u108 Z2223 108),Z6040,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),(R (R Z6737 u68 68) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4790 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1397,(R Z5551 u102 102),Z1397,Z1397⟩,⟨(R (R Z2396 u102 102) u106 106),Z6166,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3298 127),(R Z6982 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4960 u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5741 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6326,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3555,(R Z7167 u116 116),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7223 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z5024 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1799 100),(R (R Z5797 u102 102) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6440 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z269,Z3830,Z7577,Z269⟩,⟨Z1057,Z5222,Z1057,Z1057⟩,⟨Z2050,Z5923,Z2050,Z2050⟩,⟨Z2995,Z6599,Z2995,Z2995⟩⟩,⟨⟨Z473,(R (R Z4530 u32 32) u96 96),(R Z7829 u104 104),Z473⟩,⟨Z1296,Z5394,Z1296,Z1296⟩,⟨Z2313,(R Z6076 u104 104),Z2313,Z2313⟩,⟨Z3200,(R Z6817 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4857 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1442 u96 96),(R (R Z5603 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2478,(R Z6204 u82 82),Z2478,Z2478⟩,⟨Z3378,(R (R Z7042 u82 82) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R Z7251 u82 82),(R u1 Z45 1)⟩,⟨Z889,Z5059,Z889,Z889⟩,⟨Z1892,(R Z5816 u102 102),Z1892,Z1892⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6492,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,Z7644,(R u15 Z309 15)⟩,⟨(R u24 Z1090 24),(R (R Z5263 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2128,(R Z5982 u68 68),Z2128,Z2128⟩,⟨(R u127 Z3045 127),(R Z6651 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z506,(R (R Z4550 u32 32) u96 96),Z506,Z506⟩,⟨Z1314,(R Z5446 u87 87),Z1314,Z1314⟩,⟨Z2348,Z6106,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z6873 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z693,(R Z4887 u106 106),Z693,Z693⟩,⟨(R Z1495 u94 94),(R (R Z5662 u32 32) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2529 113),Z6236,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7106,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R Z7321 u94 94),(R u65 Z129 65)⟩,⟨Z970,Z5111,Z970,Z970⟩,⟨Z1929,(R Z5839 u106 106),Z1929,Z1929⟩,⟨(R Z2880 u54 54),(R (R Z6524 u94 94) u116 116),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z364,(R (R Z4080 u32 32) u96 96),(R Z7696 u94 94),Z364⟩,⟨(R u24 Z1195 24),Z5303,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2157 u44 44),(R (R Z6019 u68 68) u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6706 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4757 u32 32) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1369,(R (R Z5510 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2364,Z6139,Z2364,Z2364⟩,⟨Z3264,(R (R Z6910 u82 82) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z722 u94 94),Z4919,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1553,(R (R Z5728 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u49 Z2551 49),(R Z6282 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,Z7133,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3760,Z7419,(R u1 Z213 1)⟩,⟨(R u24 Z987 24),(R Z5164 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2016,Z5863,Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z6559 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4312,(R Z7753 u104 104),(R u1 Z415 1)⟩,⟨Z1271,(R (R (R Z5366 u32 32) u96 96) u106 106),Z1271,Z1271⟩,⟨(R u108 Z2274 108),Z6051,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3151 127),(R Z6747 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4802 u32 32) u87 87) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1404,(R Z5556 u102 102),Z1404,Z1404⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6172 u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3319,(R (R Z6989 u94 94) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),Z4974,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1733 u36 36),(R (R Z5745 u32 32) u96 96),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2645 u116 116),Z6346,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3561,(R (R Z7177 u82 82) u94 94),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R (R Z7191 u82 82) u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R (R Z4991 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5750 u32 32) u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2671 u36 36),(R Z6406 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R Z7435 u94 94),(R u65 Z227 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5177 u106 106),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2027 u104 104),Z5882,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2977,Z6570,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4426 u32 32) u96 96),Z7765,(R u65 Z440 65)⟩,⟨Z1283,(R (R Z5371 u32 32) u96 96),Z1283,Z1283⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6059 u94 94),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3163 127),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4825,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1420 u32 32),(R Z5568 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6186 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,Z7010,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7237 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5035,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R Z5803 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6454,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z281,Z3849,Z7604,Z281⟩,⟨Z1074,Z5229,Z1074,Z1074⟩,⟨Z2084,(R Z5954 u68 68),Z2084,Z2084⟩,⟨(R Z3012 u106 106),Z6615,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z481,(R (R Z4539 u32 32) u96 96),Z481,Z481⟩,⟨Z1301,Z5405,Z1301,Z1301⟩,⟨Z2319,Z6087,Z2319,Z2319⟩,⟨(R u118 Z3214 118),(R Z6828 u68 68),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4873 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1452,(R Z5621 u102 102),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R Z6212 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R Z7052 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R (R Z7272 u82 82) u104 104),Z88⟩,⟨Z939,Z5069,Z939,Z939⟩,⟨Z1911,Z5823,Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R Z6502 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R Z7660 u104 104),(R u15 Z320 15)⟩,⟨(R u24 Z1132 24),(R Z5277 u102 102),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2135,(R Z5995 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z6662 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4658 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5458 u32 32) u87 87) u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2353,Z6120,Z2353,Z2353⟩,⟨(R u127 Z3252 127),Z6892,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,Z4894,Z702,Z702⟩,⟨Z1506,Z5699,Z1506,Z1506⟩,⟨(R u113 Z2535 113),(R Z6250 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R Z7111 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z158,Z3722,Z7339,Z158⟩,⟨(R u24 Z976 24),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1939,(R Z5845 u106 106),Z1939,Z1939⟩,⟨(R u49 Z2927 49),Z6538,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4254 u87 87),(R (R Z7712 u94 94) u104 104),(R u24 Z373 24)⟩,⟨(R (R u24 Z1208 24) u32 32),(R Z5314 u87 87),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨(R u108 Z3107 108),(R Z6718 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4773 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1388,(R (R (R Z5535 u32 32) u96 96) u106 106),Z1388,Z1388⟩,⟨Z2369,Z6147,Z2369,Z2369⟩,⟨(R u63 Z3270 63),(R Z6935 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4941 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5734 u32 32) u96 96) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6306 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3539,(R Z7145 u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7196 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5005 u32 32) u96 96) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R Z5790 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2712 49),Z6416,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3793,(R (R Z7441 u94 94) u116 116),(R u65 Z238 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z5183,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2034,Z5895,Z2034,Z2034⟩,⟨Z2984,(R Z6576 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4518 u32 32) u96 96) u102 102),Z7793,(R u65 Z452 65)⟩,⟨Z1288,(R Z5384 u102 102),Z1288,Z1288⟩,⟨Z2295,Z6064,Z2295,Z2295⟩,⟨Z3175,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1428,Z5581,Z1428,Z1428⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R (R Z7019 u104 104) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5041 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,(R Z5807 u102 102),Z1873,Z1873⟩,⟨(R u118 Z2790 118),(R Z6468 u104 104),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z290,Z3860,Z7622,Z290⟩,⟨(R u24 Z1078 24),(R (R Z5236 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2104,(R Z5960 u68 68),Z2104,Z2104⟩,⟨(R Z3016 u106 106),Z6626,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z486,(R (R Z4543 u32 32) u96 96),Z486,Z486⟩,⟨Z1305,Z5417,Z1305,Z1305⟩,⟨Z2330,(R Z6092 u116 116),Z2330,Z2330⟩,⟨(R Z3226 u94 94),(R Z6842 u68 68),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z683,Z4878,Z683,Z683⟩,⟨Z1467,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1467,Z1467⟩,⟨(R u49 Z2516 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3437,Z7062,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R Z7279 u82 82),(R u1 Z92 1)⟩,⟨Z952,(R Z5081 u106 106),Z952,Z952⟩,⟨(R Z1919 u102 102),Z5827,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6510 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3886,(R (R Z7670 u104 104) u116 116),(R u79 Z341 79)⟩,⟨(R u24 Z1183 24),(R Z5284 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2144,(R Z6000 u68 68),Z2144,Z2144⟩,⟨Z3068,Z6671,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),Z4735,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,(R (R (R Z5462 u32 32) u87 87) u96 96),Z1341,Z1341⟩,⟨Z2357,(R Z6128 u94 94),Z2357,Z2357⟩,⟨(R u127 Z3256 127),Z6900,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,Z4901,Z710,Z710⟩,⟨Z1510,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z6260,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R Z7119 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3737,Z7356,(R Z166 u36 36)⟩,⟨Z980,(R (R Z5146 u32 32) u96 96),Z980,Z980⟩,⟨Z1983,Z5853,Z1983,Z1983⟩,⟨(R u113 Z2940 113),(R Z6544 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4269 u32 32) u96 96),(R Z7719 u94 94),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1259,Z5337,Z1259,Z1259⟩,⟨(R u108 Z2217 108),(R Z6035 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3116 108),(R Z6730 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z576,Z4783,Z576,Z576⟩,⟨Z1393,(R (R Z5539 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2384,(R Z6158 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3293 127),Z6974,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4949,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5738 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),Z6318,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3547,Z7159,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R Z7215 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R (R Z5010 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1796 100),(R Z5794 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6434,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z262,Z3805,(R Z7470 u104 104),Z262⟩,⟨Z1045,Z5205,Z1045,Z1045⟩,⟨Z2044,Z5915,Z2044,Z2044⟩,⟨Z2990,Z6588,Z2990,Z2990⟩⟩,⟨⟨Z469,(R (R (R Z4526 u32 32) u96 96) u106 106),(R Z7819 u104 104),Z469⟩,⟨Z1293,(R Z5389 u102 102),Z1293,Z1293⟩,⟨Z2303,Z6070,Z2303,Z2303⟩,⟨Z3196,(R Z6775 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4854 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1436,(R (R Z5600 u32 32) u96 96),Z1436,Z1436⟩,⟨(R Z2475 u44 44),(R Z6200 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3366,(R Z7038 u82 82),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R (R Z7247 u82 82) u94 94),(R u1 Z42 1)⟩,⟨Z886,Z5049,Z886,Z886⟩,⟨Z1881,(R Z5812 u102 102),Z1881,Z1881⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6482 u116 116),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R Z298 u102 102),Z3866,(R (R Z7636 u94 94) u104 104),(R Z298 u102 102)⟩,⟨Z1084,(R (R Z5260 u32 32) u96 96),Z1084,Z1084⟩,⟨Z2109,(R Z5966 u68 68),Z2109,Z2109⟩,⟨(R u63 Z3024 63),(R Z6632 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z497,(R (R Z4547 u32 32) u96 96),Z497,Z497⟩,⟨Z1309,(R (R (R Z5432 u32 32) u87 87) u96 96),Z1309,Z1309⟩,⟨Z2344,(R Z6102 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R (R (R Z6866 u68 68) u104 104) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,(R Z4884 u106 106),Z690,Z690⟩,⟨Z1490,(R (R Z5659 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R Z6231 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z7081,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R (R Z7291 u82 82) u116 116),(R u65 Z126 65)⟩,⟨(R Z966 u87 87),(R (R Z5095 u87 87) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1925,Z5834,Z1925,Z1925⟩,⟨(R Z2855 u87 87),(R Z6519 u94 94),(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z354,Z4034,(R Z7689 u94 94),Z354⟩,⟨(R u24 Z1189 24),(R Z5294 u106 106),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2154,(R Z6015 u68 68),Z2154,Z2154⟩,⟨Z3082,Z6698,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z539 79),(R Z4744 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1364,(R (R Z5490 u87 87) u106 106),Z1364,Z1364⟩,⟨Z2361,Z6135,Z2361,Z2361⟩,⟨(R u127 Z3260 127),(R Z6907 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,Z4913,Z719,Z719⟩,⟨Z1520,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2545 49),Z6270,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,(R Z7124 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3756,Z7387,(R u1 Z201 1)⟩,⟨Z984,(R Z5159 u102 102),Z984,Z984⟩,⟨Z2002,Z5857,Z2002,Z2002⟩,⟨(R u113 Z2952 113),Z6555,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4282,Z7744,Z406⟩,⟨Z1265,(R (R Z5352 u32 32) u96 96),Z1265,Z1265⟩,⟨(R u108 Z2224 108),Z6042,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),(R Z6738 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4791,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1398,(R (R Z5552 u102 102) u106 106),Z1398,Z1398⟩,⟨(R Z2397 u106 106),Z6167,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3316 u96 96),(R Z6983 u94 94),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4968 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5742 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6334,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,Z7169,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,(R Z7226 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z789 79),(R Z5025 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1800 100),(R (R Z5798 u102 102) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2738 113),Z6446,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z270,Z3842,(R (R Z7581 u94 94) u104 104),Z270⟩,⟨Z1058,Z5223,Z1058,Z1058⟩,⟨(R Z2051 u36 36),Z5930,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2998,Z6600,Z2998,Z2998⟩⟩,⟨⟨Z474,(R (R Z4534 u32 32) u96 96),(R (R Z7831 u104 104) u116 116),Z474⟩,⟨Z1297,(R Z5399 u106 106),Z1297,Z1297⟩,⟨Z2314,Z6078,Z2314,Z2314⟩,⟨(R Z3201 u54 54),(R (R Z6818 u68 68) u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4858 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1443 u96 96),(R (R Z5604 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2479 u44 44),(R (R Z6206 u82 82) u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3380,(R Z7043 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R Z7253 u82 82),(R u65 Z66 65)⟩,⟨Z917,(R (R Z5062 u32 32) u96 96),Z917,Z917⟩,⟨Z1893,(R Z5817 u106 106),Z1893,Z1893⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6494 u94 94),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3875,(R Z7645 u104 104),(R u15 Z314 15)⟩,⟨Z1093,(R (R Z5264 u32 32) u96 96),Z1093,Z1093⟩,⟨(R Z2130 u106 106),(R Z5984 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6652 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4551 u32 32) u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1317,(R (R Z5447 u87 87) u106 106),Z1317,Z1317⟩,⟨Z2349,Z6108,Z2349,Z2349⟩,⟨(R u127 Z3248 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,(R Z4888 u106 106),Z694,Z694⟩,⟨(R Z1496 u94 94),Z5683,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2530 113),Z6242,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7107 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,Z7328,(R u65 Z130 65)⟩,⟨(R u24 Z971 24),(R (R Z5116 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1931,(R Z5840 u106 106),Z1931,Z1931⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6531 u94 94),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4146 u32 32) u96 96),(R (R Z7698 u94 94) u104 104),(R u24 Z365 24)⟩,⟨(R u24 Z1198 24),Z5305,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2159 u44 44),(R (R Z6020 u68 68) u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3096 u44 44),(R Z6707 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4761 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1375,(R (R Z5521 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2365,Z6140,Z2365,Z2365⟩,⟨(R u63 Z3265 63),(R Z6913 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4920,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5729 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6290,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3517,(R Z7134 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z218,Z3761,(R Z7423 u94 94),Z218⟩,⟨(R u24 Z988 24),Z5166,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2019,Z5864,Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R Z6560 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4326 u32 32) u87 87) u96 96),Z7755,(R u1 Z424 1)⟩,⟨Z1273,(R (R Z5367 u32 32) u96 96),Z1273,Z1273⟩,⟨(R u108 Z2275 108),Z6052,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3152 127),(R (R Z6748 u68 68) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4814,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1408,(R Z5558 u102 102),Z1408,Z1408⟩,⟨Z2401,(R Z6174 u82 82),Z2401,Z2401⟩,⟨Z3320,Z6993,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),Z4975,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1734 u36 36),(R (R Z5746 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2656,Z6347,Z2656,Z2656⟩,⟨Z3564,(R (R Z7181 u82 82) u104 104),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31600 ok31600)
