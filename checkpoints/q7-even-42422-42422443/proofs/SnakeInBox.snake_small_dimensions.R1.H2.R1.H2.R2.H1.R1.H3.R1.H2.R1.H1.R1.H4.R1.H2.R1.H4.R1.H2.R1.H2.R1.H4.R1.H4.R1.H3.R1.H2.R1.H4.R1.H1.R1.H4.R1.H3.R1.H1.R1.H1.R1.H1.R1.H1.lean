import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33609 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 1826971) (lf 109960826814480) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 138551888347260) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957302051044) (lf 1099000919389798492) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624254603) (lf 3539287) (lf 13624254603) (lf 13624254603)) (node (lf 1351139265865949226) (lf 83567179038744) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12618104422856248672278) (lf 9150566947541339553850) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549875) (lf 9003001976861882023948) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 927831143100301328) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 12080873500) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 136354072559706) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 127555966140476) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 1335360) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 1638444) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798631) (lf 14966734898) (lf 7986798631) (lf 7986798631)) (lf 8658067577))) (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 6509830161) (lf 1008905282241953808) (lf 6509830161) (lf 6509830161)) (node (lf 61028197556295) (lf 8043618185729653817398) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 15570108424) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 3309923) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 819738699360550936) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101255881) (lf 1008919572671742016) (lf 15101255881) (lf 15101255881)) (node (lf 7986798647) (lf 8707709960891962720276) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339658901) (lf 878301993364799516) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524279136281) (lf 1008892084880932892) (lf 66524279136281) (lf 66524279136281)) (node (lf 8657838173) (lf 9150666047623862812768) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658288700) (lf 129755928952906) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 138551888470140) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 1135020364117164076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621361843598311524) (lf 14966997074) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1157563659344281824))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 56628003266567) (lf 13422952464) (lf 56628003266567) (lf 56628003266567)) (node (lf 184724396556304) (lf 1117002670965456950) (lf 184724396556304) (lf 184724396556304)) (node (lf 16175194345) (lf 97865930522636) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222795) (lf 3178869) (lf 11745222795) (lf 11745222795)) (node (lf 133603213615283) (lf 13423018008) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278219) (lf 14631370842) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 103365502009386) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893331) (lf 1134996726765027356) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665770) (lf 136349911810076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 122607894986760) (lf 1990885) (lf 1990885)) (node (lf 139104127525053) (lf 6936804527508742930474) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521223348365) (lf 16913031292) (lf 88521223348365) (lf 88521223348365)) (node (lf 178125514752004) (lf 927851486078681134) (lf 178125514752004) (lf 178125514752004)) (node (lf 16712016073) (lf 1004418176765280294) (lf 16712016073) (lf 16712016073)) (lf 3260681))) (node (node (node (lf 891803995751956615) (lf 3195211) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 32438747504683) (lf 9298167898639304491024) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443400341) (lf 12482773050) (lf 16443400341) (lf 16443400341)) (node (lf 16443662515) (lf 7305739392490930634764) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025301) (lf 8265105198911463276568) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029609626) (lf 1117024662405972080) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 127555295051826) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598996) (lf 138550546030716) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150619963546) (lf 12214255660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 14966489108) (lf 7852630117) (lf 7852630117)) (node (lf 2105595) (lf 8560280143281303289912) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 684626311150501904) (lf 270363) (lf 270363)) (node (lf 113812943986823) (lf 102266661503034) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787)) (lf 3490073)))) (node (node (node (node (lf 90119) (lf 3391789) (lf 90119) (lf 90119)) (node (lf 1564815) (lf 1008885487811002384) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 15033860192) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 990868890009567240) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3277149) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 1116976278525018136) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 119860189937728) (lf 16577650899) (lf 16577650899)) (node (lf 16980582645) (lf 101165002326036) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182728842672787832836) (lf 878287699444989976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 7896026204447548293148) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 138553498501216) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084845) (lf 111063828348996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 119857706909760) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429913244) (lf 131954818023468) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638257863) (lf 12819333180) (lf 15638257863) (lf 15638257863)) (lf 8658034801))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 15100813469) (lf 9150404794865009737744) (lf 15100813469) (lf 15100813469)) (node (lf 113813078204559) (lf 927841584031465526) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 990893079265738760) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771571798148) (lf 3228009) (lf 85771571798148) (lf 85771571798148)) (node (lf 1974447) (lf 8264961083723387158552) (lf 1974447) (lf 1974447)) (node (lf 1843401) (lf 1008923970718318656) (lf 1843401) (lf 1843401)) (node (lf 16712130775) (lf 101166210285606) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147957909) (lf 10940022812) (lf 12147957909) (lf 12147957909)) (node (lf 136901614297269) (lf 927851484870721564) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304993) (lf 122605479125012) (lf 15101304993) (lf 15101304993)) (node (lf 139105067245757) (lf 134154512400466) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85835946946058649289785356) (lf 14362894422) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 1135030259721961516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175145191) (lf 15570108479) (lf 16175145191) (lf 16175145191)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 3195205) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 1080973871396290576) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033618214931) (lf 119858981978166) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952553) (lf 108861046964236) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892968591) (lf 3309941) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 1008916277895102488) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398212635) (lf 16913072252) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710259417144) (lf 115460130095146) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159251) (lf 13423370284) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 9298167905236374257692) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 122609640030216) (lf 1990887) (lf 1990887)) (node (lf 9445872513899808129212) (lf 8117414162626811232298) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682637) (lf 1135020366734786638) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369576645) (lf 117659421818926) (lf 15369576645) (lf 15369576645)) (node (lf 7315742795) (lf 891817741928415288) (lf 7315742795) (lf 7315742795)) (lf 3326221))) (node (node (node (lf 1188963496369373188) (lf 3211601) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129205167055019) (lf 6715317487938654404632) (lf 129205167055019) (lf 129205167055019)) (node (lf 2007237) (lf 1135009369000771642) (lf 2007237) (lf 2007237)) (node (lf 16846315699) (lf 8707691942095406694412) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319124) (lf 9150666008041444212760) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555816989) (lf 119860592590926) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 107764488110136) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805780629) (lf 13087719478) (lf 10805780629) (lf 10805780629)) (node (lf 35738222026781) (lf 109963645501484) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 1004410478975811604) (lf 16443580645) (lf 16443580645)) (node (lf 2105535) (lf 8117450201319434911804) (lf 2105535) (lf 2105535))) (node (node (lf 516123) (lf 900803498021683216) (lf 516123) (lf 516123)) (node (lf 7896134315035445444742) (lf 13423247424) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234301610) (lf 945864786217418822) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490077)))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 1106053) (lf 1106053)) (node (lf 2214830105) (lf 900815592649768976) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 1008919578309034062) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 11408850952) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957888523) (lf 3440993) (lf 24740957888523) (lf 24740957888523)) (node (lf 11142328850567594852366) (lf 95667712540696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16577650839) (lf 138551887888448) (lf 16577650839) (lf 16577650839)) (node (lf 16980549861) (lf 115458653700116) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243008891927830532) (lf 13087473688) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 7010591510958326464662) (lf 900822190524940316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 8265105228598277226574) (lf 778331) (lf 778331)) (node (lf 70926889558109) (lf 129755526299716) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698373275) (lf 1638435) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 14362001452) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 13289119814) (lf 16577781959) (lf 16577781959)) (lf 8657969217))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 109960826978320) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 1080963973643763766) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 1062952873400696840) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 3178861) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 109961363849240) (lf 1466419) (lf 1466419)) (node (lf 1646745) (lf 1080987063388209216) (lf 1646745) (lf 1646745)) (node (lf 16577781975) (lf 111061815083046) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925125) (lf 981874339434151964) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 1080973872201596956) (lf 16711622837) (lf 16711622837)) (node (lf 827459) (lf 105012755791880) (lf 827459) (lf 827459)) (node (lf 141304224719085) (lf 129757942218856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 15033172035) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 109963243798574) (lf 614467) (lf 614467)) (node (lf 132506789388489) (lf 15838576703) (lf 132506789388489) (lf 132506789388489)) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (node (lf 12282290311) (lf 117657408552976) (lf 12282290311) (lf 12282290311)) (node (lf 14698602707) (lf 138550679928886) (lf 14698602707) (lf 14698602707)) (node (lf 7852679219) (lf 127552744914956) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447603) (lf 113259898847256) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510733439179) (lf 1135020369217814606) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130793) (lf 134151828045866) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429905047) (lf 1597484) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393243) (lf 13423247404) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925315) (lf 12818939916) (lf 1925315) (lf 1925315)) (node (lf 1056887) (lf 8560136028093227171896) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 1080983768276009050) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630279) (lf 136351119769646) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 1004418177973239864) (lf 8255266891) (lf 8255266891)) (lf 3178773))) (node (node (node (lf 2885787659) (lf 3227987) (lf 2885787659) (lf 2885787659)) (node (lf 1053937981793255562) (lf 85772107743256) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832672917) (lf 1008916280176803898) (lf 14832672917) (lf 14832672917)) (node (lf 68727597867123) (lf 7453331359479384997900) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 1597475) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 10469343260) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567305453124927516) (lf 138552290541646) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8255135803) (lf 120958627840056) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 1135009369000722476) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 1004423673115541524) (lf 16443547845) (lf 16443547845)) (node (lf 2056383) (lf 9003002003250161090620) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 702640711002193936) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 131953475846208) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 1004423676470984774) (lf 68727060930605) (lf 68727060930605)) (lf 3440927)))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 1597573) (lf 1597573)) (node (lf 2214797329) (lf 109963243552784) (lf 2214797329) (lf 2214797329)) (node (lf 5302214727) (lf 1080987067951743072) (lf 5302214727) (lf 5302214727)) (node (lf 7449731119) (lf 13153894408) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997285959254020) (lf 3162467) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452267) (lf 109963243618328) (lf 16040452267) (lf 16040452267)) (node (lf 1843415) (lf 15033172032) (lf 1843415) (lf 1843415)) (node (lf 9298276040563618513076) (lf 134150351650836) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516339626131) (lf 89620667007004) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 9297996768450533867548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 9298167937122211463254) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 129755660517446) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237069845) (lf 119860190535770) (lf 51129237069845) (lf 51129237069845)) (node (lf 516143) (lf 16643981356) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 13556768842) (lf 1908841) (lf 1908841)) (lf 17249050849))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 1008885487811166224) (lf 1400995) (lf 1400995)) (node (lf 6510206993) (lf 927851486615552054) (lf 6510206993) (lf 6510206993)) (node (lf 8657969257) (lf 8117234002149041668108) (lf 8657969257) (lf 8657969257))) (node (node (lf 9731956875) (lf 3211631) (lf 9731956875) (lf 9731956875)) (node (lf 102816619602099) (lf 981868287690801176) (lf 102816619602099) (lf 102816619602099)) (node (lf 16711950489) (lf 1135039055815114816) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 129753513033766) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 1080953531236483100) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 117658213859356) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 778248) (lf 876579) (lf 876579)) (node (lf 141304224522429) (lf 8707691956389057855526) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230805) (lf 16644333688) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 8043618181331607306286) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 16376127604) (lf 15638241481) (lf 15638241481)) (lf 3457287))) (node (node (node (lf 13355835527) (lf 3260743) (lf 13355835527) (lf 13355835527)) (node (lf 1908903) (lf 136349106503696) (lf 1908903) (lf 1908903)) (node (lf 1810643) (lf 9150593966940080570422) (lf 1810643) (lf 1810643)) (node (lf 7718199347) (lf 6789167508031340363788) (lf 7718199347) (lf 7718199347))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 134702859460787) (lf 131951596797976) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003407790235) (lf 1135026966287581274) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114409) (lf 108863597101106) (lf 16712114409) (lf 16712114409))) (node (node (lf 31337759301641) (lf 138549404860460) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260044443) (lf 131953475846188) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 1004413776973873164) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 8117459206319666413624) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939732) (lf 1135030262339436640) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106338197510) (lf 12215287862) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 1004411581171810364) (lf 16846266603) (lf 16846266603)) (lf 3293461))) (node (node (node (lf 5033517067) (lf 3359063) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 9297861658262689251352) (lf 59927477723179) (lf 59927477723179)) (node (lf 65426781003847) (lf 123157785346106) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675407238955417700) (lf 8560181039900245147660) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12013723795) (lf 89619861864464) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 95667980976156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218715) (lf 136353804124246) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 107764756545596) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 1008908582051905594) (lf 6107144219) (lf 6107144219)) (node (lf 68723570745373) (lf 117653516058668) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986815079) (lf 14966636582) (lf 7986815079) (lf 7986815079)) (node (lf 1958111) (lf 9003056064037875679324) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 98965710536720) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 113263120908366) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1099000918181838922) (lf 139104396091627) (lf 139104396091627)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 90117) (lf 90117)) (node (lf 1237135) (lf 9664036880) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 13825900622) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 138554573168874) (lf 9395339272) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476787339) (lf 3359067) (lf 11476787339) (lf 11476787339)) (node (lf 1351139264859291660) (lf 109961363685400) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12618104422856248573974) (lf 9298167921729048674362) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664576181) (lf 91269397528596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 1008895936393117712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 1008905283047260188) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980386013) (lf 138553095848026) (lf 16980386013) (lf 16980386013)) (node (lf 16846119099) (lf 129754989428796) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 548928) (lf 10537361547) (lf 10537361547)) (node (lf 139100905971869) (lf 113263120072748) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 12348547128) (lf 6912794663) (lf 6912794663)) (lf 8658067569))) (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 6510092321) (lf 1080962876280012816) (lf 6510092321) (lf 6510092321)) (node (lf 43435743043599) (lf 9150422830154240180278) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 15838576648) (lf 16175194287) (lf 16175194287))) (node (node (lf 79174300680324) (lf 3342691) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403384971407) (lf 900819991233216536) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950551) (lf 1080977167783411776) (lf 16711950551) (lf 16711950551)) (node (lf 7986667575) (lf 8707854076080038838292) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537345173) (lf 878304192388087836) (lf 10537345173) (lf 10537345173)) (node (lf 66524816023577) (lf 1116978477548437532) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321697) (lf 9298240000213807661152) (lf 6510321697) (lf 6510321697)) (node (lf 114852675792889672121417788) (lf 120960372670546) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 13825761358) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 1008923970718318636) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621361844068098150) (lf 14765514844) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3162371))) (node (node (node (lf 107762072780933) (lf 3522881) (lf 107762072780933) (lf 107762072780933)) (node (lf 56628540137479) (lf 927851484065415184) (lf 56628540137479) (lf 56628540137479)) (node (lf 184725470298128) (lf 1135017069474971702) (lf 184725470298128) (lf 184725470298128)) (node (lf 141303419347177) (lf 101164465455116) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706443) (lf 3195253) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 927851484602286104) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978131) (lf 15034024032) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643749955258445950943288) (lf 107763548586026) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 100066497314860) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 138548935098396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 108864469516296) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131228) (lf 8117396148228301717546) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914654638229) (lf 981897979403911246) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459221259480481796) (lf 1008916279371497518) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9150666052579048063176) (lf 1004423674323501094) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293449))) (node (node (node (lf 13745036271623) (lf 3244363) (lf 13745036271623) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 9298239956233342550032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810629) (lf 927843783054721082) (lf 1810629) (lf 1810629)) (node (lf 16577880275) (lf 7453313345080875483148) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170764) (lf 3383707) (lf 87970662170764) (lf 87970662170764)) (node (lf 134702859460757) (lf 8265123213309972791320) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956382669815962) (lf 1135039060915486832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 129754318340146) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 100066497396790) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 1008906378532012076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 1004393986301149204) (lf 7315693637) (lf 7315693637)) (node (lf 2105591) (lf 8707854095871248138296) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 810731505474273296) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 109963646500922) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 945863680263340100) (lf 16846250187) (lf 16846250187)) (lf 3522841)))) (node (node (node (node (lf 155655) (lf 3440941) (lf 155655) (lf 155655)) (node (lf 1826959) (lf 1080943082922672144) (lf 1826959) (lf 1826959)) (node (lf 129206509461643) (lf 16107602032) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211051) (lf 1044912086343319560) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624500363) (lf 3318163) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 1134990677302935576) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134423) (lf 123158724870208) (lf 14430134423) (lf 14430134423)) (node (lf 139104933028021) (lf 103364025614356) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1243008891927830546) (lf 878301993096364056) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 135801968418983) (lf 8264961085922410414108) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 136355548954736) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732084829) (lf 115461874925636) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111123) (lf 123156241842240) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 136352864600108) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638257831) (lf 13154902084) (lf 15638257831) (lf 15638257831)) (lf 8658034785))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 10805780625) (lf 837748699823554576) (lf 10805780625) (lf 10805780625)) (node (lf 131405532717199) (lf 963870381587300406) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 882808885621522440) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 16174669969) (lf 8855256894083166552088) (lf 16174669969) (lf 16174669969)) (node (lf 2040033) (lf 1117010363385823296) (lf 2040033) (lf 2040033)) (node (lf 16712130743) (lf 103365233573926) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 927831143905607708) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 963880281889751068) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564941984) (lf 1826879) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180253) (lf 127558113624156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 14631329882) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 1117024657037197356) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 15570821224) (lf 136904835915977) (lf 136904835915977)) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 12282355879) (lf 1117002668415320080) (lf 12282355879) (lf 12282355879)) (node (lf 12470512453668972421186) (lf 123157516910646) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153054011731837160) (lf 111060070252556) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 1080973871933161496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 67626072694811) (lf 1008919579651211342) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710125199416) (lf 120957688315946) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642899) (lf 360483) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 9150666010240467468316) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 122610311200776) (lf 1892547) (lf 1892547)) (node (lf 9335178535360133824700) (lf 8707709972986590625834) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719763613) (lf 981902379597906006) (lf 121508719763613) (lf 121508719763613)) (node (lf 13490495621) (lf 119858445107246) (lf 13490495621) (lf 13490495621)) (node (lf 7315742763) (lf 909832140437930040) (lf 7315742763) (lf 7315742763)) (lf 3375377))) (node (node (node (lf 1188963496839159812) (lf 3244369) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 129205167022219) (lf 6862891440528599253016) (lf 129205167022219) (lf 129205167022219)) (node (lf 1613973) (lf 13423296570) (lf 1613973) (lf 1613973)) (node (lf 16309182643) (lf 9002839847275296391180) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675319574676) (lf 98966515843100) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 68725718605853) (lf 123159127523406) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 108863999754296) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393365) (lf 963877534855512118) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311931) (lf 12482723884) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 1004411578487455764) (lf 15638241477) (lf 15638241477)) (node (lf 2056439) (lf 8707746011679214305340) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 83572547584016) (lf 188431) (lf 188431)) (node (lf 8486430125394151096454) (lf 1474624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 945864779774967878) (lf 1941613) (lf 1941613)) (lf 3522845)))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 2214830097) (lf 95667175669776) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 1080977172347093070) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960527) (lf 11945787400) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 819754098428919832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 13825065024) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 120956211920916) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321931657363) (lf 981891931351760920) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 102265050841116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 9298167932724164952142) (lf 778327) (lf 778327)) (node (lf 70926889492541) (lf 134153572876356) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618171440365453450) (lf 1638563) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 14630469676) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 13288333382) (lf 16577781927) (lf 16577781927)) (lf 8657838145))) (node (node (node (lf 1409359877) (lf 3178813) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 9664200720) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 1116992771199598646) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 990907372917112840) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154239495) (lf 3195245) (lf 3154239495) (lf 3154239495)) (node (lf 11289920813158002606098) (lf 10201071640) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2039961) (lf 1117015860944044096) (lf 2039961) (lf 2039961)) (node (lf 16577781943) (lf 115459861659686) (lf 16577781943) (lf 16577781943))) (node (node (lf 6641530511650192507012) (lf 981891931620196380) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 136901614280857) (lf 1117002669220626460) (lf 136901614280857) (lf 136901614280857)) (node (lf 876647) (lf 122605478772744) (lf 876647) (lf 876647)) (node (lf 141304224719037) (lf 134155988795496) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736230924) (lf 15033983072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 819750793988456494) (lf 680003) (lf 680003)) (node (lf 16175145189) (lf 15839256684) (lf 16175145189) (lf 16175145189)) (lf 3326211))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 15503646887) (lf 119856431841296) (lf 15503646887) (lf 15503646887)) (node (lf 16309248211) (lf 9150512902146787754038) (lf 16309248211) (lf 16309248211)) (node (lf 7986896979) (lf 129751768203276) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973577) (lf 3506553) (lf 1140973577) (lf 1140973577)) (node (lf 101716973740181) (lf 117657945423896) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139083) (lf 981902379933450326) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130745) (lf 101167015591986) (lf 16712130745) (lf 16712130745))) (node (node (lf 7896026202252887867526) (lf 113260637044780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 1474604) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 9396019212) (lf 1925283) (lf 1925283)) (node (lf 1056879) (lf 8707709980683172020280) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 1117012567442522202) (lf 121508719730829) (lf 121508719730829)) (node (lf 47834057990151) (lf 837769598329110582) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 1044940129259290680) (lf 7181262891) (lf 7181262891)) (lf 3195157))) (node (node (node (lf 5033271307) (lf 3277139) (lf 5033271307) (lf 5033271307)) (node (lf 1053944578863022218) (lf 8043483061248158040088) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482261) (lf 1080973874214862906) (lf 16443482261) (lf 16443482261)) (node (lf 68727597867109) (lf 8117414146134136815628) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659219) (lf 734172510832263184) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 1008892084880769052) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846287716380) (lf 119861129461846) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599027) (lf 127555697705016) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378259) (lf 102265520652346) (lf 1946378259) (lf 1946378259)) (node (lf 35738221912093) (lf 13422297132) (lf 35738221912093) (lf 35738221912093)) (node (lf 1099008067021611204) (lf 1099000914557960212) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2023663) (lf 8707908141265799938108) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 900805697044971536) (lf 1319063) (lf 1319063)) (node (lf 15638012103) (lf 136351522422848) (lf 15638012103) (lf 15638012103)) (node (lf 13429788193594314408036) (lf 1062972120894373958) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473695)))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 1138823) (lf 1138823)) (node (lf 4362346521) (lf 12080775184) (lf 4362346521) (lf 4362346521)) (node (lf 7449731147) (lf 1135030263480287328) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 13288128520) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321394720907) (lf 3195235) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745419407) (lf 12080840728) (lf 11745419407) (lf 11745419407)) (node (lf 1761481) (lf 16107044928) (lf 1761481) (lf 1761481)) (node (lf 2023543) (lf 6936804515414115024916) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 107212853051420) (lf 10537312403) (lf 10537312403)) (node (lf 1515577) (lf 109961632284700) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 9150666042126304673878) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 134153707094086) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069837) (lf 119860190797914) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564859) (lf 16912449580) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 14966931530) (lf 66528037642343) (lf 66528037642343)) (lf 17249018097))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 1080943082922835984) (lf 1466531) (lf 1466531)) (node (lf 7583948817) (lf 963880283634581558) (lf 7583948817) (lf 7583948817)) (node (lf 13577380161132323242088) (lf 8707529812508821061644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956871) (lf 3285391) (lf 9731956871) (lf 9731956871)) (node (lf 100617462112403) (lf 1008889885857677336) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711753881) (lf 1135043453861691456) (lf 16711753881) (lf 16711753881)) (node (lf 66528440393833) (lf 134151559610406) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175955) (lf 1080971123422527516) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 119857237147676) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 1826824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527069) (lf 8117414160427787976742) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914386186381) (lf 16643981379) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 11677466670) (lf 1728707) (lf 1728707)) (node (lf 136905372803273) (lf 16375513183) (lf 136905372803273) (lf 136905372803273)) (lf 3178761))) (node (node (node (lf 11208417415) (lf 3293511) (lf 11208417415) (lf 11208417415)) (node (lf 1908921) (lf 138548129792016) (lf 1908921) (lf 1908921)) (node (lf 1728709) (lf 9298167919530025418806) (lf 1728709) (lf 1728709)) (node (lf 16577896691) (lf 8117333081340843999244) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214731785) (lf 3391869) (lf 2214731785) (lf 2214731785)) (node (lf 134702322573461) (lf 136349643374616) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675210) (lf 1080987069293920352) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712114361) (lf 111062620389426) (lf 16712114361) (lf 16712114361))) (node (node (lf 18143619751945) (lf 11678277678) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010609527555859234970) (lf 138550545711148) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1004418175020449804) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 8707755016679445807160) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939724) (lf 1135039058432458864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504384708614) (lf 1008906384169500726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 1004413780195098684) (lf 15906726091) (lf 15906726091)) (lf 3326229))) (node (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 98966247407640) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834326425623) (lf 136351925076026) (lf 47834326425623) (lf 47834326425623)) (node (lf 1675407239156768868) (lf 8560199054298754662412) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 14161207443) (lf 109960827002896) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 837768497206870044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 138552827412566) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 108864268189756) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959644171) (lf 1135009371618508858) (lf 3959644171) (lf 3959644171)) (node (lf 11658900736126696767516) (lf 123151745286188) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7047274567) (lf 12819185706) (lf 7047274567) (lf 7047274567)) (node (lf 1958079) (lf 9003074085033454960744) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 819734300642869264) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 119860190675034) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 1062972121699680338) (lf 139104396091621) (lf 139104396091621)) (lf 3260711))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 1564823) (lf 927820693310373904) (lf 1564823) (lf 1564823)) (node (lf 12175328519691862294538) (lf 14362771542) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554371817700) (lf 828739301008310280) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 10200907800) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 103367511432038389123694614) (lf 1638464) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662517) (lf 93468420816916) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 1080953530431176720) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1135006072613863452) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 131956428636256) (lf 15101304989) (lf 15101304989)) (node (lf 9298289549712696230074) (lf 134153036005436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 1597504) (lf 12550643867) (lf 12550643867)) (node (lf 103916332548252) (lf 119860189937708) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040927463) (lf 12819300408) (lf 16040927463) (lf 16040927463)) (lf 8658067553))) (node (node (node (lf 1335435) (lf 3506487) (lf 1335435) (lf 1335435)) (node (lf 10805813401) (lf 819734301314039824) (lf 10805813401) (lf 10805813401)) (node (lf 100949364644899552838074382) (lf 109963377115190) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 16375513096) (lf 16040943823) (lf 16040943823))) (node (node (lf 85771571798154) (lf 3178857) (lf 85771571798154) (lf 85771571798154)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711868617) (lf 1117005965339246656) (lf 16711868617) (lf 16711868617)) (node (lf 16712130803) (lf 93469628776486) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516071190661) (lf 89620667170844) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639157) (lf 1134992876326354972) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450695200) (lf 9298276029010826690656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792886373586534460) (lf 127557442535506) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 13826023502) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 1080987063388209196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621361844068098148) (lf 14764728412) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 981894679593959440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 184725470445584) (lf 113261912113206) (lf 184725470445584) (lf 184725470445584)) (node (lf 16175177961) (lf 103363488743436) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222791) (lf 3228021) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 963880281621315608) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278171) (lf 16107765872) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710259515448) (lf 108863060230186) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282175639) (lf 10939269164) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 7896134290838605381660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 111063492804616) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345131196) (lf 8707691958588081111082) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506840682645) (lf 1008919577168183374) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221259480481796) (lf 1135017068938100782) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 860288695306485802) (lf 1925227) (lf 1925227)) (lf 3326217))) (node (node (node (lf 13745036271621) (lf 3490127) (lf 13745036271621) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 702645107706527768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2007261) (lf 1008908577555349562) (lf 2007261) (lf 2007261)) (node (lf 16577880243) (lf 8117396131735627300876) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 846777897163571348) (lf 9150593950447406153752) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1810525) (lf 1135043458961997944) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 134152364916786) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893333) (lf 107214598045750) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 1116992771199516716) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 1004400583371014164) (lf 7852564549) (lf 7852564549)) (node (lf 2105583) (lf 9003002001051137835064) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 6715299469142098378768) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 12483723322) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 1004423676336767044) (lf 16846250155) (lf 16846250155)) (lf 3375389)))) (node (node (node (node (lf 155659) (lf 3457325) (lf 155659) (lf 155659)) (node (lf 8191210140627507527822) (lf 1116971880478507024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 16644472952) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211047) (lf 9932275720) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 810743600639229976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16577650887) (lf 131954818023488) (lf 16577650887) (lf 16577650887)) (node (lf 136905641205941) (lf 107762072190996) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1243006692703223812) (lf 107212584779800) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135801968418967) (lf 9150404801462079504412) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 138554572243056) (lf 1826911) (lf 1826911)) (node (lf 68727732019261) (lf 120959433146436) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550627467) (lf 136352529055808) (lf 12550627467) (lf 12550627467)) (node (lf 1135011022429913244) (lf 138551887888428) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040911047) (lf 13154115652) (lf 16040911047) (lf 16040911047)) (lf 8658034753))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 900822189719633936) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998051014) (lf 981884780365217846) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 990895278289027080) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 3342697) (lf 3154255887) (lf 3154255887)) (node (lf 1974417) (lf 102264782405656) (lf 1974417) (lf 1974417)) (node (lf 1843353) (lf 1008926169741606976) (lf 1843353) (lf 1843353)) (node (lf 16577880279) (lf 107763280150566) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 927848736091652124) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 981894680399265820) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 122609103093823) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 129757136912476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736280084) (lf 15033172003) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 1135043453861691436) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 15570108511) (lf 16712016103) (lf 16712016103)) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3260741) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 1135017066924834832) (lf 11745419399) (lf 11745419399)) (node (lf 12470512451469747699730) (lf 131953610063926) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1990771) (lf 115458116829196) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 1117002668952191000) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 1080977173689270350) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 127554758180906) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 1335340) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 102266661453868) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 127556167467016) (lf 1892515) (lf 1892515)) (node (lf 9445872510601273245884) (lf 7231970454783723536440) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 1008926174237950042) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369543813) (lf 123156980039726) (lf 15369543813) (lf 15369543813)) (node (lf 7449960523) (lf 1004413779926663224) (lf 7449960523) (lf 7449960523)) (lf 3440913))) (node (node (node (lf 1138699) (lf 3260753) (lf 1138699) (lf 1138699)) (node (lf 837765199679471754) (lf 702645109048705048) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2007189) (lf 927851486883987514) (lf 2007189) (lf 2007189)) (node (lf 9224480056519836713138) (lf 7231970430594467725324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570224147) (lf 107212047671312) (lf 5570224147) (lf 5570224147)) (node (lf 1098981675520925844) (lf 837755296490553372) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 68725987057693) (lf 131955220676686) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255266907) (lf 111063023042616) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416458905) (lf 981884785264377910) (lf 12416458905) (lf 12416458905)) (node (lf 33539064438813) (lf 927843783054671916) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 1004413777510744084) (lf 16443613413) (lf 16443613413)) (node (lf 2056431) (lf 8560280145480326545468) (lf 2056431) (lf 2056431))) (node (node (lf 516119) (lf 8264825971336519286800) (lf 516119) (lf 516119)) (node (lf 8486466154191170060422) (lf 119858847760448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722712109) (lf 1004418178912763974) (lf 62129722712109) (lf 62129722712109)) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 1204357) (lf 1204357)) (node (lf 4362346525) (lf 819754097892048912) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 1080981570393604182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 12348489736) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887580933094851559428) (lf 3514795) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 837768496938434584) (lf 11745452199) (lf 11745452199)) (node (lf 135804116066455) (lf 14362001472) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 127553281785876) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190675) (lf 1116999920173121560) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 8264979100320919928860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 9298239990318203011150) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 120959567364166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 1638467) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 15033172012) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 14966898758) (lf 15503777959) (lf 15503777959)) (lf 17249050873))) (node (node (node (lf 4630585349) (lf 3309885) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 927820693310537744) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1135007169977516086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211049) (lf 81373255860236) (lf 7584211049) (lf 7584211049))) (node (node (lf 5301723143) (lf 3244397) (lf 5301723143) (lf 5301723143)) (node (lf 11289920815357025861650) (lf 927825091357048856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711950537) (lf 1135030259721961536) (lf 16711950537) (lf 16711950537)) (node (lf 16577650871) (lf 120957419880486) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 1135017067730141212) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 516104) (lf 942183) (lf 942183)) (node (lf 141304224653533) (lf 134156257230956) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 16107462768) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 100067235512366) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 15838576735) (lf 136904835899593) (lf 136904835899593)) (lf 3350935))) (node (node (node (lf 79187223900077411688054791) (lf 3211591) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8486322024707295297670) (lf 123154966773776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 8265105215404137693238) (lf 14698569875) (lf 14698569875)) (node (lf 7986896947) (lf 134149814779916) (lf 7986896947) (lf 7986896947))) (node (node (lf 18143082815497) (lf 3539321) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702591025331) (lf 119856968712216) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 1008926176720978010) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283625) (lf 103366038880306) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1253401) (lf 119857706909740) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 117659824472108) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 14966423564) (lf 1990819) (lf 1990819)) (node (lf 1056863) (lf 9002857885863061717048) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 1135026963804553306) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687883271) (lf 100067638247478) (lf 56630687883271) (lf 56630687883271)) (node (lf 109412288176133265261412394) (lf 1062954527768805432) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3227925))) (node (node (node (lf 2885804043) (lf 3293523) (lf 2885804043) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 8264843990133075312664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1098999269451923604) (lf 1135017069743407162) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936103172250681444) (lf 8560136003903971360780) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 878287698908119056) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 1116978477548273692) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567320846489067548) (lf 123159664394326) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16980599019) (lf 129754720993336) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378251) (lf 109963646361658) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311917) (lf 524332) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 11140587558) (lf 1892455) (lf 1892455)) (node (lf 2023647) (lf 9003056046445689634876) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 85771570872336) (lf 1319055) (lf 1319055)) (node (lf 15638012101) (lf 138550545711168) (lf 15638012101) (lf 15638012101)) (node (lf 13429734148749317144620) (lf 1004418179181199434) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 1204359) (lf 1204359)) (node (lf 6509830169) (lf 927840488949137424) (lf 6509830169) (lf 6509830169)) (node (lf 7449731143) (lf 837769590544482358) (lf 7449731143) (lf 7449731143)) (node (lf 16175194347) (lf 13556596744) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 3228003) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452263) (lf 1116991673835913240) (lf 16040452263) (lf 16040452263)) (node (lf 2040023) (lf 16643981376) (lf 2040023) (lf 2040023)) (node (lf 8121147479) (lf 8117396136133673811988) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925139) (lf 878297595318222876) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558553) (lf 10469507100) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 9298276023513268551766) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 120959835799626) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143888187405) (lf 131954818441328) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564855) (lf 1008919572671741996) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 14094426194) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 17249018081))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1116971880478670864) (lf 1368103) (lf 1368103)) (node (lf 7584096273) (lf 1008916279908368438) (lf 7584096273) (lf 7584096273)) (node (lf 132507192107241) (lf 91268860657676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 133602945179827) (lf 1080947480969347096) (lf 133602945179827) (lf 133602945179827)) (node (lf 1117015867253129368) (lf 13826064462) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926621122665) (lf 97867943788586) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838659591) (lf 1116982328255512604) (lf 5838659591) (lf 5838659591)) (node (lf 32439015923739) (lf 123155772080156) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 105014769303560) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 8707709970787567370278) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230797) (lf 16644595832) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1008901980485582894) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 16376389748) (lf 16712081641) (lf 16712081641)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3342663) (lf 13355901063) (lf 13355901063)) (node (lf 15570763942) (lf 8043708236831480463376) (lf 15570763942) (lf 15570763942)) (node (lf 2007251) (lf 9150666024534118629430) (lf 2007251) (lf 2007251)) (node (lf 16846332147) (lf 6936777489418304241676) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 3416479) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916265447573) (lf 138548666662936) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191345281055680184474) (lf 1117015866312949856) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018089) (lf 115460666966066) (lf 17249018089) (lf 17249018089))) (node (node (lf 31337759285257) (lf 1474723) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 100059853537324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 1062972117002059788) (lf 7852597349) (lf 7852597349)) (node (lf 974943) (lf 8117477220718175928376) (lf 974943) (lf 974943))) (node (node (lf 8117414155484147122316) (lf 1135043456478969976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118211393167559) (lf 1080963978207559734) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 891820484734795844) (lf 15906726059) (lf 15906726059)) (lf 3375385))) (node (node (node (lf 10403029131) (lf 3424599) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723149) (lf 819738698689380376) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248672326) (lf 138550948364346) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104933028083) (lf 8560280119092047478796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 10939924496) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 98966516006940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 123159932829786) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 111063291478076) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107127819) (lf 13423108160) (lf 6107127819) (lf 6107127819)) (node (lf 103916399665309) (lf 136347495432236) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047274535) (lf 14966669354) (lf 7047274535) (lf 7047274535)) (lf 9445859000902036996286)) (node (node (lf 1269903) (lf 837748699420786704) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 123158725558368) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135039063399416036) (lf 1098993770618060882) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 286725) (lf 286725)) (node (lf 1826967) (lf 981863889644126224) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 14631207002) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 846753699786227720) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476885643) (lf 3490139) (lf 11476885643) (lf 11476885643)) (node (lf 1351139265865949196) (lf 1008889885857513496) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14430134471) (lf 113263120072768) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 97866467393556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944596496389) (lf 734172511369134104) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669463) (lf 819740898383806492) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103322218653) (lf 136354475212896) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 108864805060676) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 113260637044800) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198964) (lf 123158724870188) (lf 138551150198964) (lf 138551150198964)) (node (lf 16577798375) (lf 14966784056) (lf 16577798375) (lf 16577798375)) (lf 8658067521))) (node (node (node (lf 1597579) (lf 3522871) (lf 1597579) (lf 1597579)) (node (lf 10805813393) (lf 900819990696345616) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 12214337590) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 846767993437601800) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771370446980) (lf 3211625) (lf 85771370446980) (lf 85771370446980)) (node (lf 1433745) (lf 7600878297068635340824) (lf 1433745) (lf 1433745)) (node (lf 14430052505) (lf 1135020364117164096) (lf 14430052505) (lf 14430052505)) (node (lf 16712130791) (lf 97867675353126) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 109962102800412) (lf 10268876933) (lf 10268876933)) (node (lf 101717107974297) (lf 13423050780) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248821469) (lf 122604942254092) (lf 17248821469) (lf 17248821469)) (node (lf 139105067245805) (lf 129756465823826) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569869) (lf 14362632278) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 1117015860944044076) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 132506789404873) (lf 14967079004) (lf 132506789404873) (lf 132506789404873)) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1006706695) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 1008916277358231568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 117659958689846) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 107761535320076) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 3277173) (lf 13892706439) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 981894680130830360) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626206978123) (lf 16644636792) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872496543863466164280) (lf 111062083518506) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429659287) (lf 13423108140) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648939) (lf 9150593952646429409308) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 122609103093768) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345000124) (lf 9002839863767970807850) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638221) (lf 1080977171206242382) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221259480481796) (lf 113261375242286) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 945860937054306354) (lf 7449976939) (lf 7449976939)) (lf 3244301))) (node (node (node (lf 1188959098322862084) (lf 3178833) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082649227) (lf 6420169582758764707864) (lf 102816082649227) (lf 102816082649227)) (node (lf 1810581) (lf 1116994970222854202) (lf 1810581) (lf 1810581)) (node (lf 16846315731) (lf 8560117989505461846028) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675520925874) (lf 9298167903037351002136) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057755) (lf 117661569302606) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615723) (lf 103366441533496) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393367) (lf 109964250497078) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026797) (lf 102258876825644) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906709733) (lf 860288693830090772) (lf 15906709733) (lf 15906709733)) (node (lf 2105567) (lf 9003074058645175894072) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 684626312492679184) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 1135009372759359546) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 1004413780866187334) (lf 15772246187) (lf 15772246187)) (lf 3391773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 1134986279256424464) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 16912908412) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 11140382728) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852390) (lf 783709902341521432) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430036119) (lf 136352864600128) (lf 14430036119) (lf 14430036119)) (node (lf 16712114357) (lf 111060607123476) (lf 16712114357) (lf 16712114357))) (node (node (lf 1243008891726479364) (lf 10939990040) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135801968320663) (lf 837755296893321244) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 138555109113976) (lf 794719) (lf 794719)) (node (lf 70926889558125) (lf 127556503011396) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111115) (lf 138549404860480) (lf 14698111115) (lf 14698111115)) (node (lf 138551150149788) (lf 13825065004) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040911015) (lf 14966882372) (lf 16040911015) (lf 16040911015)) (lf 8657969249))) (node (node (node (lf 1089541) (lf 3473723) (lf 1089541) (lf 1089541)) (node (lf 1008894837687255184) (lf 9297996761853464100880) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 999912930287337614) (lf 1008906378532094006) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 1044938474622779400) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 3391851) (lf 5301739535) (lf 5301739535)) (node (lf 16107552912) (lf 8264979098121896673304) (lf 16107552912) (lf 16107552912)) (node (lf 2040009) (lf 1117012562409111616) (lf 2040009) (lf 2040009)) (node (lf 16577880247) (lf 108862791794726) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147990677) (lf 963877533110681628) (lf 12147990677) (lf 12147990677)) (node (lf 12416622745) (lf 1008916278163537948) (lf 12416622745) (lf 12416622745)) (node (lf 942181) (lf 122609640030271) (lf 942181) (lf 942181)) (node (lf 139105067049149) (lf 134155183489116) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280076) (lf 15033720928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 837768498414829614) (lf 581699) (lf 581699)) (node (lf 15638257865) (lf 15571083368) (lf 15638257865) (lf 15638257865)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 15503581351) (lf 113259361976336) (lf 15503581351) (lf 15503581351)) (node (lf 12470512453668770955282) (lf 136351656640566) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679251) (lf 120955675049996) (lf 7852679251) (lf 7852679251))) (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 1135017067461705752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825607806998102042) (lf 1117005970708299854) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130805) (lf 129753781469226) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642887) (lf 548908) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 12080119852) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 129755190755336) (lf 1990891) (lf 1990891)) (node (lf 1056891) (lf 8117414170323392626744) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 1008926176385433690) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 131953073193006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960491) (lf 945860937456959544) (lf 7449960491) (lf 7449960491)) (lf 3490065))) (node (node (node (lf 1006739467) (lf 3162451) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064422562) (lf 900805697581842456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443482309) (lf 981894682412531770) (lf 16443482309) (lf 16443482309)) (node (lf 2007157) (lf 7305757406889440149516) (lf 2007157) (lf 2007157))) (node (node (lf 5570256915) (lf 107212852977692) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 109961632120860) (lf 1499191) (lf 1499191)) (node (lf 1567320846489067610) (lf 136353267253326) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8255266875) (lf 115461069619256) (lf 8255266875) (lf 8255266875))) (node (node (lf 828750302635278484) (lf 1116999922186387510) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860077) (lf 1116994970222805036) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 1004418175557320724) (lf 15906676933) (lf 15906676933)) (node (lf 2056415) (lf 8707854098070271393852) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 9150269686876188377104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 123157382692928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722662957) (lf 990900782491205702) (lf 62129722662957) (lf 62129722662957)) (lf 3408159)))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 1335429) (lf 1335429)) (node (lf 6509830173) (lf 98965710700560) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 1008926175378800730) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 12616957960) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652990688889487364) (lf 3539297) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452175) (lf 98966247571480) (lf 11745452175) (lf 11745452175)) (node (lf 9076798001593970114710) (lf 14630469696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 129752305074196) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876947) (lf 1134996726496591896) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 9150422815860589019164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 8265123247394833252438) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 127556637229126) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944730714125) (lf 1638595) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 16107044908) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 13557555274) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 17249050865))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 963849490866372624) (lf 1368227) (lf 1368227)) (node (lf 7584096335) (lf 13423263798) (lf 7584096335) (lf 7584096335)) (node (lf 7584194665) (lf 6789068428839538032652) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301985295) (lf 3342701) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319406406267060242) (lf 963853888912883736) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 15101141145) (lf 1117024657037197376) (lf 15101141145) (lf 15101141145)) (node (lf 9150697582724241866934) (lf 127554489745446) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 1008913529384468508) (lf 3691192343) (lf 3691192343)) (node (lf 1116994424628740248) (lf 113260167282716) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942187) (lf 1564680) (lf 942187) (lf 942187)) (node (lf 141304224653501) (lf 6936741474914936373286) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386186389) (lf 16643981347) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 900822191732899886) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 15839518828) (lf 16712016101) (lf 16712016101)) (lf 3408135))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 1515687) (lf 131951059927056) (lf 1515687) (lf 1515687)) (node (lf 8929206034056095482002) (lf 8855401025763917086774) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 6936723446222775697420) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (node (lf 103915996995733) (lf 123155503644696) (lf 103915996995733) (lf 103915996995733)) (node (lf 120410684874907) (lf 1117012567778066522) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018101) (lf 107764085456946) (lf 17249018101) (lf 17249018101))) (node (node (lf 13745439023113) (lf 123156241842220) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109979) (lf 123157382692908) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 909804096918732812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007735) (lf 8707746009480191049784) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 1080987066810892384) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504854511682) (lf 109963378065462) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 1098983324787834936) (lf 16040960235) (lf 16040960235)) (lf 3277077))) (node (node (node (lf 2885902347) (lf 3342675) (lf 2885902347) (lf 2885902347)) (node (lf 33538124898317) (lf 9150287705672744402968) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 117660227125306) (lf 1761367) (lf 1761367)) (node (lf 1675405039932162148) (lf 8707709956493916209164) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12013707411) (lf 107212047745040) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 900815593455075356) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305051) (lf 131955757547606) (lf 15101305051) (lf 15101305051)) (node (lf 16980599003) (lf 134152767569976) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 12483584058) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 113254932676652) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 12819152934) (lf 7449944167) (lf 7449944167)) (node (lf 2023615) (lf 8707908158857985982556) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 8264843985735028801552) (lf 1564833) (lf 1564833)) (node (lf 127556839325892) (lf 1638580) (lf 127556839325892) (lf 127556839325892)) (node (lf 13429788191944845590572) (lf 1062972121162809418) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3309875) (lf 1335431) (lf 1335431)) (node (lf 4362346513) (lf 963869285968166928) (lf 4362346513) (lf 4362346513)) (node (lf 5302181903) (lf 102266795671606) (lf 5302181903) (lf 5302181903)) (node (lf 16175194343) (lf 14764703752) (lf 16175194343) (lf 16175194343))) (node (node (lf 702640716170477700) (lf 3260771) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452239) (lf 1135006072345427992) (lf 16040452239) (lf 16040452239)) (node (lf 1761433) (lf 16912449600) (lf 1761433) (lf 1761433)) (node (lf 8121147447) (lf 8560117993903508357140) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 819744752848519196) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023607) (lf 963856087936139292) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 9150593986731289870426) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 127556905664586) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129505521677) (lf 138551888207996) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564847) (lf 1080977167783411756) (lf 1564847) (lf 1564847)) (node (lf 1621357445551800420) (lf 14093639762) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 17248952545))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 1134986279256588304) (lf 56628540203047) (lf 56628540203047)) (node (lf 184725470445646) (lf 1080973873946427446) (lf 184725470445646) (lf 184725470445646)) (node (lf 16175194349) (lf 93467883945996) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892722831) (lf 3539313) (lf 13892722831) (lf 13892722831)) (node (lf 102816485367955) (lf 1134990677303099416) (lf 102816485367955) (lf 102816485367955)) (node (lf 1794139) (lf 14362935382) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 101166478721066) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 1116999920441557020) (lf 5838921751) (lf 5838921751)) (node (lf 94902964506261946789871642) (lf 131951865233436) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 105015708942344) (lf 1925349) (lf 1925349)) (node (lf 139104664395965) (lf 6936777505910978658346) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730843) (lf 16912769148) (lf 121508719730843) (lf 121508719730843)) (node (lf 178127595151426) (lf 13423198254) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175145161) (lf 1004413778718703654) (lf 16175145161) (lf 16175145161)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3162443) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 9298086833846011674640) (lf 1400875) (lf 1400875)) (node (lf 1728661) (lf 109963645550650) (lf 1728661) (lf 1728661)) (node (lf 16443662547) (lf 6936804511016068513804) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956877) (lf 3539325) (lf 9731956877) (lf 9731956877)) (node (lf 134702859493557) (lf 9150512885654113337368) (lf 134702859493557) (lf 134702859493557)) (node (lf 9224371956933029675162) (lf 1135030264822464608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018041) (lf 120958225186866) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330320810210796666888) (lf 1597620) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227824150620029082) (lf 109963377033260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 12819005460) (lf 7047258181) (lf 7047258181)) (node (lf 115457138689183988937637950) (lf 8707773031077955321912) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 5756068777307456864272) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 1116992775226589238) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 909834881834975295) (lf 16040943819) (lf 16040943819)) (lf 3424537))) (node (node (node (lf 11476770955) (lf 3490135) (lf 11476770955) (lf 11476770955)) (node (lf 1351112876580225036) (lf 837753097467297816) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12617996332616565440534) (lf 9298086856935755857978) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905641320629) (lf 8707854071681992327180) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161240211) (lf 927820693310300176) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 109963243651100) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 131956025983066) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 120958896275516) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 524323) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021045) (lf 138546787123244) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449927719) (lf 12819251250) (lf 7449927719) (lf 7449927719)) (lf 2105473)) (node (node (lf 1564827) (lf 79169132527632) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 131954818580592) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135039063399416036) (lf 1099000918718709842) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p33609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c7f750398ba640e2804c3b92011402e1dc900aa02719ac8094ff787723fda7e6c3ad1f993fae1ca8fea9ff70ee47fd48a7875e229a7f1c3b51fc53f0e1da8fc29feb14647fa4f978a023e5a152c39f054910d628e843484db08e41364271847209c2137c23904dd0f3e1da83ce89b7146426d441587721052207c3b9081d10361dc840c9f2708ec7c9442f8a3a10ba216c51d085910ce28e843286270e741894317873a0c5a18cc39d06310d8e1cd836286bb0e6c1ae435b87360d6a12ac23704a909ce11c8272858f08ec16342cb84760b2a22bc3bb08ad0fb61db83ec892f146c24b4311873a0c4218ac39d06290b3e11d82ce859308ec16442cd84760b3213ac23904e90fbe1db83ee87d70edc1f543e7876e0f9a1f4c3b707d110461dc841088270ee420944e38a32138a26fc51909bd137628c84dc89c314642704f8b87723e2a295c5170a55418e1db9062a07b08e481e41df8476077a7e7c39d1f9d42362b48698a11703a4844c2b32046043a843c161210b22443efc8d10fbd1fbe3f781eea10700ec1e350819dde00ec075907f821e40c41e3507d81d60f1283dc5490d3141e6412887f912a21fa411c8d1104541de02b820ca0eb19dc839c3c720e3213c464506f81d20f12836c297010609c2835c7d9119141a62c9858b0dc1419e2fc85fb0aad41960c78fbca0c7017c2ca83eea0c308ec37c86f3059d031606280c10059417e28787930a49417637b85010e8d416e10a836902ee06b23f5c8450fd541461119050a0b308ac0b750578df20d7282ac61f0c3a155a829c39d028a0c425b7c891119f23444674b178ec61dac3a143c5875a00ec086903107892bd65b78b23162e0d9c57a50518a1e1e4c2928ff11f29319e1dc85e70aad2dbe6338b7d06d22dba7ddc03d1f750d7e1cd835ea09f07c40fd816ea09b412411281fb03b1412e167802d04ce06341b0458f8b26163c3be42b3846a0aca824c22502dd319e1b6837318cd411e37c835e9fcf1e5c7f350458af601342d0904380d2228e45587c391161f0a32ac0ad05250bd62c0865505ea14ec12487b511450d861cd8360a0830e6c37c8360a07f06140ed503d8bce022c1394bf38abe16825efc62b0c4e155a5eac23300e2099254eca41164e024c5c047a584f61e9254bc55f07892a4e5498a9717aa0c8c5ef4a97863a0c845f94a93953a2a4c18f8a96a07733fc68684e71a090f0e01c83c2a07308cc03c82648f4b158c2e583ad046601c401c87a4909f222c42747d991161f6281bc6490c821df281ac56d0e7a1a62819c3ad03463f347d8903190a21f6e41b87daa05f14fc2a087048863145c05f8430874f1e141c9822306ea0e9a816c787074940ae1d683c38ac60f0a814c0d714a9409e0388fd8a04b158438b85f6a04720643e850219ffa1e543be501f876e147428d83eea03b0a9404280c90821206646b8818a0372e542f88d08a03308ac80bc0bf01c5405678885611e25404e080845685f70e5c17d50118f7a21227f7c3931fdd403e01a83c2a01b0edc02c80c907dd402e040840ea013061c0c1840ea00f146c0a5802d03020832802c43d086e293a801c839101f238c407500183ee08240714fff911e1f9e46e87e69ffb1bd437985568153177c31740a5814a004c0544ffb810210427fcc6f70a021d227dbc51d01923eda7fbc08108253fd637d845309bd3fce2b385db0c013fc64208893912a224a7f7c22307513fb601e80f300593fae378817f06853fa61cd87011fcf18743be4fe58a320e6c381877c9fc701041e741df8cd6040416541dd83ba07c40ef4fb181d2043a453c58300a60f6a3dec8d90f791ea642487a9114e3ec27f0c6f90ef93f7e3cb87429fbb21e447187dc9fb71c542fb4fd98062035c04b43bf875a0efa7ebc7150cf10f1e1d683c69fab027c0da81c104193f4e1a6820c9fa3212c45ac8cb1169200638b86788f5f1ebc46386788f4b099440087a5108e0f1a7e7c6b502a20c5242fc85f11ae211a7e6c56500760f1a321c6430c7a1df27e5c0eb021d3f2610b81ef0a4a1fb4471888c9f8f0ecc32780eb089d1f5e45d87d69f8b1b3436a877c9f8700fc1e74fc182721a740b186c91f7f1f8444a88d29f7b1bdc26f4fbb80fe027a36ec6d10dba1df27dcc3b90bce022c2084fb18a6a1682003c007000a3ec27d5c07f052a09c207ac133004603cc070809e81e703d4079820c8ff33eac3fc4fb78c5a10c27dac51d0c5a10d23a6c2791d951d2e3a587610e993ece02e802c9f1f08ec16d8f8e9f63194415947ff8a3a10c23dac7b50ffd216e3fe888b10b53ebe46b885e90a71e944294001800e00042be82469f5b214c7d5c8d711493b1e2e585c91d8d3ea646b88009f4f215443048738f5e21ca7d2c57b07b13e8e3d488a6903b1ebc40e48558f5221527d0ce8d1dd20b7477c4f9f88d6391a7cec8d70ff1200e40d86079196200a0a7c227013a075a0a5c14b029e00b2301c6070a7e180a7cdc14d029200b27ccc143028200b27cbc6f7030e137a7cac393074d3e4e16980f705953e4604980dc9f1f03dc33082ca9f1b07cc0fd81da9f17060c0c384129f1307d40fe81da9f0f0bfc19b4f85846e152416282549ea33d4431b8f529f07330c21e8a409f03015c02d820c87830eb41e04f7f9efe3e040188e349f0338347bfc033006e380a7bec2230749) (ReplayFast.packedGroup 6 0x9841b386f102fe427c1a29157905620ea8a8cfc922a245561139016a2a3141c89d514f9f92141c8a8914f21da454e03f914aa2a30a9c89d514f8bd63f248a6c08f1a1631ec5e88c9d22922e628a5c5dd04e14526308836704c20a14403880d101e20fc14881e321453f261568fc8a28b400c14850ed870243b28a1c223213d3f2652c914105521e5c1108439228617ac2fc863f17a233bc64e8b99015a3f2463d8261227e0d9c047909f1072203c41482910eb20d140bf8d01228a451e1c18c0ca28b140428e8f9720ba11840ee4fc98df20e047e45143a28210e43cb8cc7219233ba7e4c185208244dc7e48270a27f09841b38285100e2034407883f227d45062838d06a27f0a443a98f94999f33745258439199d44ee89d8a58a27b0614823513b9a0e10f4685513990720ea289bc1fd20da0d82412c13f0d4607bc41282fa822f045c093802ca25744ac0c582c6a26b15b434c513380960922895c1df22560b22898c5e504e544be3748722a25b341c2768b40a25719a426f51298302046c0eb512781ee0b1a7edc5251fb61c82892c45708e9448e228876b09bd44861dd83b909b9447e0c281d8a23b1a8c17d511b831e138288cc01d0265445e0c5820ca22b1384889c1fd0ffd1fae3f581aea2231f7c3dc510f83fa1382886c09722171f2442851099f462122883cf8901c5441611490d6a1cb0e6c872510387ba10b2880cfdb0a4943fe3ef883d075143f62f387fea1f71f9c0d75091845a1e6484850c184e209b42f390c0a1f30ab430150f787c210ca858c2290f3e42c287acf95035e1fa442046658cca1ada803c09d200d43660bb90d8a1e706040c1802ca1b30dc486c50f1826e058a877c309059543b60c29040a1d7060408d81d8a1d31d8c3b58748a1cf17dc3e488b68d5b1ab43be50e58dfa0d7c871c6650ef9438630c8290a1bf1c041b050dd82ee0da40d750b386ee42ca0d6c3710359436e0bb90d98dd60d1286bc79f0a5543562ee826ea1a71e1c868cf95219f1c8c45c883aa19b047c089802ca19709841a245078f32141a459cfa3116543262df8f90a18f080c0b748e9874a412c0b146a18e06138a30bc6a3027e120a0d6c6eb02ee0e542768785042e143c446888f10521f9c45c8345068606b40d787230e4223a403885cb0ca203a42fa88b11f5220643fa826305661a8430b889aa18b051418a50c3807a0282860c19109c142fe3f387ee8fd71fac46f50bd82fe42ee3788344a1731a043a150b7828a0c5a311c6230c95423e8478f94a16b04e40b150b38f0e3e52858c5050a5542be0c384e0a15b16541f650ab83fa038a854c2250246075a853c1910e061382852c21521471e447ca508f8f9e2102283c507211d42867ca8287101a20fa84fc7931f293ffe7ff81aea13b05e40d7509b82ee06ba84cc081014d425e37b84e0917f210c45f5095845a14aa849c22d2123140c295508f845214aa825c7e1108140ce0e9852aa05b14140eb502789320fb280ec6190525403e439884c899b1ba42664fe78a4a1c8c7edc8b9111d3f5e1f783f69fab020c7e4c08b0ffd1fce3d887f29f6307bc44f4fab8c4210ca7d2c56520e93e46310864a9efb1e1454bc4ed0a4923ae080866b059923a639085610e45239e11d904a81eb00f407a48e5807a3f52471c50f1f910bd611882f491c30ee480e48dd8ac23f5a46dc5611fb523661098f9091af00d454b48d18dea3f9a32ac3990ca9232e1c9902c918f0eb480748bd807640ca45dc27b204d22561d78fa4911700ec7d8488784723eaa1d4c39307510a461cc829084cb08cc13242638466098a1ebc3af07ad0f6e1d783da85fb0e5c17e424984620922123c231048d0916118824485270e64149428d87320a32201c3b108050be61cb82f886830e541a0428f87320a3a15bc235056d0ad611a82b4908b0e4c7be43a587260e921d1c39307450e861c983a0889b0ecc22643d9875e0f62225c3b308951fb642287ec908721144214827908a209a40bc845102d1f8e42287e283df22540f747e9912a1fa2432c89510c920de44a88868f9f22543e747e1912a1f82007c837001d1f2641b87c88f8b20dc3e247b191161ec243ac88b10e91ece45e87b2902722f4409480d917a203243ec8d110f9175646e85d49173237446d488591ba2212415c8dd1055202646e88089137238c44d47b791c61eda441c8e3110521e647188789053238c414482191c62082457c8bb118d222645d888890d7232c43548639196218a3e3c8cb0f8d186e46c861a90d3236443447f591ae1fd23d1c8d70f4521be46b886e8ebf23ac3af48a191ca1d7a44fc8e90ebd2276473875e913723843af461b9172186a2eac8af0ba914ee44f853a9133227429d47f7913614ea3fac8990a751fce450853a83df1fd40f747f18fe607ba3f6c7f703dd1ee63f881ee8f6f1fb40f740558f6e01523d9c7b900a9003e3d9800e8f631ec400747ad8f5a003a3d5c7ab001d1e9e3d3800e8f471e8c007433f872a0cfa1a1c39506850d161ca8344899f144426744cd8a22133223ec51308f912062898480890b144c242447f8a2611fa241c5130905109628a842488030ec42004405876210121ffc3b107fd113e1d9844e8a4b143c292506d847241b2832c51920c9417e111905ea0af0e6c82b4fbd8a323ef2633c23918cd411e1cd90469fdf)) (q (ReplayFast.packedGroup 6 0x172c8d78d9d0c9e37bc6af82d71b121c5c13c8679118a22d48124defa35e3674327922b119219e4383839b0e2e1c546c491b11b452f9e8d7839b073a0b1c89382c9002a0394011866117ce0e6c1c281d308e92f9e6dc8d9d1b16357c01d864d1b1237bc5f392191b6537be38386791192029c3ec81951f952f9e01d839b0e2e20045f38bf511920da46f7522b909e3f32914cf9d048d489e4268fcc8a6314c42b28d8a8a6346bc1cd839d1b1636e433082cf05920b6c0728d9d1abe00ec2b1852f0a620e44118839b073a198416482d91b1235446d992171af648943e8886f089e12fc8db8d9700f21e8c0258d36a44b043c0d284651b45488e00a80230145488600d80a29bfb03946fe521f802a008c053521d809647d290dc39f0c8a0aba400c64f100148662a0854f0c09475e1cd839f23ad485e1cd839f0bba475a90ac5cb11b5484e2608404a3a315ec02691d0a40b013490252118af6483e31b859ea41b0e7c157520b8af6013431b920980ce228c2cf520790a60f62902c41907b1480e2bd859e9167172c2ad857b0c6e167c45985f49f4f3ebc2014d779f4e100a1c8cd7704b20e42900c0351a6d47fe0e680a6a3fb30941908c8ea3f7153c13a51f98db2170a6fec0eb07360e748d782cf0cc237f28fbc0e901d635fc8d78d9ca3eb00d41e3901100cd47ce22c84e0a0eb1ae483a51f1806a214442487c51f4601a41908bf2a3df0c841918b5ca3db151c30251b987360e741cf8d9184de46e41364391872236448f5cdab0abe362a6c8c3911b2235da8f4c5470bf9479e29e85470c0147961cd839d23c703dc16751cf9f7e05826c8cd8b1b2236aa8dfc5db1ff536468df8d911a6e15ec02683ad11ae211c42983d910923e8c42887c5006a473a8f0c68f0dc1477e2a78698a32705548c951dd88c236728edc04d02ba01a28ecc15d1a6d475e03f8274a3ab01c404b51d3806a466a8e8c895239f019c8e3c43b0b3d371e2f3808b04e915c643f889e872335dc8df83910ab215ac2b8856f073e0e7429e8255073614fc00d8541003a0b3c6d58d9107360e7c13a8d7b0af60ebc1198db91b66371c2e587f5238e230446e4dc78ca2193c22d8dc6a377172c3fa513980220f3a1c8c3911a6d37be3ec810e9bd3174c2014dd795b6373e6eb8c4e989300cc6af43919aee46fc3bd8209086646ec1c88dcf1aee46fc1ce845b08c612c48e084af0952365c89c8def1bd2130456a8d01189204e48ac869d230944e66bb91bf04121dec2198419073a324c6758c4519de2b4410e878b063e456441091388723373c6bb91bf07361dec104839103ee07fc1ce839f1fc63f0c1e780110026118c8e0825503ae151c2098435190a31ac5df8c3719822c9c65e813f02fe085430c80b72392205414951cd89822cea6e7cdcf0962127c65f4dd7863a0c8464e4dcf9aee46fc102839d0eee116c2358469092e32546238ad3063a096412b8dd31b9e359c6e48dd70af603ac026864f07b6472e226885990e621628e4c515016e07ba4f2c9e5063e279a8e3c4631b4547164298894a387118c29551bba37647063b881ff08b6118c26f51bf873a0e7c8dec59500be09528ddc39d073e103420791b98a8e006c12a51b78bb63fda8dac01b01410f5e2bd83d6a36713447fb4fd980e63f628d8c1d307152ece1b88b66951f0e741cf8bb306422a3a8d7c39b073a0406080866b059d46b62b583f51f8546ae65b832118612df61cd839f232d2d965be831d16c946a61cd839f21a9469e086906b0ced46960e68384a347198416451a180e202628cfc39d02d6467636d8336a337213c1e3519983ae0e128cbc07f04d946560d1810ea3271ae419b51918af6463e02683daa31b16241f6518b97ae2a6418e8be8a313194433b51878e7a0e1a8c2d079090533361ca86eb1135332e4108838949329246668ccb0876291a666c43d086e290a524ca49199a10e466d50e38cd2438a8c1c6eb0e454606340869117bd45fe34e8139090545f6025803522f701a480883c09f67083407d8fb2a2f31a7409c878b043a05843ee87e110f2234c24186c907a245de2cc83f6a2eb064438184de9fb71e147ed5173817202ec016434382ee1bac1a151718d660c628b7c6a3027e0bf286dc37904c2436a8b6c4ed035d45ae09c869d090145a6158866f05d5459e2738d00904f209c44b42bb9f3600b415d83149fdb01fc11c8fec966310dc5985163842e05e42748fff9ffe14928acc321026e1a7c17e501ba03634128a7c151092d453610e8162a28f1a7436240fb81fe03ec10650bb82f242ea8a0cadd09da29c287bc1db207e060c13950ef826e04e4623509f830a0df40ea4ff9873606141064fc989f614aa7c2c0c70c4243da2f7c18506c117b67c290ee85eb1e3c2f886e909ce1c8a027c5071f92013c89d41eb84960a92027d163229e3f248b3851d017e0a9c8aa9141013626ec5e88c9d1732331c308822321fa43b48a68c7b0bda17bc130836722b2427c680883d10723e5c43e880f1052111c1478291009e079c0f5833f05ea45a42198765228e3fe28b4c3d107ba121467c50fd84e2189487e51678a0e459a8a7c507229e459e683916322cb10dc67751639f92342a8b0c62d019210ca88ec13f223942f61b382612179457e2e1825ca2a3070c079514fa29e45428aec34522ae3e528adc22322b3) (ReplayFast.packedGroup 6 0x1b06360889d919e2272926c8c100cd492e029858307b141ae327906b1f951eb643987aca34b218c8d25249843a1e2c2928b6f0d91491e6848509167948f60ca923ca10f04e410e8785210e1492922c04b0f4547b629e91eca487302458084e9180d297606b841914b9485613d9214a483146428e808b0bce105291fc661059948f6383850aa47711ec23c842308423ec291cc43715b102d605880b50f4548de1a38386a46b146c28c8804a4670d1c1c2522f86320cda909c6950e8d41ae8358678a3a32b542748a70a28b0c5418b82bd04a6155a87ac4e715b9434609781d8a15b02dc87050ab8a3614647f0ccf309ce33ea6f7c80508e934d605b861922892f560e780a49663146c528851b0a3a236c46ec43919cd236e28b851b19e9232621b8ce691831f1c3df48758f220e8a3d7c7af109921c632880e9078e211c428884d10321f6c6f748058776404a401c8491f4621443e2884710a64742400c5190a3a1f562ed840c8e4b1e1439247b38e0606441b040078aca23044648819109e001c1e347b18f0e1ba486847ab80be42b2303c37f208d0f565988b28879b1e5c7f0433da212167a059c1f12155015671280550082383401780b30fb23f2c0d187aa816702cc711864f119223743d540b380823834075864f079a00bc00980b31c3a104c25f844f10ee1f6c7e581a31c3e13f430240b38082383401780b284c7014c123419d855209c202ac04100aa03ac70640559c4a01542a385c50c9e0f2c0088e1d00e606744388863245e100a120c0732425067622784c10f5502ce91987aa80ab171432783cb008200bc00883b30bb6179c0ce82b11c1a388c70880eb0ac209ec11980711002181c5ea8263016601543fa40b391621ec202ac3b310de1e8c227844d027a02cc12083d51fd620ac02a419d802200bc02083cb0bce176c2e2864f1a72383469a8e231c22384c075856104f608cc0388803067a181c131819d116a1ec646d87ab88c6387a0cec0eb0c9e0ecc43887d511321eac2268fcb027a02cc12083d5033a1eca303c5470b8a0ecc402860710ea1ec444c844d08ee0f5491a4803856a200c87a523587da386a919c07301d6068c260810f0fa23ebc43784050a6e113a918c54f04e51ece3d987f0a45f105c20c83eb1c3548ae43a881ea44f1dcc3255225889a002c1ed52178dee136a902c5dd0c0948062ee8600a3d70a548a551e58bb610428eec5e7082547660398096a3af05b40b3820ca36315f40258246a35f0d1c16651a580e61724201519f8af601341ec51878af64812400c801034223243ec8fca90b3113c42c8894a1eb172c13d8bd4a11315f489950758af6168281cc6930e89408e044808b06c137f635a914e9bdf22bc15a888b06e219e26bfc78d074a308e08686c4983b0e6c16f918697cf42cc3db883897a70b7c8ce4baf842a43d2547c73d103523160788659089d206e2b6833b8bb6181211fc36b169d043642188d4821314c46bf8d8b1aa204346c28109103623146af8d8901d2362c1d6839107360e741cf8b7d1af60cec5d78bd3047e096c8f58dab1a6e235c1e2884902aa3e8c19b86b90b4123162988d7f118a194432c91dd1b71231608485311b1635440868d8510360e7412d920123d605ac8cf833720ea36e240dcd7f118a357c6f78d8505c236e42b28d891bfa0cec32882b5103e206c40c88750c0e230433c87070e2e1c646d98da3039e2a3c81c8d97236e12fc268844f1b3923166bf81f703fe041417588c508ca07625b8c21b07512d9e3c686c511aa210c1d44aed8f1a0ea2462cd8916fa35ec19d88c50d2a2a3e1cd8a8f16320dd45874a8f87360dcc1bc8c68918b0e6c5768b670d2a11ce1bb8b70821314c46bf8d8b021a36146a8839b08e604248d28d5e821311cc0748a8f119204246dc86511189042601d80e907360e741c3838517ce065442887db021205548ce4a8f8fb22a3a5f3c73d205636ca547c39b111606541c2447387360b7416f8d5f1b7203a401d8651118a23243ec810f032a11cc1c548c58aca00ec1cd86790e0e46c41c544739b7219442b2803b0e0e41cc33c410d9afe0e441788d510ee207fc462852f0ac615946d98db917ce2a3c0868d5f08c2367423980f11b46137c15991b7103e365c43a84c1089d0436074803b021a408c1594a8fa42e35ec1c882f107360e740aa8323151e30741308b5c97cf485c6bd839b17ce0cec6c4873d070e0e2c17181951abe03a401d908897cf0e6c1ce8bd30d1e308a462cd7f17ce357c4628dfd81e2117c6ce48c59abe4804462846d1b7123161c882f10ca223125f3cd7f07220bc4074803b17ce36748ec810d0fa22064159865108ba36e23dac7b510a12f9e01d80e907220bc432c88c58566466c40f45318a62362c6a88be7118a36e416d82d91abe37f48d751b1832a41fa8d7cd5f1b1200ec1e388510fb648926f7cb7d1af523162988d5117ce362c46291e51abe0e6c1ce82cf002a0394011922700761f5c0878195014d23168d78d9d0c9e0eb42a7854123ae35ec4628db3236248ac33c88c110de113c25f8ff71b2e174c6f7522d8f461f428d8c8c51b6646bc8fb8d5f0a9e15046ce864f075a46c433c922b8e0e48628d8c8c1007a475c6bd877103fe37bc2e98d97010246dc26f81cf014d37be1c882310fea15f46d586450c0123162a791d71af6))) (q (q (ReplayFast.packedGroup 6 0x236e2b688da879b0e6c1e6526980720f1a908c55b242147261cc91c8a29f05348a74df58d6a37d2852c37321490d0e1b883429f9308a47e450b3842a42ca1e1c3ad078521163c988449f2f14647cb5267847608e4932c38724c70e3c0c28362a4c3157c463525f807e4262883c227220d49762c285870ef9496e2b58fc2a4af13fc92b42fb8d3e0bea92cc4fb2209495e2289255830e137a929c7730eda19b482a522580ba0fa28edc1fb03e6075a20ac5df082947562eb85670aad46ee2c683eaa2fb0164106514f84a20c5a212c0b70c32109288bc3a12006195286ec2270176083281ac57d048d40a616982d103b1404e87182cc9bff147405f820c9bf3086c0b04df588ba453a6f9c4e90a49379e10a821f0436277a6e6c5e7011614042094dc18c4a155a6dfc07f04e535e63b2876d0e8535ce28c91169ae305e410b81ae9adf085486e4ae5863e0c745724d698f16451a6b2c6510565358e28d85191a9713a46794d498a362ce26a3c2df24ad350621b8b828d33198434c4d338ada177446d4d2fa28e34b643c88cc9a5315b481a873d0a9e17fa5f9c78b22c52d160118015013d297601991da8277146c28e813a948b0fc425e48db8e7a17fa46bc1cd2185221e0d2871920d5217601d83c7108e206407482b322b20f12412c7bd0fa5200642587e3916a17ca3d2cf9d0f75067e28d851d033d1bb603f82708d7b177444346bb8f8a217233bc56f1f8519d628c851d201517de119855b237517562608dcc8ba301fc05345cd855a029204cc2ad0bfd002e0058801013115c621c8ba0813335846db800b1b5e49046be84671b4e02642358d8e8133172c13d80710ab60eb401c85711b7a117c6d083c30f4a211c428884b067221bc3e488b524a202642fb8d8109d623122b8c3ad242a3f441e14539a0c637ca264c023026511ee42887c923a91006157825705490fee07b813287a7106492540cf85ba0e3a005c00b08ce033a120c5dd04e5067e2be857b027735e48318d9481db088c3c983a91fe2417a067c00b1b5e35b406784631ad2157c01c83c7108e214c20c919f1a65033e067800a81ab1f9c4478524819f36bc28e851b1ad6418c6b18d3308c635a406784651ae5033e2ae805180963792005c08f1b5e146c0fc82010a1a147492a800b1ae235b469481d71ae60ec4039855d019e35a401c83c7108e21444248f9d1f5e1f143e48fa301da014420285390b9a17440cf8d6b20c6358c699804b01aa1e8c5f98069049204ec35d86bf0d7a1f8c0b0419f9ae635c46b4855d00720f1c4238faf00e6023c0fc820103ae014420c840081df111c23a405181da157401c83c7109a22bc4238853076234a428d850d0a3213042638d6f0776404c6b282350ca2462435d86bd0fea17341fd889f10fe03bc23e848100a20f62077c5170a36147468884e9168903b628d851d0afa15ec6b190631ad503665a084e91a0d033e22d8d6f0982023c10581f90a32036469980e3019d0366047820b03f2146428e83f11ad634cc0718a5c801711ac00540cf81ae2912005cd4b24aa363c0058d9b007236bc2af83ad08be146c286851d00e603bc6978dff01b2235c067884710a221244298f9d1f5e1f143e48fa3080a100c06a84c701da37b48318dc10afa012c844824722fa16842cf869f0c2204dc35e84c881db15ec026842101da0f6a077c0390482217c1e340d988be3522005cd4b24aa363c6d7845f0a66002c6fa8dff00e617342e88d4908be035c06c40ed8b4201a435d86bd0ae245aa06cc0cf0072157c1e388510f9203544248fa31a5e143404a819b17e647d435d86bd00923ec2067c55f008e033a005c5370a66352c92a8d8f007236bc2af851b0a1a14741e3884710de19dc6968df91a8e0364462844b089e003400580ef01da0f4c6df906308f5033e06791f481ab00e40cf80d5012911ee047820b03f2035c07183f714810f4e4238f9d00724224123902923e202dc41240ed8a32147467440d99a5a00e42af83c710923e8c4238f9d10a614cc28d850d0a3a1bb426280d9233e379c8318dbf00964224123917d0b4247d42cf869f0c2204dc35e80cf01aa3ec206cc4c50dda34b401c855f078e2124434884710a214e41d685170a1a11ec07688db08920f4c05a807101b10f4e28d851d08920f4c0078de70096418c6df40d98c2634b428b850d198612bc68386bb0d7a227c45081ef0baa036431b844481db21bc29b80ed089a04e466184b115ad11ee30984c50dda00e42af83c7109a22bc42887c9108e21bc429853709ce19d435d86bd113e21946a0842524a611ec9124d4181623502929c52303dd1f8e3f1875ea44b14dc299922487a711241e987a29a8300e42748439012919de92a8dbd0a6e352c6c780391b5e157c1e3884710de1304227844b0016213445786770abe0f1c42887c50d7e494c0aa816b00d23502929c6bf0d72145c28d84bd0a2e146467e917915a949361e883f6a053067c06a8e01a49a02526f8c3b124a603c43d644c98992131c7d84de581ae47d26e1c0f70599352e28b92551b5e38046f8846b011e37942ae83c710923e8c6e1820b03f214746a5859f01c640148144df1807211ac6f24dc38a3614742be857b1b86418c6f852578e7a0e3a92ac46d1ac1494e26088c4a4a3198407b82db0599468613d91a1221640aa927c8810905) (ReplayFast.packedGroup 6 0x4b8c12e82e7007a0c249a980a6961729d417d8b0a99074e241754bab8eca424a5a5cb4b06e62eaa58ad3710436085453a4b0d961a0dac1bb8b14961b320c1b48b4894ef2c3418e8a76a7134e2416751658fd22d0464081ae98b32b9462c496fa2ca342a48ac96f12294e6627e8742821b0434363424980a609229cbc12f03b92a5e3c08a96a72b140c3a3498d8f1a263297bc50325ee42e482a539390460bea4f8c21b042227c29b9c13505f941de3bd877926e641dc12a5339838e08ba50bcc0d142e0c8c4f14a15942e303418f8a14947b05149b9412182424122514c2b926720d7a512c69f063e4aaa4f7c43d193527964f789e506460c8451249ef947a27bc18e8a28a72307c4295538f87c201829c6c2bd0cd942e63b6876521714e2e0ed846703a929a6536831f14d1242e486831f121526363c08cb492df263418e896e95872b0c56453898ef61de407c92caa6db021c9b64fbf843a3efa9c3c54d0aa618ba9c2c78d07494de61db9378a7072c84632837119694e062748c96a6ff4dfc5a1836b16254dfe973836918f94df63b6876509fa484a9bdc58d07dd47ce8f984e2a6f30ee42a59377817e10ba9bac78b0f1a32c2955c78d25554bae05d806095572aac18f8abca3574bac8d552ad8f1a4ab29b9c05b2681315e34e869f18ad4dc61118217043a29b29b7d14f05752fee6008bfd09ce2fea9b6c5e104e94dae658821d15794da62c683e6a6cf02ec0a68060a6b314f49ac536588a24d8e0c98dfe987704e409b8c3aa6c32aec1088b20a6bf0c8c54c535d8abe47d29adcc9b193210dc64953598a7e18ba640c17902ee32029abc4eb19f94d563488d788aa3158c8fa454b8a9615429a0c77b0eda1de43b29340a6a71dec3bc935180fa01ec106534f807e027a7e9c77b0ef24ccc9808fd2a69b004400980caa69701641f55349888e12029a3c5e104e14d161fb84a707dd4d0e043820ca683163c12a533f836a029a99ec2cd06314cee15c8607267307ec18a52c5a58a12f299bc0110036029a335c66b08e94b6634a92d8a66b0b04808516d89ce301a471c4e902f2238a06ac4ed01aa45b2999c5e104dd4cc643f8840a39f1a7409c91cf0d914c2e2f88c0e958710dc561528586fa0b04942496589fe4c2a486c90d06422592997c6950e894cb600f83ea822b05bc08a812522e54cae0b88362a6531a54972532795d60da45a6526d86ba49b41af5325831a09c2991d323063115462a8862ea64707ec1b15321807a04ca98fc5d70bfd4c7634a928ea63708dc11d8312a633178437653178eda1d949878744a62b1db43b283830e894c4e3bd8779037204ac8b9820ca62316142e1530f8bae18026e0c6291b814c36160835ea617114c92a530983220e2a983c7650ee60cc433f86e0a3df2dcc18e8b5e96cb47bc5b2466b84760eec33585568ea30af418a46cb863e4a1a363c6cb0ea21b1a982c0cb04194c0e10b89f0a603020c13848e9827223a21a0c6eb06814bfe1ba832311954be697c84bca5fb2d3c1918a7aa5f7116c24b4af386ee2bca97cc4511bf94bde348928e8d1b0cc434652f5864a4bc2280c501215d4bce5e68439178d4bc615c8fcea5df054418c510188b2138a392d1010e494bb609f8480940b10f421b8a04a32301348c886bb8d76019a975c323063a3172974c2271bfd3f767ee8162a5cf13b41bb8ff0a5cb14243a352e3864a0bb2970c2b90c0d1ef60fd831885f704dc17d47a780ce1ef43d3509b842e0db484d52df8d3a120a96ec4f909c14b6e83183f6a5b30e0c3a352d7809a4a4490152d585d20afc1c552d381e6054a968c69f06421b22967c3c9259b1a5c2b95111a2220582965c0fd04194b2605f807d010237fc953842e9ecb1c6c38b8f64a58f114425e52c588be125a961c0eb08993efe3c581631f7e1b12960c8a51f3a098a952c151062d44be1c0874884c7160c131503981fa4a92442c21506ee232a3f5c88510750e360bc87eb225d06ce1c684e0836306c40f081b298271db43b290389447304c511843918314afe5608c850646331a95ec34707154aee25e8459092d4ae66468c3f063a2b2a95bc78d11d14ad61be80a6a35f0b648d748e9843623a2959c5f1193d4ac62f88cc8a02306441b1406ba02201aa957c57d23621fe63fc859e99971e3410d8cca9947328c21c8cb0a55b086c955c3a525530434364528f8eda1d94947438d8322061c1c652a780ba123c1f652a586920b32951c7bb00cd4a8634f81371f6146d600891b4a51b00f4946529f8dd2226a94ec07d0376029a94dc2d71f9d2e2e5c5832316e5332e8ac8ccb074929f618f8a7c8d1b1d943b9868d0b6e1b8294cc0331c314a5e1a68272a52b074c05252938a1202927f8d05f1fe22112948c8a300cd4a3e2818742a51b07340998023013d4a2e07d8456a513092c18b52878d3e1b225cfc439173d4a160c2835ea507213c930528180fe028a93fcb9b16d60dac5ba527da45a043a93dc0f9059549e61b085ef031a029a93bc04b23621e963d28066a4eb089c0ea40018afa167c45288ab1f3a213c00083c6a4e7194407482b4867b0cf41e3527181d23592937c8cd0d8949b604382709be308d46f8526b8bbe104a88bc21f222d483e2ad920e8bdb016c2f6516d842e45b2819c229206523861cf88e0a3ab16148ea4df3842e37ca6b8c4e91ae1)) (q (ReplayFast.packedGroup 6 0x32061b4837316d504363c6810d0751299e2548a6698df0db46304c558d3a4aaa534c32314d12e2e00b8025014d299e62a8c33055a073c3b6876514ce139463b4a67990a1dcc0718227198631bc3c9905120be225c4218a6707522e2c191837314dd31de34a874298b31db43b2932e98ab0ab40e78c3318aa1a5462c4c6f8446086c5644c59811e1db43b28773262a1d143a1836506fe13949ad8ae510821fa48288b2f1ade31c262ac69501c2073c98a87650eda1d0c3a2837f12292b9658a8a670f1a3e52554cae518b20c8c554491589fa2452619c1cf26392e2e5c58a8294d70e8442088390fd24594414878d14d62ebc6b7817918dd24563bd86250c523fdc964842f014e4a9c00a93629217242c48a4c31809a4d72610c79107512a9621b8cbc921b0c7c1918aa49217242c191890c85f31a7c17c4bb982f205dc6104bab99022cca55bcc3f086e30e251ec3830eda1d9499448278eca1dcc1988b0a8a8708dc12e428f9916323421b8c86839f073c15682a70bae18049ac8567051e08ac80c85431479205e1c1848b825e0bb2147c5d7055a180434681cf09160a9c3b988272676175c30085670c1232142b7825d047a0fdc24d83d1193a2eec5ba8c61192a098434e828f102e2acc09c924e904f175c15686010ace15bc15381cf091609749a0805f07ee32120e7c48b055a0a9c2eb833104b60c941978827039e1802413c31b0bae17ac3b687650c021a4c2b78bab104e1d1c1b2837f05ba32141fb849b08ea0f442238ab3193a326410e8bb9184e2eec58e8c9516ea318409b917908fe09840d18ab697731e2c292889110fa11f464a4abd84c22ade43d8aa190120a12413c4e50e8232141fb849b26fa119c1e882eb05622a8465b8c33164632cc6558caf0f1e209a550cbb915722af45368aa115762adc3c48827a23a209c6f94bb998621e245dc821d0a4a309c9c98890977332a4617869d02722ee2618d37518624dac65882fb104e14925dcd18505f5150e1c182270eda1d9429e85430a8a1a4c2b382ed04ba1d1c173811903724c4c184907689170ab424583830bae1804349876d0eca4b920e7c76d0eca0e0c3498747054e0ab49ac80bf0a82089c19290170dda073c8768c82969721f423f463b8f2218ea585c68b0dc12bd63c8863b117e428a570c32526364512557d057264a411a53fc1f30406038a245c2ad054e175c30093590ace122c1159019065e28f612e8a3d14e705bc9a98125014d122e2eb82ad0c02159c2b7868d054e4d645d5876d0ee6122c533883d108221f44498cc707ee0f441ee84271a0e417c2728adb19f2036409c8d0108fe111c26d4a67962a299c18d8a7326762bd48a190a31a4129ce53b8c5922860dcc5b28a8894cf0e841d487911695122e5d58b15054e0ab42eb860126b202fc2b3856f0d2615149bc876d0ee61e342458a6707ee02cc1e883dd084e0f848f98a7306ca0dfc3a08f9504de20f4420808d10fa224c53f8325155e4dbc16b804294ff1e349a0825d05ba11d4223847d167233d46f98cf294e71e34349876d0eca1d1c272846705d60bb497182b106360ea441e884110fa208c449852514e62aa488e8ae094e70bec8bf8c5494cf122c3c68bab162a0ab42eb86010ace15bc349868d14ce0d941bf87411f2a210441c8893105229cc18d8323063e29bc53f8aa2955f0c540f980e294ff0d9425e8fcf05620b5c23a845114fe37cc5634a73962a1e3453383651f2a20e4414884111260dfc349868d054e29cc1928365097a3f3c15882d708ea11445358aaf14ff31c47f58cd494e70a9c1568693162a299c1bf8a730f1a0d947ca883910522104449868d26b229fc16e8773202e09740f9934100be4b1253fc78d08ea12f42288a7f155f37cc6604a7f970e31c466a90bd178529ce3c683651f2a20e4414883d0fbe1a349ac877314de29cc08282dd1bf204d425e825d258a0f949a04a7388ea12f42288a6b965a2c4457b90bd15dd299e3c68b150d261db43b287730e8e1394533831b06460c7c1768aa3020a4cec5378a731f2a29ac4204a7386e60da453f4a6b91261fa42928aaf20b629d2533c6930f1a2c541d4876d0eca1d1c272884111261e342928cc289171e345d58b150bae0ab430085670ade1a4c15393590bd61db43048773011e0384535831b0646097411e848b07ee0f441ee83e126824cec84983650e823e5441e8841107221f43f4880f105231dc082803d08be4a7426f8a668917175c15686010ace29ac18d831f064603845d582a726b215bc349868d0a7a1dcc551933b21261d042454a6b81c2175c15386ed011e1e345d58b15055a18049ac80bf0ace15bc349868d0a8214f42f5876d0c121dcc1d4883d108220e43ef887d0fd2203c4148b0b06ca0dfc3a09365064a097411e929b07ee0f441ee8c77020a0b5c01e845f062a4a7426f813502c2299e53381a903ce05dc0bc82931771299e5398a6b14ca42f4533529b8a7a122e25e929b09154d963c68b15075220f443e80e1011e0ab4153936509160fdc1e883dd18ef11d4223847d18ee33dc5c89149179111f634e847ca6cb0b7401e825d253a41da245c0bf0ef61de423a84bd259203ec245936496171e341d488410fd2224c41e8823011e1db43b2874709ca424c233852505d60ac49c48b0b06c205c40d7837316c60bec5435093864a) (q (ReplayFast.packedGroup 6 0xf5c6c98559236636646cf51b3890e403e289850f197e12a467a4d99889621cc42683be9aa74f9c21f4d399b764fbc9f68d39109221a44238faf0a7e156428a850f006a403c9f493e10882035c6a98d9f236636629f7c559118e34e29f6c84d11124fa42778da4a7d7211c1df53e9a7d236b2807c3c7201e112a9f4c5671b694f9e9dc83be8897193c2888513089513be288850f0e2a13ba9f2c0d727a94f8e03d80810ffd4f8628a85110b920ffa1ebc5150a260f5a9efccc5197a330c9eec79f1f214f6e43588a8a7b3211c46353d7839a4262159c659056510162e48404a7ab00c403351f18afa012c42391f11f3a44ca7eac6211faa452a608c43d087630429e9ca41198610e465e53d1a6664f3e6e387fea79b19f43438dc0a7970e74355877ca3bb022c8ee53c180be4f029e4c3830e954f1e35486e0a78b1e7c310852b03ea10ca9e1c017004a028a7c0cf8104a94f062ca83eaa2630d3c89853bfa1c60b22333c6670cc61df29dec56f079d4eee21f93b990d6212a9dbc65d0cb61df29dac21306f2024c0d753b38df20d8a9d8c21f275f0dd47ca504b823604b4062501d843e0d9c7ca4859816e407232bc79304460ea441e88cf0d3a1b2409c904b06461a743c982230a1e0e4c21b863501da0ea441e88390fbe21f444d8df922fe45ac32b84c301d6013442c504b8646412a9d6c83d10fa45fc21c92031f5a22529d5c5670b851a9635386a50aad4ea63c9822121fe05829d3c5dd1b7d4e963cd90670d4a19f437053a38d3a1b22825d14d20963fba9b2c2af019218b49b28fb68b6b412c61045ab8b5616d29d0c409086916d62da8ffca73f1e543a1539d87ba45829cdc3231fdd132e30c83990a2220f4420883910fa472444d84cb09014e4e11392750e82075a9c4c02508254e1e0eb9383811e04229bec37d0bdd4de61f3936926eb16443be5371a4ba170a08fc60f0c222f02089c11f02260e7c062820d030643329b5c23705494d9681e82a4a6c7095c0b7536180b20fa29acc21f1f294d4e0a2816ea2bf087c086508f846e15342a2915e81bb087c84780dca66b2d34216532d8a9a4cb2997cb5117d20dd46004949824607624a3c947129200b2375c6eb022147a629e91e8a65309e47804b4d87da01643ff423f969a08fc5ad52a9a5520ea2992c21306f2024c1c6531d8bc6103298bc6890dc14b96284874aa2bb1db43b0864a8b63169c2d88ffc83c71a543a541e184ae0c62088c36704c21e4430881110522078c0f3915c82232044407882b10720d140f090a2821716a42d98ffc800b0444002810a99730edc9724b0d961a4e0a3c7c78f0f0a32e22f6c0f90bd924562f58914931b1e2c4c64cb18df232c24f8c21913e14c563c49374a5bb1bdc96e47518d5e1d4217dc32105f54c4e37e933492cb1bec4b252858dfa4a12280c6f70a014a9635a92a4a27b0e0489e523b8a2a48ea7d9c3b71f654bee3a0873b05d94b962c68556a5c71e2c29252c99fa20efa23dc47b078d036606c8d00a58b493c78152bb9c8e09ec761529b971e2e5421b8b96a49f4a6c9274c8196ea3204578529b84fa09e471f524fa1263912916c6371e0146ee10d905aa30b058c82583a0a2cb022426b8192a0e738f413b8ea48cf7159401d90730cf5001e32880070cf145161169016a0b7416c610511d8572415a85dc45b0cd935065c48d41170d1e9601887a4a12709ec13e8ec0a0ef380c13d8e10a0cb04e423f505b917e18ea565d359261d2b0e5618aca917b22f470f4aa5954a33126f4c0791bd1406683291e4917b389470c8e031c1a22f47094df180e208cc9164d6f8ade4c3a670cf9920b132ae07583c58aca0f12641c5651e6531de025804d1d5d30ce17682ff05d530a62b1855f1e61304e01a8fa49773194433c4bab915e1a4e32786788d071a4c3414b158eda1d943a28c130d071a0c82a4aa78c4a3fdc9bb4a73863e2a9a535c0791be102a621380a880d7231c01a806a94cf00ec7d24a3d8b9609ec03890e7012d24562b19014904f2b9458d8b7306da317a19fc17704c20cfa2a5cb151905073e1918ad6824b2d945404115947a0ab415381cf022a209c2e084b30eca1db4345874309ca1d141bf8365095604948288cc2824b139464184fd1932326c3c78525111a20a46558b72822b0a9c15689150a96299c1979387022a30cc15382ad122a299c11581cf0eda1d9463b84b109ca0cbc5398145024a023c27e8a6b26b5045611580e314fe0452535cae5164e08545358c290f222ebc5d5831f177130a6670831f187d2b96572837306d22da2572caef06ce2c42092c37f0eda4c6493c8cb1024a413a48ac1cf0eda1d9463b8a670962245253bc215144924560e78a7714ce08ac05f8915203129de3b6876506fe4cba533ca67054e0ab405f935914ee0ab434a8ae5262d29de5338203017602fc2548a7695130c846144a7d96ca29f45444cb186fe0d8253bc1cf237630cc53b4c59a5f612f253bc76d0eca1dcc34a92bb0e8529a65348a7694cf299c62c869515cb0e0c1bf8365055a0a9c0e7876d0eca1d0c2728ae509fa0d941bf83831906326464e8c9b0f121494446882916ea32ae5dd8b1d18c2325c13090ba95cb1d943b681cf0e86139415382ad09fa1dcc5728839105241445ca8cfd18f242f45e64c59839e3162643c82f102642b2641d37126c1) (ReplayFast.packedGroup 6 0x2544390905f28711c86a148785111e225c45c88430e420874a1c945586ea4bfc8ab89d28e4350a448986e928aa1c82a2bc323287151561ba9438a8a7139c4d54cd399a63f6c10e8908a8a30ddc9f4544f817e10d2a26c7870745455e37487870e410d0e8ab8342a89708043be54498d560c4aa23c7af077d51160c2835a81ab1e1406a5443882e37a29f5c2b906260c443b593eaa3e347c493051098abe49848849202a88315948fa42498b060922a1fc6e1287b1dac3a2543b876e0ee49bb493789fa24daa1cc021003200ac01393e0a86f0edc1dc942a939f24846fe892e926f0ee41dd9216926724cc27584ed139d24ce49b84e7126550d60978474a8670ae417354318c5a0edc1dc80c9086950be0fd81f303b150b677f874d8e9a3cb2a15c621085950a60c391209f6b03247da5427857247fa7f5d1571fd5509691f88eb01fa3ef2a11c18102320762a10c2251ff1507e2b68600a83b1b5c3d0541b8e6a1cac3be53b9a772110aa0cc48708e9505e39691eca62f1e5498b541589aa11d2982c5d70bb21df25d2c137064245325cfd3512609282e5058b9f1749477e29f91dea80f030ca03541398523c442ad8f0ea82319f4343855681830e7c06080890419503e2f2835ea81b0734990510d8072443215ac651056900062af8000a81700e4a04c55f0afa0cf2a03c40b0ffd501672881a31d2941fe01d907e9fbb04e47ee917ea80718849bd52ef8d6a4bba7a3c3dd1b3139ae7b38f471cd550063808362a7ff165412b8fcf04a9228e45185a0a7fb178c26984128bcf022c2f38270a7f715242a085c2871b13ac1c653d18c420f9421950f184da030c9e84d65863a43c2121c8190462194407487f50f46090c6b246ad8a361ab29fcd0e3059d4fde2a085fca34f193c07591a6892b12541f753f586920b3a9f9c22703b12ba68d58ae88fdb0e5c09b87eca7df2b5c91cd23915a14fae0fd835ea7d31e1c0bc84eb175d4c3637e930ca7cf012c9ae4f4784f63d1a9a1c26d01064d0a9f0c985130200b2488c911121e00b29efcc0d06462a6a87fc21b21fd0ace07882b2a75b176c20953918b5a16dc2ab52d3a5a608329c4c5530a8a1812885c039078e0256885809498fb09f47214a7d94fa2e6c1b58b6a94fb0dd41b38c7c824b29f40924f7b8ac6157c2b28f7a9907157c641536b8aa615142fe531196ea2e641918a84a5bb151c29f85c2a59708e49b552a9873a052496591ff8d560c52891d2bb1e21443e2be859ea19f3e7412249ed8436087c4f64fff907a233c43e87df064610f43c5917f02724e8c6b4914d0aba01349d64de3846601c43d14b9d88762e726eed10d118d36ee01e91fe9b3f159c32285fe8e4b1e143924d118c9e113a669c4ed042e3f6a430c187045213ec0ec4755873e18ac3be471f842e3ffa32fc58907cd079686781e48317063c0c545158e7a1812277cde30e3d112e2688d8d09c107960f2844b0a2a143c289849b1a2107960f284ef219e1d5432f87650ec21d8c289850f19ea26bc4d9845d09c61d74604840707c61a5c2ab47558a22144c28787550a22144c24c84a919a5197e0f2868510c2126432f486183ca1a142878c0889c710b427187fe8ebb367c21944ef89de433c287851119fa403c43084510eb9218680790cf10c207f421591231b75218680790cf10c21db46ee843290c3403c286845109be07ec0ff88610efa1234219510389a2155c20384e0a19f1264807465f8a26301232ec65d0cbe49526f5c1910e060d7a6f1c8df10863e526f0c56d0ad2192a6ddc209040614343be8dbb1bbb0f742254dbb892e13542164d8d877215b46c6418b831600b2271c1fd0852138a1d2d0cf074936969c485569b3f080c24b4cf9885a10bc3b6910e8ebb136c26e876d22251a860c886a08eab367c68b46fb8f3213e49c892dc89a31bec37f855687af18843ff41e583ca126426881e58a1e144c67a83d70eba07943aa8513192a12ac2568cf915a60c8c9544d9f893633526ccc0bf086513be27785110a26143c67a84f719e5354e98885c30b1210ca69cc089082521863b98427092d13be24c84d18936112e2878cc287af13bc22583d71b7634e46a988611bc23664433886f1bc6121c26848618c6e2182277c463089736946dd84ef1a710f5e6dd8d391aa618dc28a850f089637749f783d6889734e431b8dbb0a2a143c22d844b27d9354e2ae8d9e89a3144428984d119e534e669c8d528897214c43783d7089637aa6dac5d90bb6136a6c6c5db0aad34e669c85130a1e36341e784a9093633d26c6c50f201e0f2c24c8cc29aa736346a98db49aaf18fc3be4d539a7236ec28a85130a1e4fa46a993df088210fc06686310c024c3c2e285db27c202946ab8093153a2cdc8818b38a7c3144428785070a0233f26abc55d0a2a14446ab83ff1f5e4faa9efc55d27cd354e6dd855d0a2a143c30186311aa536b625083ee9a7334e49ef8dac90c3145428793e1087e21a443053f18f36192a9f7c85710d610fa9efc56f0ad636d431b83c90a2a143c9ef53ed90ce10fa9a5c429269536b669c856b1b594fa6289850f17222e042508b949bc7112c6f14d399a7236329ebc03d27ad46ce0408d93807a028a436c081014513be28a850f0c6e10fc436888909dd34e66dd8d931a71367e9f38d998a2a143c31b843e9b2715641df884710a6))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c4b08325065e0cc44b8891713ba086c3c69385121620f2178c961047624044a682f104c20b9c347897b0f7a25c44c789dd063e3b9a178c98f047608dc11c8f371e7e3d041788971132e414c4ee8323122d0bde41c880f10820e64056821f0caa0bdc0f748f38f0e4d6485988f2932f08ec11b832d289126164318de892b7061c27f90a8929308944a449518952142a3dec23b046e08e41ae835b0ed61ef249fc2e708da0b92482c695279124064ad8951054e240449f84390552241249fc93f0552271a4a8c95112b60aa44eb82a7120125ce9d9838492071e1c9d8490192a2256c49f89731202240a4b9c95112b624fc21e843b1389240621b8900917f04bc0eb463b8c7622fc43a493992e624e44ed93e913a125ce3c88973128227540bc8bae92e717c448c93e912a925ae10f8c2092d325144c7836f12e5259e049837927d1257e1b5935892a312a44c9493f819218b4965493b855a180249bc5450aa61802499c5bb1f2124be37b8746925b12341f6492382520ba23f2c1910fc9248611d823906fe415a313c62705492476114902c92370b0c1b14913803202cc04e90f292171a7c09b87df1046233c0b082fb0d8a04148b4482f82fe1bc41a28285101a20ba484c96f1a0d23de24387aa91eb0d7c1ad85e50dd923c69d18d2d22fd1b5e36786d70ef923be2cf83bf11db14cc40048e399be2cbc2758cd491070e040ec47f7842e08541098a388fcb08ec11c870306c51f5e10a821311f11c8627687228bfb159c2fe45b5843616d46fc46e78aca0f1a372c2272715006600c89968ca71e6c2de86e08a271e54585450fa0ee388a262c76d0e8d00662578018892f0e4c0bc8be688931aac18b441d8f6e1f940d443bb8f0a14921dcc0ad217e4ed21dbc6e70dca1fda1dac69f063e1b121d5c76b0e8d07b610d8c2083d3124435b4019937a006424d8996803326a400c84b1132d06ae2848474803300640f6415f8f324252015c78b1be5006600c802b126e26aa015c02b0fbe20f4a2b94390f1a2dc2015c02b0032257c34a8139076a0eeca2b94391bf204140f48474805700644af86950272107434e8477076a0edc1dd851f0f16087401584bd2876057ca2b8161020a23bc23a415f843a1e2c09c85130fba1f7c43c889122d645fc9718df3098a125c496841f0f71024684292e28057257c20e801907720414048802b11e9024610e878b02720eac0bc8df309d2224444787df10fa1f9c0af916b22fe06ac026844901ae00c49ea88ed0f761e8c04888f6877308743c586950272144c1da83bb08ea1394971889110fa45fc329850f076e0ee4055841f085e2692329c8911046223447a84970ca61edc05780ad125a50c448e465382e205fc491860725c20ac417d89208a1f238c24bc3932871107600c895f0a120ed41dd8695286907a628189b2805710f421c841d1275009e09c8df8803300644af402184aa097200cc1e9095a07a44d9849728720cbc2588129005600840138019209e251c1ba905109ca139c890899a892f07a425889a0883b50dc49643fd86fa447a0f4c1e9136612a44cb41e983da27040f4898525ce0c8c4de41ed805600840138019122107a60158021004e006448889bd043a27043c287210a3e143c1da83b707720eec0f487dd0fbe21e4448852509ca11d4097895112661a8489084db19f2248c0fd876b125a333424b841d22fe24ba0f4c9c10e420ed41db83bb0ca637f4a2b8909025e11d427284ff03d21a744d441e9876e0eec6fe88f10f0a08742928891119e1b1433986710d9221f41d581e903da45340b083fd22d626a21fec0330aee03ac7e587d110a621bc3fa844d0c26467c8bf41ed827226a20f4c785043a149444888cf0d921b14446888310fa224c28781e912160ff40b181ed02721f5a485c21d0f0a1494446850f02c2421c0f687d7a53e272a0f4d16b13961ba426681e9113d0ff60198671112221f444983ab076a0ee40758fcb0fa21f5c429886f109a344422692610dd245fc44f804d233e377c1fe87a2921308743c2851f076a0edc1dd8951125e04e40b0810508ea12f4477c4e50a4a224446791770d91194e485821d0f0a0ed41dd88ef08ea13942928891119e194c5d2896891df04140978161026e2482329c21d0f0a143c1d583b50776208c477865312d204dc34f82fb25a245640b086c5046a03a42ae857d009604140198fcb08ea1f442728f9d10321fd429290351236223430a8ccc8ca7194c33886c491df208c43e821d22d623bc0b0813712cd23be10e87850a1e0ed41dd8105006611d42728525111a225c48980e7021e1f4440c88ef121205fc4b3891b8d3e0bec15a86c491df0eac1dc83bb0d4213fc49188ef124205ec92291589227220c272803307720eec26689090d4213fc49189511242333436482fb0fda4564145857701d2011c123810f0fb21ff2484c9cb0936266a390c9c10cde1c842328909130a24fc48d83b907760ddc97384ed19a60c8c37186e909b6244a49fc3b9077624fc1bb84ed19a61b8c37484db13a5259e4b5849b12cd25461db83bb0d3a1a7c4e749098cde25443c2851f076e0ee41dd84ed1266242449f912109b608740fd876b092e24bc34e898525fe0c8c6114951a8720ee41dd822306ea417c7ed888f112e1b8c37488b91086136ca2a89128e4319bc232942928a6) (ReplayFast.packedGroup 6 0x146428e84c119fe33f44cfc43719d12666272876f0ece145c28e8dfb12fa1d0c4c4c69512e9261e28b8519248525f628b85190a3a406c81d89590be225e621b8cf092b32e4c2738b9a929b13943b787670c0625343a38959070625de28b851d12eb30244b3cc0b086e300a4acc94d09ca14644a980a50ede180c3b387470bd61474047851712ae2e546828c09054e0dfc9ad8bcd229231e24abc437167e13a467f49558a9e1504300494d8c061464272851b03f208042b6873d0c0207642a3854f243e4cdc22b901f09ca07e410081d90a321474805894d12aa35ac6ec8ded034a47324aac4e503f208040ec841912a7145c28c851d19d233ac2748b36929b080427281f903b2145c28e8d6d1bb606944a3cb3d166e10dc59f49458ade18024a1c04b009a04ea49ec011244124d66b18d48925702bc870492989a65052493d0731d55248635192ec92230dac7f848fd8c8e355a479c0c3018e045a40ac0f7281920460ae91a68eb30b3c16582d10f651d4e8b68c08805323f44ae809900520e0c3a989288e470984056881510821c8a3a9c94d005224844bb8093013200a41c18025002e027c480823904c238fa014c029137d1c8e148875320390bde1488759219500a647e870727120bdc04c836512020a24014801f004a005c15793e10c42087c3c38f95132616fc325879b0f3e26e44d784b112223ffc391474f84f63cd2390cfa321120bbc4a144cd89d6133217bc95d01320bdc4908383134623f421c881111e61c8447e8439043e1d3a479c979095225d2408c029003e009400b89570952251a3a7c09906ca24044aa82610e9e1e3485688111056432c0bb8935095624f217bc8fd01320bdc1be88f3134623f4014801f004a005c9f08977129a087c3c3895485ef23f417b892b087224d4254892685ef23f417b88f3939210e44ec84a9133d0bde47e8953087202641b289590fca0bdc42088f30e431c84254897c85ef084c04c83650fd20bdc4a28989012613ac84e42f785ee024ca288999095227324acc38b0131254e47e809907161f944a9892b1392261c4b389c292ab02641b2890104c234d47ca49438b42464c034491984c2321c86d42f781320e2c3f28901015a0e642a2855312aa24644ac8953128a14443748179042642cc30c8787092e20e409a889b0d360bdc57089429ffb07fc0fb93869fdb01748be4fdb89d64c927ebcce103ad220e0c288829fa706141c093f29f37089482781d48fe701343f94f99818e00b24a4c09d24e9221604d809d139d1fae27f8187129113360bc84cd0fd622127a5cfb7278124ee040803f014615bc2ed893a9e7f15342c5858900c200b279bc07d267d39763b987650dc1395e2ab88d10b85169622a802c8b47169429685a29be716349ba4019803250426efc0192721112e00c844a9b4b00646d24dc18032440a268c01909a1062e00c818a9a5b00648254cf98032401a670c01921e5042e00c810a8b5700642d54cd580324e92352c0190d49044e00c811299a700649e645b1803216c2665c01919c11a0e00c8682962b006458a4ae180322b82611c01925ed2f9e00c936e97bf00646e04ba58032494a5b8c01923a92c2e00c9180954f00648b942bb80320aea54bc0192199045e00c811693db00647f649dd80322f7a4edc01920cd275e00c905491cf006447349d5803240824e9c0191ff9274600c8f9a939f00647cc414b8032052a016c0190059155e00c85569397186488b49338f3624ca4e3c23b046e0ca4a2449c59f7a0e224e0ce3d1d7209ec75249bd843646124dac039078126ce31f8647135707fca2540d5842e03524d4c21f0751257e3c3895e934b0dd4a2649a180be4ffa4cdc6f7273124e614c8938931f499c04c491b8312246a4c5c329284d12562c8849492f7031c9e8497181fa4fd24b6c22313d91e3e3c9878e92d30dfc88e49638c4a501a062c019051224040624961872e4a824a0caa71b3124e62f08fd292630c8c956492586464ada48fc211152d245e063938e920f0c7466546cb8f1a1b2a391c49b134d02664a680990472240439182611d81026611d82390132415c4a6898106ce25da47cc9af086e268a46fc0bf0ffd1f5e190890b11211ef68a1900305251c8e11d82390132415c4bb4721931623e421c898685e3126c7eb40999202253404c8261122e08e49c492c51e960bc49e14099813225da178c94d05e217c4179c2ad1369026648b82f1129a08ec11c87e506b61ef40c282f3013225b448f821509d64fa484987b081331c8411d823906ba1d841ad81850fca0bc404c84e5212a249427687d6813308ec11c835b030a0264047872105e60bc43c3817106ba1b8c3f28917175e1c8c15689388e471e1c86987230446086c46f8935120e210c25c83a3063e24f204cc0990e43253417982f10f0e08ec11c835b03e20d743b086e3030a1f9448b8025002e027c479924f107622e439184e50a561c84492c93109ce24d2390c7230e421f5e27589cc85e708ec11c835b02e206143de87e5122e0bc44a689010732009411b80171312258c492851109d6250447c809f0fae024c1dc8e5705e639724a0c099047608e41ad81851715026648b894d0a8a154c11c80992589245e178894d047608e41ba837912d2511449242f1929a08ec11c898f05e20d9c1b9897b288a2502178c98f05e2)) (q (ReplayFast.packedGroup 6 0x16f434585130ed61a9c66a87448807177413785e7214d0cce299840284170c8c32b42078cc246ba0fcccef14b210e4683419f8b061fd209dc3d30832469442b400b8016369c09d84671ac104ee69d813b0016369c0ae84851b7a118c22c8d8f1956368209dc00b1b4e14dc69d813b1aaa067c6d783331b2a01342658d61075a00c4695800b1b4e082c0fc851d08ca11646de8da10aca081c37380eb20fa299c4238851109a378c0ad886f0fb622bc6be92c3089e3f2c349924102f21ba43c08d9b01c601cc91d80d711fe1e8a0cfc4cb1ac20ef4018800b1b4e145c28c8d8f0abe119422c92611b7a3684428884d040e03ac3ed88af0cf248f4087413b8cea366c0058da708c61dbc6d7819f1a76363c01a87670abe0f1c423884910a63e747d78fa3238e34ec0cf919f1bd204ec6be91b100fe483c144914b1b6d1dbe12d8d868ecf157c4a191f48d831594837453788c6363a28dc84d1369143600891188997002c2338da6890b002c2328da688470b5c40a4421834641fa20dc0eb0076043c81883c0880b16bc2ab4395880a003468843338a3614741f9865e840f193c32882071b410aae33c85372049081e91a8d808403008c22b404f816e18643de400b89ca1dbc10387670a2e08043ba85190016013c67e8c090996111c91a86c106ca1084303894d0d2a0aac63c8b3d19321d0c199831b0ef20c546838c4b09660c7456b4333842a145c28c8cfd0de20e543b387750836341c4ac85170a3233f428e8ceb0a3633d4286833315ae04e421183a08837085428b851919fa1bc41ca851d19d6146c67a850d0d3a1e349c28841107220dc44d841b099d1086027851718121b041b284cb246a111c28c8cfd0a3a33ac5ca851b19ea14344be8d09025e0df43748c9918f21e1c0bf845d105e2b5c2598d070d3a1de442283271896269409f883d108220e443e8837199a121421084ce908b48d41744779840e145c3ba831b063e1de2417c3930a2e146467e86e90a3a33ac28d8cf5040e14343ba81390436108c465831b063a1de618a8c4a884720f4420887d106e07bc23f8423099d1b0627281f904021b04868897c8d831dbc3b392128bab0c7462544cb8a2e013c60485d509ca1a5428c8cfd0a3a1d9c3b787430faa132a2eac04f0a2e302428c8cfd172a002c272820703f208043ba851d12fa04bc1fe81d903ae32641b2900b0d820b6434782df1a0e0c54625831f0baa3742360c08f0a2e31e428c8cfd0ef21d9c23a91ad0c9617ac417826105522f32265cd9b09823682155c17902fe2cf41c08c78809f013c4c3804f126a146436091d1027225f44a9800b09ca1dbc3b385170d2a152c3a383650c1e132c422883d108210e43ef816113322cec529819923920aac5e54999809e254c3b7897d0ece139434a87470a32183c005843906fe13a45788b1313ea456c1558af88c1f4e0458e44cb863625f43b3876f09ca1a543a185fb0bf20c7419182070eea194c5708c4e809f1b0400587750a32013c18d84cb098e26640d4832309861a3c32944cb809e1b04265860f12ef4f7c5f5460f89ca013c18d800b0ede1d9c3ba868912b21d0a265c4e51299013e027860f09ce33240278519099612bc261460f809e146426584c3095e3302027c00b009e12bc30749598c8a1b82027c04f09971b0400584e50ef21d9c0fc82010a32132c097894d03ae07648558959098e06a404783650d3a087442292ab10761664404864b0bd60a1a265c6c1001625dc265899892ef14745c78439055a280a265c519180e0aa4272876f0ece07e44bb84cb1566456c55690ed070240fc8a98748899714741568b310996324c21c8a32899704e434e821d0f163fbc7ff84cb149d25de28e8bc708720ab4509495794b6139c529494d8ede1d9c96c46c1801612c4307c5170a3a14e615693d28987459c68741a9992e139c64f411189622c9a005c111098606540058129130d002e261819512fa254c088810509ca1dbc3b385170a321b045ca8cfd1a0a2b5c0bc860f042232648528373108230243f4869503521d0c29c800a8d83130c0ca894c89870444261812f12ed14e62cc85eb15e9131e87a8ad48987145c28c895312ae2cf2088c4e503f2080428c853903ae254c4ab84e5040207e429c81d712fa35844a987790416145c28d85190a3a2e5467e8d05167a068c26187d512aa356426084c71ab648d422b80231812181c64c824118f204445e68419054a08f409d44c39ac2139410081f90a72075c28b8b3d0346254c682860f12fa1dbc3b387431aba1a246838789098618dc6d744c38a36145c67a84e5040207e40eb897d0d12341c34e866f1a4e146467e850d0b32117436084c31ab525f628b851912f3259c6848cfd09d62cf24b3c9bf1686139c59d494d8a32268a29cc94d0a321474805808f09ca1de410585170a3607e4100896712fa40ec4bc901b1a122e546758cfd1bee13ac3748b3d03b20d9460483fd193231e4088882f179a097c15284190a7125e628b851909ca25344b3897d2076146428e897909ce267a4bcc51d12f126fe27484ed1a05266628b85190ea71d4c607497d8ede1d9c22e874292cf253428c851d201613943b787670a2e26646fb897d0e861a544b38c089347255c4a949679332146428e900b0ede25343b384e51bee25f43a1869512cd26664a689990a2e) (q (ReplayFast.packedGroup 6 0x161c35b4b1986ce0dd458c4a7d94fa31841b78c9e98d30dcc1bc836d18d14bb60308ce0a5b3094c9654c418f2e1d12566cc41159a2a8c18f8ab0a5a7232c3b782eaa59717e42fd89d322394b0e39685d90c0929de66e8c3d14ee2cba95ecbaf160547f66608bbf198632148ad8c6a988347f418e83231881375e11e839104aa505c66a4ca9957632cc8bf8ca89b9f2acc64e917f19292b1e5678ab114de5144563490d9bae313c4868ab2989f313c6e752b784061ffa518ca311496241c51352b58bb21c1294bc087252d4ac624f86b70ccf232c33352ad83ee08140b75221871e48841c552a98ace4822950c5670c014a7e3c486c8922b159448a8f34a1530d8c37e90a8a5170d1c0ef89c90bd13cde01e8f36a4cf004c1e7526385720e2a92ec07f256a465a929c2d105ba040a922c6fd0e02377a920c39b0996433628b90cca47b0474016523ba5e246f291ac6fd06c548a69f180a6a3ab1dac8ea5031a0622532910c2d106c548264cc85fea0d341a437086ab04a9475e07d845699f3026c67c51938bca464a8eac5e9210d47460808474a0231c0c80851cd93321c12244c489097941de0e39076a38f15b48ef85fea35f234405351ab8312083407c8362a097006c82551a7837623444cf80110145469600583eea3270d3c137518586c60e2a8c0c53d105d45f6214899ea2ef002c1f65173844e075a8b6c76b06960c628b4c583105d459e24d8152a2a312bc2588336a1271cbc849514da37207d49808547105d44862fc87970bf61cb488ed087099544663b5834b0629440e1c382c5180d43d61c58115070943ce00583e8a1cb142c22c86a0939f010c0164901851224040dd809d139d438e35583290a2543863ca8814a1bb487c99050db864e4312868c5d9219b1bf42ab50cb8d5a1ac42ab50c789da2c02244c48908e930d661a8cbaa17f10e4649501f985e407c65950ab843a279a333c66708e9259e4b38ff0a1531c042ab509d873e270c80650678a8e419a849c7390995313e6278321184d14a60e58529045d421e35986af0aad42162469062a0fb09cc2a782cea0ef488c051815311a141ce2f184caa0df0b7c1c750678a9e1ada82ac6b70995414e2ee8556a097008c0a9503b8e820e3a81bc20d12b2054c07d8474943f124425e49e393c6287c8bc8a209b1f132c1b1876f0d6d1ba637481c3036e363a81ac34d010e0902818c34d041940b62488152a04b1cb439b84caa043254c19b8be78da61b7c26549cf873e273c5f3501f86422aea55fc379157d404e08a931ea00f26642ff81151b0d400e95284bc9ff307241148feda83212f2454c6050de6155a3f1c7e311513fa635286e082cb05940b4820c945728ac1b78a3e9f8b1d1c3b5859713a53ece4cc897d0c093e0624783f69d8b122435b4e718d6e25f26f9cdf30ed6144a61acc3506422afa6c3cd870bfd395e11e83910ede0c2c4cc85569bf7142c26891009bef08f41c8820d13a220ba6f9c68b1bdb1e543a24de399c24fca6edc49d0f5537660fe8dd183ea07626dec76b0ec21b826dbc37506e62cd26d7c1c9037a08326d3c4910b260c3c0a984bb0d6d368624d91248a5b00d4025852c8c8701fc32190c28a5b019c8fa87bb0a5a48a26cdc22f041936569dc92608c8701fc32181c100b619d26c7c15304191a1634282ec9a2334444244d878d4a14da6c0c731119535f601f80a2910f00cc4434d6d891e0fa219ec55f067935ae025857d2411358e73884191cdd358646880a299ab160c12a45198f361be42fd86a50996146430f8cd49abb03dc0164d5b81c2037c1064d599ca6156c7284d57863e30326aac38f257a0ba2652c18b09bd2ba607c8152955746ac5558ae898a7329418e8c529a93112418b85870b8530e68ba8dc6917f1dbc1654899870e22fc1c54873944e10e461c453b91d6429c40243958ac217241d884c10c9e226429d886310e60e5269dce431de2068c7444d359c923c6413d8ec49a573b2c727827b1e592ffe5ff8bf9086e2ff2596c4ed09ce2cb2693c18d031200b2688cfa30b45313e18e8323189d33f63be933699df2a9c0714cab83ea431a643c39d028a0832603d26306b9300e11386928227051c112811302dd2f9e11580bd041904861938120818b03141524bcb852a179a5cfc05b00ae08325c9c1fd20123e2c3128432806f00dc0d18fca96870d4c1064b3ba2e2052422b4b37911640c43734b31836a083257cc96701d9294e0648faa93db021c10649d9970227569588cc4939b0c945f349c98822103c2f184de8017002c7f649c3801637ca4d2c00b1cad23f600588fc8daf002c36b49a380164efa060c00b0181267e0058b9e9333002c9824987801650824bec00b2835256600592d28dbb002c36e49538016475a4a6c00b2685250e00593f88eab002c3aa493580164aa247fc00b2025239600593708227002c08948d180164d42333c00b0ccd232e00593b6908b002c9bc482f80163e0240ac00b27951df600590dc8ef3002c92e4775801640da1e6c00b07991dbe00590e28ecf002c7d946e980164542349c00b1ff119d600589ec81f7002c07d465780164392321c00b11c9163e00588d08b07002c2c745378016275228ec00b1f89146600586428a2f002c7f440f3801603ca07ac00b01e9132e005877c841b002c10644858016199c945444f8f2e) (ReplayFast.packedGroup 6 0x135c215820ca9772f7c21651d79ca6068474b4d218a16475c23a4c2198420ea498a8d209b370c1c6cd4389a2ea0e22a5cccc9190a0ddc59354a99986529e0768c849df741843a34ec19d823bec755540d99324bce63c836b1a11344e4b694a694c752a455d4a61a5e6284a52fca6314be298421d8d1294bf10dc21e8a5ea49f1d4c9a8491b86c6246ca0644978272125a7afd24f1ebd0d3e1a78386a96f500c32554b597d62c041bb8c0ea96741cc6d283df271152c61808349041952be31b8f0ea95b1cc4393911ca6f718b49bd4781a3ba3eda1c6c781071952ae21c8b76a953279c21c8ab4a94f0ea40768839101e529652a8bcd125633aaa51cfb720c5072e0e581bf0419528611d8ce0a3ab071c0dd820ca0f74df41674d238ee6475268ac53d20f5298e5318d2308723452586c0f91619527ea1c8602a4c70ab49318602a93b187c2cb549b8eee1da43705499830e13fc8b954978ada266439385fea92b19442fb5389a0e6103207ec0fd01f24e241645493a0e6104a1c4d2550711520e3ca86e0a0e7177c8394a239446520a802c4630826304622d84de94af2f7c6cc4a23a00a295c21c8cec9443288c6088a1d086e2882886d10d24d1524629b902501312fd61bc837317e9523e3438536a91b27ac56c843d15ad522e1ce86ab133152266058a1b087a302266dccdb0bcd521e2829396a90b1e543a3511d873a4472931c11512f947ee1a991fb059d336e8b08fb8991b0bb493182e8922332346718cdb122231ca9c8c0392721520e52a8ceb08763412a40c18525b151fe3b68115244113362668b3ea8fb47746f58dc6a8f710cca3cc7730eda19b45ef4aa5954a330a833d06709950f561ea8b2ea8ef144c8f4547597be10caa39c76d086551c659f8c9b1a0a4b9c68654398ada1cc44cc860091d31e3447453f78a9e4fda266cd0d1936133467f5327822a40928dccb97140610f45ca4da780b6369a321d1b90c85113e198844e91d30c8c4744497842a125a57dcafb264d45362ed94389203026c48042a185424532809c2ad20252cde01d8b36876b1e341da51a180724682a33c6fd28cd516633494589efb085c7be4121828a04821abc66906ad125602e84949bbb17ec2fc82ad0052155a2c1c23d0b050ee610983b88a2300d46ee44978a22125a15dd31b05752c5604c8b14a6134c249bc546f88722b42a36ca3328d742fc64c522b8f662012462c467162d0ace462922b056551a664f84ed163950a618a931b13a1407e25e94291bea15ca554caa9203d17562ea8ad6961b03f4106437186e22c32a33c2c106b9519604c8aa6a8c71e6c370537f89da33221b8d37f06e129de53b8c8aa8c308541d2c7870749517e34889d6a8bb123492051d1a3a20baa9b9c54f0bca4bdc26552fd843a2aca96cc08704e90dc66308b1d06e2327a880d1010a15276e97e8c0c8d5b17ec3cb89db13a61ab2865c797047a0e4411b92d89517432c2654a818d3e4dca239c37f0df211ca532ca8715022a2c9738a64a86350c45ab4af395e62deaa2dc2e906fe0b3aa2cc34b0591515e04d809d005950eea1d8a80a8ab2e545ba8b9b25ce2bc28e6c1872399300e1c78c03070d514e99883a8988308541d444738d2a31021b4c36908e5513637c8c40a8970f448bf54498eda1d22579caf31751511e08c812b00592eb63c68787175950ee545837714c947360ff89ab030a4732577cb8d06ee2bbaa1cc56f0c0a0f3c37b8013275950de3c683a2a86b11ac2348c32a8632d3c5ad92e715d525ce4b9838ea593158c96485f4a85312f435a8c58a84f421c2cb5355a6aa509a2c1c3910b05509e85c89d6a843151c2a786b70a2d506e2a38ff6a82f06ec6ad4b85938645da5b9cb8d16e62bbca288b84882b192c7c88414a64b089c0599324a82b1bb403f94118a8e43f41f7540d811200b266ccb9520a22dd2596c55d1ad5238e4718b2d166a13a466c5407845a038a0c5c18b09b926d672782771d95025601c809513692c1657e83751609244e04c891303b10db61b68afc96270d9c1b98b12a7ff0ae41ad53f99986321466492e7164d4fd69f183eea7334e640b2435786ae03f41674afb86ce0dcc57d4fe98bf617e432386450d4a3fa439388fca7d324a48db418986c2062445f835ca7bf1c0c8f953d1a09608329e6c18b1a713f9e3c28fe6a79702cc8b953c3826e26f29dfc2cb24c94ee60599001202e46929dbc3510716061c81753b5871e0e2c86dc2b921b54ec67ea914b274b006c1f75375871e0e2c88c9374a7333cdc0595391807638d2358c6b10b2d06368288bea811b0234670818d07154e3e6419446a7130e6c10653878d124e7a8c2c1cd230a0e3a9c2c7690ef6192a3fcc57d0ff24222913c763244d4e062a383eea6f30e2c1c7937585720d8a9b8c30102a54dbe70882791c2d4ca69948ecca58b11a41fb469985b21a628c2c2d723093d7e9628e5304ee3b3a408c03310213bf69dc902a9df73bf41e98efa9aef3ce47ad8f5f07a7174c1e94c69871e0e2c1689010964b3a9413c8eaa87a701e420c8d7707a52c662f2826e961f31a458c8b0f06de2c929a8cc0901da2faa9a1c5e509954cfe5fe905117d14c9623181d6a643394413d8ecc9adb002c6b6820ca60b0e740a88b431f9d44e61f383e90a7a44e297fcef51c8609ec75f526784de09b429f9266a5ef)))) (q (q (ReplayFast.packedGroup 6 0x28c44f454a3a9460fda59dc549100a2cea706c035007638323acc7590a1530060fe81f10936348257fcc0117d22ff49738afea113121c8314ce383fa07d40ea4cdf83f60d2418c485b810a47923dace451e023aac77c8e1721121ed442d4a35886e10f451a4c2b99c6337c21b8cd094c71494076889114c621f4485917f1855328621d8ca0913f27bc51946118c22227a9f3d3e709953e660618f9880af015c21954dd8866030c9d648c999ee232467a44c58eca1312a60c4e915aa33cc8bc8d009bdf37bc1754f838eca165a1d5c7630755346e7c18cc498bb068474a4c5798ae31743518d1aa03340643ea46b187c61ac20e2d00d054906e60e281b904194f9e2c1862ea663385c9988eab1e024f9c77c512793a61d1a7c9d1271f2619a633485eea6bf12d49af533181ae3912934d33122fd45960c384dc81ff03fc8b2485b990649a2124c85b049148ae175847524564742a5fc76b0ee61ddc5454d398bb634e207ec0fd059541264e1855697433bfc74581a31c892dde0919048939732645e68a55139633aa5b6cba116ee0dac5b653df8bc63fea9bacab3098e414254bca9720913f460e08d60839307240de899e8a333f442fa441b8bf21462085c10b0966106a821d105268531be25b89ec96272c4c6378b1c9c5f1ecc7dc819127bd2ca65978439165138ae025857d20852d2606b8d6a95e72d245794e279c5e389ca058e2aa6870f5c9e9410b821609727edc50b08b21a8265aca5501262cf25a4cb49196a0de45904b4986ea0dcc5a44bdb931a3f6a18fcc0d17de0c7c5ed517b93a61d124f6cc37190a0c7c663410b883612b4085414787160b5c808410b8b7e2fdc20d85bf021604a40a34169810627b20a3c641055a05bc8278cab255a051c6f4843327a5042e2df810b16a219242d486410b660ab4014841b044a042c9a1838524820aa40fa85bf0c8a05540b480a51efe52fc287912327a610cc24683ed008a45ea9a1c41b044a0ab405282a90c8207d42df86452982042c5a84bd797ae0c7c5f44cd98cae5372085c5a90b66106c11281f703e607c42df86490c8253841b294f126ea0dfc156802902160aa432486450d2a266c9a184e523fa33629bac2ad00520e2c92093750ed6127c6c754f1855207d42df94bf8c820ab4a5f54e1855207d42df94e1055a191432094c117015386156841b044a0292a4dd3012061517646890c2957f03dc47f46a1a022179c3504a79957e29e45364abf86e62afa408c6bf0aba2042a2dc48d29b54e961cd91752711106e20d825ca6bf128c1f4534d92c64e9220dc5bd08354ce65ba8323173131560858fde883716fc5fb86410b7e16a42d9841b21621e7c24c93390a56083c95f8c54a6871a547ef4c558b322c9c5c08c85198e32fc1b98c54a67312643cf82ad00521194233850329ee0ba4646838b05824bdc920519983ee46627f4cfe90d12526a353c6a729c147be0ef84748837106c12e5077814a3d9e051801b20ed2d865ba831d16c117562ea8c989ecb3d947b387191ec5400e6488acf063a310a277c78709dd29e61ba8a7886ab0d54a784a83a3de2a0a777d36f1c45106e2de841a964712743339124959b2fa49af8c0c94d32df49a18dbe947f29a45838a6d06422c8a50fd3e327a5235e04284128837106c51f88a7a0062b3220dc25d147e1904324864508360aa42d985a9097a229c97f8b80914f0ab401485e727a610b4a2e90f0883728fc32086490c8a0aa42d985a929fe0ab499c8a1f097a11dc15680290c6238547748035078236147548ef51d7e211c2e5885328b6229c3838eeb254e121c24688d11dde490446b838b1d12065420d4a1f897a0ab40148b7d232e01fc2f39241143e1234818842d269a028aa7fc645147e53fca6b8b80a9ff16a42d982a90c92190451f82ad0052465c2f39241097a123421693d29fa33f441e34c3586f20dcc61a54fd810a083293fcd810e4e270c6ee5101977609846304a2f89ca4d42515ca2b06ea28ba0e7cc99039e341a0c7d1010a1643940c7826ca203439458c9100971f2e545c784391405318e57c8b9496872ba45a14a3f8b7e0972517ca3f06ce28ba53eca7d24fd0dbe1b7837518c508fe53e823ea9f7046c0da800b005953e622a925491db0f1c476833c93bf0ab401492410ed617ba10bc221042e277aa7bc46708ca0bb2a7ac0351c2953ce7758ebf1d520f4c77654d79dea535c773545b8ac6200481551e3a8b60bb2821d0430b3d305e34086910aad2d3617391e305d9197e5a6865e96072c0c5f78c1b28a2305aa78c5e50e0953be05e940687cf4f041f354ed961a0b2aa75c5030e9537a62c4917690bf217c6f44ec985ae48ca726cec91c9a09ec79354e99c3a0f4c70841ad835a3df284ed063213a189aa73c6370b4553963bc8556a5e34bc48315225a10e0c5a1f3d2a507ce48942c88316a9c7480498782a4a50746c494187fca9bf18b4a6f54e18d520fb2a6fc0c90549537686f8556a9b7132c4e186b6a9b3421c189474f9caa1d3c76854d784f23afa63ecc7d1de94ace9598c9aa9ab2c341674c7d98fa3b9a91ec081007a48f2412c8250009534e2f887831fb55346098923c81eb037c07a54cf80fe533614c9346a9972f7c46f54c9855a2862a63c0931ae1531658682cca98714ec2f387b2a9833d7ca5fd3d30bce1ffaa5ed0730822) (ReplayFast.packedGroup 6 0x1e4c8508a639732280c5c88fff150923766e78b7510f6440455043a5863648ac2728785172a32644b683a48f0b03b464f8ab3193a1e1410e87d6906b30bc6594221844242aa3aacb7b12da20d202cc64723da486419285bf09361adc31890f31332181447e86e305520fdc9d884a9065e18fc12b85eb063600a4021805911ba0d949db875508ea298c1eb81f51f32075c22a854b12f2316c59e8c9928c2342262dcaf91fce327a613cc6316e9298e49482018402104a3aac5290eaa13fc84f93c291bb1b8c254849b05d648ac1ab84e511ba298c0ca938b041e0e940768c9f193a1e143eb43a589ca3264923837507491f5e07692e3184e1f5c5594c2f957630bc654907905f5298e4938f7f0a163f945878f010afa0cf477c48dd893648ac27282eb06ae12a446e8fe50a164e2c107883501da2dd241acb7b174e2eb441a8b7a91bb29f499840598dc648648f683d10bd60fbc00d801d00ba01648f288dd1bde0bac27282cf21ca1a4c107940b03f251b44c68a63075220f443e8c5b06ea434aa05c1f928da26345318835875220d441e48dd87a20d949db800b0a5211d422381f928da50dc41e887d08fa294446e8cf492bf2e645cd8a8516d62dd45018b91172a3ffc4af50f38722362c6d5940b021122fe87988be9fa3029401e8fd0a2f3303453d8b5522f22d5aa89c9c909b941264cc9048a9ff2d3c0768b56826706dc099509d8d6615b44ee8d8d0aae414c2658fb70d6a4272a7cc77325de0c640a69402a9574b4ca6d837b0df24742a2dd4ab16f550361eb83eea7a301ec0654bf597ea11d29e1c6470c7e23f48178fb2a75f126c6f753ad825e0ff48e8538f8bb2516c4cc475598d2142a359c6b30ea93f6e80883031fc9379e7ed838a956b004400e8a0a94db379c5364a7394e62ad2896d12d1a1d4dce2768a5a8b4f169ca7f52d98b0609527c1c3f1085d09d63b18f82810709d496c808327a14d5e4ab8a54939750344e54085810a51d26fbcfbd275933f61ce8df698a733f449e4a899512314a4dfc9bf26ad47ee04391fa889f026422746b18c521ac2965c4ff29f117863c393ae854307f415042a38bc20a8a6aec23b1ab9414e11c905285e70bcc014499d80520ab44ce528b86924a2a958c7632561023600d808ca00f0ab48034ff98cde4e3a6c7c39b1b1d242e1128ff891df157c47743218642242a1dcc3990771395e2f093729bef1e5c9654913844e244a6dbc2371bed30d611d8e56889715b42254aef9b6e2bba306c31d2785106e1cd841a8c17182c30687f4973b049451fcc35147d2a261918a8894170f84a874a05941628145ce8a08842f085c9714b09904621f48bf82fb161126d64da8efea863131498f4e3793de069c0d28e368f4b035c3d241c5855e07141fb4be1a512080c0f54aeb96b62bac2768b56960b50c45f08b049d37095ca6f82ae8993004c2644d2d866e2744696820c9b4353342654c81825a046c01645fd8bb617f25fac1d90302061c22b4be197ea50c24f7ce9b1e9e068c72f40c189620302473cb131901030625480c08507096c1fb40c192aa00a4a8d89ef050654ec30188e708ce13140608029026204745118f990ffd030623583f708be08bc3018029203204c424d811d07c200b40a980c1055d2d0e5a08373193928de2ee8aaf21a927be141812f2a75239e1928be09067488c05290ed059d0a0e25482828f031e04a6f4283aa7a096c4aa8029050615bc1f886010bb6544a141d541235254ec175953d064a0c6c4aa86030bd60abc12b8299052e0a0c1fb837b106602941178043161a0b3c83088e706a6002a419cfb90c06255428081dd244636821bdc7350e56516c4be4283855e0a2414b829904be320c175870700520fdc9b28fb7273a0f441f08339057e1be413391dd29b62d0c01684fd0efe083c117802f008620cc23a8195011e111c8dc913b05060ea41bd8285101621f4654847d13de28da141c83b10120a0a41aca8712162d8a419c833106a3e7442783c71d5a38648d88f0eaa8354f4a9fc2af04ae537c511553d85da54ea9cac799272954ee2549488aa372dc41f98ff32a35085e10e8216aa7308f412e4be184ba2bee12582ae86db2bec5f0836d169d24be3cc84f9125d54de0498b5285470a8c9805535853e0abaa7ecd3929fa4eb2a99c49b12b14d4e19593529b4314246d055318a12180aa97c0d71c494b6e12c92daa97f1d8ca5f552d99620b3aa95c251029a245aa94d0870aae2f7c2d7825307be165a981c22126054346868836095c3421c570552784a60c5aa92c5af04a60972a91c3f7237a09729abd3571a111d6e3ad863aaa1310b421787652a11548673980d71c59547e104877b0ffd54763ff842f0c520fb2050cdd90141546e2168a22aa333e645ef87fe9a5f40e40eb44838d3a04e46978482aa2f1e644e99394aa2b23cc2195513a976288a641cc831e261574787551186060d2c265550f9f3210ca879c39b058d19962c88664946b28d451d4b1f9bfe43ca583cb070c2e2c7aa86c4991bdd542e3ed8004a24b1264892550983ea14aaa7dc1c129f5278e4f18c0c946b28d451c550781060164065550596e24472a81c7270e6223926e8c43317263742a80c7ff14452096412806898b7316c30b8d18a9ff0f7c1fb4defa3a2429c6f754f1a3ea3be2a70c8eb08e928c63c586c493d3)) (q (ReplayFast.packedGroup 6 0x1a7c31189e0835b488c67140e792da088455d40838b7e06b409780e708ea111c02c93c9010624f491184a9095e12c424d8631063600a49c283f707a252dc3bf8325259e095c1548153084a0d941be81bb1ece071c8d3802f0b4e11cc3e993570c3a11fc62581bf179911fe9ba8523035243bc1d4883d10fa11fc7f0461d972a2dd42918a63075110969d785e72455039e2df81ad0a12020c0e984e5127a12a425784b10936016418d83f7296e1dfc1928785189629546838c9915ae26a44b683a4810716fc02c81ad025e12a425784b109360c6c8ae83f707a20c9496782a91906020c9cb93c908ea0d94168837d088e18743bf80e70eaa312c5e68a55037f326467a8c790c2e21fc39140e780b2126c80783650086065425484af09620c6c01484251f0a169c8788fd719c2083c23981bf26ea06a44ab90ef07260e844de884114c64ea4069912320fe039c0f7442586ca259421293750352255c10e83a1087207e47ff8ce6884b0d940c390af12fa0fe4a3681f914c20e8441e884110fa219423e842519cd187664180290c963e44a5b861d19724ccc4af946d008a1934891896d03f2328c650898d0e9e34ac38a90a0810704bc7bf8c8307a24e14318831b09ca13fc4a5877f0106105c0df875513960df4878912327760f1a4e5cce31ebe47741eb4755950e2d8c5048ba316f60864a298616837f03b41108525112221f46e740838a1213940978f7f12ca1d541b281bf06fa14a400583ef0a8e020c4af946d1896272c683912312da50245124755941e1d524b2c0ed28d9252e2848459025e0c6c014864b1f22187465c8ba5250a0b445b5447392ca37020d6c4730c9206b23f3ca3301da29520d6c0a50359138e07685251122223c43e87e7160e35c46168caf06422ae20d6c4b108e612bc02c87970ec21d8c25486310636138c233845f05ba0b4c0d68deb06be25e412b81fb06323bfc3c28af2835b0c6c1b881ad1ebe40f426d8ae68eb32d740768b6289c711cc2718f7f0f2e0e2c16884a90c62095c1548de70eb2179c85389790fa73cac78694091d691d6623987970ed21d8425484af0962126c02c922118d2252c60044e380b24b3c19284730ec21da43cb84b105d612a4117849b0552138c16082bf17561d6463387d28eb30bac3ac922a975712a424d85470b4e44dc7178d2089c7016423982a905d612c4257804307ee12a411787970ed21d943b0849b063600a48e881010a162dac7c284e3085210245748d7300592dae507895e88e716fc239494fa6de38c2311ca0924922832239c0590c46192c9c284a9095e12c424d8029045e0fdc967940313ae006c00e800b268e252c4cd84730325252e052831b129625e42858d2b184d252e052931318d23d7c4af41ad97362bc44a5894f16d606b45ca4ba9a2460f1c4268e4d17561d3a573c9791dfd283e7af825f1f7237bc27287851a0e326442ac98d1a251f4e0c78dee8ae321543e9453b975215c450741c58aea0fba099c5fb0bf2509c67e4059895e12c401480590266316c8e387270e620cdc1ce8681050642741574133895212c462d8059066e483412d83f715ce030439b872d13860abc12b80290936403429d83ef0022006c00e81c50a1a04cc0e18d2c838b1d040e284748a770abc9068cb526c9071602c920d04b60fdc39b872d13861d0412b8c5b07de006c0a681c50ee6175c18c84110a75071612d83f700b2483439b872d13860fbc00e801b0e82095c0e28667206a115c8f29096996b18b4a6f8381204a40d46cd4ca9a3ce255498786b72049316e573869518b5328e6f288bc99433fe472a4c5b95ce016419880c106fe12a412b8c2fa6ca288a573c0590c0528d651a8ca3087a32824bec20f03ae152a02cc0590bf617e42df83f707a2191c31f82a904ae18c418d8029096212bc24d84a915ce45441ce94ad19fa421c88e854907be0f344be86f7167611d40828dc3063204d4a3681f912da1e341d4883d0fbe21f40b092df15a5278e6068be522f2278c5f5878d203a20f443e8c5a95cf0c948798ae3025e0b7416980a5155e239c9984ae395c61cb43a0866729b52b8e34a94aa8807100c6344abda8b627fa550c6171a39237668f8ae322fe345a02cc4af2432016489a91ed0b7e0fdc323863f0552095c31884b1093612a48a893b1154204142338abd15ce237461783871fb61d4a617c2ef190630bc6318375181d318e4938f010afa167c4528f9d2266389c7014c5b981a2a6c8bf8c04985f0c6c8bc4ae797de2b9ca34812d023630bc1c38fdb035130bea348f8928da54ac1eb81a908124f82573cb75136a0d940c64abd8052029449e93f519012a861e88beb12da486489a831b11ba139423a8447181a26341d4883d10fa11f460249259a4a34648bf8ae691bb0c6c9a843a5864220f202cc32f064a48648f685bf07ee191c31f82a90c6217ac24d84a90d6e4ec487989990c0a0e942b68058874b0c6c0828467025e0b74052854b074a2bcc3aa89b512f23f946838c9914aa2f3456b8c7921de32d449280d3227d0e962a58785228251a47f7883d0fbe43bc0b040598b7e47b490c832509361adc31890f311fa1b8c15483f7276212a419783d10bd60c6c02c808f014a06541d2836506fa2374550896d074220f443e8d0715ae45fc67a4aa198ca2dec5de8abd1951237646e896d1fde) (q (ReplayFast.packedGroup 6 0x3adc76683d31e3d347668e93cb055a180c59389d91e5a394c0d18e969a3b347c15682eb007e0f3c68e929d0a7e2a946cc93770eda02048024d1f855a180c0668ca193b2328268ed0950eca36641568603007e0f3c92e853f08b63fec4ec8e2314d731dc5354d1983ba52144da86f72485345e01182bf04812d0e24c91388faf2d0c27287d7248e0dcc64c4ce38f3241843a24cdf9a6a143c0268a62914734d4432850f0af6013403389e3114532866508f1099972ab456a915b152132e667590ad179932d669a88652322143a657cd0f0be2342a651d1932062412ca66906704e129ae7118f2d1d2e3c847678f271dc600cc5354ca19e623c646188e229877026c67c814b25d52ece24c83e8958b00cc59643558ede0d542654aa397662dfa3d3c3af009a1e9a09fcc3b158a04fc55146638e6e180a249c4930b22198c35b45a1a5221682643d017265a33ba0dcc1d128ca06e2633c7650eda1d12631c0a90995316e4aa91e71ce130fe0fe936d279d30b615689d929723c0a613d301281e25321f6c9c307d93066977917107dd303e04c857322f5136621a8089811213644d54c01a032485a5f9cb9516ea239c7f84bed8ab618dc3f1921097bb017c534c3f304b90d664d5835914d1245648a901496d72daca5a4bab854e548a5b5d05706d92d8e983868d17bd2d7604c90d0967725cc1ad4b0584fa385a575c23d0722266457544d989b2104a575c7370e5a409414e93e694ef0b6485449bd9dce3c0435f8f04930f52d45ab8aeb20a22d3a4a9c087161a0d4c83e4923810e0d4c91894c482072fc48288c18804312cc2588021137a026c04e8123055a040c8478cca820700844de80df0206023c0848167130e0a9c4a98187096212b4115d1fd17010086010839d045605141959059024e46bc4de49018322519c6904685904e411ca5c402194ee04a458280210132413c9568cab095a12c424f822b055a1a14176890112452c161978a7789622fda298d51d1549050e60790c7181100864de80df004204a41c2839b273105066ab8bdc804314c425984b120b2050c59d84ad209e4ab4655822b093e0ab48478901054e00840a089238d2e51d45524141855a14c425884b320b2050c6558b3b095a08ac956849f054e00840a083650206248c58291e3059e1c0c3d08cd504ba166497b84cb0c1229dc4ec8c8520a2088c8968a2515ea30fa59dc531137a08ac6559059209e050c25884b3070a0e6c15682a7004253b44b986ed0a8e4b74417825c963f255422b48f991f20bca298c9bd01be2c7c4de807f00fa023c081832f12e614c44a94b1f893e0cbc1c2839b095a26f42588953070a064405382ad00222a944a0951d28360fb2583c6950c052c168f18d20960709b4137801b27012bf63d582a529be4da23d7c5650f5d2aee0599001163d2ae615385e694c7448c432935d0a1d26f625884ad1379283e3b58761292d272e09189cb08c6476a506cf611d3e068c73341038962283411581031396051410281fb054e496c7e1918104b927168ba89c4939711ac0b740218a9215042e18020920337a4442c7ab04b9040e4e5812304562834081823b110a12c42318fc30a82037c4c3890103b207fc0c094c5064e0b3a480c2d10376321c16441039396283409184690456118c25884ad02ce116c33b8fc30a7e15042a2810303b21fac175874b030a1d4c6df8eff0e9a2d4a081c09d045606ec48081030dda2a9c8ea8c870ed21dc43a1832f277d28364e58123264927ee4f18f310ac23cca4f1c55d0ab63cd24f0d33703151bfe8ba903d04e61bfc26d49cb855a12c4256849f137a037c92f8aa5266e54724dec22b13530ab480b8aa492fb0ab455249658c06479c893495f8ade32a24abc27d1ca1252e3018955240254b2432d3211e6121562b792008eab4884634931c8e47083458691fa8c3b180c80d8af31edd16c66a58b388a532cfc0158cfe89e321f4926917e844325b411040e792da039c10c8a38877f080c0818f988713048c1c74083877e0164014846701061e5c278874281070efc22f84670952020c02c831b0b7e45742948389249d14a604185bf00b24544294830105de15cc1548257270a45741df845f08ce12a425784b109360c6c0148fd10b623e1430e9175058a1c8ca948c8104d617ba30eca7d0f6916c68ae8631249e0bbc6418e2f09b6257c53e85e718c514a62df805922ba020c8a8922704ae0c640fd835f077e0fdc1e884a9095e12c424d81050636278a1dfc08300b200a424d84b1077e1e5c27887450e8614a42849151070a0e742df92270c963e4412b8cdf0c3e46941fb44f18b6245721dfc4a9095e12c424d808300b216fc12b82a922a20efc1fb44bf981a2c0c229cff115fa2fcc5f643bf990615cc9c2915d244e0c6c3aa8365071e0e1c66f8195145e11d430e84bf215e179c60383010f0a114c89183bf109a22249a884f1181a2fac50d8a9b180a3ffc8a144538636114ca7f461d9676201493283190bce080c0a6940c88a70e1c1c7831b005242bc22985e713ae3f6c3bf861c8f0b24f40e3917d23a91d5617792270eaa11d43e98319285e1e123e9c805298623aa3c2c0a5160a1ed23aac4e529fe1d5405284ff249d1d5627285a709fe272c7af946d03f2097c42a472392f2169a311c59107dd169ea5a847f831a30220dfc9fb141a) (ReplayFast.packedGroup 6 0x139418d94a88507063c08a80b705a20c94156828305e3138c99b921f12aa479c83082cf054e454c93c83610f6600fc69c88df05e225f2271d091031d0a0e0c780b705a20ac4192874b0862487c83087450efe487c010854b09ca023c1988325063613f423194a909360a0c3c783d11ab6138c0b88835175e0e8453a8b47161220f2218c22d19c6037c58643719df2249c90e8e1683ab089c0ea418f816e0b44198832504ae10c40c7822703aa037c11d8227161a515c1b8805d1b5e1a4c9d682cf07770fc42a08fc286e30274113802125d630eca1784bd06af118c1fb418f816e0b4415382ad0c060c94198825708620d5c29483d1016608ec1b892cf07e2126c332842509ca142c1dd8f5f0bce063a1ddc331055a1e8411d929b07760b045ef8fe486e30cc415687a10c060c9418d8021097a2a94243848d0d620dc42b987550a1637ec2698c6286e30ab464280210a96180c231861d22ea499c1b88f5f17320e845328bad107a0c845af452981660ab430182a705a20c6c29483f7259e118c22d86231ebe179c9bb84dd26b618764bc8af90c39188e15682d104760c6c94d80bf28ea0b047fa837115cd0d5e05b82a7064a095c21880df01c2188c1e89337055a180c1688021019a0d5c1f8849b19062ba42128d5b0e46139448083bb161e18e64a78eab009653c21ddc0210a960c9418d837107750d5e05b82a7064a0cc412b843101c2188c04782ad0f42180c168831b004212f4243848d091e356c8d7817106ae00fc4e184cb08ea02a427290e5297227644888c85164e3dcc31c8bae8c470ab430182d1064a008461683f7266e126c1e58ae9235d10c6168822d0862188c0eac0b303a9188e1688431045a08ec06f8b0d28ae188c00581bd030a0b3c2a093ad09523f0a311c23b045a2c34a2b92eb0a0a50ba218c431095252e2294c2ad0c0630b2218c2d109520ab430189d91e05103e6d683ea87771d642078617110221e4421888d07422dec1dd8b7e881f2de47f88ba286a3464c49c84ca81f72ccc6478cd728a2339205bc0fb190602dc27282a705d60c6c1a887070e820e0c1bf857308623dfc2818459081e43c45d48bf2881f0ab42078aa50506126c5818ba888631cbc08a909306fe0e0c39c874106620c940108b8b266e465c28184fd0862366429488de88630cc480585e9151610c425e4529891a536c249c54f1fed10c6311828286a303ec05b84e5054e0bac1b28331064a0c6c15683510862379c113909f22aa4a6c9ad8ff11a1231e45e686eb1a0910c6021822d0a4e10c41168a7f055a180c066849909522aec66f8b80886302cc53f82392326526c49c8cef0a8e153c2658ec524a50d461568603004203340e99337243e0e2c6f38527093212a40a98d5b06a20fb4650440f855a4a6a07dc463016f095c15382eb06620c9418d840f01f610c41f880b700420e0c0af854b06fe0d9406684750936124c99384cd0a52105c878912314c6143c432804b1b2a18dc75c452980420ab406693ef26b62c0c48483a114c6143c41e804b09e2241c62344cd899a2e6207fd0f1160502de1f882eb06fe0e0c90f933701be00840af854b022a0d9415684750936111c0a98d5b02e203fc3ff93ef26b60e4c1d0883d108221f40f2890921de45ac0f78bc9016e339a266c021055a2e545cb8a8516ea082c5c8443181f6057c20780210eaa10c405980fb05d60a9c1bf815f08b63ef4115443180420bac07d815f081e14a43aa40fb881e0a9c1758331064a10c407d83f1055a4f2c38f87a10c0615cc1c580b30636133423a471f816629fc116909509421d849dc92210a8e526a266c447092613341c585e718d248d4a5940fb85d612a41f882ad0f42038406f808f0c06008423a849b01f6328c3c7941718d225e4796871f20351e3e02e81528e3f1e3c1b2831b071631a4690897912ce48d40b8871f163910c620782eb004210c44b780430eaa02cc53f822d1576321c243925292df0bac21893cb0716103c1b2896f14d5133615690a712f23cac7968637099929ae15686030636116c8ba8979182232124b7d145168510c6175840f0a520a9c192802108621d561988fec8a5300fc7e1929d0a7a4a9c6ad443181c2037c84a87650a521d5421885e712de4a740dd801118d23fdc2a3902692df038406f80211ab6002c24790368eab35b494e8011176514a601f8fc3253a14f424c9176881f095c15382eb06ca0cc4192831b00420ab40668755070604540af8d990a9625bc1418c4d1efe02cc9f7935b25360e8441e87df10fa14a466d840f08b63ef2207c40f0faa01b465a88a3138234d4287813922d608c40b080eb0f4d16c631b8d6a8a5300842a58365055a4d6c1d08839101e2104449929b27de425c24d8a6b04be242465c8ff10a52082c2d84a6b9efe347415683c90936116c6548a6b0a1d347615680cd0bd6228c68f85291a09313601080e1266e487c01f9167235d25be0af81151b3225f23aac257054e0bac1b28331064a0c6c68e828312de02cc9e5838b0952313466d875528fe3662626c2ad0c064ddc853935b12f230464b3901b1e5925be1758365011e00fc94e925d095225bc6268d9912821db46084c4d8102116c4e4496f855a00849bb93ef26b64a6c10d83a1107a20ec4678809050e0ab480d8ff112de347c6268d0d0e2a0ed268fc6371e2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c16990f9146e02cc3038257019a04742358c830371047608e82dd013204c4553940702862e02081c0a7000e0dc4233811d05ba02640988aa7280e0a9c1698f5f28fa095c059831b055a03343a5846b0ae610949ad8103161e2bcc6f58af8884b0264878930d2a310dc6053800708ce047416e809902622a9ca03831b0e9651520dccb1306e103f611381db023204ac0dc40f39a460c62053c0a7084a0264003803d0042437479b809b004203f46ad40a7800e04bc003803d064a03cc25f8f37055a180c08a8021266e029c03d93e312fa0384a9944bf855a180c08a822d02be141c8d792630922316a079c007025e001c07080df01e63cdc6ad832500424cdc0a9849b000e1094233874b1859121623583f6884b001c01081cd05ba43721fed0471bd6142a003c25b000d03f64e88336816f15ac1e74007800e0ff407e82a704ae02dc84881d5016629fc18d8a2f00420c6c1d283ab0dee137c22894850fa648ba1fec0b7000e095c07e9091084a0ff2229c6010bb6532a218ca71163a126c2578b4104162ce2212c0b314fe0c6c156895d12ea455448b83850df210943a0895523ce4d4492189c509c210246e084550ade273a212c31b26a213949cf849b06f50ff605b8bf686a3089c4d442c3962e4e7c917418f8fa611d2081cc8307fa3aac0258e1681fb001c05b80fd05e20754081414389361332081c31b02864d4207ec007054e095c05b80fd14fe300c7bf82ad0c06040c2578a7f180607d44d441038d7202fc05d81f514fe03343ce84b50da64d7c1a888a3170103f61c38a7f00420cdc8b6898f180602fc05d81f501fa010c67782c318320fdc5fb40fda64a0e3a003c0b70042001c07e82570206063c19b879520ba109421881bd0302131459144318a124fca212c2ad0a121d2c1d584c523ce15bca48418f8132037c04d809d044e0ab44e88d5b1b5e1a4c0c0874b0756255499e4103800e026c04e80b7282e0eec010833712ba274207ec007016e095c07e8103065a063a1ddc4af17ed063e8a88bf68207026406f809b013a089c010833713a2356c6d7869319c24d9c08194e1044e4bbc18c86af17e9040e08183bb2989040e01092ef06321d8c84a8a4481fb0a9c00380b703a6063c19680fd23de063c0dd80df0206464c98c902082070e1c0dd82ad2802301c8088ff70ec21db446f9033095e2a9207ec0df044e10c421280fd0a82040a218c6ed0a7e040a212c3870376500460390111fee1d843b688df20660c861568974831f0e1c06f8c0301360274010833713a215342a985450aaa263c3f28da50ec21db446f903311f1040e2578fc2800f02dc081818f000e0cb415380e101be1e54156921f064203f445f895518cd0c8601080e10642487c212807d08621be482b91531bd910c60c986f709fa5212212d21f266e00846ad81531f022fda190c03f014e46bc24e904a800f063c08180b70042095c15380df01c20cdc00383010642356a1fecef923ea385a190c00700420cdc18088d121220c6c053803f064206441d2d24326a10c86586832086f70d246064321832623ac27e8474800f008419b92ef05de1c1c99b83211906424425e83f7000e50545b540079df23b540038f04869300841568c0917d6302c54d820b18090c8601082ad24be424425e8f8312e9063e08180b70636063c19683850df20a9c06f80e106420d2407e8d5b0f2a0084156933712aa2ba43a184a3094a1394a54432181be0e1437c8be726324ecc03e90110da61e5499b949306420ab4257849d0a610c8625a8bf6831f040c05b802104ae0a9c06f80e1070a0cdc37c94b125de0c843a0873722a64c8c8088773090a0e1423a803f031d0c86010833725de0c6c84884bd25de0e1437c8365011e4cdc0c78013007e0fdc19093b3264640440b88b1709ca0ab4606931508a64af45f7418fa53a063a141c07f21f9063e053807f2765040e05b818f0206487c141832d0dbe0b2c16388bf0dfa095c153931924f200fc64184ab06f50a0e05b818f0206008419b8f870602356c06f80e1124646bc01f828286f752d41568603019a18e44c34283990652d41568603019a18e45a94103855a180c05b818f05060cb412b82a7296a023c18d80cd0206320c1788143130e12fc6f591970c710c86a0886ec820752d415682f10286261c231810326163dba178c4a917ed0a0e0c780b70636008419b8283095e2bfa141c4b51859063e1c780b7855a0c9405b82d1031e0a0c113850928460ff43a58955059d0a0e05b818f05060bc41538257022a0b441988325055a255419083a507ee0dec24d8424874b0ab4059856f07e2180490085db21be239c7604321864a0cc405b818f022a0a0c1789091055a2554059832108620dec1d2443180420ab43aa83a59b322a92190c56f079e00544a542f185a21d2c27282a704ae0454198832506360084a75854b05e2118c1fb832107ba237c2f38f5f09990c8601082ad26b64fbc0768c211a0a341c625883d0f220c82178c74b09ca045419883250636008415684bd154a321423188df0d6203b42f38c0f1ebe1dfc1d287588507063c08a80b705a20c94156828305e210c2294c37326b510c61688331064a0c6c3a58431243e41843a2877f0a520084383849b099a152c3eb43a580420ab45bd8ba7150e0e94610452985a20c94218874b09c7) (ReplayFast.packedGroup 6 0x37da07bc2a7031d036653480a91222029c15691e701ea1b9424d84e1095e0eac01080d92082411c90088050ade11d415391eb0036132499d825481b3029c37284a9054e435407b80d911ce26f207bc9b5099902a607a82a72002064427084af0e6e12a43968a690e0e0ab424d825d0b0611541bd846b08be121496d8fbd22aa03dc2f380a9204a0c2c9d98021099a0f042188ee91dee3fe43288ed2886303640e7860f0646332a1e0cef11e463cac70f8f2f1e1a193c35f8c1281ef455420b8fbd020a29fc01080cd11be1dcc08a831512ee03dc774802f07822124434844108863bc40108977298210c21bdc4e10e6e064425780f520020a9c22a872d04ba160c53f8a692796114c84b837a88ab0ab44af952286f70ab422a856f10aa35bc61a837a88ab4b6c23a88df100a1dcc18a44538e5a1cdc12e8583054e0ab44a285e72a460fdc054902506160dee55b897283231ce407ac0f503222d648a840f581ea0ab41bd89550ade18042a9845307964a7427084af09360ab44aa91e704ba1cdc156823d15d60e4435b830f1ab506461bd80f5070612a4010854b055a25542b786010aa6114c2f584af06ca023c1568190856713041594191a6b62e9c3c6890881eb03d40478109014d03d624d8a6909c20dec22a839b06fe09743968021055a037c07080f50d7a0a9c23a91ab03222c7a22ac4e104ba126c27083f7047a0e4411b82ad06f625548f393a7095e1cdc3968a6900be418c5d493d7236e109c23a902529b6135c22a830b28ae2eb617489729753418c05f88df1f6e43d4070809b013a06ec6db437b96fe29a448884a909c212bc2628ba9093602645d68d9911be4f8c1bd803d29f642621bdc2ed06f52eb61569063090a2e225d4cb7f09c209725d3d29b21424d6a5d1c0df01c219d4156885507ee3cdc0054b7f94d22de648880a6922f2a4c397c36d1dcd13865348b790ec61d843b487950e6e1e6415689550ace480404c845316fe010424d83f50ace0ab49008ff312aa479c12c80e1054e13843978b5d20ae3cdc176818e8e5f0264397809b17ea245c190472f8042033490f88e708ae11d408290dd16ae1cba270c2ad09c23cdc5c4c2ed12e92dfe02080b314fe09648208317169a0c825bcc5c104b62de41ce8021121a36125bcca690ace0ab42e092a113321a6c4aa855308a6259425483650b32008415693ef26b624c44844b5f9c1e53a470d4b59873a029a5abc021055a4fbc5aad35b06462422534c50314d212bc24d846725f60dea229c2ad08a529a6534823d0722029a534cb5514d20ab44aa874101322dc47f9944f0a06096c190874129ed2d561ab8a6994d2029c1f89383200125162ed8944969f18dc77941e7981a2d5c0f38b54968f349c8204169a09605a2599c763060622fa58dc8d100fe0c047c945ab8d1616ac6f94b178ada22a436b438d992232241c68b1a839324f40e480a4962753743ea4b0991521d1c30248a98bb222a207bc0f70476008467781c307f52c0e4d087aa95d315a48fc4abba7b6110a55bc25705d12a1e355948281eb073407a928c86530ca48ff48c181ae22ec46093d494eb035c2d84a6ba52a1d0487c4a658f2e192a525c0990f2a16b42db917a9493227c64c4a4592da0ea2517cdd11ff527e63b1943c8b5702642d5418183fa060479f49cf8052005400e92231fad271691182cc93471be4897499b9a5e07724c7c24f0549093612682ae92fb0abc4b7c29b04b925763a1895d0dea1bcc6ef496780522774157414383b6060c0a141e183c20cda4aecdbd0e85253e3b9877b098a50e430e43e787ce37f24a5cb83140210ec5c441e794f6079c5ac820b169d079e15689f914f61d545a740d183ce03440d74191832240442f6820c92732cec8088d38924f075c16e81da922f04ac4e68b4c92231da43b88746920304ac021478f84b61e3a475c7970ad21c9c2fc863d1b025392451c6370a3122160ef9175225520d6916863712ad1f9615680828faf08f41c88237291d1f4e413904129711ed6524849b29451e3e12c810a8efb1bcc37a8ddf21c51d6610d869d06462d9a3aacfff27351d162ed941e8e7340040534091843a02440b0472f9c2e3c147558fa10e47012ca20471f823a132a37ed31b062619842ab46eba26236822d5c5ab1bd909962e5826486870d0c85946ad8d5a326410d8ad68d5b088c97e466580420ab4561828f063a2adc01082ad15860c7461e46398d2a266a311c31d17b118763b294488bcb46344424555885a10cc10194fc8a63132c18189a2897f292c0498b32884b123c3c74057a37a015c12a43bb998a290421d8cbc86e33bec175434983e21382161d1ed04a906e624c950d1f7248aa098c6b10d59015671980551c11040e17592d3059e336482091ec81eb008407a40a780820cc41dd404184b6010408182ad0c0642446068bf709360d22020c0a7000e02cc53f8041044e1df407180b90262050e04c8c808263029c020822701c602e40598a7f0efa040c0108337000e095c0e88131162e0c6411d8c80826329fc12b8021066e089c07180b9070e45b44c78c808083001c2338007014e040c12b8021066e0104177874b296a11ac3da404188ce008406783850df21c1c12b8a7f05860fec764802f0082320c5a9845f175104762f282708207001c05382dd14fe02cc07e810305ba)) (q (ReplayFast.packedGroup 6 0x2cec49c911282db0c6c2fd8fe302da1a24255841b0e5a1bdc0ee8d19248653fa20dc2ad005217ec2fc86a5290a23f44d9919882db17ec1e78015058e00447f185f90f2e0cdc256841b08d205b43a3838503ae07f47c5951c88371cb437b81dd16d6490c77f43cd8bf60f3c00a85f90f2e0ab40148cfd223a0b4c8a692b681e3095c32685fb00ae0f3c009863f002a3f8c3cb8645055a1a54197832506620dc439680f127a612f40c4c5fb0bf21e5c1568029297e2a2c358951f1bba244420940f18bf6193402b8fe30d2a1e5c1e78015064a0dc4396825700260aa48a5801100fa1c1c32286310a5612640fb845b07da03c202bc1b90e82015ca7b863f03721d0402b844f0a12140c395864d0bf617e43cb82ad00520cbc25e866d1515015e0dc85030e5619343cb82ad03120aa431f84f300ae4f4a0c4c1b90a121cac3a0864d00fa17ec2fc8797055a00a4154863f223a062454e87a683130e6c557913703120d4c81041b98c9a06e45fb42d38a920ab4014908722e20f3416641b980fa06e41c19396837301f4326841b06620c94154872f0f2e14ac0f8820f055a1a5437985eb153a230c169845f03720dfc5c08c85148232f45df8c6b015e44fa169c47505a60b743428e4491870ab454e84990f2e14ac0f8863f278a3f545718cb105ba1e9e4138e448e5f0ab4322807d0c9a106c3798331065e095c31f82ad27a604c425e46f383fe07dc493866d953a0422098c2ad005204c2329c5fb0bf21e5c1e683850b2e257a02bc10b0b06015a279c63f2196042a20dc07d0c9a13cc154863f0835146e15680290d4a1a24329441b8bf617e43cb85eb055a00a45c08a41177e3214056821f0a362a7489f8c6b08361be488e89ec8a37242c9cb8bf689e73ba45c082ad148217ac1548bbf190a02b410f851b0a0e330c7f78839101e20a433684f28a370ab454e8e4289e7065487684f318d6222428d913e8cdb2efc12f8fd5215a32f2279c70721da31ac13090bd09e63d0a326c2ad0c9a0164085863f05520ab402c86452196548a326c46b0207040c34a84b100fa1e5c15683f108b612a4231864d047a0e4412b82a90c7e2adc86582ed0ede25c41c1872d045e45a2326c5fb0f2e1c1c32282ad005218c4154863f1f8a0dfc86a80f08983035c59640f184ba0b44078864d0982193c3288edc8c9b3dfc7288e951d9a3c947108f171e5600dc07583b3009a37c2078cf7f1dca08d47948e551c4a3b4478d80f101ae01c43d344d9a80a3caa260c55d0cf2230c7d1859f240615f475741038c8a0ab401484b1095e0fc4081825d0c7e04cc19b410388d2118c254845b07e212bc258810300fa17ec2fc8797055a00a4154863f04ae432c54984c10aae160c39686f903ba1cba260c5fb0bf21e5c38382ad0c621524326876f0de6257c02b866d06ca1a6c0fc946d1dee25b4955855d0cf2230c7d192031dd5040e3228391047a0e748a8825c80fb191415680a50a1201f43bb877b0722130411e8ffd0cee040c1f88596820701f426082ad014a14240ff81f703b20e0c7fe877b0f2e0e7491188bf0e7a1dc43bb90bb1bb901f631f82ad014a142491185fb0bf21e5c322802901061364258849b095e25646be83f108d200fc03e807f140a07640818b08940b0ab4052802922423d9a081d0ed0a0e023c2f5820f038e3f141298103181a2fac0f38be50f1a0d9c850495989b2126c1568083014a142491185fb0bf21e5c014866700b2155c502845708ea1c9c4ac4a058f2e1bdc4acc5830215136615680a509b2242e1c18bf689b3242c1568797014a14244ac86770106141c2fc81d91bb23e2c26c927f1409136628481d91bb2141c0d583ab17ea121c26c93d2921719dc1568083014a14249118797038e242c344905d1645242e15680a5044a07d401485f90bf61e5c33b80830a0e12f4545872727d2242c502c43527a526ae0fe81f503ad257e1568029182e2c224acc6770106199a25fc4bf01f5244626889ab1fe923ae7e78c3525490cce7d78853009a106419983d88e431eaca6f936115f9020e05284670e42020c28391050c05020e01e80a30106119c0e6846d11d6131450f48eb8e42020c01e80a3010213247e882032686180a390c03d0146020c040846709923f44101904308da073401e84c91fa2080c94084670382048c09788eb095614ac3908765080123ae68d8083927a07042648123036a3f44101849b12b212bc254803d0146119c940812f039a11b423588eb0e42020c58d830506b630ba475c93d09923f44101849b095e00f40518081039a11b4235805901820f5c3228485021616541f74721a5ca25dc22994d717351b96a3c93e28d7b35dc7a244e18f3641a226bca3514be0dd450244cd908e21444248f9d0f8a1c82264c46b270513061c8823d0982096c235810a89831304a9c839089830ab42208769055a2f540fb852b0ef608248d987ff055a11ac02c93d288ab1e3c90644539eca3d547a787151ea511069c2920c886315b4475950287831dec3b287730c7a4aa21bdc42d054610ba07bc29504b9036653480f506f62de407b80b3212e03621bdcb7f031f138424d837b05da063c12e437b81ea02cc53484c5013202fc6cc87ff07c20bb406c8191881253420c7d0630909036627080d904b903de24d82ad128a29a407a8021220e02cc07b845f0992) (ReplayFast.packedGroup 6 0x4ea0b7c10907ea08140fb8097099205bc257839d04ed0f4e5448a7315bd0e761ce890c84ef04241f880970722042469f82771276372c5be8dc507a6372213bc0970992359c0198dd3072211046ea80cd0ab616c209dc98901e9025e6a89001241a0e4411e85bf04ba04ec06b80310722012c03387bf0f8e40042df84410c6246a406b8031072236ac6bd84c100e236e404b8c1d04ee362209dc10907e234c41cd839f08aa371c8d483911a86351409d8d4e88ab350c69e82090ef610cc084839107a635141fa8d4d08aa353c13d88b288ab04248e087d4848309044f88a6c889f24e47e1413182121da40fb91c2821334dc22a83910096362c01a8109047a0e746d58131019a00842d080670d721f14428825d066e0b7416f8d5f1f9a36e2098cd8b08aa36ac9068391006a18c4a04410988aa186c8d48d370212362c22780d7026236aa2d0c04b006a157c2be85a08c37186c0848db304fa362230dc1091b660e6c1cf861b0b8a172c1378d7a8c37362c01c861b0c67157c451461b88aa36aa2e3c04b019a154222ad383200211522ced1cb231d0f162b689d70dad0eb63c88c40868b1afc83a42799d2e09e474242fd93663c42121c9ef1d4238ec0d38ea282b71594438415782b6055c7d841978f5a3f1a05ac5610ca200cc3d78fcd14ce1c3c3848847016a2122037c03b075a1944074867907860f1483f870f0e12211c4268211032e2064457927124e6462409b90d90d3e20b4418882b104607bc45082fd00de171c121428b80761eba11ac5330b3902d659b86c104222064939817724e21944074823500760eb405a83450b961fd403a87ed0aee258203ac04700ea1e8a05ac69f072e04dc074823500760eb441688311056208c46781ef1142217496880b50aee18cc2e3828b0c3527be4f781a5034239fa4f7ce7703463dba4f3c26124e5274e7b68f790e2e3dda3f6c7ed11aa4b424e5c21515d90aae38b856105551ebe3d786e6938f19444e346798ac219e483883c2833f0ebc0cf49c78cf241c493049b39d8609e477c497180664b5a138c27118e5257e7018b051c45256627b90a6927314fc20941b5813606d44e88d5a924f2a54546826114f51df63be90e092230cb4a2c8be682670134099490b8aae274c4cc874891db4a6c1568b8e91872f2c4324511938e144244ec099168d1e9e39d8a688f070fc45a146af89923f4232fc6af2719007e00f865e8ceb132433a411d823a43023bbc7731665088606193a081cf039c28f82208ee34a04020c2ad00811d1e0e084c91661088e111851f0a96008498147358e024a2a397c4b325611cae3b994bc811b004c04646f38ab623b2361cfef18411a1601e94fa828f051c1c745198ac61462336c22719f1197e0088a0a8ca71324a2e464d8b12197a303ca792875146e31085b30c950926124924a8a231aac4e644fd97fa2fe45ff84392991101644e86c2810b104c042840c874b16e4202427198da10dc63842418422084c10a89e68473008c68b86070481021e1b98ee680830a9c30185dd0472021c02084fd2542435428886f9290a1774138801b23520e92020c0870a221774138801b23524a848f3825500820972248ce3713de39940d08e9c874b1be439b8cd504b9021e11c815f010d0b1605484bc810f144411c90d50bba09c404392e10922008427e82c5150e179c84b8977074913f628891a9014d0b162ee92a0847314442ee82390e821cac39a851b073a435451b82c5014e13f42b3950489fb144453484910042454c2ee93010a22146c1388087280e4354970801b0e6a13f412e90690c5f2b341d245d7a97e1a9425e451b8e8200842ee91a904e228dc011851b02d208b48d487410a220084534895508ce12f416592630da60bb228dd1a90bba09c40118741146e14444aa8467093a0b2c02082ec8923177411386030922454ca4090d527260e04233903e8923180c2848491017a008430191a90a0e089c28885dd0a361cb494b820d02a202a425e829921c1124630180bd004246a411385dd2a62146c94b8381041a09040b484910532409228dc0bd0042180c8d48507044e14442ee823921ee4e9c03f809d25421be47e98693029652145d184bc8a2315b490044f38f32128482a44e39992139c660444f9b12042413b8d7a8837175c31743e9844a3f5a19dc56f06750f361e6878b0f1a322a1e6ccdd0f26323a04fc02f013e3dfa1c6c31d0b690dc61b887910f0e34321b8cc9b0f06327a199c79f296d0b4e1be8c6a84cb08944e541ff81e2098a098c55f02610626a2193c082db3fd46e0413380e600c406b8333254504c68fa80090a2103ee7d4826481e3474c3fe407d86620cbc02b85eb09c613dc28282ad29722a7407d8b73158e27c41c6878d2141015e02b84630c9a17ec02b83cf00260aa48a5863f002a00447f1807d0bf21e5c32280f10a36097411e90cb072233546eb872720c207741b88b6b181a2c045eb89ee81e319342fd8057079e004c154914b0c7e0054008807d0bf21914156802904ae03c4098816d19fa04cc169815107d105b62fd83cf0026452c098863f00223f8c2fc82ad005206241f481ff0d4a05b20ffc1ff0ca640940ee41ff8eee07fc0fb81d70ca5062624f849d066d05b69e984ad066d04c631f85fb079e00540098797079a22fc20d816d02621dc40c4441ba1da))) (q (q (ReplayFast.packedGroup 6 0x9064bb93508397042c24690850d6e10a453d81cb071e119c646420185521382048c5db055a0cec3698091008600a402c8d9f07ee042c02f92190482121c844820108121692120c33b0bb6024428a847481230ab4014863f067601642ed8d9f07ee042c02f91ed0c8e1b4c1f485eb08be12ec1209105038602447c083dd10b60832048c1c3020a017c1b2802907de10a4374820d11323204097812d026a0c248ba808b12361b8c3a980908dc306a464c409181ce02448698bea8123303454f8c1b12ee0242120c4bb0676176c30285591b3e14542f58365071e0e2c12082d722ea47741b186e3095225e43708f0d1c3e3cbc79589c71dbd1b868698fe7164228e45bd8cb317b632b225dc5db0dc10fa619d85db1b3e0fdc8f685150976129c9a2842907d20594370cf8b1a724a5c0a343e9a09e010c1f4838f071635541748c8d0696363a369c2ad0676176c6cf83f700b2042c90c8515014a46dc8df81c7244646cc0dd8429041a369c49487788a2b15b428a467d8ec21e5c93243c58552095219ac2ad005206e419a867d0e4e0f1219ac1b90ada1e6c36781c98ede18120dcc1b9095e19da0dcc63f0c8a1e6c15682a922a607240dc8623014a488c19a8331065a22fa19ac6e11b7a1aac83d82ca83930aa43cd82ad04ae24f483441b9855a24f42e681b90c8a1b4c6de832d066a0ab402c82a9055a488c9e9849d220a054c0e441b9855a0294369876b0c7e1e6c47a853d23da20bc0dc48f5855a18fc9f180a3007a488c3228dbd066a0cc402c876b0552454c2f5879b0052023c45485410bf6473450c901111ea29ac4d44a1996a228645d88a9917d22f8c0568219227d1b4e32287790da60972265ca8b0e7a132c04c8b7095174dac8f488da899710c439384ca91b72dc42b493ab1516155a2a9c8db0aa6006496e44fb89f6061c11481d69517176426547a98aca1b9c3d48fa495130ab48db9259014919b605f866d22a918be2b687730eca159c05386e1004202fc97c842f236e455487c81150c5d29ee18783070215164e2c9947694f304bc6194a778c0623aca4149998d262662539d15d1fbd29b68b082ae8d77106435d4a69934a075a533c6370de52526113944712920bac4a6802c8d77467c02686ba88631cf404c843093bb00a415789dd0801263e14e82ae8b07160c96c855713ba17a2315ce3504f63a12289c2af0c56263a10ac2af064a2f82109caf1042a084c4ff441d8662144a0acc15902ba1072279ce5118ba3c02036c06d09e506d603681b4922301b4488490b80da242a1e2c06d0789297e03694d4946f01b4974416980da05a2218c06d0861072603681c8946b01b458b46eb80da1baa003c06d000d03f603680fc8aab01b42aa453180da14c21f6c06d07d9287e03694b0941f01b4613495380da254a491c06d12450d5603683548f0b01b43c24a0b80da5442502c06d209127c6036938e93df01b483b49c380da53f2342c06d0d0926ce0368abe935301b459149a580da3582395c06d0e55267e03694da933301b4a62496180da524a4a6c06d1619072e03681ca8cdb01b4336494380da283a49cc06d23a923fe036907291fb01b49c448eb80da527a472c06d204923460368e56919701b481848bb80da4b4a45bc06d170922ce0369416914701b48bb466780da199a397c06d0e5d228603691ae8dd301b4374416580da0592438c06d204121b6036916890bb01b45f3484580da361a418c06d173d20be0368fb2905b01b462947ed80da401a3e4c06d1ab5002e036800a8f5b01b44e1477b80da26923bcc06d11f91b5e03686d68eeb01b44cf476f80da266236ec06d0db91da6036894c8ecf01b44a1471f80da23fa387c06d11c91c2603688d08dab01b446546cd80da2112360c06d105d1a3e0368dfe8cf301b43bc464d80da1dd2311c06d0edd163e03687668a6f01b42c7451d80da14da265c06d0a390e3603684ca841b01b4106413f827e33146428c37071a2b021b7c36f18fe0d9c653461b9422024c57b461183ea4d8a1b4cb0f06d116c610d8d6486d32bc41b48aa28b43030c64044c98ed64332245c539154911560368b1728c5113e10982151566008451944418c462faa1d8d46919310e7e8ba903c803301b42b386d50d9a16b44cc801924110e7653b838a86f745842f3837a873700fc43643958c6e33121c8c8eb23790a8e24d9062814f01b405342778d1e122a104c6210c9a50aa102c2b1265507de56a8ad914e227aca698adc82df2dc472e413b87321842098c6bf1a21042603682a30e3d01b603684690211025e87f8df880db04c403681090cee36cc04b8dab072215f46dc823108c6368c22d91c11b3a0e546cb8081089d04c66a88db9012e36ac1c881311a6e04ec6d9803102dd04ee03693bd021104c604b8109072200bc01f81310c62354469b8db9098236aa098c131027505be31b84c08277042401f806d03ee26a468d4097812e400409d921b1b6504ee09882090ef604ec3ff8097073e0e6c6e381091aa234dc6bd88bb0f9222dc2318d510212368c90a84691b7104ee03693d2812f042492d806d82de096c09d84410212025c2648d3718920e440258d5f23ee08c449d8d7d014a365c0368195076249f209dc109012e34dc1c88dab0afa1324624804b02621dec10480cd055a019c3e288ad241e36cc49d90f90ffe) (ReplayFast.packedGroup 6 0x8ec1c582ed1526535c259c45316b508ee15680290992363a104c8d11aaa155c32b826e82130ab42df805509324f4a02ac5b30b7e3f0c23182a90c92190412c825b08d616cc2df86450b520ab401480b708d2004c00a8c5500aa08241eb942b254a123492081090ece133202ac645055a00a423185bf08d6096c12c86410c920aa42348c55016e00542d985bd0b52179c02a90b103ba099425e92a5037e22fc1fd41bf85d20df43b340558552179c32282ad0052118c2df846b04b61904324846918aa02dc2d485b308b616f42cc84cd0c46155c20384b305da323411d8499093e25e402a81bf121a4bfa0dfc125037e035c73244b3871e12ca266c2e907f612ce7af8b5287f70ab4014838709924992186d35724aa27d4181d37314a90bfea5a85ef047d08ee15680290b5216cc2ab85bd0b7e508497b877b0715081e12f85eb1a55077e16a868900420cdc180823b03be0c0c7c3846904b60ab406680cb11d6504c10382fd1dde47d402582cf964a3ae211dc02105aa1a2419b830304b6198411d82cf0e761cc42b68727140a42546fa92c509790b3e16a82a70cc208ec16785e70d22532c8488320859f032c7af8206854b1be414ec0b306c1081e16a8b5283bf038406f89230f91032e330873f0e661cf4394823b0196077c0109095040e1a4410986b511322f7c2454213a70e12f2103c1df0196198416c90390e661ca410987c9061203e4180830d040e09740108661047615a433c86d907e6155c47f897729e5084e39f81df0042198416c90390e7a084c23686d904b645cc9198977059d084e0ef873f0cc20b6481c821324a245cc1c2421388ba1cfc39e8729270e0b6439f81df00421ccc1a380cb0e7a4b144bb8213059e0c0c50584272749084e16c81df0e661cf433092c507e22d4c39487ad068e033411d86910936532c1f7804514c5077e0ef82d90e7a09d41c241df83be1cf4234829d08da010a0efc73d08d2032c16c87330e52077c10984b3054a15a43c784b10e1d0a9618d8bf7094e09749628afb04a252da109c1df01960b6439987290cc208ec4bb8687102a275c4b341df868e1cf4234829d04ea032c16c87330cde077c36d82ce83bf0d1c0ef84ad06564bfc1098b75173223b48dc810d0b323e420efc3470e0e0fec5a992ff22460bfc12d93911852219428783c7099a299c75c40cb8e7a032c0ef82d923460d1c39e8021233a0a94167d2ff16a50a9616c80210e7e1cf439493871525077e33082d924f640e439e87c90539032e330823b0d22032c585895c81970b3c06582d923460d1c33082cb003a40e401181df0e7e2724394873304761a442c188990e6a0a9460b8679244e0aba065c66105b21cfc1658023003a468c3998729047607d4065852b16161cd45118c170cf22992167c66105b20b2c00e80230e7e22147c784690e661ca411d86910d122f7c44c829f22c252ec96c84130a8e1cbc157833702150a7e246899e853b0a7433082d904ea2d14165829f15f60d1c15794df0e661ca4359873f0476305c31381f50a56288214fc29d0e6608ec14f88990a2e187c60b42c9965227ca14fc2750e521ccc14e8b45244e198416c82cb068e08ec2b486410c9a282c1858d2324be042a14ec66105b209d45a282cc84eb198410a838307020b349118215070209d481e866107060b3401182c924a21cfca1287330e52266c0fa926b113214c418582a50a020aba13ac2150cc20e0c1c082cd0592007401187330e520a7418185310dd609d414f869113b90a7e330823b28bd09d614f82752a690a76330821507060e0416482cd0292007401187330c3a24e44198899062e0b3c14e95350a36032a419c215070219841c182cd00460b240a4861d127220cc11d86911a4520ce14b826c8c3b08541c092510cc20e0c39f899b03ea0b3411d82c90292008c2838691059e1dcc691826d05525402280c46902150b3e330823b11320c5c4eb898e842b1a4410a42758c42032a10ac2150f2e14244d1827503c6468a13ac509042a1e5c4d19251285e198411d90e91216275ca93825b14c90856284850121d2141c330823b042a43b44d19281002a00f4157942f052a09a42ab81e305964a2412d82751a360f7c5114215a1d21984928942f042a01fc940826d002a0a54167923f05aa0c5a10ac61d21d219844e28661042a20ca32dc7270e6211841c687790ada4c3a2c8c021055d1186230873d0e76140623681dc88c311b428084610ee6015c28391b711be2622280c05723ce15b439e873b1bb2196c3448507055e538c12586b70936346a230c65b0ee61cf404c873b0a023e5c6c685db0b22118451781dc93533664536495d93ae0aba0f2c299266505660f281588277079409d415783ca055a202c1e5080902d60f280b480df079403743b983ca0ee248dc1e5222123d60f28ccc8f7307943dc47ef83ca1fba3f8c1e50fe107be0f281ee8f6f07943db475f83ca1d7a44dc1e51135226639987290719216e1c182ec905f3574a144771844a413c0eb46e98f2a2572266c04b0afa13322d2c9ff141227f45038feb2285134e3b88955106512ee32c908a890f0cc46f943e99ec618dc7b04201a5aa0e3a0e5c1cf28da07e4191946f13d50246156833b00b2176c3028d9f23da486428a83f70216017c100809103961de4269902f0952139428584b106fa)) (q (ReplayFast.packedGroup 6 0x5cc18d8509032e0abc4a7817d21d211841d5417da29e05f20cbc0290f2e015c3a492e521d21bd410a8c1704a60c4a0bed28917c207cc1018f8d0cea50ba0bcc1bd013a026c4e887c882eb14240ba890512ed05de459814928ad05d62848175013a04b4059814e82eb0c6c0b9865b02ea0e0c39b804121da0ab44aa91e702ee1dcc0bc801d029a094438f831082f305cc18d82ad23ce255432d817502ee1ad4284850702f20b140fd94a1062105e61138237061e3384459820d22522a9a0bbc2a70cb605d439b872d044e0ab4283931b11ca453c20d8bdf19c21a3c054815107da18ba0bac5090756453c0a1c22721d60264a2b814303b905ce18d8a930d2a205a068c17704c20bda058c7070c62180c54285f102222acc859883b10120de405889eb014a07dc049843d08760a1473b8ad715a20abc12f80c90c5a31a497f81eb09562432058c111156602c485988411126034482f8ad681a32a142f88111089e2acc1bc80b121a61ec456a8787216620ec45c9183155a1b8c38386310c0613dc1168f6f214e14ac15385e70f3a4c24634890d1ec502c62768ad700c712a4560405380c61e2c34e821d02720ab431880b1130628cc4bf80d108723f7485a8fc11f7e324c1e8857b0fba1574529859f101e208443c8053177622948b582490c9e195430a87f481a30ab403180b1146601543c5869d043a0344088817311e2473c92483d1020a139485f83f71f5607f40fa8203079629a20b9c2ad00c602c4519878b043a03440b9917f090621ec43c866f1012223497184e501ae12cc2668c9f0e2a1c641434173855a02c45198055043a044409c863105e60f440b988d311261f84971816109ca42fc08283f71f560f2c0fa89cf1f3105ce2bd82ad016228cc34e8631146215742cf88a510a610e48cf40b18f161a7410e8139055a18c43aa80ed16ce2bb404b84e50cde20f426687df10fa233c52d8109216a45fc339897080c7055409c82ad0c62341c4d889ad14aa1a7410c8c99039e0e4c3c68b6715da025c41e88410fbe21f446790b522d645fc364806500c603ac2bd855d0b3e2294429886f0f46467c7e380b102fa07ba0acc4650fc903460ca80d102b233ac1568a55042205540b981750f9a1f7c0e790b482eb0ab452a80af11b22e520acc19502b203440cc817504224b8c44b88432736110a0bac19501a2066421c8ceb0eaa324a0b9c11101a205640cc8155042205cc446883925c632640e78aec82e702bc09c8199042221e48b583030f6e05d40bc817328d60ecc03180650d3a04e43aa878d06462d9c4d68197012d0c0e1c9839905522eea0acc0d10952044409c8199060633ac10881550552073c64c8bcd0f1a2bb40ac80968607139431882f3055a0c0c1d8c05726aa081a181c11109da0c0c21c8cf083330ab40fc4159908206648e440d18c42056406884af040e12a4896420780aa06c602b8a6481a3081c0ac8417022208441568631095e26ec4db8a591732327404983730742210444987e90f9e06bc0d880d102ea05cc08388d900c61e8c82f93ec840f0564088831b0c42055431882f3076225dc22085bb12661aac7f4820687630aa41d884af189d0ec618d8211027218c417982ad0762327452c8bd1072602b45cc809306e613240b8817902ee340463d82b925c21c0c1b186a11a1e0dec22390b307a22d2c41e43b18c4216ec49990e30d56081ea3191ed1469056608882110272055435c82070646110c627897716ea0564154879f0f2e2eec0e7946925c60ee4448837b10fa512a0acc111040e0c8c22181390d7205545ba809312ee313c10890c905523f545dd8399015a13f43dc87b710fa1f2c1dc917f11b213941e88159278a145c1d843b9822213f4056839901260ee42648c9f0a2f25a447344fd82f205dc64b8c6105724042264d0fb0fdd110e1568a32840f0ab410381110952295434e8417042204e431884c914661f9c0b090b507263fbc0cc81a5107a210422181ef126221f44338047238a45fa103c4a9022208442598093040e0f448bf888110f2210c44688cd139632649718d6909ca0ec433784cc840f015415680a51f5650ac1bd83f703fa4b141ab845b099a0cec8ae84df12f239fc1038e5a899b015428044c9822208443ee87df10f220f4448916b22fe272c22383d119323eac48f92e303fa327c2728fbd0c1d12ce5ca875516e904462668b3909662c7427e8b3d02222cfc21e820b099227d2088cb1d0966133459c84fd167a0ab44fa8755022229c2280c05714e5014e8b786170afa443c0298fad07b113f62548b26899b126c59344c9804229c2259cb27095e2d021f3c7650ee61dbc950426d902a217496c825c84d740244e442659a2a0fba11dc76b0d520fb2104c38d09a22582084c98d0d9101563c7846300aa0aa4324864104b2096c23585b30b7a16fc32282ad0052116c08483e7047611a462a8208847742c413284bc841300a4646838f09fa12b429581f3244a0c44104871f00462d141368f5f13b612ca104c4fd095a14ac0f890df04d64d3c58089770921042602a82a90c92190412d846b0b6616f42df86450b520ab401481090992413c256846918aa0994104823b099909967e18264899b0e2c17684fc8993042415486490c82096c23585b30b7a16fc32285a9055a00a425e8469216214ac62a81f10412) (q (ReplayFast.packedGroup 6 0x3cc2668ba50cfa165c1fd405b88d2016c23582ed007e118c03c928101d646b401b904d014212a425783c9291225dc081922304ba2d4c18594d70c8e18fc3b7871f0c0a24f444e4103807e4a0491182c70cd20b2a03cc05b002e0ab401b8075128211a423584a91711016e02d91ad04b9016e03c803f01d60c34101801700b603cc57d8499095a27ba02dc03f01d60c3402d823700f211a410181c7039a005ca2b803700ea2534254894105d225d2079c39b085e288a03cc45b08d200fc075830d0406074c0e691ad002e0ab488292810736028c217848b0962126c1e4904b01e60ab4014807904ba0c245d2867d0c964b0c1c640f382060ba2075c0eb014a005c01b80e1004200fc8d6849b08d212140799337243e22840a98157014e0ba20abc2d102070c2412e40f38936038406f802105da0bac4a6933726e22282075c037095201d400b80a5055a25044ba40a1807e118c00b91ad006e121403b80990792116c254947b01420c8405240a188b600dc04c8017079200fc23191ad090a01dca3d84a9064200fc9409445002e46b401b8463095212bc22d8485096201d404c83c900ee51ec80580a104ba50bc606849b011e24f467081d9041e079c07583150756348c5f5898d047e17ac85040eb896212bc54994d70182040c15482c2814301d422d80370132005c1e4803f08c646b4242807728f6402c2578c0d096212a418d80a1041e07cc0709281045e095c8a8944501e60c641778be501822fac476869b075618c41b38b6725561d4c7168f3b0aba1fe2050c257007e121403b8099014250bc97681d88143029c052407781be01ec050407588c6005c03a845b24aa45943b6807727bd01d601f8b8b266e497c22d818a806f005c2318fc308b614fc01b807522ca495404084110eda01de6cc839a80eb3f0c29f8ff7002e11a4235846308b600dc03b8075007e03ac6ec942f085e055c0d0c2ad13b1055e4d28229091503ae7e1853f002e11a4231845b006e01dc03a803f061a080c7fb842f13b244142454079861e0c1c12e40779f8614fc33b803f1af21d2c7cb8507061a3fdc1018076806f005c01b80a524be4ddc0ab4037a4be3f0c2a2845b08c600fc4f0803f00ea3f0c2ac845b08c611ac23491ad002e00dc70f80371d2600dc2e880331e463cbc7958f1d1d963b1c78a83b301d6193c2bd807904661fca03acfc30a7e116c33b846308d2005c0d081fb040601d40d283791f8614fc00b8081082251cc802437989ba00dc79641a59af23ef47fb80a5086a055e848848a80ef10d424540758cee388c8d686771e6219dc22d81a11e4e0ecc231846b285e06547e1853f0ab219dc234801717ee0df46df8e971e5a36c479a8f191d9e03ac019906b0c9e3f2c2bd804d04661c44385859d0fa2209493e847900ea1fd403b85cf02ad06867e1855908b619dc231846b08d200fc0d281a1061b22cc0e389a48343068479341a5807e0694052403799822c9c2758cc8802f0fc4234830d08d6005c01f84630cee3f0c29e8559254e00dc1cf81a0834b038445041a19e6a3c0c74b8f2d110e388a01bc3f1002e19dc22d830d1e4d005e23183f1006e15bc1e78011002e068496181a50c8e198a0d2c3ed091a1de44aa8a04834311ac0d081dd034a2e8408841a5834a38d40d38110834307747278eff1d26068408841a5834a044201bc45b061a3c9c18683f108d20de401b87ab1ca6388c06b83ff148100de234830d077211ac23b80368837106c8ee40379ca63a5c79a80eb0c9e113443b87db006d0ee61868f2c873f4a7441687c907d6028c05280c312710c361f8846908b611ac2318379087e0ee41cf84611a3617ac539915d08860c342488e1f01ae2902186c30d0e2a54bc72a44919c1239f471c8e81102252a2230c3f1073e0ee41bc846308d6116c2348461093a0084156848b0bd602cc8aa8c85014e2e04088837307d2124468284ed09d234347de8cfe892318dc26c43e9a0a234140e783e888c30fc41bc84690f560ffe053825c873f0ee43c1914507e212642f5837907fe118c3c1845b073e0aba20dd1751b8e30fc26e439f8f563edc390839f0f010ffe9ee87828773118c23485eb07721d2c1ff837907e2124420d89d287730fc47e1853d007e0ee21ffc3f11f8614f401f83ff07730ee423043ff88d20de41ff84630bd61d2c24887150e363dd2248c3f119910ffe31b83f107fd0ee61568fc30a8a14f401f83b888c34a9c94e87c9105a409c68d444394e6332221fc37908c6116c2f583f108d23ca47918f250e2a18dc6648a731989106e31b83ff9f86151429e803f198a0ab41dcc93d24460e6c1f58f9907ad0de61f8856b0b1202dc1818011093a4632181c0550b850bde265868127ed0b162c4821484a317244358863116a10fc1ff84e70be50926398838c8433480402b9204842b015457441f7a30e10644c28856837b00e401a8e0283331244088417d89fe11d20b9c19900aa0c6c0b9868903320ab40148fe902f906660b984af032f065c0cc81bd02e60c6c12c81f70d56453c4cb844902ee29fa0fbc1990706462a0dec1730d121e5418d8a871b7a0974153822710da06ec059419982e60c6c3448795033216dc3688a4b0ede18020ccc689290614241d5417d8a1205f20cbc5071a3505f601486e882e705cc1c1897682eb18fc58a417382ea) (ReplayFast.packedGroup 6 0x42444d8a9b0aee04bc34e84750fca111c744847d0902001409e92070fa111068f6844a887f0dd4542443586e6024c142442b8be22a1220dcf910a711056a46913b0646227c0e744138a1e4bfc0ae8102882312bc25583fb80d2122a1f5c48b1b32346a1d8c66f0d5a4d6c5b38908818b008c03f80c4873f0ab401483b0863f0b1c0af4141863e10f40a08bf0866b110454d41f38ed6446418a82d71365054e02f83e881a306f470c80311c8d0056407882901a1004600a8011065e0c940a9416f82de0ab405281c700ae47b454486d30c7e0cd449d93d7151e29ac1cf848926a61cba0b7c93b1fe605bc1fb816f12aa180c9eb8a8f237e29ac214842711ca03d491180a5038e220c49c8da726c905be2ed86010a8a180c396873712aa479c9eb8a8f237e46dc53583eb22c226a41fd81fb03e6137c2958591055e001c0b792c687f746fc215873712764f5c54791b714d6020449c80a501c21cac23a43eba37e4d2c95384271272239499b892c87d30fac25283ee87b7346ca1593d2879f2aa41e9843715550f2e01a856323361ff21e4c85500b108ee3ca87ab04761f5c9e343bf8d16292c24343b98cde029a1d9d3fb21190e7e9f48778872b336c7af43799e020d9e4ab8f30834b16240d243498d7e1ea219dc7f110260a42124c72704910c16010802911e60f5a181c56706050b1e3d382c68603057449342cba996122a163c74129ee2fda161c29f07ed08de11187f71641083e2458621040d08060108ac083cf00c42ad8a74836f12a448441a587e64a9a0c5c1b7038608320b3c03b2531055e1b281db03b200f4342812f00fe49e411f4133a57e2b046628cc7190a32fc1d681390d3a1d6441e866f10fa4d2423a41078a8e14fc18141038c563a5a079c41327fa135437f88e081430d2486b407788d2116c2318077055a014c034848b093212b488290d70f3e07c405084cd016f32f45608111198232145208cbf199202bc24b40a1aa26137c009876d016e0f3c2b7864a80d301dc231845b002e50ac310843303fa01a47de84df0ec2015419d8f9080d3005c03b8621086650ac02988d70a8e14fc2f180690dba0c0a034c46900a601dc00b942b0c4210cc46b8463005a07f423581f503ae4f1458985e31fbe47740618203082a489c3cd8c59195648841978f5f130d014e03b82ad0052118c235845b08d200b400b83f509520f2c24d83c9095e12c405080531f5650ac31081fd03ea080c7cc83bf03ae0ac403488d71626178c539897901e60e3c929820081e73d7c1b083692a421692034cf85055a00a46528fbd02da47b48ae4053802e00b4234845b08d6118c03b83f50952126c25784b101420f2402988ed00d236d4600860480d345d4539915d24aa0e2c7af4053895e01dc15684a9002e00b4234845b08d6118c1fa849b096202840798b8f095e0ab425481f907ea11ac234802d002e18c47bf8d350a1e2194026857b13c6167c96b88a51156035c42987c31c6a0f6c52e805300d103ce00b802d08d2116c235846300ee0fd4254849b095e12c405084cd055a23b42f581f901ce51b44c6810301e60d948288cf514aa428406b88e915ad040e0fc898d28da039c47687d50bd625e49ab81dd06ca428406b81cb16be095c70a40f383ba25e44da40a1879202847dc80f3020613349024103855229cc12f82ad020607e4a36898d0396344a081c2ad03f2097c4bc935714c207741b2946d131a072c5228839101e529485693750eaa339a079d21709b648148ae40a1a856294c20d4077802e028403b8a6d144503ae4a28d6f0859028603b846308d611a4016801701420fd425780eb1b321ce49e5894700424fbc9ad80f311da251466d837316ae3a245068e6b07d2068c7348e611cb21c542e58bec81e703345ab8e89141a041c07981a31eba3d640998e2881e7398c73086bb1c0903ae016846308d602849e580b3095e0fd4010807708b611a400b87650eda137c0759377128e040c9ad82a7159623b43a1897906e60fa2075c46308b600b405080b30eda137c3b2877308d64f2c1e483f500ee11a400b88fd0bbe25848b08629004a3694a3c8945014e006c3b687650e8625e412e8255057a169a050c0770916005c6cc8773004200b40508a7f18b10286016845b08c6005c03b848b26ee36643b987650eda028423487391cb9028605b80b30026137c4b0407788d200b424c84ad095612a4050807721224afc6638ac1197e3214a5c869d12620e5439c90f91de901de00b8a6d00ed0286231846b005a005c48e8b932a124f2c03bc4a9077501d63b0852a80c3137c26e876d010236644e4405b8136274449c40378dbe1e82016c0eb00f2118c016846b285d00b602d825708c6055c03c803f002e11ac03b8061244600fc234807902ae00dc231816708d6026403b83c9095e12a402d80752502005c0168081085e03cc050877703162e3c3a9942c8317030432381c882cf12bc3a584cd018103ce235805b04ae118c0ab8079007e11a4175832501e61d2c26684d281e701e401f846908d60bac2318077006e0f2425780eb0952055c94091ad002e03cc06086470c7e47b44ef876681e703cc8ae85ef14fa3b020abc05b020711a4053407980b611a40538017007e03ac1868203250200a402d803702ce074c23491ad08b612a424d83c913de0c1c1808305064a))))) (q (q (q (ReplayFast.packedGroup 6 0xc545a68916833307740cc4249814e43e439e82ad0e8a1cec4a788df11d61a6c36d815f063600841d8418f84b643e41d580f521f21cc43938679049200843d3815f055a3fcc04c818f0ace12bc340890b29961a6c1fc442d91da14a44a343f992ee0ec21d5d0f907561cc4393867904921e9c0af9107008202cc820818f06da02642b386810d123634a658b571dcd0eae12490f9008202cc820818f0f4e441c1b68a7f075612bc06c831507f23b9a124c42d21f1063e87c8695031e43e43d380a90755063e87c811511ca09240c740a981ea02a2216c42d015302cc054442d8e7a03d2099c133022110ae1d582c713f10fee0108acc87f3008454943e7804224321f2c323026e1b2c1da85b122b22b146fc40b181620442075c42d0c4a03ac95083f687c71b6410a8d150b0e161444c41f1804207c40fd8653209d0eb601683f6874f278c715436f82461dc21a5c54726990d1661c91dc865b0f5c2454327810611b4053431da28e2dbc97142f59cbe3d4c7a691a11e810b4e06b92d684eb05d4532422b85ba0b7c23a40538132014a110c6450aa5084e1018610842300d4a0442018aba0d120cfc231033d053e0fd814e811323fc04440c580260312077c38101dd032e065869883b7196c13a41d98c7a0f9a0d5c211089d04d60fe8134803f007400f419783761e12036c4b500d9023604c8964804b009404640a98e7a02a20c1ca0f041906062a789f082ff00c4260414f8306060207ec0fd24e9052604c951682770dbc5b6413583e2254a08dc2b9062103ce1c7838b06960ba2013c1350236008409d86f704023214013831d257e2fdc0a48c36804f046c156851f09ca04d409d80f3164e3214662820109160eb441e887d17ee045434a8d9907a2009c082814f088e11448328cbe829f0fec23a4027826a147c245811b027613940798201055a2c9c6428bf7022a237c2048d990d2a33141d6883d0fbe264c0138cbf08a20f941fd94d108e9052e5a78ef482930454870413b81e64dfc59340f38a3e122c08d80f31b32139409a81870eda4b2c1568993170228dc0a5814d24aa111c92b8021186e32fc4908881108604ec66483a7190904ee0cb8fef190903ce272851f091604d408d80bf027614844c980f282771ffc3b690ae81e70ab46628227030e002c1e8848b146e102420384270cda052c3d58cbf259605243718c3701e6185c3518bbf10fe04ea0a5d45722a9050e36a8d8c8237147c2728d1b073e147c2458d1b005204d4290852309ca290466484ed0222050c65f811b02960f4418d8c85075220f443e8617186e053c1938bf6829f00ac3aa832d198d052e08d848b0052346c0c3862122c210cc1ed8221177e02ac0fa80c7190237640eb808f07362e040a585eb190a2fdc89f82d282970154913814b04ae52740b6414ba59a2fda08dc48b0052346c0a181870c4201dc08d814f08e64cd40a5840922c210cc0fa8203018e37640eb810b152e1b0402a816f27e2407a0a7c48b0052346c0a180770c42053c21982210406031c0858a9723da162c9f884bc829f00a40a180770295046e310811b025a543c0a5c7ab0215050e0c3862112f6114492b84dd0ed61d84204875d19020f8c2688de1002e24a209ec1db03b24f8c6c9413589c6147c290852309ca33042748111026a0e7c68d41359982264c24580bf0402089c1fd813d23ba43b463586f102fe08ac64283f900420ab40cb82270752210441b84cf088e04d434781831f162e4c37a85df042612341f2838d0286320439981aa826b00841568197044e04d40fd8097020a45cc0a781ab285e250404d814b0e661ca445b422b80420ab40cb8227040246dc69c93931386041409a8097190904f63ff8fb7085e16349538693045502c6a9b8a1a80c732bc5cc405398ce1a04a2f402b800a2b640158add0162018c56b800515b210dc0158add000a2b642158063000a2b44a46806315ae04f412f8ab3044e014c05f914310762024071808f050a2a1209ec13d044e0bd40318ad7000a2b6421b901715a10bd60028ad900562b742158063000a4fbc04780630d5a2acc56b802b15ba001456c890f087e2a4421e89eb044e027404d80bf150a0dd48a485e1155a20ec34988b913a20bd456a87b320220df40e98884887f0a9c09ec00500c65232029c02b087e2b72015cac109520014a4684af15b604f40888ad7150a2acc0028ad9214a210444983730056414456a84e524722a6c37b8a851566001456c813d0222429441e887d095e2b6c220890f022a44547a38ab51b32102456983d129a211f4223805308e904f609e84418d2a2a6a09ec507121e2a6c1c181150212089c05f9017156a027404d8ce11291042600293ee81df44f41568275289900160028055158212bc03182ad01de015c3cb8f91039503be0028055158212bc486897715b60c6c03b806315ae2acc15689eb121e2b7424d8ad3150a10e4481837515a220f4828937510fa13948a08187025e0fdca9283d102da11f434b80ee800b018c56b8055055a27ac21c8ad10c4206c40318ad715663fbc15689eb0f2610e456880ed09ca20f44678ac1121e450426381871fea0014337844112662b6c24d914715a50016560806315ae2acc07684e51fde0ab44f587930872450456e807725ce20f4467887d10720e4c257849b15b62b4c6b4869d0e16) (ReplayFast.packedGroup 6 0x451465e8c85004200ac10d82ad198a428c41c880f280e02f45df8859047a0a4c24c8cbf09563214010802b198e1d6433783fe85ef12ac6634293990a0bdc14983038596330a149c2ad0b320084015821b198a428c41c880f019a501ca77914501562efc08f829305222bd4025825f0aa24aec5c042f7990a0084015860d186e096c53f802104b2112495f8e148597009c82842c5932e1df2152c2df014d078ea7b81e284f3008415692b90be2400a115c061014d04960108124842b2454030941283f707ec1848bac840f0fcc25083328373048c0b9419986da4b9411f4167a86e20f446783b482bf4f047db8b02829f180c0dc8b9882930b1c87c4141811e035c287413f804200aa099ccd30a39039631287fe8197050450a408584f23a2a03ac1671d19018612d813f00ea1b6410a858508ca0b140308d15055a057c1f5406188da04fc36c807500c2008410a854d020e11942b4808514fe0664570890c810b01d409f86d9058a08542c2846500c2039415683eb08d2057c042909480c304fc36c8075055a0bdc10a85850ad20a9c232858b0b0e0b1423483e30196226416f82e30626117403080851b324254245408580420ab43d084990265018615680210b16041c1be826f00c24f2c0a4890d13b21af2030d499030e018203ac055027e0eec36c813f04b60854236856908ba16142a681070a9211942c382c50eba52eca3a808503fa07d465584df00ea12f20a4c941201504fe1f986d9027e0524254831b004200ac2d780550ad224345aa8d990ee6189412c86fc829312a409f8021044201541f986d90ad219bc2cc86ad0292327464c935b13021b1c6cc8a5711a6224c97184e52172139464c94690cba1b820a4c13f00421ab4110805507e61b642b4866f0b321b0c08688411a1624244dc8d071126366452b905f0c12139482d90b900c504fe02a86d90cde166409f84a922761b1c46a88431492457c7f78a54827f015436c84b109521052072c09d029e4fca067c37f2899027e3ef887d119e01f60c790b5009a01f2046c015107101f63c38393274645fc3ac869d0aba480c2bd8671114a3e8c42987f5076e2254309875e80b30234154813f0c7e01f442e91930662244404f8741070e404403b836500b212ac1d8407d813e04fc046807700b2081c06784bd00fa42c481d40cf80ee023404f813f0e82016410382570c7e191c03e80e4813f023402b8149027e023403b8059040e095c31f8647013e12f407282df019d039619b838714164bba067c0cf013e052409f808d00ee0164103863f0c8e0b741be822b0cce122496387790ede1c12067c07700b2027c18d93f8813f04fc03b808d04ae18fc3238055055a18c48828d47071e0e2c0678c8305a20ce433382a5224a03940118b45013e22f41658303056a207c3ec884f078e3a3472391951e190c0e7208ee102fe3a9a165ce551e5e3c4c2108e98854b04fc04682a908050526046813f0c7e0ab401482a506620e3c882838710ba1c0c03b836500b20ec209fc2cb0662052409f808d00ee016410382a90c7e191c15683c911760fb425e807d272e454c18182d508ba206ca229165256a1de424683da8607023403b805905960fb409f807d0792376431f83030866122a1f6c08d216204fa1e4c2cb025e04fa181c331011a01dc02c8207097a01f4a0c42cb80ee01645fb413f811a015c03b805929720234156807700b204fa10cc0c70b4226aa0a4c057011b08640a4808d079254fa11cc3030c0508660a4808d1a35052600e808d014e15b449b89550e8a0b2a046c4ab0292180c2b78059043212b412b856d011908660a4856d014d05260a482190c061e6439d90948433029c0a4c6030a0e48048f389550432052402c89dd03fa04fc5ae8826829308648f3860308d2052210cc60312aa48043cc874102be14ac0fa89dc811b023474d83ba811b2554046872d0a06086481a856f07da0b741bf8239207a47cc89243ed811a08642b785dd0a0e1cb43cc833724664bbc157906d05320fe428683ed08660eea1fcc5070a0604ca046d3950a0e023419283f9027f0294082ca9d1c8902363cc8503011a15bc9ca86f9066e47440828499027d10be4398c3c86b71ecc69c835a86ef0a3c1ea837718550fe61b686f929690f4e0918f9a87671e54525943e87571194053432d895a142a103c3ab044a18fc1d98207285615544ad816f0fd5081e1d5832d0c7e089424f88a3040e47b21d9c4ad09150cb61d584ad044a07ec0fe818713860cb21d8cbfb267d0eae02b832f063612b457f43038cb60292110c055160e0eaa00cc3ab00aa006411091e9060619fc46d4221844202621d5c0550756006436c83b280330154218873d013200621d5c46d04b601542e0801d1a52471c32d8465096202944bb8198859b33dc528843d19e90a962fd85f90d4a2392124c0352055075e1f089408173089c0fe80b9017632040eb418f843649a457641818a7e153c2ed94ba81eb188421981f527ba4f1427b855480b3007402c40d993ca2aac21d83d281530da49ff94b4803b02a415680d9031e0fdc2b682490082250c30191e712aa24dc47587450c024c3c36b87310cb61cf4a658495210a12340c0831107de1a5400e9337054a0b3206cc46901530ab430180f5049212bc3d389550082008405480b314fe10ac883904101b2)) (q (ReplayFast.packedGroup 6 0x9b68ec85c921cd06d601e81b513a2228205dc22d01c602ec80b8a7f0a860fdc207853d0a8e1654912423f8596321211dcd8d2995084e31b940883fb0ab418f860283e7017c2ca83e8835b1bb4a6788cb23be0c1c44c4193880e064a0c8c09d00b50606091904c823b429c08e8b19223505f699c800482cb00341c18274826b04d494b82ea829f053c1374157801a3e420a7c5370715051e1b28369296a181c5148a3f16c90516006841a827b00348644105855a00a461140f5864e0972079c3cb2361039e0068602811b0e6419d4057990a039c95f80570042346a02bd2bf13da051401080e7079a0c6c02b80550552489c85b90c5047a0ac45bb80f315ca03d45238c71165e2e1c5e1808d26b103d65729143107220a407a8a2d142227cc19f8a0081eb2b9402b843901ea2bc45c18b69068618845328b8c81eb450c41c880f10821fa444980f515ee2edc30d8027213503d602b8655015a18241468a6504c231d47be8b10811b02b404640f3a57e27b402b922721b62fda073c4ad257d031e2b6800d0e7a34cc8f4839c801b191402b800d016f01dc1fb404f948e290c0278a1080af191406384ad001a031c07a80c7001a039c15680a5153a02dc02b86fb12b208ec65e4057818e01dc02c800d01ce0ab40528a9d016e18c466d91e50036042c02b87b301e6209c7374057801a336c2ed805900ae051c1c7851523da32341e240f38f66209c73a8e07221239b205bc0f3055a126402b80b681e700343108b132855039e85880c7855a00a4006848b0c4210cc03b80c701ce545410940e780b2042a063c2ad091600343108433018e016403b916107b62c4c02b91ed005206046cf92191b1a042c12a84e125f102be05680af1781003600680590162003402c93c1011102c61f8810b01230a8c9e0400d80b20034044c0770215003600687ab091a165495388f700aa188402b82ad00520164154864706021de47ea91bd0ede15042b7856d08aa022404880f3223205f43824091811230cc606932f137902262ca92a700be1884156802903e61abc04483d703fa030c04880a9020902460919447016102262ca87ab091a18849a5808902ca024409780b1a65e2b34773409181524afc773400d8c8e01641f8810b055246f40ab800d09620ab401483df115215b402c862107e61dac22a85d91faa015c90c8f850162024404480a904da303417382b9191a064438240b1855a016431083f307be00a422a8f8507ae030c15680a500ae00a402c813d1c86039c058413d855a015c014805912ee039ea688c8c801b0ab401483df02ae22a42b6855900b218841f9876b08aa17641f8810b055246f47ea805724320f747c2841707a217ac11f83d70156080c061831516ee0ac409e89cd288e0ae4017890118661c1404783651f92039c00681ad029e327463d913f17a106b601583231b9e327c5ba8c6110f644044158340801b065402c8e891dd241fc1e3800d1d7e3bb442385d31f4d04f602c82ad00ae18841f883dd02160fcc15491bd02ae0f7c014876b08aa22a490c91cd047e0f5c0fa820316ee0c540ca8559056604f418589b3035a1c7a185c05907e2042c8de83151fca20142338059061625dc8408e88861725dc77442b3a2320e1a11fc62100ae055c3b582ad00520f7c454856d00b20fcc22a83f102160aa48de8fd5012210a453c85d90ed60aa402b921900b23034136823f1fca0d6c7fb85ed13320f4c1148753048109b602c89bc82af01641f8810b055246f41f986211faa015c7c2838d04da0c2c0ab856d061a0ab401483d703fa030c1b1830f24ca0aca187c2e705d2511c1c5430d80ae0fcc02c809106b60ccc159c23f137a30320abc05907e2042c15491bd0c420e34187830b07e63e1413682ef1faa015c90c83df07ba0ab401486050bb60d2c1eb81fd03ea0d8c25884a901ce0e446e083b7032a04f410c8c8102ae0ec4186866f08ba00bc1e483e302620fac74782b31d210fae074908b0a5e41fa1f1c45d07e204c478584bb1d190f2602c85eb1de2073c8288725193d0ede1b19379076b0da457343b1805204f46408ab7070d0e4602b84a900b20fc408584e508ca119c55b823f08fd0cce02c893e8603165402c863f0c8e0aa41c8423b86d20e2c6b141b984321ffa0a1c9a120c504c602c8ed302623b840a18021003a010475e8e1300c206e476b86770166118c23582a71d0e0ba48b98b3b060106e60988ee10286384c12c8ea700c23b940668722828704c477086450c0604c47708061028606e40988ff31dc1050e0a181b982621914770414382863b6c77281311dc2159c03b920114463b5c7098ebd082e159442f88c68287141c0528e410952050a098c13100b23b4c11d801d0c060ccc72081b902220ec477286bf095e12a489d43b18e761cf476f81a71da906e602c8ed30372196c283885b29110cce098801d0c061c1c03b8ed700b23b4c11c80a51dca06e435f867b1d0d08ee03b8ed70abe04c42cc80591da6180c8f38e13006a47c493088031d4e3b649e087ab1606017c7e7862d047627b20a1c507153904c631880591da601dc76b81431c263b940989260828715b415680290c6201641de863f0c8e1b54709810b006a498419e88470aea15ec7d788a920a6050c76c87791d7a3b6ca219084862712ac2454293807211ea05ecc850606) (q (ReplayFast.packedGroup 6 0x3340f18e151dd2231c8fa8849009a3e8c77580a903223bcc0a58ef511de1c1ca3841e383de037c07082a729ae3d44141919703c602820f7c0df01c20a9c057836529ae0a0c8cb848b03c70a9c12e9523260a4b6a08ec11d054e02bc15680cd2826097411e81e318fa3ba470a8ef306ca49848fa8849008e3e8c77a8637241e326c6828bcf0aee1ef20f1c11d055a076e0a58b96823b09640308915023906be0ca802709e9069e15688c883430c0c64241838d2a10aa0bcc2e50d420e2a0afc0df013a05e402d8de28243008401584132621047670a80511c8502be25580af0952015a057c1fd212212a40d08ef481430014662407d8fca12f2027c39f055a4a4a00ac55b1e0500165fb807d009e2e0402a800d055200540c18057015e001203ec015190a2e041ba818300ae0284773801500fa2e02050c0151702013c02a82a903a6023c0c18c8500ae1e1c1ba83a3107620241568631050e09fc03e825d1de2385477987151dee0b645818eeb034e07dc774839b1dd901f61978005990a18c403e8004809f005438382a90142013c09085e709ca047447141218306015c05094a8809f01540908257001a02841568c85009e25b40c18057002a1e1c5c08375074621043f4889322ba1c1c31885cd1ebe219428789c120de0b740af89e31efe2d220afcc69244212fc4718171035e085c59741218306015c5c0800d055a048405292fe824301545c0825d0306321402b80a1009e12f4156822f002a1e1c1ba83a3107a208c15487070bce3b9c11e838b069a0d1c97a815f05420dec1068ccf150210ba027c0a1002a32145c08375001a015491382a90e0e060c02b82ad065e097411e81210b9a31f49da91bd06f60b2402780931c85048602a8b81065e097411e80a10306321402b80150f0e0dd41d1883d10460034913915d05521c1c15692ff29ae46d40f8918507164ed46558363237a4d0421982b1199e0be421740a180aa00343cf93dd0306321402b80151702457438382ad014a2a7408894511982126427b86cd01423ee41ca8c691c8502be1978123044a048412e92ff213e364200ac1db002a003402a8a650c622674611401583b6078c00682a900aa4f740c18c8500ae0e4c1568aef149a2e346728b35178a3344a1b821f015e186441e88411072445c411880f002a08f44958c7522ba097412f8325065e310c567813705f608140f741e38a0e33220edc20f1991069e70a91091dd5060e3cd80550956051203eccc500aa01f43cd8145095601f2083c233050101f602b821b0bc220f4467887d0fbe210c1ba8991132a331c03e8cbf09320c0a07ec5e712e502f689e838103b61d2a04fc21b15da20f4421809e810f29fc0598087030602f412e8041003a0ab42b380611a92404c07e856727f6041c5a690410bfd03f62b380990b5a21145ae854f169902f60c18087017a0bb4030825c817b021c05e80fd08d608544af80cd034e08b475c41a792be09f471e85c71c8d03f60c18087019a03f412e806105da11ac10a8e191c06443414980731c222ae470e40fd810e02f453f80b301fa2bc406681e31d72475c72981a71e5a11c410a822da43a3c420f1c08703060ab45cb863703c6394471e806105da171c7cf41e3810e060c05e8a7f016603f457880cd034e00c4116804b0b8e019c46082a70f821efc45787c7116a3f6412e81e300c20bb423882ab1e5d08b61568b970c6e033475b80611d76158438b826d147a3ac455c8ea483c73c242f38ec2817b060c0438a7f004202f412e8ee703c62a0c224805683c7170498840bd8306021c12e82a700c20bb40f185b70b823f8c05e41e39ebe29fc146876921e208b40f1428d98fa29fc010811b1219060e53f80b301fa0ab418d8059064a0b9c7af8301054e029c19882e105aa060c116828d128e10b41fe8ba0851b19bc4a3842d26b624240b3869505190c0602c82e71ebe02cc15380a721e2179c16a835f0eda237a173c22b14fe02cc07e8af1055a2e5c02c80a705c209c48eb863709e509c602c8f01024b18dc7814087810e02a4192812483c72d5c63e88ec824b096405980870b2a02a453f80fd0132049400e92cf095224fca7b81e3057202440b683b4824b0a9c0928a7f010e02a405980fd16060ae44138270824b021c05dc4af1bb502a615391bc810f096405b80bb0152095c53f80b301fa0ab404c8259024a0b9c6a083d5051e199404342e796c63662092ca7f016603f4092837b061504961568d4106020f5205dc0a904ae0b9c53f80b301fa0ab404c875114ae02ec12c8d4107aa0494180c27106e60a3a138c0571dcd049615683d50652438c4c5828f056230ac1a1827081770964a1a83f68153095c17380b314fe026411694ef04b204945708301015250d405d430183060ae43b440a994fe02cc07e82ad060e015c3ce90e3291602a47af8f011e0618dc5cb4125845a095c12c80b3106253bca038a7f01fa0ab412a82a106020c1c09289ed0b263d7a092c4ab02490c06a7780772a450b9e12b82e714fe02cc07e83010082159c2b6830b1cba3664189430b80ae0c1e3e98ee686031a5c03b82590ae50b9e00e82e70ad64b3a173c5b907ed014675480511dd10b2e31b85a30ab61f8a159c3ad09150a8e01082ad04ea199213cc27915050a366288c1f188a24645da4275895e0f3a137c42b2905) (ReplayFast.packedGroup 6 0x1443ab878b0032029c337805f0c6e1c7467d405f80320ab460a832518ad014600c80a7008e0c6c34a9350804f010400c80a70cde08ac18d802709da13a496283df07ba0f440248cfb19e6269c34886810aae101ca6540498f16120a020c0190456010402382b307a2008415693ef0916029c337831b0db6126c484878b0906069a020c0190456006402c804100921194088846d008e0c6c156947120de021c12194b524590126059801900b20084053822b054e095c0ef804900a2411c043836d066e4bbc00e92c500be03fc7af405f80320ab41388b9680a3012401080470a96006405381df0cde095c15380b314fe0c6c1568365054a03f419b83190d361dcc46f935b1afe2422024c0190d12029a023c4a9003b0ab400e8cc4808b0eac00c4041814e006200ec01d00320c6c0108c850f2201040228637005612ac0f68cc7107a233c24c93a3197d011600e8c850956331c010802b0436006418d8b8106ea029c33784ef0eae35fa020ccc92122007666180190636009ca544019803212bc0208365015e068200cc04106ca00640578021039e08fc0108019262202bc5ab8977054e01140158041003a011c02882d705720122028c0af00322d5c0239155016629fc00e802112ee0a9c0228041062a1dac3b988df0bce04849bc82e31189011e0108019015e073c5ab8041008a25dca9580470a8605dc08880bf054e0a0c0479525003a0d9415692cf00a20b8c16c869508ba0dc41ce817922c605c406a8d0280a3487c2a1802100a2108c6dd845f0dc9014605f82a70506038412e854305d207ec15c82bd0f921c2457081932995011e00e802100324c440578b5712ee0a9c022802b008209640238a7f0622046c16b8049a1e2104a023c021003202bc0228b572a5625dc02083f3017e0a9c14193771b32250404087730eda04546dd931b02be4c22022c02100820d9400c80af121a1754208823f0b822eaa020c01900420104022804704ee2432023c0450032008419a4045808a01041138099003202bc010897706421aac05f9155229e24d4a2b4045803200840208099015e01140ea809d013614444e689d116ae1dcc51b8d9919c20f8402f88a6808b089c095811919de026c0da40418082012402280512676453c023801d0b56045404c8019015e00845ab802b11ce385c0ae80871d164f8ca6840518082060c024c049008f01140208019015e011c02883fb0d564c5c04c85b70b5a147409984c5058e0eca023c0450082006408a82c500ad01160208019008a011c02b80c70d1609ba023c0190042011c2578a92808f00740208045003200846f9890c808b00640578021055a01142e083cf152604541f98d98808b026402b80c70d160efc3ca85b70b5a10ac3f640418032010402280710152011c2e080951e06008413c40c78042462a023c047015301c41f3801880e301140208e170032008403880e70152031c02b952b0056057474592cf0132021ca68808127c6117c23694cb0eda197a063ce1700320084015815d1d16031c2dc8056818f02fc04c82ad1aa6031ca6580e5057a0964a6c40c7aa5602640638751247a29fa063c099074a102ca6840a9808202bc02385c10341011e35c8041008a039c20b8f01024a011a04ac2ad0bfa0f0446f407197ee012600c8021095e25da023c0cd1576168a022c045008e0122028c2ad17fd01260578320808f006402380af16ae02bc2e0848a808f0064023825d04a6021c057848b02a60eb2023c0af16ad011600c80af0545010600c80af00420ab4a5a8369008201141bb827525e24faa022c369296a00640108045008e051c3b988df173a0a9c15c85e706b9011e1b494b50eda1c0438188df1fee021a022c369296a0264022876b0ec249148f04045a96a0da400c8041008a237c0108607015e2ae43d9835d06c20ae405991b716c2142c4bc874c808b02643b684270c4a18b4346926d0582532a020c369296a026401080411b320dec3b9876d28ce051c3468a56808301041b494b5015e0084156837707ee01842e09433079d01061b480af055a10b49bb8d9906f6497c3b6829c803301dc77480470092006408e80450082007406694f51c2a3afc77b816f0dce15947768847243a3ebc0c48ea8808f011c7734049808e3b9c023811d003a17ac05782ad198a01242cc8ff326ee0a3c31d82a7023d012608e80af008a05bc9bb82b28033047400e80190a8609741538050808f04741b28099008e0974153804900a301440668ee91c2a3bcc6188eea80a315b400e93c116061654330823a809304741b28047054e09740a4801d019a320c7748e151dee3bc4a7a86e723ea1c64426804d11123bac0d78b0301522fdc15c8826808f0ab400e80af198a05242f580210b3208842b38ff328620a9c46f828f1586047c8dd4045823a01141b28087003a2fda022c11d003a02bc1a88ee7023a010470a8ee9004202bc2a580cd1b06390c75f8071008a0e3c81d873d1de23bdc04a81a3033615948fa806b008e012448d40459c8604740208ee90262385415380b314fe0ab4066837f26d647a40638ef70aca47d4028804504aa44649bc413181a2047402080cd070a0e2c383873d058e3bdc7218ebf00e202543d78d3b0ca20b5c098411d823a38547748ef50b8e0964754411d855a076c08e80df04ba504c2a180af055a)))) (q (q (ReplayFast.packedGroup 6 0x440af81bb0216548c18482ef0cfa4b3c0b6807a80d305f4034407b805601ec0e781a90646130a03dce891dd20fac7694079801a457431885ef00f2021417e8eef005629f40ae8f0129ae084412b82ce80f305f4542806997222dd40c78b9880cf004c1f88fab005a26aa01cc0770c42003453293dd0072021c8ae8013003e0fdc04c8979008644542048407027e03fc21480a88073387c00689330c4229949ee802b0d5a192c3bf80130c623a4c0ae80770936008e00c8d07136232644d68cf5013e342200cc0ed0a4a327464a84f11121004e0068933027a019c0118621003e047c4bb801300f200643cb863100aa11b423380690fca52d472f8f531e9a114c78080390de5008e09e879f002601e400c87970ec2003431880c307ae408c045840911ce25e44a88e731e923dbc13d85cb259211ac7b4401380f2019c00c813d0f3e1d8400689330c42065403d80130046030c09583d707ba408c045812f12ee11b4235807d03320bd203dc621003e054a03cc621003e4f8c0a980de80cf01dc09e8797024e048c310801f00f248a40334079824601ec1964067827a1e7c3cb8019024e048c3b08621003e105c088807f00ce01e4a5a88e705b606441af4079801a18c47398f691ede00e4a908efc80cf188400f813d0f3e1e5c091811100fe006420b807900cd01fe4df807b814e10241824079824604a4a5a4067801a18c47398f691ee23dbc3248f7b00720f1c77e816b1e0221240498f4f0c663e8c35f82348033015400682a900ce006409e87970ec21d8c310801f08da11ac2b99523105e549423380c312c60f5c02f845f068a197c8814067827a188400f80130f2e047c096838e803304f400689330c42007c16e8067066e0b743cb838f0386074419383870c42054c00c81b90116287c33e406785ba04f43cb83888067208c17d87df026e086c3c688d50d3e0e5c0b08163250e1b141f280e9009600cc2be855d0ca2019c3dd88190c161fd415a86ef0ebd009e10f802680eb383403a4011805e095c04c805903a6004400380bf0a0e0452008c011005e025412b825b023a02640e9807905be1b6c1c38d15093611748ba83ad0f020fba03cc011095200bc01b802d01320c9c0e984750022126c02c825b0ae600bc04a80c7023a06ec1d6937b0cce115c08a83df02d900460178131005e025400880c903250046017809504ae02640e381d30a561d94062809b0a0e0d94047831b127205bc12f8011135233144ec8177050a203441f887519090046247801117ed00be12d811d0132074c0e3805921ae00bc3cd93f1028a3e4430f83e9075900be03c8005005e1f9416f9150805f001412d8059023a0aa403f81a71f221dfc03d81db28260c9412b8203018e04940178417015602640e981c721ae0cac177915d009e18c41b2808f075a057c1ee81b300fa19bc05e8ead1d723ad475883c704a2212a05ec31b18121ab40c6814b035203743fc810d098501fe0278325070e0cac02c825b22ba02640e981c721ae0aa449c8a1f02a2499403f81ad03b601f2003c0070179072e00381ca8033006410c41b9803206e20f1c0070a25077e003853a83b7001c6be40cb800e032a0ebc00705990756003823881b3001c06c41b7800e135a0dac007046d06be0038abc834f001c9e841a3803208220d0c007131d066e0039506832f00642eb4193800e0eea0c8c0191a4d06260038afa8107001c041416d803205b20c3c00712f9060e003824c82f3001c3da4177800e252a0b8c00713d105be003840082bf001c0cb4153803232020a5c00726ad052600c9528828f001c8dc413f80323292099c007113d030600380c08263001c68d412b8032543a092c0191f3104860039488823f0064a68411d800e24f208dc00714c1045e00381f8822b001c5114113800e51b207fc019279903f600c811281cb001c32140e3800e28aa070c0072501037e00390c281ab001c3fb40cd800e1dd2063c007244502fe00393648173006434140b3800e285a057c007252902a600c858e814f006408b40a5800e44ea051c0071f75027600c89d08137001c0514099800e029204ac007055d021e003822e80e3001c47d405f8032155a02dc007142501460038a268093001c5234047800e28ea022c007149d01060038a588053001c50e4027800e27da010c007146500760038a02803300a4003c047000e00640138041064e007424d831b0042069c67a8c9501da029c11584e5258a0f844894021803a12bc010802b0032011464c8d0707721d62022c01d00421ab4257802b00320c6c0228c9d014e08ac33792c507a20122022c021003a00ac09c80070032009c0208327095e0c6c15683930d8603b441c84e527e6244c0b881870f6e075c0db820b031e107c67640078082007406f849b095e0084015800705e626044d789a7041626e2003c02700320c9c04e802100b62f4c0034041804e089c8aa80e311f2011405c4027804e011c09f8019014e19bc02080511a0e32643ac8cf500be0072020c047055a25d41568047085a006401380a700b20a9434a901b1e05009e010802b004e0064053831b0222014464e92e70082343a028c0190db6029a020c6951819009e088878b043a010400c80a70cde0c6c01392e3063a224444788cf11721b1c3628051294e017e00c822b014e0f7496240518d72) (ReplayFast.packedGroup 6 0x14e0018186809f000c0c14047800605e2022c003028d00fe00192b2805f000c08a40298006275200ec003017d006e00180a48033000c04a40158006011a009c003196d003e34a82ea801b08a488f400b80060bc40904005813204740088939091e1792001c055000a02dc00180450009000e002803f001a18c412b80030026005400c800b05a20b7416f8f7f13c6006c118857d255e1fe4887804b1c5635ac45288ad026e036c06980d71ca6390472a88191c6a084c074865124e6391c1f88e49075e067c00785f70c2a05ec046401b801a00fc4f186311c7a0b4c02d400b80320054005804f00a5006600a80130006095c01f800d1d563c0c0f38e44802b004c0018257007e0034318802f002a3aac88788ab109e3c0c124801e80270014257801b000a004c03b87e48027015400c8005002600a400e8365063601fc15480bd08da11748ba807305aa52d417f91df0dda0772039c36506be061457c8af2803b04ec979843901c6007202dcebb1d723aac7538eaf05ba0fc4741803b1d59013e0278055003248dc12b8005002600fc006833705de006c03b941300e623b2029c00b00aa095c02780050026006403e833703c24bbc0a680770fca09941fb404f89620012014c0050026044a001c0770005006e2548004800700142548002801712bc00240038006003471140039c32001402a83f700260aa401f80030336002c10980911c1d002e0de8e0d01ca03d2001c00d00aa504c002801300320aa401f86311c22172c00d800b1c2e4dbc0ef81af0bea14641b588b1000603ea00dc0d10a1e18ca005c3f70016020c1c7838b00ea084c707825724764b6a005c3f7037607340e380750016033419e8f810389006602a80190f2e06c40538144803301543cb815700b612bc05480550362187c304879702ae01f429b800d0552014c0aa84b70236044c08b878d073e006412f9333033a022c00d8027268a11bc63383651f2a20e440790ad052202b40144019809e00fc02a800d1ebe1cfc3a786bf25fe095c2338f7f0031014e1cf80a900aa06c4027803f001a014c0b9808b03ca3d7c97f873f04ae0cdc4f182ef00e5014e029811106e60082029c0550362014c05880a900aa06c4304879702ae013c00682a9011208f405984a912ee046c88b8112816702cc97f83572466050a058c00d007e1cfc4f180a900aa06c40278257066e0bbc039923329f20d5a039c00d0c6201ca054c0550f2e055c0d8804f007e003431880b902ea02a44f181e50162095c16882dd00b61d3c4e0850f0206443c957817f114a38fc720881913cd02c602a879702ae016c02a81b1017202a40f2850102ca01f420e879702ae14dc0278707007e003497f874f0d7e00e408b84f9081a392c05a8e5280f7278c97f874f0a1e34d435f904480e727043fc850e808b004c058403f800a0154022803f023a004c00688ed040e0eb201fc055018a0114008800d00e600fc07093291e6101ce02a8f0f008a003402a9413018a0c9c008807505523cc4780863126521bb42e28021078e0dd44004045800a0114009805b895223b2022c0551ca2015406280cf04ae00140098fb9008a06547108f1f1d6e01cc02580d700623802022c055008a007402d80d71c41016e02a8e50808b015408881ab0042031403e800d05520014009831b10ca0de41b3825f0bce053c1d0884110721fa440780450126382c73d80d300b632e43cf807b0dd6182400d8291178e10641038e7880b710e4a638ce9214e1394076404580b642b402240cf80aa003443240c5800a004c044807700aa00341fb92db17ba081c0f984a703963bca010cc85095232640108c85217e004c09940c3800a04c2060c18703c502d62e482ca807700ec05a40bd88c60562055c323031d00ee01d815a815300340674053801a014a053c00d0209027e006931e80f70034325400780f6001a045c00d01dd021e00691e680ff00348ae407d801a489a03dc507008101e60df82ec80df15840374069853e0e32013c0d50446009c0da40678f32039a021c00d12a90106006804100860fcc7f980eb0229010e02084af0082003403b80e70086019c3b5876312aa016412e806904960b0a034c00d0129019e006805914ee23ac47280c080870764006805903420972020c00d026100e60888b9901260102011c00d03a9007e03b8ef8802712c40094019801a18c42878865074e2702009c055002601dc00c800d27ba24cc0ac801f015e53dc4bb401f89ca02bca7b9350802701dc00c84e5001a0aa49ee915d244e18840098933003e119422c81590ae6010ca9182410cbe0aec4b181488033003415480131266188401c806707ee0f441ee8019037200ac2f38069001a18c4209850f2246219412b821113810066006893327ba00e403383f707ba004c15486ad0c42192c3bf915d244e299431880190ffe42bc1018dd90022548c18a880508ea0b644bb802b0ea6008a00cc00d12664f7401c806707ee0f741ef83d105521884325877f22ba299400985e700f200643a6942d0022057c0dd810b2a463bc4184897706c64b3c1748ecb02da19bc03d9051220101ee356807b177a0984632407b9f2a20f441d887d117223748ab8924803305f4356802b00322e5203cc039001a019c49993dd07ee0f7415485e70c420f7c1e8801300ea06543258a6500f2)) (q (ReplayFast.packedGroup 6 0xc71e895f06ce356495788351ca5003e1f980a8801b0d9400c82890082000c047827d12be3ae4018804b01ae4f9493b87bb0f8a0d9c7ce885107ea0fcc13180b08013002400c8017000900260068077011e0344007801d008200247108e191c46000c1098e0e8013023c00c80d1001e0074144800300123c3c93b8eac80130064144808f01a2003c00e80412826000c463852d23ea2124004886922163ae40018eb70c6e1bcc22292e70029007600c800505120104001825b07e60fd40308e151dd224540538c770aa1003e00c800500060c6c12e85c100420c8c01c400d81260442003c637255d001602d800329be3edc8b08c85000a1ae402b8041001a1664030825b034a001c1b28069004631f2003c00501421e2400183a3003a20f401488cf0086001c94f80270d360c5c007400d801a147c061400d801a03da00ec789074620f4467875b253d003e0508a2500d9003600580050d72015c0508789001a0d94144825f065e0c940078c8b00921ab45648c3d0746241c5128167026e183441e88390aba025c03291b1104620a43fe87fb05f61f64457881d01d22ee493990d9021d003e00682dd05be0c9419780050d72015c050878906ca097c02180291992003c1c5801d050a202c403880d119e20fca1b8ab1184a317c34f92d10c6a23d200ec08f09f608a424c81690a0a44a4139854f00ee4492007c04300520d941be8c850932001405087890d720e8c41e883b10862024083800f00e200ac028803302e1003e00280a10f1210d421d8a6f00b22caa006c0c3095a0104006837912be030c144800b001e010ca4394b8801f003c941801e801f000c755400d804a0034192800a801b0074134802d004a0a6400286b90082000c19b800d097a4b340cb800f261a017c358848a801f0c9c1a98359001e00da006c0050d720a5c0128337003a09a41938299001a0bac09a8099057e010c114886120521a4c293811d205a0d52006c465001a026200ec003003a016a012c00304b9008e14b80230145004e00985f11975008e0e0874700ba19d2002c2f70185000e023804301ce008c02a803d000a0964432866f04ae000c00c802508263dfc7a5807a804b00147af80470086000c12c825700a60094027811f001500f602a800504ae00f40318047008600a4729403d800a00f403180230099018e043804680ab12a4023404d88da1d3a01ec055007a008c3308047008612ac24c84ad009a15b48f68067013e072461a86b6809b00140264055808e010c00280e700461d3a01ec02300aa00f403080470086039ca0980050206143c209806b22450156234803c809b104c0154047800600bc7db801880470a5400c400580320a6c011802d008e01840018099127200147c094a2800b00147da805a8047095c016804700c2000c00c804f0046013404c80fd095a3edca51848a809b006414a800329ae3bbc0268fb7021205740418084809b006414a94d7008e018402a802d00063edc04484a32946016a023c257008e020c034404784b2095c001801900e60154029824f052a011c0e681d3127200f407c80790ec200b4020803d0bd215cc3354047810602bc12b803d008e010c1c7838b0582000c90f90a7005a4492023c02d04b200640018fb7008d00f6174800a802f12c40154003802e01045e58003013202cc01e82570032092c02682e3082600ac03184b918dd018e25880c2809b0e3c02186890119000e0398257002e0184029804d007a095c00b80611796018c04080c712720154001807d0ed61d84394896103461c0c34b838680fb0184001807d0e661174048826b095a1094219407d8daa0e3436781e880c7013412b801700822f2c1b7802b08da104a026c465002d00f612b801700822f2c7778f5f29ae020404d8099007a02140ae802b08ca060200bc257002e0964040809b007a02640638bcb00d202bc0e3807300aa014c03c876100164df4174810114be4954249401780822f2c7af874f0166005c12c88650a1e002c16b80631a6a0ebc026857b0402229445587c300fa05049ea407d9ca638fca4a8e4080c7005c5e580411ebe002c12c801901660c6c4b780550e9e219435f80bb0036010c0318123023210940c5406380c6010401c8e52802f09640208bcb10ca02cc18d8f7f082601f400b807a8167095c97f40418082021e02180e680fb3dfc5e588c30e9e0d24891407980f2002a036cc3d087a0142034c2ed0015016610f83a9107a233c43e87df027242d49d180ab22d616d402680650b360f642b88fca80870bc405a879900fa1a5402c80190086021c0598fb7019245843c0862d23ba34e40f5804f19622d3439688e500d201b435340b58952016a03ec503093202d42548695251e0064390807d00b502d625480b323ba1e6429581f50d2a4a3c3ff805a81671e6431c879909f202d439e80b2816b1bec3cc84f90a5607d4497837f207a12a424c805b016a10cc3908018816b18b400c40b38dee484a058cf191e0e0f0c72440ada95e3c42003cdcd000e40f2054c01922c212a401740a79e723d5c0ff8f5a80d7420c428806b0126542a052d2c12421025671086371c45000e00180c08123000ca0e408d8006032a01bc003006d022e00181d680c7000c03140898006036203fc003036d01f600189a880e7000c0d0405b8006064a02ac0030311) (q (ReplayFast.packedGroup 4 0xa24001800b00123c040798eaa8013002c0208c290006097400c82890012012c0798011052e0a64009838f070e0d3c0c2887105de433c9ec401385be0b741688f331d2a00ec770401180320a24005800304ba0024079804100222192004c0110082000c71e89c100120f0c0ca884710a220643ed801305ba0b44741888b1d4d004e00c8299052e09ec0018d7506360e1c1a792370672061413388711d4e0bbc0098e8300de03a475d82b70cb211747594013831604b404e400d8006004412e400b800609747078e21001606f4109400b8006383c1de832700ea084a000c01905120104001800f001a00b40058e191c1e388404a80008017003c020800d005a002c788800b001e0104006802d2826006414480131e62005e07891b0802701040018eb88017003c006802d0006097418d800b1d6e35d47568637006a40ac379833d10921c5c389870d0af215dc7d1889b24de539a005c00f0082003401680190512012c00a8551006a003c00680a907a2010401694130006097400c8289042640ac6d48847109603d47ce88b51d2a091412385330a6a16042bf80130be6005c9ce803f063625ac005828b107a0cc48af887d1541005e254807e80270c6c1ba87170e261c3400584050662004a00ad4131e1e02b4957400d80320a241b2800d0082) (ReplayFast.packedGroup 3 0x309520004001cb81000a0062000c04500ee12bc000800304b60fdc1e8804309620064017939d0056008400d80ab0115000e00080430032000c12e83f322c200ba000c00f00320a240208003000e00047298f311d72388c01880d724ed00060038003000200641448041005a504c0068f011c2e3dac00b8f3c800f000c00c8289008200240058007005a386400a8eac8017504c23489fa800f002400580190512010400380151c31001e004800b00320a241f880071c42394478b804b0f4a098a003c007014a386a005c0031d5a383c75b8e3d07e2156c0188eaf01ae482a004c0010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33609 : (runProg 6 (evenMask 217) (s33609,get4 s33609 0) p33609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33609 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R (R Z4789 u36 36) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),(R (R Z5550 u26 26) u36 36),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6700,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3724,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z4941 u86 86) u96 96),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2212 u44 44),Z5700,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z2997 106),Z7033,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4018,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R (R Z5106 u26 26) u38 38) u102 102),Z1370,Z1370⟩,⟨Z2384,(R (R Z5809 u38 38) u102 102),Z2384,Z2384⟩,⟨(R u127 Z3165 127),(R (R Z7245 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2609 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R Z4822 u26 26),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1989,Z5593,Z1989,Z1989⟩,⟨(R u127 Z2840 127),(R (R (R Z6761 u18 18) u68 68) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3773,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1167,(R Z4980 u96 96),Z1167,Z1167⟩,⟨(R u108 Z2273 108),(R Z5728 u96 96),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3036 63),Z7126,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,⟨Z1404,(R Z5144 u96 96),Z1404,Z1404⟩,⟨(R u40 Z2468 40),Z5869,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3200,(R (R Z7270 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z688,(R Z4588 u36 36),Z688,Z688⟩,⟨(R Z1627 u24 24),(R Z5396 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6212 u18 18) u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R (R (R Z4859 u36 36) u38 38) u102 102),Z936,Z936⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5615 u36 36),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u88 Z2892 88),(R (R Z6904 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1268,(R (R (R Z5012 u36 36) u38 38) u102 102),Z1268,Z1268⟩,⟨Z2300,(R (R (R Z5756 u36 36) u38 38) u102 102),Z2300,Z2300⟩,⟨(R Z3092 u44 44),(R (R Z7191 u18 18) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4186,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1469,(R (R Z5163 u38 38) u102 102),Z1469,Z1469⟩,⟨(R u113 Z2527 113),(R Z5984 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3223,Z7423,Z3223,Z3223⟩⟩,⟨⟨Z708,(R (R Z4620 u38 38) u102 102),Z708,Z708⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5465 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2693 84),Z6272,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3355⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3663,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1025,Z4900,Z1025,Z1025⟩,⟨(R u106 Z2172 106),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2947 113),Z6973,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3880,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1330,Z5043,Z1330,Z1330⟩,⟨Z2345,(R Z5786 u36 36),Z2345,Z2345⟩,⟨Z3119,(R (R Z7224 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R Z588 u44 44),(R Z4418 u26 26),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1497,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1497,Z1497⟩,⟨(R u49 Z2546 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3248 127),Z7682,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4735 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1798,(R (R Z5521 u26 26) u96 96),Z1798,Z1798⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R Z4795 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,(R (R (R Z5555 u26 26) u38 38) u102 102),Z1912,Z1912⟩,⟨Z2806,(R Z6727 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3746,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,(R Z4950 u86 86),Z1129,Z1129⟩,⟨(R u108 Z2218 108),(R (R Z5712 u36 36) u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u106 Z3003 106),(R (R Z7041 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4052,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1381,Z5121,Z1381,Z1381⟩,⟨(R u106 Z2393 106),(R (R Z5813 u38 38) u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3182,(R (R Z7249 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z656 79),(R Z4534 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1549 u96 96),(R (R Z5379 u36 36) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2623 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),Z4836,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2016,(R Z5600 u96 96),Z2016,Z2016⟩,⟨(R u127 Z2849 127),(R Z6825 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3795,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4987,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5739 u96 96),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3050 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4154 u38 38) u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1424,(R Z5149 u36 36),Z1424,Z1424⟩,⟨(R u108 Z2493 108),Z5882,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3210,(R (R Z7282 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨Z692,(R (R Z4600 u38 38) u102 102),Z692,Z692⟩,⟨(R Z1631 u24 24),(R Z5414 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2680 84),(R (R Z6221 u18 18) u82 82),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z941 u20 20),(R Z4865 u36 36),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2096,(R (R Z5620 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u88 Z2903 88),(R (R Z6908 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3848,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1283,(R Z5017 u36 36),Z1283,Z1283⟩,⟨Z2304,(R (R (R Z5760 u36 36) u38 38) u102 102),Z2304,Z2304⟩,⟨(R Z3096 u44 44),(R (R Z7196 u18 18) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4276 u36 36) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,Z5189,Z1479,Z1479⟩,⟨(R u113 Z2531 113),(R Z6008 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3227,Z7440,Z3227,Z3227⟩⟩,⟨⟨Z712,Z4646,Z712,Z712⟩,⟨(R u106 Z1752 106),(R (R Z5475 u38 38) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2706 49),Z6458,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3690,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1064,Z4908,Z1064,Z1064⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5662 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u113 Z2956 113),Z6980,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1338 u82 82),Z5054,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2352,(R (R Z5791 u38 38) u102 102),Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4436 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1503,(R (R Z5353 u36 36) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2569 113),Z6132,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3252 127),Z7693,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4741 u36 36),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1813,(R (R (R Z5532 u26 26) u36 36) u96 96),Z1813,Z1813⟩,⟨Z2750,Z6578,Z2750,Z2750⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R Z4803 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R Z5562 u26 26),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),(R (R (R Z6749 u18 18) u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z255,Z3760,Z255,Z255⟩,⟨(R Z1153 u24 24),(R (R Z4957 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2225 108),(R (R Z5716 u36 36) u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z3008 106),(R (R Z7047 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4088 u38 38) u102 102),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1388,(R Z5128 u36 36),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5824,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3189,(R (R Z7255 u18 18) u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4553 u36 36) u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2634 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4849 u36 36) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),(R Z5605 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,(R Z6837 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),Z3810,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,(R (R Z5002 u36 36) u96 96),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5747 u96 96),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3061 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4170,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u84 Z1435 84),(R Z5154 u36 36),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2512 49),(R Z5954 u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3214,(R (R Z7290 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨Z696,(R (R Z4607 u38 38) u102 102),Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5421 u26 26) u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2685,(R (R Z6225 u18 18) u82 82),Z2685,Z2685⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z951 84),(R (R Z4870 u38 38) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u106 Z2110 106),(R (R Z5624 u38 38) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2921 49),(R (R Z6914 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u40 Z357 40),Z3861,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1315,(R (R Z5021 u38 38) u102 102),Z1315,Z1315⟩,⟨Z2326,(R Z5767 u36 36),Z2326,Z2326⟩,⟨(R u108 Z3105 108),(R (R Z7201 u18 18) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1483,(R (R (R Z5330 u26 26) u36 36) u86 86),Z1483,Z1483⟩,⟨(R u113 Z2535 113),(R (R Z6034 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3233 63),Z7640,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,Z4698,Z716,Z716⟩,⟨Z1765,(R (R Z5479 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2717 49),Z6472,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3701,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),(R (R Z4912 u38 38) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2180 106),(R Z5668 u36 36),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2966,Z6984,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z3938 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1343,Z1343⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5795 u38 38) u102 102),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z7234 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨Z1510,(R Z5362 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2575 113),Z6156,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3256 127),Z7729,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4757 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 Z1846 108),(R (R Z5539 u26 26) u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2768,Z6588,Z2768,Z2768⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R (R Z4816 u26 26) u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1978 40),(R Z5581 u26 26),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2826 63),(R (R (R Z6754 u18 18) u68 68) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3765,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1159 88),(R (R Z4969 u26 26) u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3013,(R (R Z7052 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨Z491,(R Z4126 u86 86),Z491,Z491⟩,⟨Z1393,Z5137,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5859,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,(R (R Z7263 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z678,(R Z4570 u36 36),Z678,Z678⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R (R Z6203 u18 18) u82 82),Z2647,Z2647⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4855 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2039 40),(R Z5609 u36 36),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2876 40),Z6897,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3820,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1262,(R Z5007 u96 96),Z1262,Z1262⟩,⟨(R u108 Z2287 108),(R Z5751 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3071,(R (R Z7186 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),Z4178,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R (R Z5159 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2520 49),(R (R (R Z5963 u18 18) u68 68) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3219,Z7341,Z3219,Z3219⟩⟩,⟨⟨Z704,(R (R Z4614 u38 38) u102 102),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5449,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2689 84),(R (R Z6230 u18 18) u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3345⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4874 u38 38) u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5648,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u49 Z2932 49),Z6934,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u40 Z368 40),Z3868,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1321,(R (R Z5026 u38 38) u102 102),Z1321,Z1321⟩,⟨Z2341,(R Z5782 u36 36),Z2341,Z2341⟩,⟨(R u108 Z3111 108),(R (R Z7218 u18 18) u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z573,(R Z4310 u86 86),Z573,Z573⟩,⟨Z1493,(R (R Z5337 u26 26) u86 86),Z1493,Z1493⟩,⟨Z2541,Z6072,Z2541,Z2541⟩,⟨(R u63 Z3238 63),Z7656,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z720,Z4718,Z720,Z720⟩,⟨(R Z1788 u36 36),(R (R (R Z5512 u26 26) u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),Z6500,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3716,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,Z4920,Z1085,Z1085⟩,⟨Z2203,(R (R Z5676 u38 38) u102 102),Z2203,Z2203⟩,⟨(R (R Z2990 u26 26) u42 42),Z7006,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4006 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,(R (R Z5093 u38 38) u102 102),Z1363,Z1363⟩,⟨Z2377,(R (R Z5805 u38 38) u102 102),Z2377,Z2377⟩,⟨(R u127 Z3154 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4498,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1520,(R (R Z5367 u86 86) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2596 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3260 127),Z7850,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4785 u26 26) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R (R Z5543 u26 26) u36 36),Z1871,Z1871⟩,⟨Z2781,Z6628,Z2781,Z2781⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5551 u26 26) u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R (R Z6714 u18 18) u68 68) u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1099 u18 18) u24 24),(R (R Z4942 u36 36) u86 86),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R Z2214 u44 44),Z5704,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2998,(R (R Z7037 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,⟨Z1371,(R Z5111 u26 26),Z1371,Z1371⟩,⟨(R u106 Z2386 106),(R (R Z5810 u38 38) u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3166 127),(R (R Z7246 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1545,(R (R Z5374 u36 36) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2610 49),(R (R Z6185 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R Z4823 u26 26),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1990,Z5596,Z1990,Z1990⟩,⟨(R u127 Z2841 127),(R (R (R Z6762 u18 18) u68 68) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3774,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1171,(R Z4981 u36 36),Z1171,Z1171⟩,⟨(R u108 Z2274 108),(R Z5729 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3037 63),Z7168,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4144,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1413,(R Z5146 u96 96),Z1413,Z1413⟩,⟨(R u40 Z2469 40),Z5870,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3201,(R (R Z7279 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z689,(R (R Z4590 u38 38) u102 102),Z689,Z689⟩,⟨(R Z1628 u24 24),(R Z5404 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6218 u18 18) u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3619,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z937,(R Z4860 u36 36),Z937,Z937⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5616 u36 36),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2896,(R (R Z6905 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z341 79),Z3843,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R Z5013 u36 36),Z1273,Z1273⟩,⟨Z2301,(R (R (R Z5757 u36 36) u38 38) u102 102),Z2301,Z2301⟩,⟨Z3093,(R (R Z7192 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z543 79),(R Z4262 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1470,(R (R Z5164 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R Z5994 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3224,Z7430,Z3224,Z3224⟩⟩,⟨⟨Z709,Z4630,Z709,Z709⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5469 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2694,Z6280,Z2694,Z2694⟩,Z3357⟩⟩,⟨⟨⟨Z146,Z3665,Z146,Z146⟩,⟨Z1046,Z4902,Z1046,Z1046⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5655 u96 96),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u113 Z2952 113),Z6974,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3881,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1333,Z5047,Z1333,Z1333⟩,⟨Z2347,(R Z5787 u36 36),Z2347,Z2347⟩,⟨Z3124,(R (R Z7225 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z590 u44 44),(R Z4426 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1499,(R Z5348 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6108,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3249 127),Z7683,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4737 u26 26),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,(R (R Z5522 u26 26) u36 36),Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6547,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3530,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),(R Z4796 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1913,(R (R (R Z5556 u26 26) u38 38) u102 102),Z1913,Z1913⟩,⟨(R u63 Z2808 63),(R Z6728 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,(R Z4951 u86 86),Z1148,Z1148⟩,⟨(R u108 Z2219 108),(R (R Z5713 u36 36) u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3004,(R (R Z7042 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4072,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1382,Z5123,Z1382,Z1382⟩,⟨(R Z2398 u102 102),(R (R Z5814 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3183,(R (R Z7251 u18 18) u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z657 79),(R Z4538 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5380 u36 36) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2624 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z789 79),(R Z4838 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2019,(R Z5602 u96 96),Z2019,Z2019⟩,⟨(R u127 Z2850 127),(R Z6829 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨(R u88 Z1218 88),Z4988,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5741 u96 96),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3051 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z502,Z4158,Z502,Z502⟩,⟨(R u84 Z1428 84),(R Z5151 u36 36),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2504 u104 104),(R (R Z5886 u18 18) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3211,(R (R Z7287 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z693,(R (R Z4604 u38 38) u102 102),Z693,Z693⟩,⟨Z1659,(R Z5415 u86 86),Z1659,Z1659⟩,⟨Z2681,(R (R Z6222 u18 18) u82 82),Z2681,Z2681⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z948 84),(R Z4866 u36 36),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2104 u42 42),(R (R Z5621 u38 38) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2906 u104 104),(R (R Z6909 u18 18) u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z349,Z3854,Z349,Z349⟩,⟨Z1285,(R Z5018 u36 36),Z1285,Z1285⟩,⟨Z2314,(R Z5764 u36 36),Z2314,Z2314⟩,⟨(R Z3097 u44 44),(R (R Z7198 u18 18) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4277 u38 38) u86 86) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,Z5190,Z1480,Z1480⟩,⟨(R u113 Z2532 113),(R Z6016 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3228,Z7442,Z3228,Z3228⟩⟩,⟨⟨Z713,Z4676,Z713,Z713⟩,⟨(R u106 Z1753 106),(R (R Z5476 u38 38) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2707 49),Z6462,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3392⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3691,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1069,Z4909,Z1069,Z1069⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R (R Z5663 u36 36) u38 38) u102 102),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u113 Z2958 113),Z6981,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1339 u82 82),(R (R Z5074 u26 26) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2358,(R (R Z5792 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3128 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4448,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1504,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2570 113),Z6136,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3253 127),Z7695,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4742 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1814,(R (R (R (R Z5533 u26 26) u38 38) u96 96) u102 102),Z1814,Z1814⟩,⟨Z2753,Z6579,Z2753,Z2753⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R (R Z4804 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),(R Z5563 u26 26),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2820 63),(R (R (R Z6751 u18 18) u68 68) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z261,Z3762,Z261,Z261⟩,⟨(R Z1154 u24 24),(R Z4966 u26 26),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2229,Z2229⟩,⟨Z3009,(R (R Z7049 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,⟨Z1389,(R (R Z5129 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5834,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3192,(R (R Z7256 u18 18) u82 82),Z3192,Z3192⟩⟩,⟨⟨Z669,(R (R (R Z4554 u36 36) u38 38) u102 102),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3598,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),(R Z5606 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,(R Z6870 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z317 15),Z3811,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1259 u26 26),(R (R (R Z5003 u38 38) u96 96) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5748 u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3062 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z506,Z4172,Z506,Z506⟩,⟨Z1436,(R Z5155 u36 36),Z1436,Z1436⟩,⟨(R u49 Z2514 49),(R Z5960 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3216,(R (R Z7291 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨Z697,(R (R Z4608 u38 38) u102 102),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5432 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2686 84),(R (R Z6226 u18 18) u82 82),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z952 84),(R (R Z4871 u38 38) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z2115 106),Z5630,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2926 49),(R (R Z6915 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u40 Z360 40),Z3863,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1317,(R (R Z5023 u38 38) u102 102),Z1317,Z1317⟩,⟨Z2329,(R Z5774 u36 36),Z2329,Z2329⟩,⟨(R u108 Z3107 108),(R (R Z7215 u18 18) u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z562,(R Z4282 u86 86),Z562,Z562⟩,⟨Z1490,(R (R (R (R Z5331 u26 26) u38 38) u86 86) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3234 63),Z7641,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,Z4704,Z717,Z717⟩,⟨Z1783,(R Z5509 u26 26),Z1783,Z1783⟩,⟨(R u49 Z2719 49),Z6482,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3703,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),Z4916,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2181 106),(R Z5669 u36 36),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2976,Z6988,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z3978,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z5084 u86 86),Z1355,Z1355⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5802 u38 38) u102 102),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4470 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1514,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1514,Z1514⟩,⟨(R Z2593 u82 82),Z6168,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3257 127),Z7730,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4758 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 Z1852 108),(R (R Z5540 u26 26) u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2774 u38 38),Z6596,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4817 u26 26) u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1980 40),(R Z5583 u26 26),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2829,(R (R (R Z6755 u18 18) u68 68) u82 82),Z2829,Z2829⟩⟩,⟨⟨Z275,Z3767,Z275,Z275⟩,⟨(R u88 Z1161 88),(R (R (R Z4970 u26 26) u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3018,Z7107,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z492 106),(R Z4128 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1394,(R (R Z5138 u36 36) u96 96),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5860,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,(R (R Z7264 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨Z680,(R Z4572 u36 36),Z680,Z680⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,(R (R Z6204 u18 18) u82 82),Z2652,Z2652⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4856 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2040 40),(R Z5611 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2881 u24 24),Z6899,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3823,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1264,(R Z5008 u96 96),Z1264,Z1264⟩,⟨(R u108 Z2288 108),(R Z5752 u96 96),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3073,(R (R Z7187 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z524 15),Z4180,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1452,(R (R Z5160 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R (R (R Z5964 u18 18) u68 68) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3220,Z7349,Z3220,Z3220⟩⟩,⟨⟨Z705,(R (R Z4615 u38 38) u102 102),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2690,(R (R Z6231 u18 18) u82 82),Z2690,Z2690⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4875 u38 38) u102 102),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5649,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2940 113),Z6942,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u40 Z371 40),Z3874,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1324,(R (R Z5027 u38 38) u102 102),Z1324,Z1324⟩,⟨Z2342,(R Z5783 u36 36),Z2342,Z2342⟩,⟨(R u108 Z3113 108),(R (R Z7219 u18 18) u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z576,(R (R Z4334 u38 38) u102 102),Z576,Z576⟩,⟨Z1494,(R (R Z5339 u26 26) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6080,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),Z7658,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z721,Z4726,Z721,Z721⟩,⟨(R Z1789 u36 36),(R Z5517 u26 26),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z6504,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3718,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,(R (R Z4938 u26 26) u86 86),Z1086,Z1086⟩,⟨Z2204,(R (R Z5678 u38 38) u102 102),Z2204,Z2204⟩,⟨(R (R Z2991 u26 26) u42 42),Z7013,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4011 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R Z5103 u26 26),Z1364,Z1364⟩,⟨Z2378,(R (R Z5806 u38 38) u102 102),Z2378,Z2378⟩,⟨(R u127 Z3162 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4510,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1523 u26 26),(R (R Z5369 u86 86) u96 96),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u49 Z2597 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3261 127),Z7852,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4786 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,(R (R Z5546 u26 26) u36 36),Z1885,Z1885⟩,⟨Z2790,Z6668,Z2790,Z2790⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R Z4791 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5553 u26 26) u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6719 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1100 u24 24),(R (R (R Z4943 u38 38) u86 86) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2215,(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),Z2215,Z2215⟩,⟨(R u106 Z3001 106),(R (R Z7038 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,⟨Z1375,(R Z5114 u26 26),Z1375,Z1375⟩,⟨(R u106 Z2387 106),(R (R Z5811 u38 38) u102 102),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3175,(R (R Z7247 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5377 u36 36) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),(R Z4827 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2003,(R (R Z5598 u36 36) u96 96),Z2003,Z2003⟩,⟨(R u127 Z2846 127),(R (R (R Z6763 u18 18) u68 68) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3793,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1181,(R (R Z4982 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u108 Z2276 108),(R Z5730 u96 96),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3045 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z499,(R Z4146 u96 96),Z499,Z499⟩,⟨(R u84 Z1422 84),(R Z5147 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2477 u44 44),Z5871,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3203,(R (R Z7280 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z690,(R (R Z4592 u38 38) u102 102),Z690,Z690⟩,⟨Z1629,(R Z5412 u86 86),Z1629,Z1629⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6219 u18 18) u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨(R Z938 u20 20),(R Z4863 u36 36),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z5617 u38 38) u102 102),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u88 Z2898 88),(R (R Z6906 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3845,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R Z5015 u36 36),Z1274,Z1274⟩,⟨Z2302,(R (R (R Z5758 u36 36) u38 38) u102 102),Z2302,Z2302⟩,⟨(R Z3094 u44 44),(R (R Z7193 u18 18) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4270 u86 86) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1471,Z5166,Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z5998 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3225,Z7432,Z3225,Z3225⟩⟩,⟨⟨Z710,Z4634,Z710,Z710⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5472 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2700,Z6302,Z2700,Z2700⟩,Z3359⟩⟩,⟨⟨⟨Z152,Z3686,Z152,Z152⟩,⟨Z1048,(R Z4905 u86 86),Z1048,Z1048⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5659 u96 96),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2953 113),Z6978,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨(R Z1335 u82 82),Z5052,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2348,(R Z5788 u36 36),Z2348,Z2348⟩,⟨(R u63 Z3125 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4428 u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1500,(R Z5350 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z6120,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3250 127),Z7684,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4738,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R (R (R Z5523 u26 26) u38 38) u102 102),Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6556,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R Z4797 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),(R (R (R Z5557 u26 26) u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2811 63),(R (R (R Z6731 u18 18) u68 68) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3758,Z244,Z244⟩,⟨(R Z1150 u24 24),(R Z4952 u26 26),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2223 108),(R (R Z5714 u36 36) u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3006,(R (R Z7043 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4080 u96 96),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1383,Z5125,Z1383,Z1383⟩,⟨Z2401,(R (R Z5815 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3186,(R (R Z7253 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z658 79),(R Z4548 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1551 u86 86),(R (R Z5381 u36 36) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2632 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),(R Z4839 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2024 u104 104),(R Z5603 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6835 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4993 u38 38) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5743 u96 96),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3056 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4160,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z1429 84),(R Z5152 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2509 49),Z5922,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3212,(R (R Z7288 u18 18) u82 82),Z3212,Z3212⟩⟩,⟨⟨Z694,(R (R Z4605 u38 38) u102 102),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2682 84),(R (R Z6223 u18 18) u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z949 84),(R Z4867 u36 36),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2107 u42 42),(R (R Z5622 u38 38) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2912,(R (R Z6911 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z353,Z3858,Z353,Z353⟩,⟨Z1286,(R Z5019 u36 36),Z1286,Z1286⟩,⟨Z2318,(R Z5765 u36 36),Z2318,Z2318⟩,⟨Z3099,(R (R Z7199 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,(R (R Z5328 u26 26) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2533 113),(R Z6018 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3229,Z7633,Z3229,Z3229⟩⟩,⟨⟨Z714,Z4694,Z714,Z714⟩,⟨(R u106 Z1758 106),(R (R Z5477 u38 38) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2712 49),Z6464,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3394⟩⟩,⟨⟨⟨Z194,Z3692,Z194,Z194⟩,⟨(R Z1070 u86 86),(R Z4910 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5664 u36 36),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2961,Z6982,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z421 1),Z3894,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1340 u82 82),(R Z5076 u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2364,(R (R Z5793 u38 38) u102 102),Z2364,Z2364⟩,⟨(R u63 Z3138 63),(R (R Z7230 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4450,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1508,(R Z5355 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2572 113),Z6140,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3254 127),Z7727,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4747,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1815,(R (R Z5537 u26 26) u96 96),Z1815,Z1815⟩,⟨Z2757,Z6580,Z2757,Z2757⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),(R Z4813 u26 26),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z5574 u26 26),Z1923,Z1923⟩,⟨(R u63 Z2821 63),(R (R (R Z6752 u18 18) u68 68) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3763,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1156 88),(R Z4967 u26 26),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2235,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2235,Z2235⟩,⟨(R u106 Z3010 106),(R (R Z7050 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z488,Z4116,Z488,Z488⟩,⟨Z1390,Z5134,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5836,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,(R (R Z7261 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z671,(R (R (R Z4555 u36 36) u38 38) u102 102),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3603,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4851 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R Z5607 u96 96),Z2029,Z2029⟩,⟨(R u40 Z2865 40),(R (R Z6884 u18 18) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3813,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1260 u26 26),(R Z5004 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2285 108),(R Z5749 u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3063 127),(R (R Z7184 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4174,Z512,Z512⟩,⟨(R u84 Z1440 84),(R Z5156 u36 36),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2515 49),(R (R (R Z5961 u18 18) u68 68) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3217,(R (R Z7292 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨Z702,(R (R Z4610 u38 38) u102 102),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5434 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2687,(R (R Z6227 u18 18) u82 82),Z2687,Z2687⟩,Z3328⟩⟩,⟨⟨⟨Z113,Z3644,Z113,Z113⟩,⟨Z969,(R (R Z4872 u38 38) u102 102),Z969,Z969⟩,⟨(R u106 Z2116 106),Z5639,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2927 49),(R (R Z6916 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z364,Z3864,Z364,Z364⟩,⟨Z1318,(R (R Z5024 u38 38) u102 102),Z1318,Z1318⟩,⟨Z2338,(R Z5779 u36 36),Z2338,Z2338⟩,⟨Z3108,(R (R Z7216 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z565,(R Z4294 u86 86),Z565,Z565⟩,⟨Z1491,(R (R Z5334 u26 26) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2538 113),(R (R Z6036 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3235 63),Z7642,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,Z4706,Z718,Z718⟩,⟨Z1785,(R (R Z5510 u26 26) u96 96),Z1785,Z1785⟩,⟨Z2724,Z6486,Z2724,Z2724⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3704,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1075,Z4917,Z1075,Z1075⟩,⟨(R u106 Z2187 106),(R Z5671 u36 36),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2986 u42 42),Z6989,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z3980,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R Z5086 u86 86),Z1356,Z1356⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5803 u38 38) u102 102),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z7236 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4474 u36 36),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1515,(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),Z1515,Z1515⟩,⟨Z2594,(R (R Z6169 u18 18) u82 82),Z2594,Z2594⟩,⟨(R u127 Z3258 127),Z7731,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4759 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 Z1858 108),(R (R Z5541 u26 26) u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2776 u38 38),Z6608,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R Z4818 u26 26),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z1983 40),(R Z5587 u96 96),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2834 127),(R (R (R Z6756 u18 18) u68 68) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,Z3769,Z284,Z284⟩,⟨(R u88 Z1162 88),(R Z4977 u26 26),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3024 63),Z7114,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4132,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1400,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5862,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,(R (R Z7268 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z682,(R Z4578 u36 36),Z682,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5393 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2668 u36 36),(R (R Z6210 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z4857 u96 96),Z917,Z917⟩,⟨(R u40 Z2050 40),(R Z5613 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2886,(R (R Z6901 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1265,(R Z5009 u96 96),Z1265,Z1265⟩,⟨(R u108 Z2293 108),(R (R (R Z5753 u36 36) u38 38) u102 102),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3082,(R (R Z7189 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z530 15),Z4182,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1464,(R (R Z5161 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R Z5970 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3221,Z7351,Z3221,Z3221⟩⟩,⟨⟨Z706,(R (R Z4616 u38 38) u102 102),Z706,Z706⟩,⟨Z1712,(R Z5460 u96 96),Z1712,Z1712⟩,⟨(R u84 Z2691 84),(R (R Z6232 u18 18) u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4878,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5650,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2943 113),Z6960,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3875,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1326,(R (R Z5028 u38 38) u102 102),Z1326,Z1326⟩,⟨Z2343,(R Z5784 u36 36),Z2343,Z2343⟩,⟨(R u108 Z3114 108),(R (R Z7221 u18 18) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z579,(R (R (R Z4386 u26 26) u38 38) u102 102),Z579,Z579⟩,⟨Z1495,(R (R Z5341 u86 86) u96 96),Z1495,Z1495⟩,⟨(R u49 Z2543 49),Z6096,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3242 63),Z7663,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z722,Z4730,Z722,Z722⟩,⟨Z1796,(R Z5518 u26 26),Z1796,Z1796⟩,⟨(R u113 Z2733 113),Z6535,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3719,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,(R Z4939 u86 86),Z1096,Z1096⟩,⟨(R Z2210 u44 44),(R (R Z5679 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2992,Z7031,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4014 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R (R Z5104 u26 26) u96 96),Z1366,Z1366⟩,⟨(R u106 Z2380 106),(R (R Z5807 u38 38) u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3163 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4514 u36 36) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1532,(R (R Z5371 u86 86) u96 96),Z1532,Z1532⟩,⟨(R u49 Z2598 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z748 79),(R Z4787 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,(R (R Z5547 u26 26) u36 36),Z1886,Z1886⟩,⟨(R Z2800 u102 102),Z6670,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R Z4794 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R (R (R Z5554 u26 26) u38 38) u102 102),Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6720 u68 68),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4948 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u108 Z2217 108),(R (R Z5709 u36 36) u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3002,(R (R Z7040 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z470,Z4050,Z470,Z470⟩,⟨Z1377,(R Z5116 u96 96),Z1377,Z1377⟩,⟨Z2390,(R (R Z5812 u38 38) u102 102),Z2390,Z2390⟩,⟨Z3177,(R (R Z7248 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R Z4522 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5378 u36 36) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2622 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R Z4828 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2015,Z2015⟩,⟨(R u127 Z2847 127),(R Z6768 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3794,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4983,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2277 108),(R Z5731 u96 96),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3049 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4150 u36 36),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1423,(R (R (R Z5148 u36 36) u38 38) u102 102),Z1423,Z1423⟩,⟨(R u108 Z2492 108),Z5878,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3208,(R (R Z7281 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨Z691,(R (R Z4598 u38 38) u102 102),Z691,Z691⟩,⟨(R Z1630 u24 24),(R Z5413 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2679,(R (R Z6220 u18 18) u82 82),Z2679,Z2679⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z940 u20 20),(R Z4864 u36 36),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,(R (R Z5619 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u88 Z2900 88),(R (R Z6907 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1282,(R Z5016 u36 36),Z1282,Z1282⟩,⟨Z2303,(R (R (R Z5759 u36 36) u38 38) u102 102),Z2303,Z2303⟩,⟨(R Z3095 u44 44),(R (R Z7194 u18 18) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4274 u36 36) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1478,Z5188,Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R Z6000 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3226,Z7433,Z3226,Z3226⟩⟩,⟨⟨Z711,Z4638,Z711,Z711⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5473 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2701 49),Z6426,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3689,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1063,Z4906,Z1063,Z1063⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5661 u96 96),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u113 Z2955 113),Z6979,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1336 u82 82),Z5053,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2351,(R (R Z5790 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u63 Z3126 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4432 u36 36),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1502,(R (R Z5352 u86 86) u96 96),Z1502,Z1502⟩,⟨(R u113 Z2568 113),Z6122,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3251 127),Z7687,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4740 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,(R Z5531 u26 26),Z1812,Z1812⟩,⟨(R u113 Z2745 113),Z6572,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R Z4798 u86 86),Z758,Z758⟩,⟨(R Z1919 u102 102),(R (R (R Z5558 u26 26) u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z6748 u18 18) u68 68) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨(R Z1151 u24 24),(R Z4955 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2224 108),(R (R Z5715 u36 36) u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u106 Z3007 106),(R (R Z7045 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4086 u38 38) u102 102),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1387,(R Z5127 u96 96),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5816 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3188,(R (R Z7254 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z659 79),(R Z4550 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5382 u38 38) u86 86) u102 102),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨Z35,Z3594,Z35,Z35⟩,⟨(R Z810 u96 96),Z4848,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z2025 u104 104),(R Z5604 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,(R Z6836 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z3803,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4998,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5745 u96 96),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3057 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4168,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u84 Z1434 84),(R Z5153 u36 36),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2511 49),Z5930,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3213,(R (R Z7289 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨Z695,(R (R Z4606 u38 38) u102 102),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5419 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2683 84),(R (R Z6224 u18 18) u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z950 84),(R (R Z4868 u38 38) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2108 u42 42),(R (R Z5623 u38 38) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2920 49),(R (R Z6913 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z354,Z3860,Z354,Z354⟩,⟨Z1287,(R Z5020 u36 36),Z1287,Z1287⟩,⟨Z2321,(R Z5766 u36 36),Z2321,Z2321⟩,⟨(R u108 Z3100 108),(R (R Z7200 u18 18) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4279 u38 38) u86 86) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,(R (R (R Z5329 u26 26) u86 86) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2534 113),(R Z6022 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3232 63),Z7639,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,Z4696,Z715,Z715⟩,⟨(R Z1761 u102 102),(R (R Z5478 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2713 49),Z6470,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3697,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1071 u86 86),(R Z4911 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2179 106),(R Z5667 u36 36),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2965,Z6983,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z424 1),Z3902,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R (R Z5078 u36 36) u86 86),Z1341,Z1341⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5794 u38 38) u102 102),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3139 63),(R (R Z7232 u18 18) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4464,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1509,(R Z5361 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2573 113),Z6148,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3255 127),Z7728,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4749,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R (R Z5538 u26 26) u96 96),Z1817,Z1817⟩,⟨Z2766,Z6586,Z2766,Z2766⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R (R Z4815 u26 26) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R Z5577 u26 26),Z1977,Z1977⟩,⟨(R u63 Z2824 63),(R (R (R Z6753 u18 18) u68 68) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3764,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1158 88),(R (R Z4968 u26 26) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2241,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2241,Z2241⟩,⟨(R u106 Z3011 106),(R (R Z7051 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z489 106),Z4118,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1392,Z5136,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5853,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,(R (R Z7262 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z676,(R (R (R Z4556 u36 36) u38 38) u102 102),Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R (R Z6202 u18 18) u82 82),Z2645,Z2645⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4853 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2038 40),(R (R (R Z5608 u36 36) u38 38) u102 102),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2871 40),Z6889,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3817,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1261,(R Z5006 u96 96),Z1261,Z1261⟩,⟨(R u108 Z2286 108),(R Z5750 u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3068,(R (R Z7185 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),Z4176,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1443 u96 96),(R (R Z5157 u38 38) u102 102),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2518 49),(R (R (R Z5962 u18 18) u68 68) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3218,Z7296,Z3218,Z3218⟩⟩,⟨⟨Z703,(R (R Z4613 u38 38) u102 102),Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5444 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2688 84),(R (R Z6228 u18 18) u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3342⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4873 u38 38) u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2135,Z5640,Z2135,Z2135⟩,⟨(R u49 Z2929 49),Z6921,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3866,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1320,(R (R Z5025 u38 38) u102 102),Z1320,Z1320⟩,⟨Z2339,(R Z5781 u36 36),Z2339,Z2339⟩,⟨(R u108 Z3109 108),(R (R Z7217 u18 18) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z567,(R Z4298 u86 86),Z567,Z567⟩,⟨Z1492,(R (R Z5336 u26 26) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2540 113),Z6071,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3237 63),Z7650,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z719,Z4710,Z719,Z719⟩,⟨(R Z1786 u36 36),(R (R Z5511 u26 26) u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),Z6490,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3706,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1084,Z4919,Z1084,Z1084⟩,⟨Z2189,(R (R Z5674 u38 38) u102 102),Z2189,Z2189⟩,⟨(R (R Z2989 u26 26) u42 42),Z6990,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3988 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1361,(R Z5092 u36 36),Z1361,Z1361⟩,⟨(R u106 Z2375 106),(R (R Z5804 u38 38) u102 102),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3153 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4478 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R (R Z5365 u86 86) u96 96),Z1516,Z1516⟩,⟨(R u49 Z2595 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3259 127),Z7849,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4764,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R (R (R Z5542 u26 26) u36 36) u38 38) u102 102),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2778 u38 38),Z6624,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3560,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R Z4820 u26 26),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1984 40),(R (R Z5589 u38 38) u102 102),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z2837 127),(R (R (R Z6760 u18 18) u68 68) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3771,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1165 88),(R Z4978 u26 26),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3025 63),Z7115,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z496,Z4138,Z496,Z496⟩,⟨Z1401,(R Z5142 u96 96),Z1401,Z1401⟩,⟨Z2454,Z5864,Z2454,Z2454⟩,⟨Z3199,(R (R Z7269 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨Z686,(R Z4586 u36 36),Z686,Z686⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5394 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6211 u18 18) u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R Z4858 u96 96),Z935,Z935⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5614 u36 36),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u88 Z2889 88),(R (R Z6902 u18 18) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3832,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1267,(R Z5011 u96 96),Z1267,Z1267⟩,⟨Z2295,(R (R (R Z5755 u36 36) u38 38) u102 102),Z2295,Z2295⟩,⟨Z3086,(R (R Z7190 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4184,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1468,(R (R Z5162 u38 38) u102 102),Z1468,Z1468⟩,⟨(R u113 Z2526 113),(R Z5982 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3222,Z7412,Z3222,Z3222⟩⟩,⟨⟨Z707,(R (R Z4618 u38 38) u102 102),Z707,Z707⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5464 u36 36) u38 38) u102 102),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2692 84),Z6264,(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,Z4882,Z1023,Z1023⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5653 u36 36) u96 96),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2946 113),Z6971,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3879,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1327,Z5034,Z1327,Z1327⟩,⟨Z2344,(R Z5785 u36 36),Z2344,Z2344⟩,⟨(R u108 Z3116 108),(R (R Z7223 u18 18) u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4388 u26 26) u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1496,(R (R Z5342 u36 36) u86 86),Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3247 63),Z7665,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,Z4733,Z723,Z723⟩,⟨Z1797,(R Z5519 u26 26),Z1797,Z1797⟩,⟨(R u113 Z2738 113),Z6537,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3722,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4940 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2211 u44 44),Z5686,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2995,Z7032,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z5105 u26 26) u36 36),Z1369,Z1369⟩,⟨(R u106 Z2381 106),(R (R Z5808 u38 38) u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3164 127),(R (R Z7244 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1533,(R (R Z5372 u86 86) u96 96),Z1533,Z1533⟩,⟨(R u49 Z2607 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3264⟩,⟨⟨(R u79 Z749 79),(R (R Z4788 u86 86) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),(R (R Z5548 u26 26) u36 36),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2801 u86 86),Z6672,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33609 ok33609)
