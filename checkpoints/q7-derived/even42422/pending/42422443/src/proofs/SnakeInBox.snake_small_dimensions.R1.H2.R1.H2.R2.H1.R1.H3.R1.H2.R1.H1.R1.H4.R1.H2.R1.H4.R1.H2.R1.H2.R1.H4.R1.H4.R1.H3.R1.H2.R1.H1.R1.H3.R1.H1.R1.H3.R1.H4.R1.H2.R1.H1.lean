import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s40505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 7674737340853250474026) (lf 57349)) (node (lf 100617059377319) (lf 9298140883638609985564) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 1004418174752014344) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 882780298319101960) (lf 7449927719) (lf 7449927719))) (node (node (lf 1269899) (lf 3260771) (lf 828760195756130354) (lf 1269899)) (node (lf 33538393350181) (lf 927836086473392172) (lf 33538393350181) (lf 33538393350181)) (node (lf 7583965257) (lf 105014367191076) (lf 7583965257) (lf 7583965257)) (node (lf 16175194321) (lf 738671710534139924) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295474325) (lf 13825761358) (lf 7674755365147364638780) (lf 14295474325)) (node (lf 64324987412517) (lf 138546787188788) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248573974) (lf 1004406083345154104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 936830094138802196) (lf 16846315739) (lf 16846315739))) (node (node (lf 14832345237) (lf 589840) (lf 14832345237) (lf 14832345237)) (node (lf 9224227823600260169882) (lf 136354475212896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 122609103372362) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3162439) (lf 882806686598234160) (lf 1335435)) (node (lf 26940786663433) (lf 927833887449972776) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 1004400583371014164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081637) (lf 7231952413996934955016) (lf 16712081637) (lf 16712081637))) (node (node (lf 1171471) (lf 3342709) (lf 936846586276347954) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 954858784151732270) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 990883183862710310) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 945837291111579668) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237141) (lf 113260637044808) (lf 891820486144081988) (lf 1237141)) (node (lf 31339772796951) (lf 113261912113206) (lf 31339772796951) (lf 31339772796951)) (node (lf 2040021) (lf 891816086688284732) (lf 2040021) (lf 2040021)) (node (lf 114852675792889672121417788) (lf 7305676355290286866468) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269911) (lf 1008919572671741968) (lf 1269911) (lf 1269911)) (node (lf 139100906021021) (lf 1117010363385823304) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 120953527591004) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 945846089486581796) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3440975) (lf 891820483057057840) (lf 1351813)) (node (lf 12416524425) (lf 954855485617012776) (lf 12416524425) (lf 12416524425)) (node (lf 44535523139655) (lf 945837291984273428) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 7748515291257270468616) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389090458612408334) (lf 3539325) (lf 7674728341350577111096) (lf 10035389090458612408334)) (node (lf 26941055115281) (lf 119858445107246) (lf 26941055115281) (lf 26941055115281)) (node (lf 8929188018558074372242) (lf 105015306240048) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 7674674278363839266836) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378251) (lf 783712100156669968) (lf 7748542346939895201862) (lf 1946378251)) (node (lf 1515577) (lf 138550948364346) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 1004413780731969604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 6789203550022498926628) (lf 974959) (lf 974959))) (node (node (lf 1843361) (lf 756690502795198492) (lf 1843361) (lf 1843361)) (node (lf 614467) (lf 8855446078252865290324) (lf 614467) (lf 614467)) (node (lf 17248821409) (lf 8117233999950018412552) (lf 17248821409) (lf 17248821409)) (node (lf 3227941) (lf 7674692302657953431590) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 111058459639856) (lf 13355901063)) (node (lf 129205167038635) (lf 1008900880973856812) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191291231262545068174) (lf 1004406082002976804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 990866692060708872) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 13087604776) (lf 936849885348102200) (lf 14161240211)) (node (lf 133603213631667) (lf 954865381221548084) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262509879316) (lf 14966226992) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2040055) (lf 8117450179329202356244) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 963865983540641808) (lf 8117513259410799607882) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 136353267253326) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321749) (lf 122608700784708) (lf 6510321749) (lf 6510321749)) (node (lf 9445859000902036996286) (lf 828752499174735908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 95119098552453) (lf 1134992876326256668) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687899719) (lf 1004384089891045384) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990891) (lf 738665113464373256) (lf 1990891) (lf 1990891)) (node (lf 3506477) (lf 936842186350526506) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 8117504234619358806058) (lf 155659)) (node (lf 127005875314855) (lf 774711499716657192) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 74774039224328) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 945830694041813000) (lf 1958119) (lf 1958119))) (node (node (lf 13624270987) (lf 3244397) (lf 846774594265645106) (lf 13624270987)) (node (lf 11068532865974057410602) (lf 8265069181109560524844) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7583965201) (lf 90167738884132) (lf 7583965201) (lf 7583965201)) (node (lf 8255348851) (lf 7748380189865518874644) (lf 8255348851) (lf 8255348851))) (node (node (lf 5838921751) (lf 14362632278) (lf 8117504244514963456060) (lf 5838921751)) (node (lf 64325524332597) (lf 981901273039798324) (lf 64325524332597) (lf 64325524332597)) (node (lf 16577650887) (lf 1004411580903374904) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 990873289667346452) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 14630469648) (lf 270363) (lf 270363)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053717661) (lf 1004418179583852624) (lf 139103053717661) (lf 139103053717661)) (node (lf 3482023) (lf 891802893958037540) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3375433) (lf 945857082320945200) (lf 1089541)) (node (lf 31338833158153) (lf 1134999473396023336) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738821) (lf 1004406080929234964) (lf 6241738821) (lf 6241738821)) (node (lf 136355549855972) (lf 828737105475076104) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 11745222795) (lf 3424633) (lf 990889781804892210) (lf 11745222795)) (node (lf 131403384938639) (lf 100067235512366) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 122606687518758) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389300) (lf 6789203541226405904404) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10805747849) (lf 123156241842248) (lf 909834884653596740) (lf 10805747849)) (node (lf 93696104730989123407757334) (lf 123157516910646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 945860937725395004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 765702104391434276) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1237135) (lf 1008922871206674448) (lf 1237135) (lf 1237135)) (node (lf 138551150198940) (lf 1135030259721961544) (lf 138551150198940) (lf 138551150198940)) (node (lf 1843297) (lf 12818743404) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 765703199339659302) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 990899676335603760) (lf 13221798021)) (node (lf 32438613270539) (lf 9150539916047970631720) (lf 32438613270539) (lf 32438613270539)) (node (lf 100949364644900102929432590) (lf 105013293449236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501035) (lf 7674737322161552801800) (lf 8389501035) (lf 8389501035))) (node (node (lf 1543675923) (lf 3473791) (lf 882806689819557944) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 138550143057966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995625029) (lf 107758515421232) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 828743703081713684) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644171) (lf 92363808899088) (lf 936857581392625734) (lf 3959644171)) (node (lf 66524279119913) (lf 13825065032) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956382669815962) (lf 945863686705791044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 7453286336677250744356) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 8264898035527627112476) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 8855419057754612645974) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 6272631650169745866760) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 8117450189224807006246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133315338247) (lf 3178845) (lf 114356994572336) (lf 40133315338247)) (node (lf 6862972516324592599178) (lf 7822239236948668891180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 891817740586237988) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 6272631656766815633428) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190509587) (lf 13087653934) (lf 101162855268408) (lf 46731190509587)) (node (lf 1089973376620322978) (lf 13825065012) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14295916693) (lf 1004406082942500914) (lf 14295916693) (lf 14295916693)) (node (lf 17249018041) (lf 7674737328758622568468) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280084) (lf 4832264208) (lf 111058459918410) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 123159530176596) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321693) (lf 990900782491205702) (lf 6510321693) (lf 6510321693)) (node (lf 8658067553) (lf 7674692301558441803812) (lf 8658067553) (lf 8658067553))) (node (node (lf 1026913085091496068) (lf 113260167282716) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217821735768159698950) (lf 860278797419986952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 7231871349203642138632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506479) (lf 801734199945347114) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3326269) (lf 828760191729549360) (lf 1204357)) (node (lf 8486285992611741450374) (lf 783718697629237288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107521035) (lf 860277698713649172) (lf 6107521035) (lf 6107521035)) (node (lf 16040911047) (lf 6936777487219280986120) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119755) (lf 3441009) (lf 882803390747803698) (lf 11611119755)) (node (lf 12684992683) (lf 8265123224305089069100) (lf 12684992683) (lf 12684992683)) (node (lf 62128917192721) (lf 1004400584578973734) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 7231889370199221420052) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761431) (lf 15033720928) (lf 990895279363031100) (lf 1761431)) (node (lf 33538661720085) (lf 1008923970718318644) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255893) (lf 990893079467360312) (lf 15101255893) (lf 15101255893)) (node (lf 68727732019261) (lf 7231871364596804927524) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 221199) (lf 16912449552) (lf 221199) (lf 221199)) (node (lf 33538661785629) (lf 1080977167783411784) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135030266232520860) (lf 122609506091088) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326217) (lf 909817291930681380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 882808885621522480) (lf 2483200005)) (node (lf 92919941079177) (lf 113260972589096) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315529797) (lf 891817739512496148) (lf 7315529797) (lf 7315529797)) (node (lf 136355549855912) (lf 7453331357280361742344) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 13892968591) (lf 3187075) (lf 7305757431078695960632) (lf 13892968591)) (node (lf 1071961176664227982) (lf 7822257252446690033710) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361361107) (lf 860290894329774122) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187076642734132) (lf 7674647256766074994708) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1515669) (lf 1008922877850550356) (lf 936856482417868868) (lf 1515669)) (node (lf 101717107859607) (lf 8855392018564662329398) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 103361341546556) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606779068) (lf 882795691481890852) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826959) (lf 1008923970718318608) (lf 1826959) (lf 1826959)) (node (lf 516155) (lf 8855392031758801862734) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 6567707497755597504520) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522845) (lf 891803990382477350) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 945864778902454320) (lf 4765048839)) (node (lf 58827831861259) (lf 783720896652492844) (lf 58827831861259) (lf 58827831861259)) (node (lf 131405666967751) (lf 860278799299035172) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389500973) (lf 909801898767892488) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570453523) (lf 1335312) (lf 891813889074315320) (lf 5570453523)) (node (lf 1466419) (lf 837769590141796404) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 111063492804656) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 7674692292762348781588) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 94561490010128) (lf 945864781184254022) (lf 12550643867)) (node (lf 136901614297257) (lf 15033172040) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 990899676537126980) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 801730901410463780) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 783712101901647900) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9298167939321234718810) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 6936714436824497684488) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 8117504232420335550502) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 120953527566384) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 113261241024556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 909817291058266148) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 6936714443421567451156) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645553156114) (lf 138551552344116) (lf 7748515319844572790844) (lf 10182981059645553156114)) (node (lf 33538930286643) (lf 15033172020) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832803989) (lf 1004417078058942514) (lf 14832803989) (lf 14832803989)) (node (lf 8389615707) (lf 891794097865015316) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361557) (lf 131948911951888) (lf 990906274479308880) (lf 10537361557)) (node (lf 102816351084699) (lf 123159664394326) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 108859436556358) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050873) (lf 7305793448880598712356) (lf 17249050873) (lf 17249050873))) (node (node (lf 56628003282983) (lf 131951865233436) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035945575865442498) (lf 1004403881100640264) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693605) (lf 765686706665242632) (lf 7315693605) (lf 7315693605)) (node (lf 3227955) (lf 7674692304856976687146) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 990889780730806320) (lf 1204359)) (node (lf 26940786663461) (lf 819747494782468136) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173398212802) (lf 860280997248581652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15503777959) (lf 8117369107938839773192) (lf 15503777959) (lf 15503777959))) (node (node (lf 11543855236) (lf 3539313) (lf 891810590002561074) (lf 11543855236)) (node (lf 26941189349415) (lf 819750793317351470) (lf 26941189349415) (lf 26941189349415)) (node (lf 16107839694) (lf 882810541465698342) (lf 16107839694) (lf 16107839694)) (node (lf 16309182643) (lf 846758097833033748) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 16644333688) (lf 7674737355146901635140) (lf 14429642887)) (node (lf 93091568025198314593337364) (lf 1135030259721961524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843415) (lf 122607895478328) (lf 1843415) (lf 1843415)) (node (lf 68727329235005) (lf 765702099828031524) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319063) (lf 131948912115728) (lf 1319063) (lf 1319063)) (node (lf 11658900734477227950124) (lf 1117009263874179144) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 794719) (lf 115455969452114) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 936838889694953508) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 945859281344233520) (lf 10000343173)) (node (lf 11342766217) (lf 123156577386536) (lf 11342766217) (lf 11342766217)) (node (lf 1495254455284219972) (lf 909808494965243924) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 7315742763) (lf 846751503984590856) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398537) (lf 3416479) (lf 846777892263657528) (lf 44533509398537)) (node (lf 62125695688749) (lf 11677532206) (lf 62125695688749) (lf 62125695688749)) (node (lf 133605092909203) (lf 105014769844266) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 6936804515414115024916) (lf 8121147479) (lf 8121147479))) (node (node (lf 1515657) (lf 1008926176385433690) (lf 990899677409542212) (lf 1515657)) (node (lf 9076653869361651925158) (lf 119859250413626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 891820484734795844) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 945846087204601892) (lf 1056887) (lf 1056887))) (node (node (lf 6509830173) (lf 1080987063388209168) (lf 6509830173) (lf 6509830173)) (node (lf 1564855) (lf 9298167932724164952142) (lf 1564855) (lf 1564855)) (node (lf 15101304993) (lf 7305577260705321746440) (lf 15101304993) (lf 15101304993)) (node (lf 3490079) (lf 91266713255974) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 936859778536783920) (lf 13355786375)) (node (lf 102816082665643) (lf 11543150636) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813078204559) (lf 1004400584444756004) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 936823497069035528) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 123156241842192) (lf 909828287583830072) (lf 14161191059)) (node (lf 63225878437907) (lf 963870381587218484) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327672045589) (lf 120959097602096) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 7305793440084505690132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627467) (lf 1008900880973791248) (lf 7748569370736682729546) (lf 12550627467)) (node (lf 1531963) (lf 116562057658446) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 107759388057668) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 7674674287159932289060) (lf 2023647) (lf 2023647))) (node (node (lf 88255274414894044227608610) (lf 927827290380206108) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026937276495052932) (lf 107764958093380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925351) (lf 7674584199774221926408) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 828755793683021866) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92368171745412) (lf 3490145) (lf 7231952437086679138354) (lf 92368171745412)) (node (lf 59926672416811) (lf 123156845821996) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192783) (lf 945860936114782244) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 7674584206371291693076) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10537312403) (lf 12483584058) (lf 7674737350748855124028) (lf 10537312403)) (node (lf 33538661834789) (lf 113254932742196) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 105015306715186) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 909808496374530068) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805813397) (lf 1116992771199516688) (lf 990907374527807570) (lf 10805813397)) (node (lf 7010609527555859234970) (lf 123159932829786) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218715) (lf 945866978798223434) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018081) (lf 8117450188125295378468) (lf 17249018081) (lf 17249018081))) (node (node (lf 56628540203047) (lf 1008892084880998428) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 1004410478170505224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876165) (lf 8117333079141820743688) (lf 1876165) (lf 1876165)) (node (lf 3424565) (lf 7674728333653995716650) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 8117459198623085019178) (lf 155653)) (node (lf 96218610196615) (lf 9298167905236374257692) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477224663142154308) (lf 990896930509520904) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7986798663) (lf 891787497708060680) (lf 7986798663) (lf 7986798663))) (node (node (lf 1400971) (lf 3309923) (lf 7674692309255023198258) (lf 1400971)) (node (lf 59926672416805) (lf 954857684640268332) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416017) (lf 90167202013220) (lf 5436416017) (lf 5436416017)) (node (lf 17248952529) (lf 747678905225494548) (lf 17248952529) (lf 17248952529))) (node (node (lf 14295408773) (lf 13826023502) (lf 8117477222917199183932) (lf 14295408773)) (node (lf 64324987412501) (lf 954876376337989684) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134471) (lf 882810542673657912) (lf 14430134471) (lf 14430134471)) (node (lf 16846315707) (lf 8117513229723985657876) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730837) (lf 13825064976) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 111063493148746) (lf 139103322218709) (lf 139103322218709)) (node (lf 3219847) (lf 7748524313849688014884) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3211591) (lf 891813885987192880) (lf 1597579)) (node (lf 31338833174537) (lf 954855485616848936) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436432453) (lf 860288693830090772) (lf 5436432453) (lf 5436432453)) (node (lf 16175112361) (lf 7453313342881852227592) (lf 16175112361) (lf 16175112361))) (node (node (lf 3154255887) (lf 3252619) (lf 936846586813218866) (lf 3154255887)) (node (lf 96218744414351) (lf 1008901980485484590) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 105014501408806) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 990873288056373268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416376969) (lf 113262784528456) (lf 7674755369545411149892) (lf 12416376969)) (node (lf 65424633258007) (lf 116560447045686) (lf 65424633258007) (lf 65424633258007)) (node (lf 2040033) (lf 909832140706365500) (lf 2040033) (lf 2040033)) (node (lf 114852565098911132447113276) (lf 7674611236765148987428) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269903) (lf 1080977167783411728) (lf 1269903) (lf 1269903)) (node (lf 139100905906333) (lf 1135024762163740744) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827035) (lf 122610311331932) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 990882085223497764) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3457359) (lf 909834881834975280) (lf 1613957)) (node (lf 828755251310133384) (lf 1008898681950765096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197556295) (lf 1004418175557320724) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 8117450172732132589576) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 7748515317645549535288) (lf 82209907429036952849072136)) (node (lf 62125695672361) (lf 123156980039726) (lf 62125695672361) (lf 62125695672361)) (node (lf 8929206032956583854226) (lf 105015708942384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 7748461254658811691028) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 10469212176) (lf 8117477228414757322822) (lf 3959660571)) (node (lf 31339772813353) (lf 8855446063959214129210) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 936856480001851455) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 6936777502612443775012) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 303139) (lf 92369446043676) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9298167936022699835476) (lf 680003) (lf 680003)) (node (lf 9445746397716005126304) (lf 666607518889443336) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260709) (lf 846767996659007526) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 945870276460675120) (lf 13356032135)) (node (lf 129204227498123) (lf 1080958476085526572) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092566125297806) (lf 882810541331480612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 990866692597579784) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161436819) (lf 11544059948) (lf 945857084602859576) (lf 14161436819)) (node (lf 133602945163411) (lf 1008908577555300404) (lf 133602945163411) (lf 133602945163411)) (node (lf 12544308438262509764628) (lf 860288695843356722) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130745) (lf 882786898073387028) (lf 16712130745) (lf 16712130745))) (node (node (lf 51131384569877) (lf 1116988373152940048) (lf 945866980207509578) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 138552290541646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 909835982755938374) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105473) (lf 7231970443788607258660) (lf 2105473) (lf 2105473))) (node (node (lf 125905692598437) (lf 100066027552796) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 860277697908342792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925283) (lf 747672308155727880) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 990885382684278826) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 936842188229836842) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 7600833269868454576168) (lf 100617059360903) (lf 100617059360903)) (node (lf 6107553867) (lf 105012488208392) (lf 6107553867) (lf 6107553867)) (node (lf 2023655) (lf 990866690986606600) (lf 2023655) (lf 2023655))) (node (node (lf 11476885643) (lf 3309933) (lf 7674728338052042227762) (lf 11476885643)) (node (lf 11068532865974057410596) (lf 8855364991469339918380) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 62128917192777) (lf 122606553301028) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679251) (lf 747678909788897300) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237139) (lf 14362894422) (lf 936852083834486844) (lf 1237139)) (node (lf 31339638464533) (lf 1008922871206674484) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430036119) (lf 1004417078461595704) (lf 14430036119) (lf 14430036119)) (node (lf 9298289549712696230074) (lf 81371645968404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270359) (lf 15033171984) (lf 270359) (lf 270359)) (node (lf 33539064438813) (lf 954876376337989704) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520916) (lf 990906273606893648) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178761) (lf 7674755351953225105444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 990893079265738800) (lf 1409359877)) (node (lf 31339370061833) (lf 100066832859176) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315480645) (lf 882810540257738772) (lf 7315480645) (lf 7315480645)) (node (lf 1117024664420122792) (lf 828737106011947016) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 13892706443) (lf 3449251) (lf 990889782341763122) (lf 13892706443)) (node (lf 855780147877691534) (lf 7822239238048180518958) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020455122562727954) (lf 105014769352746) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582258228) (lf 6936777493816350752788) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12416458901) (lf 963883583041880142) (lf 7748569367438147846212) (lf 12416458901)) (node (lf 93696104730988573316399126) (lf 131953610063926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 990896933999181884) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754468946140) (lf 801730896981262372) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1564823) (lf 1080980466318344208) (lf 1564823) (lf 1564823)) (node (lf 1135011022429847708) (lf 1135043453861691464) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 12987084341976450695248) (lf 7785513055) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3440925) (lf 801731996492890150) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3195219) (lf 107759387836464) (lf 1105927)) (node (lf 58827831877675) (lf 9298113868637915480104) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912858300615) (lf 81371108990996) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533805) (lf 891787500795248648) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812111379) (lf 3506559) (lf 7674737348549831868472) (lf 1812111379)) (node (lf 11216124826914795126824) (lf 9150512897748741242926) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 64327672045651) (lf 122608700391472) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 7231970434992514236436) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 927833887449874448) (lf 936857581929496646) (lf 6107389979)) (node (lf 1405154423445291048) (lf 14227767368) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1810525) (lf 945863680263340100) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 7674647265562168016932) (lf 2105567) (lf 2105567))) (node (node (lf 1351843) (lf 9297915703657241051164) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 8855446079352376918102) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 738665108900970504) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 882796794214907942) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133315338245) (lf 3293533) (lf 990907372917112880) (lf 40133315338245)) (node (lf 8633913991695816810658) (lf 102266124582956) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5436465225) (lf 891802892548751396) (lf 5436465225) (lf 5436465225)) (node (lf 16040911023) (lf 738671705970737172) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 1335348) (lf 7305793462074738245692) (lf 46732801187861)) (node (lf 1089971177395601554) (lf 14227767348) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785989) (lf 882810542271004722) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039993) (lf 7748524305053594992660) (lf 2039993) (lf 2039993))) (node (node (lf 10478164998020239958042) (lf 113254932578320) (lf 8117513262709334491216) (lf 10478164998020239958042)) (node (lf 138001394393267) (lf 131955623329876) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 990900776048754758) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 8117414159328276348964) (lf 8658034801) (lf 8658034801))) (node (node (lf 1026915284114751620) (lf 116558702215196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023109831) (lf 747672311309844488) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 7305658325498614562824) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 7231952432688632627242) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 846774590507466800) (lf 1335429)) (node (lf 8486322021408760414342) (lf 6715398561528040243240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 1004392886789505044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 7231925392399170682888) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611119749) (lf 3457393) (lf 882803391284674610) (lf 11611119749)) (node (lf 12684992677) (lf 8855446056262632734764) (lf 12684992677) (lf 12684992677)) (node (lf 132506252353743) (lf 860288695038050342) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880243) (lf 765693308298412052) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 15033983072) (lf 990895279899902012) (lf 12282159251)) (node (lf 64325524299813) (lf 1008926169741606964) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711868629) (lf 105015709368376) (lf 16711868629) (lf 16711868629)) (node (lf 70926889558125) (lf 7674593222366639472676) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 188431) (lf 113254932742160) (lf 188431) (lf 188431)) (node (lf 68723570810925) (lf 963886874261880904) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135028616763703452) (lf 990907379560972370) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375377) (lf 909817292467552292) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 891816085010481200) (lf 4630683653)) (node (lf 11342766245) (lf 116559507521576) (lf 11342766245) (lf 11342766245)) (node (lf 7315628113) (lf 891794096455729172) (lf 7315628113) (lf 7315628113)) (node (lf 136355549839528) (lf 7674692286165279014920) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 927837190347636870) (lf 3219847) (lf 7453331383668640809016) (lf 927837190347636870)) (node (lf 8781505959233624260750) (lf 8264979110216524578862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410819158163) (lf 882810541734133802) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 7748434233061047418900) (lf 2023543) (lf 2023543))) (node (node (lf 12416458889) (lf 1117009268907638868) (lf 8117513256112264724548) (lf 12416458889)) (node (lf 135802102669479) (lf 12482838586) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 105015977869372) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104999932092) (lf 891802890870849572) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 8191210140627507527822) (lf 1117010363385823248) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516151) (lf 8043744299713359953998) (lf 516151) (lf 516151)) (node (lf 12987084341976450596896) (lf 6789068426640514777096) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3359007) (lf 936839987327270950) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 990900775847247920) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 95669054717996) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912858267791) (lf 860280998322323492) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 909801899304763400) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 1597456) (lf 7674755362948341383224) (lf 10134659219)) (node (lf 32439284441139) (lf 12214255668) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 114362027737136) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 8117414150532183326740) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 11543085072) (lf 990900776921169990) (lf 14698127515)) (node (lf 16711622839) (lf 16107044936) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 1004423676336767044) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 6936804524210208047140) (lf 2056415) (lf 2056415))) (node (node (lf 1351717) (lf 8855220867485170778140) (lf 1351717) (lf 1351717)) (node (lf 125358554259650) (lf 9298240000213807661152) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990885) (lf 7231862342004387381256) (lf 1990885) (lf 1990885)) (node (lf 3506473) (lf 936839989206581286) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 120954064437296) (lf 9740205152082650513412)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 936853736860024868) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 7231862348601457147924) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981059645083369476) (lf 12215148598) (lf 8117450201319434911804) (lf 10182981059645083369476)) (node (lf 31339638579237) (lf 16107044916) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295802005) (lf 945860937054306354) (lf 14295802005) (lf 14295802005)) (node (lf 8389615675) (lf 7674755343157132083220) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 138546787024912) (lf 990906275016179792) (lf 103914386186389)) (node (lf 138001260109995) (lf 131955757547606) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369885) (lf 122608835002438) (lf 8389369885) (lf 8389369885)) (node (lf 17249050865) (lf 7453367401470543560740) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239321546759) (lf 136349911810076) (lf 30239321546759) (lf 30239321546759)) (node (lf 963883583311200390) (lf 1004406080123928584) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564549) (lf 6789167505832317108232) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 846770195682263082) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 97863783039024) (lf 1335431)) (node (lf 31338833174565) (lf 837761893560385576) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982089117834) (lf 105013292957716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712081639) (lf 801715507710803976) (lf 16712081639) (lf 16712081639))) (node (node (lf 11544002698) (lf 3178869) (lf 891810590539431986) (lf 11544002698)) (node (lf 61026184060971) (lf 837765192095268910) (lf 61026184060971) (lf 61026184060971)) (node (lf 131956429430990) (lf 882796792805621798) (lf 131956429430990) (lf 131956429430990)) (node (lf 1126035163082014898) (lf 882786895388868628) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14429905047) (lf 16644595832) (lf 7748524331441874059332) (lf 14429905047)) (node (lf 93091568025198314593222676) (lf 1135039055815114804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2040023) (lf 882810542942093372) (lf 2040023) (lf 2040023)) (node (lf 68726792364093) (lf 6567806592340562624548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319055) (lf 136347495497744) (lf 1319055) (lf 1319055)) (node (lf 11658900734476825231388) (lf 1135023662652096584) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 778331) (lf 115461539659858) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 936838890231824420) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 990895278289027120) (lf 11074084997)) (node (lf 101716168319113) (lf 131952670539816) (lf 101716168319113) (lf 101716168319113)) (node (lf 1495254456089575498) (lf 936830092729516052) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 7181262891) (lf 846751504521461768) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509529617) (lf 3441021) (lf 846777892800528440) (lf 44533509529617)) (node (lf 26941189333009) (lf 113261375242286) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605361344659) (lf 93465736896554) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147447) (lf 7231952420594004721684) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302433935496) (lf 1080987066810892384) (lf 990899677946413124) (lf 828750302433935496)) (node (lf 9076653869361651925142) (lf 123157785346106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 1004411581708681284) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 990882084149395492) (lf 1056879) (lf 1056879))) (node (node (lf 6509830161) (lf 1135030259721961488) (lf 6509830161) (lf 6509830161)) (node (lf 1564847) (lf 8265105231896812109908) (lf 1564847) (lf 1564847)) (node (lf 123709890896033) (lf 7453151213295266594824) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522847) (lf 91267250126886) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 945866977925742640) (lf 11208351879)) (node (lf 96218878664843) (lf 927836086473228332) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717199) (lf 860288694903832612) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 8117513223126915891208) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 10940022812) (lf 7748569360841078079544) (lf 12013723795)) (node (lf 92487031301390908245950482) (lf 1008906378532012084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 12818677808) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583224) (lf 7453367392674450538516) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14698111115) (lf 1080958476085461008) (lf 8117504252211544850506) (lf 14698111115)) (node (lf 33539064487979) (lf 117661569302606) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 122608700719172) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 7748461263454904713252) (lf 2023615) (lf 2023615))) (node (node (lf 88255274378863047984037892) (lf 954848888547082268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 115461539487826) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 7748371176069194350600) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 846770192460939306) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138699) (lf 3514795) (lf 7305739413381651562546) (lf 1138699)) (node (lf 33538124898341) (lf 131952938975276) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412305) (lf 1004418176631062564) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991998988336) (lf 7748371182666264117268) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14295408787) (lf 13087752250) (lf 7748524327043827548220) (lf 14295408787)) (node (lf 33538661834773) (lf 116553870278708) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672326) (lf 105015306780722) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599019) (lf 7748569341049868779540) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684894365) (lf 12482723856) (lf 115456506429522) (lf 12684894365)) (node (lf 9224227824150620029098) (lf 136354072559706) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 990902975072010314) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248952545) (lf 882795694166409252) (lf 17248952545) (lf 17248952545))) (node (node (lf 88858040197222780681601030) (lf 1134992876326420508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 909801897895477256) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876133) (lf 801715503818473480) (lf 1876133) (lf 1876133)) (node (lf 3359031) (lf 8117450191423830261802) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 909820590465564714) (lf 90119)) (node (lf 127005338443943) (lf 6715389554328785485864) (lf 127005338443943) (lf 127005338443943)) (node (lf 1477224663142154248) (lf 990866691188293640) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7986798631) (lf 909801896485978120) (lf 7986798631) (lf 7986798631))) (node (node (lf 1663115) (lf 3342691) (lf 8117414167024857743410) (lf 1663115)) (node (lf 59927477755949) (lf 1008900880974020652) (lf 59927477755949) (lf 59927477755949)) (node (lf 7584096337) (lf 122606553235492) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541456) (lf 6936723450620822208532) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 954848892909928580) (lf 14228414548) (lf 909830486070214716) (lf 954848892909928580)) (node (lf 33538930286629) (lf 1008919572671742004) (lf 33538930286629) (lf 33538930286629)) (node (lf 16577650899) (lf 882806688410271800) (lf 16577650899) (lf 16577650899)) (node (lf 16846250203) (lf 945837293393559572) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832607389) (lf 14227767312) (lf 14832607389) (lf 14832607389)) (node (lf 33539064504365) (lf 136355548954736) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890928797) (lf 111058459811914) (lf 123709890928797) (lf 123709890928797)) (node (lf 3285391) (lf 8117459195324550135844) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3293511) (lf 909828284765110320) (lf 1597587)) (node (lf 31339370061861) (lf 963862685005807656) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241787979) (lf 1004403881905946644) (lf 6241787979) (lf 6241787979)) (node (lf 16711983273) (lf 7674674271766769500168) (lf 16711983273) (lf 16711983273))) (node (node (lf 5301739535) (lf 3375481) (lf 945853785531105330) (lf 5301739535)) (node (lf 131403384971431) (lf 1135002771930906670) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020456222141603906) (lf 91266713640998) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329169461) (lf 81371108605972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237129) (lf 117660831105096) (lf 7748542345840383574084) (lf 1237129)) (node (lf 93696104730989123407855654) (lf 117659958689846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354475983060) (lf 909830485197799484) (lf 136354475983060) (lf 136354475983060)) (node (lf 114852675792886373586534460) (lf 8117333094534983532580) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564827) (lf 1117005965339246608) (lf 1564827) (lf 1564827)) (node (lf 103916332482716) (lf 1008926169741606984) (lf 103916332482716) (lf 103916332482716)) (node (lf 1827031) (lf 120959097798748) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 990882085760368676) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 936856480001851440) (lf 11074183301)) (node (lf 1400875) (lf 8265069178910537269288) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 990896931314827284) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 882780301003620360) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090458612408328) (lf 3383707) (lf 8117450199120411656248) (lf 10035389090458612408328)) (node (lf 62125695672337) (lf 131953073193006) (lf 62125695672337) (lf 62125695672337)) (node (lf 8929206034056095482002) (lf 105015977410608) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 8117396136133673811988) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 774711497837576208) (lf 909835984165224518) (lf 6107144219)) (node (lf 66524279136309) (lf 9298167921729048674362) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 936856481008582724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 7231925407792333471780) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 7822176177757792567324) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 9298239993616737894484) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 666607519426314248) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 7674728331454972461094) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3473755) (lf 990906273405468720) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 1135001672419278892) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125265038) (lf 882795693293994020) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 74774576201736) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 990893080339775544) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 1135009369000722484) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832804051) (lf 1004403883919212594) (lf 14832804051) (lf 14832804051)) (node (lf 2105593) (lf 882786898610257940) (lf 2105593) (lf 2105593))) (node (node (lf 10478020867438799962132) (lf 100059182432272) (lf 990902975944425546) (lf 10478020867438799962132)) (node (lf 94905178124558541550600218) (lf 117661971955796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 945864779774967878) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067577) (lf 7305757420083579682852) (lf 8658067577) (lf 8658067577))) (node (node (lf 1026915284316102818) (lf 102265050841116) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217785703672605851654) (lf 738665112055087112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 93465736511530) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 936842188766707754) (lf 1106053)) (node (lf 6715398561535624495238) (lf 7895981175048344272936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5302214667) (lf 74774576095240) (lf 5302214667) (lf 5302214667)) (node (lf 1892551) (lf 74774038839304) (lf 1892551) (lf 1892551))) (node (node (lf 13624369291) (lf 3285391) (lf 7748515314347014651954) (lf 13624369291)) (node (lf 103915460059301) (lf 9150539918246993887276) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750363153) (lf 860280998456541222) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 6567806583544469602324) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237127) (lf 14631067738) (lf 936852084371357756) (lf 1237127)) (node (lf 64325255864357) (lf 1080980466318344244) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577650839) (lf 1004418177973239864) (lf 16577650839) (lf 16577650839)) (node (lf 2072701) (lf 747687701318516772) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 16107044880) (lf 270351) (lf 270351)) (node (lf 68723570860077) (lf 963883575726948424) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008927827197329564) (lf 114356457824336) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211529) (lf 7748542328248197529636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 101162317971504) (lf 2483101701)) (node (lf 10920724719606218145828) (lf 102265856147496) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7315628107) (lf 882786897200971796) (lf 7315628107) (lf 7315628107)) (node (lf 131956832239784) (lf 7231970428395444469768) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 11745222791) (lf 3473785) (lf 97864320385074) (lf 11745222791)) (node (lf 1071961176664260774) (lf 8264961095818015064110) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222074355730) (lf 860285396771553322) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434528969722038816768052) (lf 7231925398996240449556) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1319061) (lf 981897981551394894) (lf 8117504248913009967172) (lf 1319061)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 990895278490615868) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468946108) (lf 828752495148138532) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1826967) (lf 1135023662652096528) (lf 1826967) (lf 1826967)) (node (lf 138551150084252) (lf 7896161339924160348238) (lf 138551150084252) (lf 138551150084252)) (node (lf 12986944728738600452128) (lf 6051198663690790535176) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473693) (lf 828753594659766310) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 107759924707376) (lf 2617319431)) (node (lf 32438747488267) (lf 9298167911833444024360) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967755) (lf 105013293514772) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930605) (lf 7674755336560062316552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3422724115) (lf 92369915805712) (lf 8117459206319666413624) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 9150593962542034059310) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51132995624981) (lf 108864469516336) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 7305757411287486660628) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 1008898681950502928) (lf 8117513257211776352326) (lf 10537361555)) (node (lf 11511308765289750364200) (lf 14362001480) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332555817045) (lf 1004418178778546244) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 8117369123332002562084) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 94568469331996) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 9298167937122211463254) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 6567779555349635563528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 7674737338654227218470) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926016521) (lf 3342685) (lf 115455969345584) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 7822257251347178405932) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223439) (lf 1004411579561197604) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 6567779561946705330196) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931262867980292) (lf 1597492) (lf 7453367414664683094076) (lf 10182836931262867980292)) (node (lf 1089973376418857106) (lf 14362001460) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785941) (lf 936853737799548978) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 8117459186528457113620) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020038606868) (lf 116553870114832) (lf 945870278205522000) (lf 10478164998020038606868)) (node (lf 103916399583387) (lf 136353669906516) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369941) (lf 108864469827654) (lf 8389369941) (lf 8389369941)) (node (lf 8658034785) (lf 846766897147379748) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368103) (lf 117658213859356) (lf 1368103) (lf 1368103)) (node (lf 118211393151111) (lf 105012487651336) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 7674593206973476683784) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 7674674290458467172394) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 882803388063301680) (lf 1597573)) (node (lf 8486322024707295297670) (lf 6862972514117985091624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 860278798225293332) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 7674647250169005228040) (lf 16577781959) (lf 16577781959))) (node (node (lf 94568470102148) (lf 3482023) (lf 7748524321546269409330) (lf 94568470102148)) (node (lf 103365704237220) (lf 9298167914032467279916) (lf 103365704237220) (lf 103365704237220)) (node (lf 131956429430990) (lf 860290894061338662) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315731) (lf 801722100888240148) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 16107462768) (lf 103361878523964) (lf 14429642899)) (node (lf 64325524299797) (lf 1135026961187029044) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761493) (lf 101162318291000) (lf 1761493) (lf 1761493)) (node (lf 68727329366109) (lf 8117315080136474017828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614215221262) (lf 116553870278672) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570810909) (lf 1008922871206674504) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232471708) (lf 990907373118521426) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3408145) (lf 7748569349845961801764) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 909830483788398640) (lf 4630814725)) (node (lf 101716168335497) (lf 117659019165736) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315628101) (lf 1004411578487455764) (lf 7315628101) (lf 7315628101)) (node (lf 1925227) (lf 7748479262460251439112) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 3375485) (lf 7674692312553558081592) (lf 26939175854089)) (node (lf 26941189365801) (lf 8855274920576303972398) (lf 26941189365801) (lf 26941189365801)) (node (lf 133605361377491) (lf 882798991828877354) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 801722104780570644) (lf 8121147507) (lf 8121147507))) (node (node (lf 1319049) (lf 1135023667417153620) (lf 945863681135755332) (lf 1319049)) (node (lf 135801968418983) (lf 113262180548666) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 103361878417468) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754468700348) (lf 909817289648767012) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1318945) (lf 1135024762163740688) (lf 1318945) (lf 1318945)) (node (lf 516143) (lf 8265105228598277226574) (lf 516143) (lf 516143)) (node (lf 15101305041) (lf 6936642379230459625480) (lf 15101305041) (lf 15101305041)) (node (lf 3408159) (lf 945847186716229670) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 108858899480624) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 7822203208151649861676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405666967695) (lf 105014366699556) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 8117504215927661133832) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 10939334672) (lf 8117477220718175928376) (lf 10403094675)) (node (lf 32439284424723) (lf 100060390408244) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045637) (lf 122609505796144) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693423836756623476) (lf 846758101054357524) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12550627475) (lf 94562832187408) (lf 990900777458040902) (lf 12550627475)) (node (lf 16711622825) (lf 16643981384) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 107759387836479) (lf 6241869909) (lf 6241869909)) (node (lf 2056383) (lf 7231952429390097743908) (lf 2056383) (lf 2056383))) (node (node (lf 29140078370853) (lf 9150368772665060474908) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561454579844) (lf 105012488036360) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876163) (lf 7305649318299359805448) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 936839989743452198) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342520455) (lf 3440993) (lf 7785513008) (lf 11342520455)) (node (lf 26941055131685) (lf 117659287601196) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 936838888822538276) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 7305649324896429572116) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980840616371454885892) (lf 13087719478) (lf 882808888305942588) (lf 83418980840616371454885892)) (node (lf 31339638579221) (lf 16643981364) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 1004418177570586674) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255332411) (lf 8117477200926966628372) (lf 8255332411) (lf 8255332411))) (node (node (lf 12684861595) (lf 12214255632) (lf 114356994801744) (lf 12684861595)) (node (lf 138001260109979) (lf 136353804124246) (lf 138001260109979) (lf 138001260109979)) (node (lf 105181121531399715726983196) (lf 936859779543466058) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050849) (lf 7674728330355460833316) (lf 17249050849) (lf 17249050849))) (node (node (lf 56628540153895) (lf 138548935098396) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035941177349128326) (lf 882810539452432392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852564517) (lf 6936741458422261956616) (lf 7852564517) (lf 7852564517)) (node (lf 3309875) (lf 846770196219133994) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 97864319909936) (lf 1597575)) (node (lf 22542605918217) (lf 11274715176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 122605479002132) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175128745) (lf 801715508247674888) (lf 16175128745) (lf 16175128745))) (node (node (lf 94568470102148) (lf 3277173) (lf 909824988512075826) (lf 94568470102148)) (node (lf 91277957943850287122169870) (lf 11677368366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131956429430990) (lf 1004417077253636134) (lf 131956429430990) (lf 131956429430990)) (node (lf 68727329415253) (lf 909808493555744788) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10134659209) (lf 16912769148) (lf 8117459212916736180292) (lf 10134659209)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 16711950549) (lf 882808887433527356) (lf 16711950549) (lf 16711950549)) (node (lf 114852675792889672658419804) (lf 6936741473815424745508) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564833) (lf 954876376337989648) (lf 1564833) (lf 1564833)) (node (lf 103916399599773) (lf 981902372551442504) (lf 103916399599773) (lf 103916399599773)) (node (lf 778327) (lf 115456506323026) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 8117513238520078680100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 103361341259824) (lf 13221568645)) (node (lf 12416524453) (lf 136350717116456) (lf 12416524453) (lf 12416524453)) (node (lf 1495254456089575492) (lf 1004417076045676564) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 16040943819) (lf 7453367386077380771848) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389081661512728584) (lf 3473789) (lf 7305793459875714990136) (lf 10035389081661512728584)) (node (lf 62125695688745) (lf 116559910174766) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206034056162730178) (lf 105014769909802) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 7305739396888977145876) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1135030262339436640) (lf 107759925035076) (lf 1269787)) (node (lf 9076653869361651826838) (lf 131953878499386) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 909834889686761540) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 90167201628196) (lf 1007735) (lf 1007735))) (node (node (lf 1319069) (lf 1117024657037197328) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 8265123246295321624660) (lf 565315) (lf 565315)) (node (lf 17248821457) (lf 7674512142180183867400) (lf 17248821457) (lf 17248821457)) (node (lf 3178789) (lf 801732000922091558) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 990902974870536240) (lf 13355835527)) (node (lf 129204361732267) (lf 954857684640104492) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405532684431) (lf 1004403882979688484) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 945830695786921992) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 13087506460) (lf 8117504242315940200504) (lf 14161207443)) (node (lf 92487031319405306755432466) (lf 12482723892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509879364) (lf 12818743344) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693423836756623416) (lf 7674728321559367811092) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14698373275) (lf 11677319184) (lf 936859780415881290) (lf 14698373275)) (node (lf 32439015923739) (lf 123159127523406) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 107764958265412) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 8117396144929766834212) (lf 1958111) (lf 1958111))) (node (node (lf 88255274414891845003001860) (lf 981870486713958428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 12818677855) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 8117306057544056471560) (lf 1892547) (lf 1892547)) (node (lf 3391789) (lf 882798990016774186) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5033517067) (lf 3539297) (lf 7674674294856513683506) (lf 5033517067)) (node (lf 59926403964965) (lf 136350985551916) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434513) (lf 990896932388569124) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323012656) (lf 8117306064141126238228) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 117108525670547) (lf 1335368) (lf 8117459208518689669180) (lf 117108525670547)) (node (lf 64325524299827) (lf 123151745351732) (lf 64325524299827) (lf 64325524299827)) (node (lf 12617996332616565440534) (lf 122607492825138) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599003) (lf 8117504222524730900500) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832378013) (lf 1080966172666970128) (lf 120954064568412) (lf 14832378013)) (node (lf 9224227824150620029082) (lf 138553095848026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766869) (lf 1004423676739420234) (lf 139103053766869) (lf 139103053766869)) (node (lf 1157563659344281824) (lf 882795694703280164) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 88859811084653856798556166) (lf 8265096193911231774748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 1004417075240370184) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 828737101985349640) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 882798992701292586) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 7748569353144496685098) (lf 155655)) (node (lf 100616656707719) (lf 94569274638376) (lf 100616656707719) (lf 100616656707719)) (node (lf 1477224663142137864) (lf 105012488142856) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 6912794663) (lf 936823494652854280) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3178861) (lf 846774593728774194) (lf 11476787339)) (node (lf 59927477723173) (lf 1080958476085690412) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223377) (lf 105014367256612) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 7231871355800711905300) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 14228676692) (lf 7748569363040101335100) (lf 1237015)) (node (lf 33538930286613) (lf 1080977167783411764) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134423) (lf 1004410481391730744) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 990873289130475540) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939732) (lf 14362001424) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064504349) (lf 138554572243056) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218653) (lf 945870277333106768) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293443) (lf 891802893421166628) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 936849882931986480) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1008898681950601256) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315529803) (lf 860290892853379092) (lf 7315529803) (lf 7315529803)) (node (lf 16712081577) (lf 8117396129536604045320) (lf 16712081577) (lf 16712081577))) (node (node (lf 5301985295) (lf 3408249) (lf 945853786067976242) (lf 5301985295)) (node (lf 131403384971407) (lf 6863008546213539004462) (lf 131403384971407) (lf 131403384971407)) (node (lf 102157552558725185994768402) (lf 105014501474342) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 81371645476884) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1515671) (lf 119859854393416) (lf 8117477227315245695044) (lf 1515671)) (node (lf 93696104730989123407855638) (lf 119858981978166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 936852082962071612) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 765702103854563364) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826971) (lf 963886874261880848) (lf 1826971) (lf 1826971)) (node (lf 138551150198956) (lf 1080987063388209224) (lf 138551150198956) (lf 138551150198956)) (node (lf 1827023) (lf 120954064461916) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 90167738990628) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 945863679390810160) (lf 13221666949)) (node (lf 32438747504683) (lf 8855392010868080934952) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465358) (lf 990873288258060308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 882780301540491272) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1204243) (lf 3441023) (lf 882806689282687032) (lf 1204243)) (node (lf 62125695639569) (lf 136351119769646) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 107764957872176) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 828743702544842772) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644179) (lf 11274616848) (lf 8117504250012521594950) (lf 3959644179)) (node (lf 66524279136297) (lf 9298239979323086733370) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 1004417079266902084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 7305712384087305895972) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 8043537106642709839900) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 8265123247394833252438) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 6125057697579801018376) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 7748515307749944885286) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3490139) (lf 114356457701424) (lf 1122313)) (node (lf 129205167055019) (lf 100067101294636) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 1004410480049553444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 6125057704176870785044) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 11678277678) (lf 990893080876646456) (lf 1220629)) (node (lf 837769598262853778) (lf 589876) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916741) (lf 860290894866645042) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 7453376399873705295892) (lf 17249018041) (lf 17249018041))) (node (node (lf 10478164982626875818004) (lf 426000) (lf 990902976481296458) (lf 10478164982626875818004)) (node (lf 103916399648939) (lf 119860995244116) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 1004418178912763974) (lf 8389402717) (lf 8389402717)) (node (lf 8658067569) (lf 7453331372673524531236) (lf 8658067569) (lf 8658067569))) (node (node (lf 8412490009117514285188) (lf 10469572636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1004392885984198664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 6936723444023752441864) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 93466273382442) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 990885383758381098) (lf 1138821)) (node (lf 8486322024707362447522) (lf 8264916056523206393896) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7181393995) (lf 122604674252808) (lf 7181393995) (lf 7181393995)) (node (lf 1892519) (lf 74774575710216) (lf 1892519) (lf 1892519))) (node (node (lf 13624500363) (lf 3408241) (lf 8117450195821876772914) (lf 13624500363)) (node (lf 11611234469) (lf 9298113870836938735660) (lf 11611234469) (lf 11611234469)) (node (lf 62127843385361) (lf 860285396503117862) (lf 62127843385361) (lf 62127843385361)) (node (lf 7718199347) (lf 6936741465019331723284) (lf 7718199347) (lf 7718199347))) (node (node (lf 1499287) (lf 14631329882) (lf 945859283089244220) (lf 1499287)) (node (lf 64325255864341) (lf 1135023662652096564) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 990896933730746424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 6789149506826970382372) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221207) (lf 16643981328) (lf 221207) (lf 221207)) (node (lf 68723570860061) (lf 1008919572671742024) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344028) (lf 114356994695248) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293449) (lf 8117477209723059650596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3490121) (lf 101162854842416) (lf 4630585349)) (node (lf 101716168335525) (lf 11274879016) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241787973) (lf 1004410478975811604) (lf 6241787973) (lf 6241787973)) (node (lf 136354878750888) (lf 7305757404690416893960) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 13892706439) (lf 3506553) (lf 7231970454783723536440) (lf 13892706439)) (node (lf 1071961176664260750) (lf 102266258800686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953392339) (lf 860288695306485802) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676543674628493180980) (lf 7305712375291212873748) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1220745) (lf 1008922875703066708) (lf 936856481880997956) (lf 1220745)) (node (lf 135802102669491) (lf 138550679928886) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 105015977803836) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606779068) (lf 846766893926055972) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564815) (lf 981902372551442448) (lf 1564815) (lf 1564815)) (node (lf 1564735) (lf 8265096221399022469198) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695200) (lf 666607514862911496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490077) (lf 882796790993518630) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 936857579513495600) (lf 4764803079)) (node (lf 58827831894059) (lf 9298275998224501112872) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858300559) (lf 122605479559188) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194605) (lf 7748542312855034740744) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570207763) (lf 100066497314832) (lf 891813888537444408) (lf 5570207763)) (node (lf 11216124826914660876304) (lf 9298167915131978907694) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 64327135158341) (lf 122608834625584) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 7453331363877431509012) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 1080956277062172688) (lf 945864780647383110) (lf 10537361547)) (node (lf 12416639145) (lf 14630469704) (lf 12416639145) (lf 12416639145)) (node (lf 6510321755) (lf 990899682979577924) (lf 6510321755) (lf 6510321755)) (node (lf 2056439) (lf 801730900873592868) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 5704851525) (lf 9150593986731289870426) (lf 5704851525) (lf 5704851525)) (node (lf 1892581) (lf 6789140484234552836104) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 7748569350945473429542) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 115456506216496) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 11543314476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 909832139095752740) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 6789140490831622602772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046450943836164) (lf 116561319460916) (lf 7674728343549600366652) (lf 10182981046450943836164)) (node (lf 8929061901273685835922) (lf 14630469684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832804037) (lf 936846585403932722) (lf 14832804037) (lf 14832804037)) (node (lf 8389615731) (lf 891794097328144404) (lf 8389615731) (lf 8389615731))) (node (node (lf 10478164998020239958036) (lf 123151745187856) (lf 945870278742392912) (lf 10478164998020239958036)) (node (lf 138001394393259) (lf 138552693194836) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820701) (lf 108858899685446) (lf 6241820701) (lf 6241820701)) (node (lf 8657969249) (lf 846766897684250660) (lf 8657969249) (lf 8657969249))) (node (node (lf 30239724216359) (lf 123155772080156) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486173319) (lf 122604673695752) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693637) (lf 8117315064743311228936) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 7231970447087142141994) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 936846584397054000) (lf 1138823)) (node (lf 1384489) (lf 95668786282536) (lf 1384489) (lf 1384489)) (node (lf 120410416439435) (lf 1004393986301149204) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781927) (lf 7748434226463977652232) (lf 16577781927) (lf 16577781927))) (node (node (lf 10470113412) (lf 3506545) (lf 8117459203021131530290) (lf 10470113412)) (node (lf 1433647) (lf 9298276000423524368428) (lf 1433647) (lf 1433647)) (node (lf 15034097870) (lf 1004406082137194534) (lf 15034097870) (lf 15034097870)) (node (lf 16846315699) (lf 828743699055116308) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 16107724912) (lf 7453376426261984362564) (lf 12282159239)) (node (lf 64324987297813) (lf 1080987063388209204) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950551) (lf 105015709433912) (lf 16711950551) (lf 16711950551)) (node (lf 68727329366077) (lf 747687705345048612) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319067) (lf 123151745351696) (lf 1319067) (lf 1319067)) (node (lf 68723570745373) (lf 1080980466318344264) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 115461539594322) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 8117504231320823922724) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122437) (lf 3391821) (lf 936852081955274800) (lf 1122437)) (node (lf 12416524455) (lf 119858042454056) (lf 12416524455) (lf 12416524455)) (node (lf 1495245659191197764) (lf 909832138022010900) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 7315742795) (lf 8117414143935113560072) (lf 7315742795) (lf 7315742795))) (node (node (lf 26940249612297) (lf 3391869) (lf 8117414170323392626744) (lf 26940249612297)) (node (lf 26941189365777) (lf 9297996778346138517550) (lf 26941189365777) (lf 26941189365777)) (node (lf 120410953375891) (lf 936842187357421610) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147495) (lf 801722105317441556) (lf 8121147495) (lf 8121147495))) (node (node (lf 1515681) (lf 981902379597906006) (lf 945863681672626244) (lf 1515681)) (node (lf 7010591510958326464662) (lf 116560715481146) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 122608163913788) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056891) (lf 936838887815643172) (lf 1056891) (lf 1056891))) (node (node (lf 2214830097) (lf 1008926169741606928) (lf 2214830097) (lf 2214830097)) (node (lf 1564859) (lf 9150593980134220103758) (lf 1564859) (lf 1564859)) (node (lf 17248821469) (lf 7231790284410349322248) (lf 17248821469) (lf 17248821469)) (node (lf 3440927) (lf 990883183661023270) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 108859436351536) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 819749693805723692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 860285396368900132) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 936823496532164616) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 113260637044752) (lf 909828287046959160) (lf 12013707411)) (node (lf 63225878470707) (lf 954863182198259764) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995510293) (lf 115461539381296) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 846758101591228436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111123) (lf 927836086473162768) (lf 108859436662854) (lf 14698111123)) (node (lf 136351858475176) (lf 16912449608) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 107764958199876) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 7305739405685070168100) (lf 2023663) (lf 2023663))) (node (node (lf 88253503491431971867082756) (lf 10469408796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125357547602052) (lf 105013293342740) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876131) (lf 7453223270889304653832) (lf 1876131) (lf 1876131)) (node (lf 3195179) (lf 945847188998209574) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11342520453) (lf 3473761) (lf 6936804531906789441586) (lf 11342520453)) (node (lf 33538393350187) (lf 119858310889516) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535523123217) (lf 1004417077119418404) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132323242064) (lf 7453223277486374420500) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10182981059645553156100) (lf 100066497462326) (lf 882808888842813500) (lf 10182981059645553156100)) (node (lf 64325255864371) (lf 16912449588) (lf 64325255864371) (lf 64325255864371)) (node (lf 990909030104334484) (lf 990896933328093234) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255135803) (lf 909808495837659156) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832345243) (lf 963870381587218448) (lf 990907373990936658) (lf 14832345243)) (node (lf 138001260044443) (lf 138552827412566) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890978005) (lf 1004417079669555274) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018097) (lf 7748515306650433257508) (lf 17249018097) (lf 17249018097))) (node (node (lf 30239724199943) (lf 954848888547246108) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575395639430) (lf 882780300131205128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 7674611221371986198536) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 7453367404769078444074) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 846777889042399280) (lf 1204363)) (node (lf 31339370061863) (lf 92363808997416) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173196812426) (lf 860285395295158292) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16711999657) (lf 6936804508817045258248) (lf 16711999657) (lf 16711999657))) (node (node (lf 11544002692) (lf 3309941) (lf 909824989048946738) (lf 11544002692)) (node (lf 91277957943850287122137102) (lf 95662343880750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16107962577) (lf 945860936248999974) (lf 16107962577) (lf 16107962577)) (node (lf 68727597867093) (lf 936830091722620948) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416376981) (lf 16913031292) (lf 891820485607211076) (lf 12416376981)) (node (lf 31339772796967) (lf 12214403126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843413) (lf 891817742196850748) (lf 1843413) (lf 1843413)) (node (lf 114852675792889672658288700) (lf 7231889378995314442276) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826977) (lf 963883575726948368) (lf 1826977) (lf 1826977)) (node (lf 139100906021037) (lf 1008923970718318664) (lf 139100906021037) (lf 139100906021037)) (node (lf 778319) (lf 122609640308818) (lf 778319) (lf 778319)) (node (lf 3195157) (lf 945846088949710884) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3408207) (lf 103361878130736) (lf 1220741)) (node (lf 11342749833) (lf 138549740404776) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 945860935041040404) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 7674728314962298044424) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750792) (lf 3506557) (lf 7453367412465659838520) (lf 10035389090457605750792)) (node (lf 62125695688721) (lf 117659421818926) (lf 62125695688721) (lf 62125695688721)) (node (lf 8043744303020015894674) (lf 93466273767466) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 7453313349478921994260) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 1135043458626453624) (lf 7674755370644922777670) (lf 1946378259)) (node (lf 9076653868811560468630) (lf 136351925076026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 909834883244310596) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 90167738499108) (lf 1007727) (lf 1007727))) (node (node (lf 15100813469) (lf 1135039055815114768) (lf 15100813469) (lf 15100813469)) (node (lf 581699) (lf 9298140914424935563348) (lf 581699) (lf 581699)) (node (lf 15101206689) (lf 7748299118475156291592) (lf 15101206689) (lf 15101206689)) (node (lf 3195173) (lf 7674674288259443916838) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 111057922768944) (lf 11208417415)) (node (lf 102815948431499) (lf 981879282806980652) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297862) (lf 860290893927120932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 945830696323792904) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 11275624488) (lf 936849884811231288) (lf 12013756563)) (node (lf 102816619585683) (lf 102259413696564) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544200348022960848916) (lf 7785406512) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1693423836756607032) (lf 7748515297854340235284) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 8043618171440365453450) (lf 95662343831568) (lf 936859780952752202) (lf 8043618171440365453450)) (node (lf 67623924883483) (lf 131955220676686) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725718605853) (lf 107759924928580) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 828752498637864996) (lf 1958079) (lf 1958079))) (node (node (lf 88255274414894044026257412) (lf 1008892084880834588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630151028807) (lf 666607518017028104) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892515) (lf 738665112927502344) (lf 1892515) (lf 1892515)) (node (lf 3457325) (lf 891806189405732906) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1171595) (lf 3162467) (lf 828760195219259442) (lf 1171595)) (node (lf 59927477723179) (lf 138550008840236) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510223433) (lf 990882084351082532) (lf 6510223433) (lf 6510223433)) (node (lf 13577380161132188794928) (lf 738671709997269012) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10537312389) (lf 1597512) (lf 891816087560699964) (lf 10537312389)) (node (lf 29140480991253) (lf 131948912115764) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 860290895269298232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 936830093601931284) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861589) (lf 1135009369000722448) (lf 12684861589) (lf 12684861589)) (node (lf 9224227824150619963546) (lf 131956428636256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733455517) (lf 111057922941002) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 7453376408669798318116) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 9298113862040845713436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 945830694914506760) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 846751500763267080) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 882798993238163498) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p40505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab41e8881d113d3f5e06692b69d133a247eb52dd8f46227a154c761055206ca96dc0ad0152009a1e8c3bd07a14b661dc86c5021e0cea8cac15923293f1e16082c3131913061e584c09d134b6474484db1f8d4b6626984cf1d0d4b5e2699132a5ab1db42b292bd25a706e443e81690f6320543d852d18dfe0dea7cecf9d1eee39cc2668f788b6716642d952cf8b4a168429252cd8c1e18ba965c65f0cba17a2964c3b9021e0cda963c14d004d4b160dc8565258716643b685af25831b5495fc875115322ac45452bd8b3206e42b285aea577183c315409f8bfa027a8bccf09227613448bc52b98e8e1d3c39552b7877a00cc079927307a1130634c84c0a56b1dcc3964fd79d163f5c2688fcaa567313c6cf84d11ac14ac68268ea709a241ba260c0e309814abe3b99213253a17a2956c3c90c8a17a21bec3b706f94aae0cb81a102754aa60cf81ad02754a9e94d92a5837a06840c352a381b2130a950c05704254a7e2d185a509794a7630b86130ec10b6e0e482daa53706f409d5299857e2b1a94bc3cb01b2130294ac6ff06f93e767ce8e7b099239f27cec4d709a23e72909c77324254a4e1e584c08f1f21bc3c75291821e0cf2947c3c70c1a0fd2946d12122521104898528b839a183c107429f81460a7a1bfc3b706fd4a261db86ff06fd4a1e322808f04dd4a162c3849ea5071d94350871e85630eec1585281855a49fe33586670bd149f60e3807d04ad49ee0e5829303d52076437881ca4f317f402481e8a4ef033c018831709a6478493ad1db01e51e8e43787a283d701040f55273903e1e9640987a4813f012404f52719cb6398c2678e42a4df17642ed870aa4db17442e9870aa35318648d4526b81d605a2934c659076a0afc051829c911f1d9c378864b0ab61c8433d88b71172223a933c5990ede12442d8473581221cd402d8026a40717b40169202a4cb0a4c81852638faa1ef2930c5fb1ef5497e79886751ee949763f7879ca4b748ac3b88760a4b31b8c3738760a4af01f412a525584b6097420f47ef91621fba929c1cb008a07a2928c2bd12b9493e92785f50be244f2927cf7b0bda3df2926c22704423c42925cf31043a3eba924d249225e17cc8ba52498bda17bc898524781c61312193c3b3064d20663c68818a48b17ec04f5243878e017405883f8a4830cb48d4523f804e46bc171833aa47b17ec91dc28f2473010404f5237810a106a91ac153029e106a919c5a5236248c6013814d03651f8e46287e29d0739ac10e8e82a45f21cc916c8b90f5148ae37d86f90bd1079e79b8fb3043a381a04fc1cb03cd026e04d800f013d08460e68210a453021420e51a9839a46a2913d067244b10ac82c52238c82107420c80210e0217a2726ce3f1cae10ac7265221828a14aa231c5a70162118a90fc085083d48762c0921b87461cca43cc87b10f1486601f80d3004d485e37b814b06c548561db8707242719743b052118b460edc3848760a41f1a6407182eaa41b0c0c26d80cd01e90f9e303805107cd482e0ed920980e2481e3df878d91661e32902c6630d09480e0e1920186260a1c0ef51ff809e01ca8fec6ff0ec147ee0c2809ca3f31dcc39551f78f02205a8fac71509b21aba8f9c16101e947c604a817102f206ca8f7c36d036547b63e488869113228c44451eb82f602528f4c31323cf1c5c35747858f0a227435751e58d9e046c19d51e389a6033c07a51e18bea0c5c0ef51df87861a2c06784aaa3bb03d48edc7c30f4322343d051d98cc21a128ebc663056147563fd88c5114907962fd81e4a3a7020c04a51d18c52473e37086e50ec1472e1e491caa39b183c11b833100be084a8e5c645011e1072069c0d501a606ca231c66d08c547261dd82aea307169c33684669e4b09fc792473582e205e404881b301a6460a399c7330e8a1cd28c1c1cd012e009c0b881792305471e82491c5885a410a8e1c5a708c520c68d681b2904b21bc4124821916220c23c0c781104120e644a88388fab22c43ea51c1885a41227fbc1110365213e31c86371fed208e3c2884e8fe71e143f947838f06208a8dfc3c509e60f521ebc3c50bfa0f5a8dec5f91ef91f5e1e285f907ad0aae1dd82aa8f971f2c45987d687b30f141ec47c991621f228ddc3c507ad46e63f887d991461f628dbc1cb03d546d606c84e9020946ce43b8797912a1e5a8d8c1150232009a8d7c1170226009a8d6c10d0216009a8d5c6fd02a615128d4c0630425469e40388c511694696242876f0b36028c0dd85b1234721dc3c4c7890f2e03028d0c0d705d5467e8cf8b2d068628f28cfc345069228aa8cec1cd054609a28cdc385166d466621a8e54a32f053c0a9841ea32346448cb907d05fa43828cbc30905e2428a8c8d083216a0bdc88641db8386076a8c6c1cd0bb60b8410a4ba7a31a46445d35189a312465c17883051e95465e84182f31ed146468c88f6f05e642228cac74d0e8a097c1bf518da31a0c2417883051ea1462e8c58309060a3cfa8c9c74d0e8a05441be519185ee0c347a1518f922e234c15f88e8974f2e9c8c6d18d05fa0c4c7a0518d9ec20be4840518b9e5a0c4c8174ba79ea641dc18090ba9333462c4d08ba7090e26624d0c47f090611ac4d0518b890212142378b8ea31341f47ac82f92169461e3a6874b230b016c8c1c05f0365460601f8104a2ff09fc14282871e31) (ReplayFast.packedGroup 6 0x196c14e536d808a46da9b5d19708cd4da63218270a6cf1c1c1bf53658dfa15e4398536381461964926536184b24ca40d19288a6630e3c998535f90e216b29aec04502754d6e2b593598ed20caa9abc2590e8a1d241bf81a326514d563a8837ea6a71dec2e14ff78b4a3fda9a8c82d10ed4d3e07f80f9004d4d362bf8524a697216c2805349a5c244ba9a3c2ab0562199c137534582864d0e0b5922d10e616b29a0c7c7103d4cfe0d4813aa67b1bdc205852aa67746bc19e5339868204ea99bc0a708914cd60e085c2a6231c242a44789837212441629267262221dc0c88788a6670f7435e81090a014cc60a1856b03724c3a997c10f06754c3632b930ca65b00fc04b532b8e0605541728380a65309648e453278e4223063d888c0a64b052c37b8364a647052c295532185be0cda98fc05704214abe957832aa63b183c108531b837e161c2e1531982a6151a98bc657088d4c56269912aa62718641fb531183724c4233fc15d0e12151a33cc67f0e7619e2988d267261f21cc916816aa61b0294223530b810a0272984c16b245e0caa983c65707ba1122982c03b24ed4c0e235840b07ba44fa980c3dd08094bfe92a8078a5fb051437884a30a514bee43c8896a5f3198c8e452f78cda472297ac60d0c5d4bce7008e0f09b636ba978c29303c91eb60db87aca5c317e41e947ad82d603143cb87aca5bf208c40d52af8e424a4644e8872a503011493bc5fb03d1495e4408870a4ab014c02a81b2a4a3002c3dc4885832a2212926c0c10cf622663cd8898a49717cc96f523f8de22252911c7690ad64bb2910c4cf1d35484e33182aca41b201c1b151f581c61a6417651f1801a006408251eb839a4aba39ac03f0e690aa61dd82a8a3d300fc8f851e1877248fa8d2c54f23490abe0e682ae91970ee494848c987764a02463d24d249516be3b685ae918b17b48fa48c38bea47a245cc3b725c122de37d9212853f0ed414f48b3858e4942458c1c324ed22ae31d925691470f2492a48958b36488243dc03123c121be01b91ea90cf0f249114815806648322d8c03700f1075e0e181d6853b0ed414e4253838e094a12bc1c704ad09560e3825488270f04209432b8b3216c2194c3b3065107fe0e281fe83fb07140fe41fb838a07ea192c3b306550b761d9832485430ed415041dd838607720ecc1c303b1077e0e181de8393072416e44a9878612a21f1c3bf07c50f961df83e487d30efc1f444a587861292256c3c30959129e1e184a68a57166c29544478b3e111a3dbc8150f6d1e6e40a879a832b21ec0ca47af90f61eba41dc87b1075211643d8844905f21ec433479990f61e62409c87b105d204640988108f8f204c3e3479190261e42005c86f001521ae437886a90a321bc4284893912a224a421c895108520b644a882c8fcf22543f347df912a1f7a42ac8ab10a91fe645587f890b722ac42d482b915620aa44ec8b9116d218e45c8862906f22e441b4809917220223fbc8b90fed1f7645c87dc910323144404787918a1e1a430c8c510c121664628858907b231441e4807918a201a3fdc8c50ff52236446889c901f22344074805911a2012419c8a310651fb645187ec900722cc40147eb91661faa43fc8b110fd1dfe458877e909322c4424474391921d0a442c8cb0e85220e46387429103230c3a145cd9102173243fc87f0b991eee44285cc8f73220c2e641958f7206523dbc7bb03291ece3db81948f0f1ecc0ca400b8f0e002a3bfc77f00151ea60dc85990b6221cc45c87a9028605a445b86f30e3e21c4462880706060d8a900c1c30bda4802977c04709ea0f621b0c3b106c10d8e1d8836286cb0ec41b245298b3614a227dc59d09f513fe2ce84fe89fb167427e45018b3a1402222c59f088911262cf844889570f0c25552ed8b3216ba2d5c5990b5516b62cc85aca5a30edc96852a1839a4a82956c1cf25594a561db9294a5470f2c95152618bf24982920c619248107ae0e581eaa4cf06ec933527d8c7649f291ac3c9246948de1e49236a48f1a64923521f8792487a90bc3b1242d07960e581e4a4530f2491443e7877e0f9a8ebc3bb23ad4bae02191baa35716048d551bd8bf646f28dfc047237d0ab61dd82ac85670eec15941e9839607a2233c5a708cd09a60e7826884db073c136426b839e09aa2a0c5a30a810f561e283d487a70f141e944218792108220dc3c9083510661e48418a34307448d044618b4e118222fc5a708bd11962d3846486730ee419c433d87720cf219fc3b9067d12f61e584bc87030edc1c0437b876e0dea1bcc3b706f1084e0e68212841f07341074215839a0852137c1cf04dd4676043919c85cf074417342eb83a20baa262c3cb098912fe1e584be841b073410643f7878e0fda287c5a50a1d0cde1dc833686770ee419d42ef83a20bba174c1d105d10bb60e882ec84e3073c13843f9878e0fe21fac3c707e90fc61e383f087e70f1c1f9441d8792107220fc3c9083d130e1e584c28a93168c2a445458b4615122a1c5a30a85151e2d18546a32f0f248cb45c38b42170a96cc35325b14a7e1e5929ea50f073c9435279839649e2907c1d1241d47961dc91e4a5d3010c3eb51cd839a4732973c05b04214b967aa84db1ec10abe10682130c260aba3dac7b5032905ce0b981b2a5c700cc1e8485f90f6217a3fec8ab0ff94b8612c8378a5bf)) (q (ReplayFast.packedGroup 6 0x52261db83bb182b021460a5487903e1e440395485a8f2076aa41c78f00e55206a2388c4a8ff1dfc3de81dca8fb176420e547b819e1a2c2545479a40e01caa3bc00b0f89265e4c989a1171e11c44cb547587720eeca39c61900c60852a38c5d9002e0852a37c017012d51b63868594a8d7112c8e554678a5a487aa2ec50328a701641fb544da4ea077a354c7c3111a1aa2a24c3b70772038c34c82eea88b17e4a2953399112194a653c52d0b25328e4c782b7158d324e1db83bb289d323602485fd07b131460798be9a5ba1ab20cecc8d17d23144a22823d047e324c0d5819d267132560c2872a991f06ac0ce813a991b328c65383b9076e4f2464787550e9a512464683b717d2314414983a4991b0ee41db93c9191e2fa462880450eaa1d341dd944d236e17441358ca3191a32540c1872b074d513665183b9076e4f24647944d191a51145f48c5103c649ec64acca70eaa0edc3a68c950e5a0bf438b835b15c951366538be918a21d543a6828d194651263968c9505fa327e38b8af69933021404b4c158c8a09c25f4d45d191e5124a228c9f04822fa40169467193217e40988c15289a51ac3e287a301e6131c1e9546b993e51141208be9005a085c0ee85f11945519e64f944504822fa401682170bee07743e287a30262519aa32c1812301513e0418268993f511410b94651932513c26384e709e6327c6538c1528b7033ca2d54698062512aa27c5f903560674a275465a88a085c2fb803503ba1f143d1946528cf3054a2680f309b6329aa32d44503a604bc12154638a06518630683f6a8bf1a3c06884a8a8bb511410b83b707720b9c90793c9018e327c60a8ca709a60c5ca2dc0310bea512e93a81dca88f22343e15445a88a3144a2583b9288e2b4aa22d455191e49e464c9447194e4a0460a944d0066136ca22868d28b30b6c3fa94578f4603caa2ac3b707720ba417385d3002207a2a22d4450606323aa29c03d237551361db83b9018e03341738c8ea88f511c375944ca88f51340d5819d0a42511c64c85f9289f0f649cc80470275511ea238c93289a14845758ca7289e314426d8c15025e2fa41148a1ca8a346cca0d544fa89a1bac94081ab033a17ec0f4803b02755136a2383b915ea0d5c64983471439512ea228c8f28930c046535447a88a323c653830305ee30540988c92a88b0edc1dc82e905ce4f242e98011182a07a4653831718a14f5e32c93d687630ec43798880a8872b9c1c48b32a6834d040ed54418bb60fd425c543f839e073415644b98972143a9b7c69726dd50f65948b1f091a25d2a1dc967090e2bc2a1ccec121c20c5c7ac54378d4243829d5c02725b64eaaa1ac03103ad469615f91a4a86706dc0b55431a3920ac412e82050bd150be35c86d4a6e7029c9b953d1837602949e885b290bb029442e8859108621c4224873b283550b601682290bea0c34039942ba40e0772a14c15d0e1215129e3c769278d509e0a186f306c550961cf9288a8471b3419f54218ed21544195541f8a9e102c236915aa30f1d248c382b0a83b06ec23d9392a83706ec24685b2a8331af4084832890171ff440554179eda38e4113903ca64f15cc99354158bee0f42993c38f264d486604181cf2431504e0dc81450aa64c3e98792eca823046c287540f8de24abaa06c6b90db1502e07080dd036528062b385690a9e28024ffc5670ad215844ff5409876e05440d954078af6170aa02c15106fd500e28f83d8a8031d1434253ff8cda02c423253bb82124eea992c24726494ff69e48ba6a7f7020c136537d87424df29fccb8116aa11cc5b053238dee4c8a4c9c46d090e11fc4c9529582a24a529c6c1450ab249aa1b2c6f706c918ce0db8767271918c631885cf0c654fde0db848727eb468c9ad538382a24e0a451c66d25ee02c415888a3040608141fb84668fff042435e81950ffe0c9a9f9c0ad04160ac29f8c0fb0206009a9f7c03701294f4e9e9815705cd4fb602681fea7d704040c353e989324ebe33693aea7cf4bdc24c53e585564f8e0d4833ea7a7483c9e982e8a7c3004404c53df8c8609ba9eec4990b854f6e24f9036a7b31bc439053d7857e19ea9eac3011c1d4f4e34b8544a7a3111c9e7c84310ed4f3619b86c905d94f2e1699216a793035c17353c7a5da4f16948871e959702940518acaa787131427b52af8ed24aba9e0d2db05614efe1e583c90a854ebe05882b086cb091c93493af06c94ef60a88186a7771af4193534ba6962102442c1090d7a22129dcc15703654ede3a287490a8e4ed60d191c2a76703ac78053b1918205aa9d7c8090fc94c9e0a186f3264e05aa9d6c03f01291ea62b587a8a757096c8e453a98346151a9d2c201055a0aac3ab93a4a74f080415893a583520cf20a3c14706c54e8e12c92f781624bda9d0c7550e614e7e0df9352a73b1c1c130837ea6e30edc9b8539b807249540135399807a0f529cbc0610a1618541fb5227a44e41129c3c25f270d4d2677f917509b64d229cac86310e54e4e05280c0a7234d041e8538fa0ce0a1c79b538d8c964d8a98dc77526354e2e3b99204a7130444287538785be009a9c2c5fb0c5d4e0e12c9288a70305340a78026913301b433c889901894dfe431883ea6fb0544944537b829a03f40c3537984664b329bbc6c70ec14dd620593738cb6111a9b8c70306fa4dbe3498760853b) (q (ReplayFast.packedGroup 6 0x2a64a258c5299af135c608803f19ad51262678c869a3f0ee45694cd782fe46d25f6cd1f17d93156066803328b12fb662b8bed1822335c0ce831f076e0ee41dd82f118be05fc1d2829118a6315414c8aa899af30440ce831f2892034466b8c78a89330440ce831f289231e434782db0fea1fbc428889b0956321c29386af0e1a156c63e818109e2164aa24c19d063e335e1dc84e916452fb65f68c56992b1834a2e4bed833a0c7c62a821f05ea00cc06680f30f3e200c1a5488b8b920b6a077c0ef17da335ca248c7918c60edc1dc83bb05ce4f2417480c7003e30442ed86870bc2174c1388c8718a6525464a83a9074e06144458c7d0e2a320264acc8718f2318c6088755076e1d34386888b192a0e92445c4d104e6320431c94a31116227c32986a70ce21b4c31454a389a2214425585270856487c6375495876e17841dd827118a6321c608819d18be0c54a51944b8532315266bc19d076e0ee41dd94ab05ce0ba4a2a801f0bc2174c1388cd7189a32f493d8d3319ba0a646a4823d1a2d35261dd83071539335e1db83b905d2174c93d94ab19ae0ee41db82e90ba617841dd82e7003e09c4a2594950eaa1d3439694b11a9232c2a58c30f033a2bdc38b94b105323312a58c30f29470eec54e5495833a1d543a683bb183249ec3968c2718360c24a4a544ba8aa52aca25823d1845512e1db83b905d2174ca2a944b19ad525638b82991549512e93d87550e9a1cb46a4823d19fd352618a8c9e99af36a4a558c491a92344c1878cd6a3e70a3c6494cd7833a0edc1dc83bb05d21784a4e8cb919ae336a6a4c23d28a934a63e481fc99af0a6454e4bed97da17cc2f68d5697db35742f78da881df03bc2fb8be98bea3572077d4ab1a922fb40ce80ef0da62fa46948cd71b2f086466e4d29876e0ee418882e7294e34cc0c294951b51335ea248d29294600d4a254be9806a51241db83b909b60c5c5f481dd0f8a1f0c3d1888d0d5a1a1c17780c723e6529a5f4c31709b600d40ce81c504322fa413994b110f52fa604d8cd702c21a2c5f491e29a5313446cd40efa89203bc26884db1b3503be01a80ef1a52365c18b81dd0f8a1e8ca5a816101ed52de00b8098a96b0edc1dc94a705cd365e69480352946365ca2554a78022007c04b4d978616345a694d4a7033903be1dc8d2906ae528c01a819d042e090466e8c0b009a03bc0ed827304ea324c65e40ef877a06740e283b707721ef43e2877f0f4601ec077816105ce004404b4d29876e0ee4694868705d1364e10e81dc9a530ee41ab8317006a51241db821703ba52d43e1888d0d5e1c346cb88c3118a34a46c9818507512fb61db83b905d22fb461186eb18361784a4e8c190ba6176c01a819d043209d40ed87c10fda18a433894a497db512461f8035033a0edc1dc821b17da309c18281dd0f861f0444687ed189a133c34582e705d21ab4008801f0bb617842e986d3293a02643148c1904e619c4a528c1a97db51240ce821b068230fc01a8c4d17da133c34581dd0f861f0444687ed0d5e306c0ce821b077652dc649809b1832061414c827509ee2952a5bc19d04e60a4460c8c490532192c16554b5862e52bc0ee54a183b652843e254b38802527aa58d4af19ad3526a558d49185552be26994ad819e49d28f3c4d30d16479a6a4ccc728923524a578273295952be6498cb304ea52b64588d5ca9570edc1dc93c8849f07e4127887ea9530774a53c2190436330aa52c299059552761db83bb2921525621a8da4a8eb192c9264d6d889612626b4c299198d343e141827d1955333615b8ac497db0c3418b8c2297c71a143144811819e478c357855f095506760ce83b907764ba494582330472343c408949d294a2fb401a802f17c52fb61dc83bb0c1e085400b800d251608cc5f68ccd012d347e2f78c80999b060463e843519012fb65f682f3292a33ea5f6c5f707720eec307821500964a2c10b823928ea07743e2878f1a3e33345f683fd00e5347e2fb83b907764a2c10b81dd0c1e085400b800d1a3e09cc140827528e232c40bf809c9a3f1f0c40787c50f1e0ee41dd860f042a005c025800d2516085ca3a94a7012e01cc0c0816102fe0ff46b48d1f07361c6c6b654a787720eec9458239181552964088d5ca947033ca248d9aa9330ff48ff481187720eec9458237047220446474c03a3fe206640c83d09023343c1dc83bb0c1e085400b800d2516085c11c82331022318c6018c078302025a601c5f517ea00b418681dd0f86203c00b800d1a9e026404b827302c205fca538d1a90230ee41dd860f042a005c025800d2516085c11b8239046651d4a51881109aa31f460194991ad120462f98c07005e52941e8881f0f8e20441db83b90132025c139816102fe076c9fe8c5f18fa529e38c839aa94b0ff46b484351ad9301e6018435180d528e1dc83bb0c1e085400c800d030213c408254a18f1e01baa4fc02f07a220640384d0f87720eec3078215002e003494582371a06025c1dc83bb251608dca4e81811a1e10d4689549d87720eec94582370472323a9aed35d236d51c61db83b9077609aca388268881b16d424d400b881a002aa4dc2bf157952661fe942c9faf136c7eb5497a7220772a4ac3b707720eec17482e70bb6006410a549384e20a52a48c08304e1523e0c28294a91b16d424f5483809e520aa45c04f290d) (ReplayFast.packedGroup 6 0x22a436e4da98b4a168c66b4d9b86ce0e926cbc0f31b074b74357429d814e0a726b4c5a30b4e48da6aec3a30e61348e35d92c49a3f4bec33e4d0f831616ca67cc29903f933ce2d285a319db036425f4cd78796491a65cc31703b9321e02c83f298fb1c240ae837e98df018c98945af8b32158c34f85af18d34afc36c4c578ee647f2629c34f06793126066868d060603cc92e81c8988b01440fe4c3f8c5a18bc3309258986f183c52a4c3198620c041818dac986336c418b8dcc98571bf42a04c118bb20842605c645083d2fa6338849e97af04dc09381b2963b162c0a9859495bf162c2ca8ad782a61522558c31d05d529a6003807294ab0cb410946058dfe1cb2300c32d05d5171e3258b96875f515c42942d78d9e5042124c5d10b9e112c1fa81f9802e10720fbc03503bd07d610c81da83e72fb407781f303ee07d42fb80350b8e07e46738c6f0f8a1e8c6738c1f098e03cc07b8c1f019e33cc0b18a5483f317dc01a83bd098e0edc1248c4d1a66033463787bd0f8e2b7468f835b03f232f2124c19d076e0eec1248c27182230641ad8c53153509262fb8035019a092493a8ade8493033434685f7006a31bc3de87c50f861fbc3d1888d039220541c786ae83eb07dc0f98bed01de0ebc2e38035098e0edc0fa86010f8a1e8c1248185074a0ea4139870d05ae067468f831f049a308a16bc5f70c021f044448c57195909263aa83b70e9a092439583a902c20b5c07a46018bee00d4a54819c875f2fb40fb81f301de07d41a085f7006a0ef4263819d038a0ebc2e38a69183e2f5c60c8c49189a09f431c868d03be1ef43e1887f111a181430086af0d5a1c3c3898a6d9102229436e4a698b8e07d42638a690bee00d45368ab1049a077a558c1f5190e32e2536c1f50bee00d41268d0f03bd29a62e38035033a07146568cf919f609f443d94af19e610d452ac4e519ed171e66b8c1f062e33ea16bc0cd15ae33e2124c249188907de0f984c717da03bc6758c2b00620bfc06681f703ea32cc5f48d5704fa51320fbcceb18560bfc0188d1b03ee2fa463741f799d630ac06682ff0062131c93a41f385ae07cc0fb8c2a85ab007c04c424f8bea1a340ee82db04971fbc3de41f797da03bc67582ff07762a740fa8cb31ad206720f9c2d717da03bc0f98c6903e607dc26b84d5189907de0f981f70496136c6d284db09a2033417f81f70bee00d41de819d038a1d7c0d78185049e07743de8d9b05aa04e4605804d0efe01f46c1852d28ce48dc2c685e10b6a12f4281846485ab06741dc83bb1a2e0c7c54c829919b9093e6cb819c849706746228cd7189a092c10c8c1a8497133c61f85f7006a06740ee824b0f7a171c2ff8607104230c428183f107ee10fc00c84bf0a4e14b461b807d0825092e2fb8035077a06740e2868d0602133c0ee8c3f0f7a21fc31a863b28ce30da124c435189107de0fa8c1909b632f20f9c1f503e630640fa8cad05fe2baa0fac291192507ce0f9819d183e33ec18b83bb19820a6455041f383ee335c0f98cd70bee00d41de824f04ea33720f9c0cd0bee00d41de819d038a0edc1dd868d049a21ec0ee827314d207cc0fa81ef156209241259250849b033493a41f799ae17dc01a83bd18fa2c74534819d076e0eec5368a5505aa09340fb4cd786020bfc6264b1d84fa31220fbc5f7006a0ef40e281ef03ee51fa534c3b707720eec58e8aab048e29a2643c27519b531f6139824e954b0344552424f83be093c3de4ad7886a33da552c68f09550b5e5f680ef154a339c68d8c27077a00d42fb82ff15be1ef469782d70856348ca44824f19610b5e61384db1a65093e0ce81c5076e0ee41dd8ad715c22a8416b824e95bf06740ee8219198907e60ce81c5076e0eec16b8a9d03f207dc3dd877f0c6a01ec1384aa597da03bc56f8c2b01de33ac17c819d076e0eec5528cb306b635a454d4aa5819a00c417c87550e9a5224a4e8d3d1aae18d41e085f118de1ef43e387ef0e5a2a9263cc31f06992a960ce81c50776357434687170f760b6c0fc8aa498e700240e44c6f833a07740ef821904e609ec6498caa98a70a6460d4adf876e2b7c6378c1f05f22b841ad8c5298df0c445754adf95be31a660f84db19f5315e67c86390ca610c4338948d19d92b7e56f8c5309b6315a076c7c50f4603b262bcc57085636a262bccbd2912360a629cc191823522461b842b18912b7e17c835b076e0f3c56f4bed81de315c6348bed1822317c17d8c63033a0edc1dd8c6f18a60d6c6394bed81de318c5f6813118b531cea258a9a98df5224637842b190131a60778c6318ae2fb462d8c6918f21a3c66b83b7190204c46088c7318fa0ea2639cc810bde1c34643830328921aba634c755076e1d346348c11007e05fc06c83a9020a13b43954c6999ae517444f8c870d1a0c0c6348c7298fb061421a8c7ca8bb1e8c64383b7060620546348161074931ce2f983b70d5e1c341d5818518fa23146404c698d1a17cc01983bd033a07141488c8118a618e4a2488c518fa51743dd8607086210ac6348c7318de112c042852d0835517606694578f4a03caa24c033019a515c44f4cd7a89231e42638cd718fa061464384db182203648c0544989a204c46084bed97da315ca248c5f05e20674a2cc31f1a3d512662b944918f2067418f83b707720eec66b8c7d030a321c1d282f70522)))) (q (q (ReplayFast.packedGroup 6 0x563415e958a881b3e6c17b8f4a857b174c3ab82bd0c4a08e42068a592ad256849d2833d06720d9c08982ec857b0af452c866d0c62558428d812f2b0639d47ab830f1f11562e2fd958aab4355e453e55859eaa56146e7559f82ea0252aaed2612aba377aacec75f0eba19b49478017015a47be03087cba68e47bc15541fd8f9607f2412c7d1104a0f9aacdc66d093156661988212ab1b17ecac65597a9be0eb2acac4ef25c1564e228806307e956469148f90ab1b562c1209558ab1755a43368a592ab2173c2fc862514fa563cac686752b16126492f851907e1562e33a958f2ad219b424e925f1f360fc4351958aab1b5564ac7862514fa173c9308ddf2b1a3e9c1fe86a31f0e29cc28883f0ab1f54044aa558d933212747cc558b8a2a29caac4cf7108563dfaac3cde107fa3e2292fcdd924be4c061fe8f80881b55a4336840c90b30f74980850110b220a27aec063251d10367af86751eb23d842068f5d29be1c5453f558587fa3d5aac1ca7114de0f7453a5351a6a216caa59c0b9296556060158dd2915b20b4456557f86da022c9a3557d86da09baabdc76d2acd55e61a28a66aaef1d7c3ae82eb05d20da406d81b2aaeb06e4ab35573835246b404182aaaae3066c0bd91d3055555be1ee8500857b281c15e8a52aadb1aec36c556b814a02f2679c66d09352a3e3a887492ad208041528a8f0e56061404a83a5003e02046794a8f854a1d443ae87490eae0e9c1d6815102f655ac1544a8d94ba2a3c3508a8caad7551c1c0556994a60afc4a9554b830a026aa9dd54b2a75559e96e85b2aacb08046295551889a472a6d8cdb10b65552e3a887490e5a5544aa555638d761b727c7cf8f1ef210b47b94f8f885610d47c74db190ea1aec6d85551850a29ec1429550aa9717ecaa5556180b24a3aaafc2c11475552e2fc954a951711ec545554b8ba2552aaacc953058e281aaa9d2bf0b6555463258a7eaa771d443a495530e5a55642fd8f5f1f4e0c24aa8953b2ab70b144b355519ebe55447d355598ea21d24396955b2aa654ecaa982c52ab155761fe8f8694db1aec536555b8ea21d2439695550bf63e9c312955a912322a4448555b94fe29f43508a58aab326441c98966aaaf21dc4498676aaab1bac31855538bf63db2aa8c30914b1553e52c954d94d60e2453f554b9ec610ac2188f672a823da2aa4c08301312a5e35286a3152d551e06d82eaaa8b377caa1c037013155062269228aa7f28fc1c98a1caa7b01641fa553b970e0e4c5795539808a4912a6bc0cd29ad54de15293faaa6b022c1365533854a09aaa98c5d30b9e0cb452a801905dd52860a680e48e6b073439a5431805a5282989c4d326254eaea1f93aaa80349fca1847ff8b3a1ffa9b1c7512801478615f936291330b1c44c45e58bca4782353c5ed0d4d479e18a91e6849f0c0412745af8eca16baa07c551281d217623b885ca7a311ec9e84633891218ca3d4c3890f5153e606f94f8a9eb06e4a7a54e78376539aa66c0312999315e1db8c56a30f02b48c35375814e4dd299ec14b26794c1e23a9306a5fb156497e5505822e5412629c10f18a512e636384b8a84f0e3ca135383873e4e0aa03c1bf280d4d6e0dc935a9157071c455487b838621eaa89c03b2a2546ae2d191aaaa5f0e9ca96c3ad02a20e02a95c043261554a62fe927aa9b3134ca6c55278a5a107aa92c04503060412a91c0d302095486304860b0ec131e610d82f318f10c9e35d8326aa3f17ec121551d8af64e7aa8dc0832a3301fc8e4551786564f3c2245515803e00440be8096aa2708fc922551182a61512a87c30b061e3782a86c7570ea21a6c965550b80c20fcaa20c019022a5102a84c61107e9541e02e81b2937311fc241848113715416103833caa072d7423b8b50888b029423d8444aa030b1453754ff819a4772a7ed4fd05fe0c5c85154fd9e020c047584eaf9d5e0c0417f8ef09d5f3abc18b909aa9f7447c890871522394c1611f9304a9430874a5054f9834e0694a7bd36f05d953d62a992eca9e753cc21a842b220553ce879842d21d953c6322808f0b02107aa77c23d03c953b677e8f97062e45caa75c6650bd153a62e181970336151c3a891c2a9cf0afc05184912346499aa72c0a508fa195c22454e3811a14d420f54e1810609baa6fc7490ea21caa9dcc5a3277153762a79266a9b71db4a0654d980620c5c98954d78d1a0b6a62cc31706063162a6ac17f01060a449d654d3819a0bfc95b51dd806247740ee54d1851a4722a67c8591149533618581dca9971db4a0954c9846201e2931c1c310f6498c45554c784b25092a62c04103d1530e41287c4a98300ac8ff54bf862e511aa5ec3a10e5d52ee06b8104a973476ca5454b58b42169c24b54b181da077aa57c17f275952ae01b8083012d1ab626986aca88f033c26980f28f3f511c0ee478d8f1a1e7aa54c03101e5525e01a9496a94705fc8c0549d865a0ba2a4ac18128ff16842d1945d89e21632a26c63710fd512e0bf83ac99e70bac1c046a78e2a1a9a5e2c6a3178913b62768cf2a5f74bec33d544981ae0bb20fbc5f703ed504636a88839152220a1f2c0510c0e0f92989c68b1b06478a3a5c4ef0e954b7695f86dca4bb058492e474b8ea61d2c2d085a30b161634962c1850e5949d62f084c4a4bb1c342c85247802e02521ebc04907ad47f639d832a9b63) (q (ReplayFast.packedGroup 6 0x580e4c582b715852dee53983cf0ea219543ab85190b6a29d41ee934b223a299c2aa856f069e4cbc53b89cd0982544226fc5ad0caa1d5c43a887110aa20f499b937507b60f745bd8b750afa1604088850f16da27cc25083cf01d6137aafcc7692bf1580654e82b712cd57fe28a8a74abfb29bcafdc47314e1549606b84f12a49483605981b298d306e44a148b58eda1a8c2b08c68831322d40c4920cabf3159c2d555f78d461a8452555f18eda1a84af855f58de60ec445a9282abe71aec3b69574abe316acacbc87510e622a444e9596abdf021c13642b594fe2b2415a8a3e97572eac5cd86a3160157b699e95eba6fe4dd2af4c5490342143aaeec2832bb9577e08495deabcf11acaf2c0a7269704249a548c18e3e23040b4530395762ae455f93031581578e563869f157957863528af4abbf11ac9a555dda01609d47cc534b87ba1af49a555db89ca1522207c40f10fd2a06540847f08d62a22542c0cf23b92a06542846d150131a663485aaabb30f3c89855d7837236c2aeac4a322dd574e2c09318aba325ac236896eab9f0d9c13555cd8cc2125aae5c76d0b65572600f80190165571eae395c912a60ad44ae55c9928e571eae382c10576294aae3ca07056e285aae2c11b067d570e2b285acab8315242728594aae70e54ab955bf915255b2adec10909fd54de24d94fca5a74b4c1954957892211e44ab54fda9fa3e6c73c83031e9530c66189536aaaf122caab4825904a1b5aaddc7690ac64bb29a5d34b089156e6916816caad30ae4ab44407879e101aadbc5470a82055c949443d879e15bc21e55b58ede16caad2c76f0b553abe75795a4ab67064c22455b1857255a453d41b58bae06d2a15d42b00dd2a3e5478e56aaaf1dbcaab85b2ab1b037c0d95431809a50c2abbc60707d14f8614c88aaa67305740aa84c2a58f046c19e4829889220f441451b3806a0772694cd290f790fe653883f914e931164b889a388ee2c1a418c48d0eda220a1fcc3dd29c90af699c87c0836b06d415c866d0932175415e9559036a46cc1fc82b905020a0c13a8075188a19b4acf89a310610fe613a828305020ae43368499057219b4acf89a307f146ce0da82b90cda567c15e827505060a04aac85d5058a260c23a91b300ea311424c8831806e1d7c3ae910b2016020c153886f106146ce336898308ea12641fcc5cf1cae442c80582a50bf20fe4547d12f07fa45220daca7b036a55643ab95692b1e55945474c45806e020496393ee951f55a433695b100ce299c3128a7d0ed61aec4a98a71014a220c53c851914ea042442c4883837616cc388d1b301791b5e3038c44836b29ecab4866d0932563cab4866d2b62556415e81d30ba606d41218625040229f453383b30d762964ad094390dae00fc54741b5ab1e55a433695b12ab20af42e985d106820d5453e8237036a0d3c5338a5907661aec36b958d29fa55dc17580a927c11b5e3b587510e9219543968a7f0d4244346c791750dae1c4444141b58ed60d04ab4866d2b621d7c3ae81b50332066c15594e1010647a4ad98a670d76559c0e08a78ab671d443a48757067e29641b3872d14fe1a847808311221956c6247847512ad40068608e2507fa432a6fbcff920020ff46fb55ab81be0da23f5c7eb0f7e076a9ecc14527624f62618c1d31862371417f8e1cab47218499e559b81d605b60b6818902dd566635087670f561ebc45488bf2b2f4a0c39e86d6ab2700c40ed5591895e50a296ac0eb25a956363af875d02fe4eb408f80a9010206caab9c56b26b648bc0b75559929e556453d47a98ed21ea2ab8c3f5015a0aaaa9dd55d00c619b4a8452618a92163a161c975068a259a15ed53b057a0b0cad180370baa1d7c3ae82b9047247bcab895732b35497e16289848f970b144c742c385860af42e885cf2b46547c2fc85fb0f96564c92f959727f6563292fc5fb0bf2174433695aa8f9717ec2fc85d124be49842e8866d054a566421884232b210ae63e582c505722572ad7c05f0425568e4a782bcab1b5634acc83fd2b4556b6115821f1b8d56ae24a92290b6a3e3aa07c651281d56a627783d4ab4f0c0c73455a59f1239d41818f46ab3356647bd55a39e4209e47c3559f96a60b144c0559d8102567a7e3c0850131253e4a78fc7058a251a161c1390585566e0d980a9013149862fc85d127f65634921959724c21004accc2791e3d565e5a982b9157149869308ddf08023e62abfc15d07013e3e7c78f911ef610a47d1555d80c608425afcb5f08e62dfa4afc05f2b310b0e2fd82bd058654ea1fcc66d2afe0fe2161c95f0586566c3e5495f85860b1415c85d10b9e565c337895f08a2193caae5597ab360b0aac6cddf04f237228ded1bd08023782a9bcc311bc1497ea9b92439f3209e479142c385861f2c336894f16a617e411b958d2486567498089a3a4be11ac4d1558d8cda2664ac693019bb24c047ba525f88ee2d7a161c5f905860ae4162894712ba08dc3368981130611d47cc925f2b1b5674abfd28f001a55c2aafc6a118d216ca5e2c6a11789490e0df85b92b2d47be0d1957f05553336030850b07ed0da61b482ec8f9733344c643f98f960fe24a7d55f1f8e253a1fcc66d0ebe1d741fc9243002e47ba3e5c66d0ebe1d742859509002e02b43e5558b8a2a2612ac1c7650d421b62923c00d248d0af653d85fb2a76) (ReplayFast.packedGroup 6 0x2cfe1c38b3ead030e1c599558d8ebe1d7406d958c9abb1d443a485871ab908ee11d8231067959feaab8af6846b0cec11a833eacfb022cb355351a6a21012aabc64b2aad59ee4f78b3b071e2e0ab3cd0a305f23e6ab3bcf6921060c0488652af8c964aba7a7ce7f06063d3ab36d66d15e559d65798b3d070e27c2b39c76d16fd3ad61808eb4ace31d44148837d2cd5482e016920aa41300b490481d6acdf0e545c4566d970e0e544f8566b8c7e09c2b34c5f92c29599e30883f0accb42ec75c830320ed575eaeb8af0acc73bcc77f842b1db959863a887490e591796a8285e4acbf23fc2358902acbb23b448d86a1123d596e34f913aabaf1db456995d713ad19be3af87510eba1d24a9096150ba219bab2cc9e716ae565c5a8565795e22bbca6589d696b32d2c5b28b2326962d6256cc6b915b1440688590ef08564402b2ad0df2182594e21590d2ac9b59345c0564b95862dc45ae80a72c952cb65aa8b7516c24d2c59651eb8ebe1d443ae874923d5594631e841cac9f1b7cab7c6a31645343e35c83dd0892210441e885b10e2343cab7564d958e2d545ba8b6116f62cb2b25cb5d16a24d2c59456498ebe1d74b23c08100fe06cab22c48708da252ab1cc00d001e02cab10c05d07e956ce35c83dd2b661402a67c63f04d9348e16993ba86c31a8c69141b5ac4206d41b094ceaae7022c0d951eba53a08527fac1b92ae50d86b1081890eae198cb1c8ca30a3247ac629834f036a197432f8757021e0cecb0582d12c3a198c0c495dd0cc21d443a4865506c223a44ae8abb157e17a423b80a50d720f741708449153a2abc420883f070a216c404956f242e063c56083630de62b242bc91ab074a1cba1b0c757021e0cecb0e8189036a0d847fa51eb8a32198caee86610caa47ac4ae8aa91576581c55f51eb8cc657743308655056e260c4ba95e7130d0d8632e865f0eae4cbcb0582d103da19843af87510eba195415b898311a6029c8f582e112ce25ec1c2824705421f94404921706c226240a191ab128558961a289749feb197432f8663031206d415b899111a6259c2f483930d420b84b1283a712f6091c7fa5639836a198c0c4865d27f619844cb86812c71590e1418ff2ac832ba45738b7b15d958fe0b8809cac7b0bb419f563b8c7a48a2b1cc1eb248558de273869aac6b27a423589e6ac672d642358b4aac63264c489562f839e0744486957f11f158aeb0e88f2ac5311b42d6562790160d82976c6a10eda4bb2984c5692611224644886deac4b18fc13555698ce255a29a3c017015a4d1ab09c46f08164572679c66319e5583e13c8f1cac1b0a941c055fd8afe583a9f2d5cb0d724b721fcc1cf039a07449f241898312584c31383f8abf71d5ca8291e502365424b05850e87f30fe4ae355bf9bda089c789557988e60f74abc85b2ab1f1824316418994fa062428f96130cc2062428a83f90caa29e45378a750eda57ec5298a7112a60f74a9a9579a79e4cda7c0c3dd1f020c348a554cf8cbe18ba5bdc0a708e64d2a0c4c18914f91fe6a7e8c3107fe3aba18cc6b92b1e1a8ca6786da856b0d3c997813b01ae51920c4d613056a06241fc866114de29cc52c86a30a32197c1f881b514e229d44a983dd08ee452c1e9846914a629c40538b7a856b584c32f81b50c5d062653e8a7914b20c64b098a730cbe198432e83f9036a1d5c15a83412af258749978a5311ca29c4168960b0bd20b845358189235629dc2a6933d08da57aa0c4ca6b0d4629fcaa685630de64a0c0c493c6856b0ad4b098a73063206d4351866114e21fe453386bb08da22d2a9ac1bb08f616ca3fcc8e30cbe197447285e90cc21d5c087834f0676582c170962523561064b0690d8856b584c53983190cc20ad4b158a672bfa1aec45a42b594e658ac1fc876d0cbe198432e81b50ea2294c47188e514e217a4afe82b50ac222d42d586b910e229d441e962926ea29da15ad62b056a158caf883832a6a553218cd61314e60fe40da962f14b2197c32e87510eae0c641a09579265e5874a8288e5139a314c2f49627231a4b540a18a6a86330c644e686a30eda56fc95e43198cbe19743a88757021e0d3c19d961d05a22734351876d01d64af443a88e50ff217a4b138318ac5f2964b15962f139956fe43a95bf14cd58be351876d2c324af2b16c8a90dbd58ae1a48a06ac27584c53d4a5f8bb617843374a5b94b6102c52f560dac1a29c2b14c4b52355589e1c183872a6a29aab12c3a72a9a42eab11c33b0672045c108553585c20deca9a837c918315c446055978eca565ab10c1b52c29587e0888524ab2f06e4acb526b82860e1c935561d839a074419c561b8c7e4feab0cd2bf0dbd565e1ca856b0d424bb6acb92ecac2f43842da90e6ac2b182431456138ce20fe4ab454eb8cd253aab04c47726950fe61fc866314f50fe6b04852307f158461ca89ccac1f12c4a8856098cc619ac0da8628a46346b4918558f821255ba1fcc3f914f1199e101806487f319b4538958f12a61dbca0d8871107a53941ed83f90caa4f440da866b0cce58243ab81110a1e12d4b06c40b14ed58264719608ac1707441e586990bd1582647285e8ac0b1af408487510eae216c3fe9604ac0f11dc052934aac0b13fc9dd84a105a21a6a36fc6df0e721b6aaf1d5e31591577655c82b71301490eaee9242836b06d433186232b8d))) (q (ReplayFast.packedGroup 6 0x25e65b681bb15ea46044f9856501d616b4438887707a620f43cb8edd12f211224d6cb6d03762bd45c487690d4a158ca9a93d1133621dc20483d307b61e5c946897987fa02f205dc66112f202ec33089ad0caa4ecc28a957516d21a8c87049ad95d22bc4569876d08f606ec6d849798cc219740da87510e9219543ab8af51232246c5c087af2596264c0dd85152882437c5aa8b61158e25e44d683a324521cc4869842d09bd26b65b68af5230227cc0758ec092f32db457a8b771711117694c86db08ba258e1a28675935a2caa22ed68925325a343b6941b10ea22a44dc86df2ac61ae43518b730a2a2aac15f8b3086330b0c22e86750cc2146428f83190a32198432a89628ceb1174161816f253219bcb3489670a3e25e44c689850d4643a433a90e092f31d443a484690b6a11343958979178b4364b0b842921911176161816f08ba188c3408bc485870b0c4c74bc58cc219749759229132e595222ed29912ce589494c845d2d1a259c4c081b50ea21d2424f8bc50e5a0e8c4a1898d12ea06e42458db0978b5a344c09299131a264424594368177540ca1e80bb1789559eb10850e96ef1a948704977965e2b245b1897716ed545e4f89303857e273a8eacb87057e2b225acc0512aed2cb630486230cba1984afd49ad857e2aa24cdc7692a2d25e635086a3135905be0b786610cba1a04311823d068218240da875f0eba1d2432a897901224ba4914899b026e049c1a791d51aba501c9cf85190a3e05dc0c283f10f5e06cc14a80a10166073cb38801d25960b449818b2d16462b4c58f8b210d4611dcaec4b2d8caa26945968b59169a2d3cb02847110824dd25acc4772ace2d628eac13125d2198434083410caa265c8ea93b30a2a55d4ab78b50aaeb06ec3b68bc50b662c8c56988750d4658b2ab7caf116d2559e35195d8937306ec4dc53b3ac9606ec3b68bc5163e2c845549579164947564cb8af5170259345aa851516da0f3c2b08f751dba44b4188818521dd266e4bc816f0cc21a043af875d0caa04dc093834f13364e7c28c8177036602844c089751306577c4c3499b8cc20d0432a898f12ce26044ba895d1306262c4cb86bb16f622d4ac5898692f305bc33086810c4608f412083410c1206d432a8131026e049c1a789791336146428f83f10f5e47544e789e713c627a44bb89eca3ab19848ea8ad3163e2c845928b2308ee0f740758ee8a3ab1d242e1854b2c9219843af87510eba19544d291d50af2529ca3780b30366057c95fc39f25694756330865523aa23fc47e8b57169a2d2c965839501d658143d5816ca3ab1fe41688b2d014a11dc95f8b58965b1aec5ad8b6327764754ac149a5953a2b9c574897715d9266e3308655134a2cb40db899b15a62ca458f8b2115521db4abc941b164a21d428a88a92c9d266e0db86610caa1aec4cd8bc52a06592c28a8b69257f1a8c9d94bc58d761db44dc9563169222bc43c9534965b279c4f789e303761aec4dc499b95e22b9c4cd8ae893731db42469566934b198432a8af51702264cb2689f316c22d5456381bb0a2a2db407585651fea3bf426f8b8893371db4239957492f319841a089b9165a14644c7831992ce26044ba8987130a0c644c149639336258c4bc89a52bce26ca596c661131e26044ba89831316250c23995f29373198432a851f0a2a25744c08975130e260c5bd898a92ef029cb0447af95962cb45b0847716a911763b5898c82df08f41a0875f0eba1d24337816f25321ebcb44845d037e04c4093834f0a32147c5b992bf036a35740df86db0cca1d443ae8295292205441be9409030e0b4490784550af625dc5e286df114a1fec9dd8b2a92ef0afc2478ac1157a578caea445d82de1ebcb44823d0cde182431486db2532174c1a0875d0eae127c4dc968d0eda06ec0988137024e0d3cab394fd0d72483c1748b732812117428747af847a19bc0b78749036a4a6433283410ebe1d443ae87af037e049c1a7851912ee4afe0ba8185257e06ca4bbc987052a52440a8837d05a226343b58977114a1fec9dd8974a57f11542e147af836a05bc11e866f0c1218a44b389812532174c1a0875d0eae127c4dc968d0eda04c409b8127069e53f490782e9073a0544a04818708ba152c28785ab257e25da1b0c3ed00c905be120823d0c1218a42e983612b320d043a8874925325a24098834f0a32147c5b986b902de1caca53946f0b6a0bac1fb87f90db72bcc15f8a9c82df55bcb368af3178a1b6c45787af170e27c45b581b701d615c40b7556f857e273c5648a9d2ade2af2accc3410ea21d241a785190a3e4a644b3898d0ed656644bb8943130a1cb439588af01d60e0c2a59690ab33250c4c889852adf15c41ca95992b350d861b0834125325a343b681bb2d121234a0d968b2ace21d435d88a9069e145436f956f2bad0d8694c968d2d2a0d3c28a894312ce25d41b08984ad2b2604b46929913725a2e1a0834f2d155a4e14c9262ad135a245a956918f5e05b2b47c64b15915a36b46898a96e72afc15f8b72ad1b5a345bf5299931e4a645c2568d857e2b0ab45c76d2d1606ec2d9887511521b74ab186b916495a2e3b68977115e21e463485b292ef1b74ab186b912ed5a2615f8ab8ad0f004c0108096a8df0034a375685a94e0bb2af4c7510eae57a2b41c76517050da63af875d0eae0cfc0d9958d06d1) (q (ReplayFast.packedGroup 6 0x17dc01a9390a413089c9044ec39d763b242678ec29bc708a46f15577819e134495b524b899e492aabac5f520e939467268423086239427c8c42308623e42ab7c6130421557e7cc842b1f1554d683a84db1d49438ea9a84db09a2438aa9ad0c909a6430a6dfd5351b6e36fc2678dc4aa6b54d426d84d11cbd54d672384d31c813e862688fa0aa2f1a3435754dba9b64ac2a81ce9d1d4610a474d54db89a6136c82354cf8d161abaa65cf771ce6134c7be549b9c1a4fe66e5827d1be1380e701904529363802701d3f929360fec70153f9a7f2381aa4dc3ff08024102a2dd06704fa3f829c4d3890a4924ee23f8481127537b6a2d949b1bda3762a4dc22304523c4aa2dcfbf1eb208747124ded843637b2a26c2a5299d0d7e0e8835e9f63013c0268fb086331a6418c543d89a6516aa1bc0311b6d50be2f7924e9f9b013c0268fcca7f30ff48275023a042408c1fe8dfca2ff412c82a83fd1c193f6e8bf8fdaa7cb109c21890429fbb3f7413e8f309fbf3ccc13e8fdea2ff45fc7f2827b1e793f6e7ed903d04fa3cba9d9d51f2c294d163b78d1ea5234a44242848116a14d0e9e79372a613587c09d52fb8ebe1d74910d40b097d3fc6009802101393c0e78184cf1dc10b7635d82dc9fdf48847504df59fde37d42008ff0a5bb4bec2d6529196a611fc5bf528d84b205441ce837ea31b09641cf8294a297036434d50d389de3232865c56f24d542ce0dd93449f0306ec9a14db18d760d143b6955e9abb1db4aa994da8ff304c43fc444d8c7a113420c4d0fa3aa0e54a8b4bc582860e1c5bac48716e92efe3af875d0c7e09c4b3e808703650d8e193818f06c52dde2be872a96eb06ec9844b738d3e158c9e34b61a6ea4f3cb144b5da5224a0a5adc991072a259a598d1f505ad07fe02881fe8ceb19d44ba4b2d870e0e244fa4b278af64c62565d0af217210ac8594aab806e025a4d6c573170526962b9855d0ade2efa4c9d1310b6a44ea4bcc3111e0125dea4d8b6a92c72294ac1488395ee0d1459747af8376572a388cac9153a0e2455746b78ea21d24149872c8d6b0e2459e4449890a26321afd58d004d05be388832a81770a647df406b8eda4f92012c06b02de02ec22486810e921d5c629810f03820d7c11c813b0b86009428f946489bf26042358982889301ac05d816f231e0d7e3ab95052c3a314c087932f038208e4b24813b0a3e00fc06b934f02090c6607184c2856b15e439542a19c560ff4864406b82de1d5c05d95052c3a18240da82170caa0ad431186810cba198459683f50632314c99781ed046608e403584df08921ad447f8b5115722d245a692cb0b321db40dd83b501461ae48c6953529222ccc43a887110e60a541d888a90fc62204916838316ae1b54150835f07460c3c0b289e68d6b198434086b716ba540c5b883dd0d6a452a35bc6610d0219543b6848d283621d443888a9107a1ad4a178b5b157e029499b888307fa44c47cd91bf06163c0235ac30f061a13748df8e7889bf198457a8b7516aa2d849fc8f8080d719840da82730caa1ebc0358b5116922d343b686b925ba54d2035c06b16ba540c26f8b7080d71db424689b921be38948658f590d6a1adc35c806b077e070c2f88b5b03b64f44a2687bc8f5f2dd45aa8b6127f2137a337c6b91371137e1ee90ca88932bc45738a9d15da2ba43b681bb2af10c660b780bb056a19845968655131e26044ae89831316261c05384730eda343a15ac16f0eae02eca82961d0c1206d43a88749253219bcb3486292d1a078c3b684492d121b6c246941b10ea20ac629810f265e08e424f831909ba0f6c22b83f70a06100c28a82b50e564754350915f085245ca15ac10f03761d443a487570a960ad40cb81bd0a92545c2c7872d07060e7ca65934516710c668c78318889306d4304862903c65a34b34929902de1d5c05d95052c3a26044b38c53021e4cbc11c8449131a122c24f84dd07ee140c28a89850d4644c47cd916f061613247809173025a0ad226ed301061a1176898914b07fa3962224c96713025a348c7898d0916127c18cd439007e04b406b9649004d02ee3048655063202ec22486230d02198428c83f10f5e147c1e9845d09ba0d1458f8b21164a2c8c23b83dd079e446222ec0bb0e92070422486810a3e188c2e183d30cba19849148655063214643d7860907e205bc0da84dd08ba137c6ae9635294e58cc07594651d8e10c475d44df89ba137c5a48b570d42436422090d089bf25dc35090c907f6434222ec51f08b913764d28ad288bb188c1e9865d0cc248a43409654889302ec18c816f0c1206d494c866f2cd218a4b4486db03c6258c36d81c10e92147c22485c309063d6487094390602519406b907c88931d443a484690b6a113439591d50d422f1205dc31902de19543ab845d0c461a0433080bb09be25e41a2962b163e2c84a1e88f516522aa496580a50eda06eca9a88832af221d44388b2510aa20f428a811108922c8c1ed83fd0d46143c25084b509ba153459349798cc21d443a486550eae2ba45788a9d11da23ac56980a50eda11ec96586bb2c8254d428a811110ea21c457588a9107a1b54224869f07b62bdc28792b50e5612d41c181852cad137e33081b50ea21d2432a875715ea2b2c48c891b17021ebc965899303761454a208b5516c22b1c5b689ad12f20e8c398856109bd) (ReplayFast.packedGroup 6 0x115c5c9cb9d135f120c4d749b58b3a16644d844578a5a115c5af8bdd2d82167c2ce857707a626d45d68b8d079e34e46a583ff09a65b345fb49b596be115c2bb8bdd2d8214cc2db8579136a19842919614936b165c2ce846908ca06bc3b086e10b72269c2418ba30d3e2e824d3c9b50d3e26ca2dccb930906269a22bcb5f0b3a166422b85b913632e7c24189b08b7314d42968b5f17ba5b042cb85770b720f4c5d284590c1a3334a2981b317b22f6c0178bd4974b18341f8445796be167c2cd859d0b3211a45d98bc7173a115c2db84810d0a2f225afcba516be487a5d2c51917492f6e2f98bdb17aa100496f4ba58a2a5b045d2852d2dc6133c2188d98adc72e94218852d1b322e94b6084312daa214c3d296e30b2a05840c281811a62312c019831523c55b8e218852d23565b8420096d118115b862cc8b9497c72f042408b94974b14645d2493b927624a25d2cba5098e14d42968b5f17ba5b041e98d4b09a630b49148bd90792166428d812d025e3fdc5fb8459271234e436383ff12511b1e30586c70bd12e9628c85150b322e545c7c48313512d7e5ee84690bb218f45d2841516be2f8c2cf85990a2a2eba5afcbdd08d25b8428d96c10b3e16645db869f1772167c2cc8469171e5a6c5af56e18bb22f8a5d2c59b0b325b844dbc9b717495b8631e85d917ba11a45f1c5b70a2e2f8a4dbc483136d18ee28184e50a5a549c2f084bc8827010c64c407d8b3e166c03e863b08252f762fc8bdcadbf140c6bc54bf88b258825eec5d12d822f74a5f56dda4063472b6dc27301355b662188da0adaf058404d56d389b60c5c0014bddad822f7421885eb2da600d496f842f2dad4b7e26792deadaf108cb6b52df87a24b7cb6a56d78ba236846bf94671b315b562cd859d0d161292b69c5fb19055b4601b8c9897bb17445ee94bf9ab210cc2138d511a7e0214a338d4b2da2212444d94bf0302061461691e71a3952fe04285d128ce352cb6888530f4a17ec6328097005200fca5f8c2cada31a2c2cd859d095a033c61696cf807e301ab66c12f18595b2e0428026ad93020c0134bdd88020fec2eb85d50ba2173c218842317ba35bc6048d7f2452116401b8059199a487c0428027026a4ee2b60d6c92d82357ab64cdab086656546d356c780fe02148e156c58b36167406784a6ad87036401356c1886236aab5fc68f05b507d62fb81f4809301242fe91b6ad7b1c5c2f68652a99300ec02b94c8ad770ee436287609817023c60556b18c42186c2f451858ef619842e1819b08c90b5600882d48027004c01080989d5b461410a4bab97560c5c1808eaca7bf0dbc9ef4bab9ce60c0c7a24b998cc6475cb5882ac927f17642e8862e926b4dbc17449339756578457d86a1173123be4778935127e1a8c47848efabc224cc35088ee9def3c1c77184291ded5ae600b80a90426475aaf0c69f2bc15ade8e5951908395ad6148809a8d231a543488760ad671b1c3b086950a1d5ac6054826e8fd74a3c306962100c6475a165c7eb05955abe3078212a34f469c94156ad8dd64bd2b55c23725995aa62da9204ad4f06dc1cb816aad4b1bfc1c056a3a43e1c1c322837ead431ddc90253c58ed2158c35286f3278a16aa14fc65b03de0a7a360c6c10d7e17a233dc65708fa19eab4fc353119555963629564ab4f1dbcad3569d8ee21caaad3c1bb092216ca78dd5a71e355a6e3b98684ad330754145569789761522b4ac5f3102a1a346c1566dacda28ea4bbc97713095a461e3805900ee48cab45c3f12cce185630a8760ad1354843144a49abee2922b41c3450ce959f6a218b56a1a35a244c042a185424342b39c3fd209959c636d8966acdb285c15f8946acd331bc158866d2ccd053e07f80f907764b6c0d9814f269d293ea1f802725b6015c1584a4995ea29243528a4eacaf073415956558026006c03c4c45988a593c4b4847512d5593e247847d15f131166228afe9123224433e466780ea199ab26c389166d19f63b5867cac97043c09d5641806203b40ee56358bbe175c31455018486183c3144a879c0618343144955ab3e2554a808a86a33729cc8cd8aeaa4bf29cc92f8b6a8f9729f43e58b84ac670e4c5ab555baab62bcab16c5db2c415666acc904920e6136c751562b89ae411ab14c07900a6016423256078cae581ab12c3f700ba470ab0fc05900f15826824906b09a23a8a9ecc1b7072e4f62023c04707a958162c48732abfb524414a55fb8c42186c91555f3821e0cfaaf3c29d26e621143f455e38c3a188c91540f78bee1344078c0cf28d1000e07b800301e151de306862c83af51dc0eb55df846e5552846c0cf019a4232aecc4db272153662fa94d8a3cf17b48f34633857e18caaebc76d2d05574e3b59672a66f196c99b55338c7e54caa20c6c7288156d638095fcaabb1bf4ae952c78d9e4b1aaa0c6192ab912e631e9540822b045425c529587424a529a4c4c7269130fe2d38c3ea68b4d14ada553b945e2d541a38b1e8c27184ca9d55d588a25422ad4c427217d10962178425208500f601e95a8ab9718f420c54db9e6e4e448224b5f89022d7a7d0c0572add39ee73d8fa11d0139ee26784db1cf54ac601980351cf13fbea6d8fef25615666acc8ea709aa3a6aaccc4d909ae4132ac6c613041d4b763b792dc8c1318242fd862ca4a30144928558b839e072c14a539183ee))))) (q (q (q (ReplayFast.packedGroup 6 0x5bfe3b79350adfb120451d56fb861603da5f1c56d079e44b2239c473162d2eae5d58be2a41b591c90653418bee4d02b7ccaf312ce0b1c50e4a8b92b62a2c54956f78862109c7b956f5a75e59448e582aca68300d49a056f3962e121c4b85341a6820f42b78cf590506437a3d4c4910f515bbe51e8b85058e263ab76d3af23955bae1638a32add30e545a056e78ea20ab2b64c1cf00b20f1c01b96c8adcb4f847fc56e38a4e2c42b6ccabd057626129e5c5e1279522ce4598ac505762632522c47114895b2e34681c8ad87198c01256c181060a52b5fc28f27f531ce1ad8c7304ad525e2fb9496a60f0294983969fa79e569ab2bc60f2b5d57a61a38ad2abcb12249eb55af821e56baae2c6cf2b8955ce80e82ff1d4d2f8e5f18f7ca9d314b418c53cb84ba2322405c38905a64f2c40593ba9823107ca368c108a671904299841ea8eb112c7ae546d98164bdc20d53b58112113c20d53b18bb6174c31453a984264a2c02d91c8a72b092422591bb001a003ca3e83f4a6ef112c1fa533d8a5a130a988c30106260c5c755530fa61e0bfc1889088a61f3b5c17c8eb6a5eb080415852dfa226136c87952518d8a5a7a8e0c3950d421c927d6c143071e05aa761c66107da119244cc48f11312cc659891e49d6728fc163899093cb275c59689e49bc70e3c56e4da3a3e607ca6bec293261521962d293769087176c2e9862e8a571d9ca3a418d88161bdc0a5933d0a5621940c68843088d314634580cf18a105ce0698105024205ca062c0392d8502fe05f818d018914ae19593950a55355e21591c083ab07546e54d5386063cfa1b1c38906c5353e13480872ae534f610d821d1bf934a66f18fac9a3f0afc68dc6590ede569c2488d1e9a0714bc25e4ceba1c63b0a663c5d90bc20bb4b114cb381a25afa631c0d104965afa603c61f0c4a17a25fac74f06f92f8e0e98bab21260bfc7724bdd8bb217443154bdb8b9e0fda5eac5d90ba218a25e7c1cf2cad2f261dd877b0cc61d825e3c6c506752a9e2fc92f4942b124c9cf4a13833a0edc1dc83bb198e2f245e78cb3178e03bc6758a1317ea08845ea82931a360d6c5538a15063e08f46814bd5998e06745098bf5044201340778ceb1aae2f3c6598639178e2f2413983bb18c617c401681db0f7a1f543e4825303f60b4c54e4a1397aa331c5e78bc7076e0eec5ed8bdd0482284c50a4bdd98c62f3c0778ceb198e2f1c0ce83b90776340c18f82f31531284e5e780ef19d6331c5e383b90776284c1698a1097b72f540778ceb198e2f3c5e38cb317920edc1dd8293047e346c1ad8a1497ab331c0ce821917a92f66225956097ab4c146314bcf97920a3c6ab81f3007e020c1dd83b7182a34f42168c071a9d2f2e016806e9793324c6ab8cc719662f1c13c83bb14a52f1e0ce829919652f0632d95e4976f03cc3c68072974707149284ba18b4a169c5d24b9d973a4ba46a94b9d8b46169c91b8d7d0856368a3cfc5f50f3e533a5c9c0cf09a62c4634584aa936f26dc75b84cf1d6526de26d84d1214d26d6021809683fb07f412a49639a52076a1b1c34505a61aec37989630ff6201c1b149b3aa8202c47ae49b182a606fc2bd8186935f0eec335876091b306e4987415b82b623624d3c0372d9516e622f85b9238515062a08464849b50d4018824c933f4ec438f493182ba24bc2608930927b1654a14493b82ba24c6384837c92531834a2945c78b8e2e6a46cc157004d16e60d184590a910fae2dc859b0b320fac4db459788be11843ab85418352143a22bc1a30a910fae49484570b720fac2a0866107962f742cc89b51276269a2a0c59d0b3211a422f850313610fae2a089290b72115c5ee859908d2165c5e483c711b2470c1f581a3127a1bf42a448d99252115c2dc85410b2e2f74330851b2c29165e234859d0b322f345cf86fd0a92068c24091c30cc22f2a2a0c5970b725b042ce85990d4a2c4422b893108d22f742dc89290b322f241e388d90b72165c49496c108d2115c2a089310ea22b5c263946c926311a4b608bdd08ae16e42cb89290d4a16641e589310a0612d422f8661127653aa498c59d0b322c422a0c6a50b3a16642a089310a062c42498c45f08c21d449d445418a82150c3a893b4925f057498849298b72165cb6085990b3e16745da851b176e1a8c58245978b72115c2cf859d0b32165c494892f176a2ebc5dc84af0afa30aa497c99f125216e422b8bdd0b321454234892f172a24c41f58661135d24a62dc859b0b3a16645e385151779165e2dc96c10b3616644cf8597177a144c5e786a11625165e2dc899f2d82167c2cc8597175e144c5db86a11609165e2348bdd08ae16e44cf85990b2e117c1e388d987d624a424188d88b2f2f744cf85970e921d443af86611366144cb4449b38cc216e42cc8be2935f12045e049a7896a53aa4cfc59d0b3226c42dcc5230a3216744cf89af0af215dc2dc89b32d821a7c4d349b38b3a2e8424189b2934f5b042ce8ba30906269a4d7c59b0b3a2e742ce859b135d267e28c859b0b3a2e4c22b8469133e4edca74499f8a32267a1f5c45f2386140c1f581a3176615225e4d5e908bd2ece38087050bd12eb633091c288af115c217843325d235625c6c5f509961c6418994ce88af4ba422b96d91aa1267e2cf859d171a16742cf8483133d2d7e2f992de88af2d7c2cd859d136a) (q (ReplayFast.packedGroup 6 0x7447480a307920f2c48f955d121e0e8c2208587122606ec1e384431206396c0d485550b5a21dc3cb80bd00ce01b447086272536246c1a0873b1169110e2aa8b608883131c47888fe8797110c22283cb0882244c3b4870d003a23a446980a30376539c195891710ee1e5c06082bb11c2189cb2e44458882244c41c88dd0a96154433d44438882244c46983c788d2124423d8917078e240a1e5c44112261da441c88dd1e4a00744748443120e0f2c46981bb29ce0cac48b8873113a1c7c1c188ef11fd0f2e221844112261da4792870d07920f2c46981bb065621cc44e871f088a162a221c8d30882244c41c88dd0b2e15fc487801d11d21da40dd832b10e220f49ba89030886192c48b88ff1cb606a443a88a9014606040b7806700da2384313929b12360d0439d86d88b2f11044898769003a23a446980a3037605bc49b88fe8887110c48b84410b2e11a41e396308b2f110448985670886245c3b4883911ba3c9400e88e90b2e4efc487871d10e221cc41e889d26ea1c8448183831cb623fc0d1819b27d623c21e3c3c70792249a38ec4412bf2244a2cbc70d0882165c293858b11a6110448985670ed23c9438681bb065621cc44e911d0e39165e48784411226159c3b48f250b5621cc44e872107960f24222c92f11f60e2447644438882244c222854b088511162208913107223749df890f0aa2110e00e88e90cb219c4469918f0376124496e44419072237488f890f0882161448384452286240c2058442888b20e446e84410b0a241c88f890f078e0f241e589170c9616d4b0989030b2e242c46984a3091245b2220c83911ba110422289170c962302222c4452286240a460c4691072237488f890f0ab6007447483c922ca102c4819143122e234c8c788ff0ece5794460900e888320e446e911f121e156c0df83c70792170c9cf8749122e117c3259153120645c422091649e4b0f241e586f31e49450e1e383c90cc2124c22f511d8a425972221c3c5079223fcb2f8442a1fb15e447a4e49a6224c3a615c49d204d266e1998212925705842c849259f4a0bfc85549238856456a47ac3c9079630aa1d8d33126b5063698b937f1129007600e8913031a0ec4472c51f124520e6011801502c2025a2eec51f120d11161e283c70792447c48788ff0816156c8939143079e0f74483851112150ec600e891307620632221c3cf0b6a448a1d8c77b2d510076469892b120611c41e283c707920f2c0dd88e50a962494487892f11f611142ee891f0ed21bcc1958873245a22741d88443003a246c7d688dd0afe241c34f871d0856448200ec4451256240c1d884430b52234c238818d003a00541e3862711fe125c470807900da39221d8c8e50a96234c495890308e206ec2ee891f0ed20cac43883cb07922494487892f11f602942cf899b076220e448583dd11fd20e639d851b12351cee1e383cb0d761ae447a82d7121517762d4892b031a125c9c5444591ca152c46981bb1256240c23880a5088a1cec223883d26bd1116469892b120611c4472854b014a06ec41c8437065605bc438883d0bba111241cc835107220f443b91fd088d249646981bb0b5224ac4818471031a008c00a8099012e249424b920491cb16a44958903092e2392492c54f1256240c3b1874506564a3443895a311f5239601180150792507c48793bf012d23061e283c722a60ff489c467ba77e243a2eac0eb0d4a23020c6c91711a619ec16288e51256240c32b847d014a0f142ea8913093606ec3b78925031a247c3258567133644bc2ee816e831b24ac48183cb23564e0c48788fb0a9e06322eec3fd11fd17562ea85dd0a4618a233dc8d31256240c48b847d21fa126447f911d079e19ec483876b0a3a246a88fc57b277d44761e290448cf724ac48189170cae11f4052911d0cf6225c4229317081610a4487924d036e23742bd9170a23b0f2491250fd91a624ac481891708fa0f141e4849b244d403e44b8799017d030e0dd80c30f2e21dcad3492b8cda24aa792c8fb0de224bc487493987ba2174999492b878e0f24058846691e3248c483892511df24ac39988ef0a4a3c941e283cb24e224dc87e86eb254e0f1449c88f1227124de1e283c7126d23c61e289390e2e431418488f09e4b007400a862700f123be399851b11dd396e1e383c90cc2119a49cc3c70796133c8a683fd025e396a477c92b07960f1449c88ef22f124e61e283c7079604bc93888ef126f45541fe913a925b24b47928fa2925b09ec143900e92574efc2b085551271249e330845e9247241c49189258046005404b4923a77e28541e283c70792248c1e78925125a249c28c893707ba445c216911e924f0f141e3911d07ba146449b4925879e0f141e483cb0aaa44cc89384a308161464495492387920f2c49189270aaa102c8b084a30a3224929dfc153277d43f61e283c721e643f41fe8e36a30702c48c157198d8a0ce43079622a9eb050c0dc876d29ea21d443888731152201c916921702d20bd4181940cae2f1a5425e5715a3524ebab89c1bd28115c464d991c8ae1f43847cd830522195c367be90c906163b92b85ced51eda0c5c88a5709ae120c4c9875709ae123a0417e8e6cae130bec18a8f50aa134ebca8482b0ae0f1d8429c9704915b22b420257058d22130ab81c0590b615c0628a85948717050c2b4838b11b1) (ReplayFast.packedGroup 6 0x65600981d1039a065448881bb0ed2240447995c5121220e447e4195922206ec480819511f21c9448688ef28410656009865b06a21da40dd859901460ed40e881cd039e177c48c862711be07bc14f8fa91f560d740ca45df86c623aa19cc91500360d94009924d11a2177c48088e31222167c32d839d074623e448e88eb0de61da419c88f306c6189c48c433980260ed40e881cd2b8a0ce448489190d72495c3d7401b80365a1a482c8d10bbf004c15d88de8baf57ac2ee401b91d624041b281d10036072c2eb85df02fe4bac1fa88fd17563abc1e783dd120a1444484541d835a06c403244bb8e0212eca88540180c2541a9ecc55f27b14fc60ae8709285213041be53eb811e19141364f439ede0c0c7a153dd815e009a5b9c1bb16e54b9e1c081b305464b9a2eac6f30ba92f3e2bf8bcea797024c04891b0a78308f492940018002001c07953bf806a08a4a3c8442a757033c255539b8be250c29c3c6fd0e592f0654e8ae715d22b4c5e08aeca7070204b1f5381a45224ba30ac5e9116e18a20ebc1c303ad18463088614a5070e4c9414015802a4f029bfc0152795031600a80c4980f005460349a7802a269a5d9c01517651b1e00a86c682b700540ad4a4f802a293a9bac01527014d9600a95e2a6c30054afd46c1802a1b020a7c015029d4cee00a933aa6bf0054b58435f802a0d7a9a7c015270d4d2600a94eaa66f0054a865333802a4eaa98bc01528014c4600a934ea61f00549f85219802a486293fc01524fd4b7600a939aa597005496548c9802a232239ac0150e69496e00a925aa4670054919522b802a48aa8d7c015235d46b600a91aca36300548d84027802a009a2f4c0150bd14b6e33b87410da948c600a83bb2a3648c49f752d3a39651b4ae595189aa7354c79552bf8d4a158c38f4445834a1112950c5d70bbe18ba483c1b9120d17762ad85dc879700dc1e55185873e4d8269ec3832e112dde10c8d3c8ccf1bf45bb41f5806a07d214fc2bb053d179e05686668bcb179c2f243c5806a0f12681c6951a053b0e0578ec2979316845e44c3b892646120abc1572d2d244e041891287d70fac61d4d4587d635126c5c3eb1b1533be1f58cee996f0fac65b4c7587d631d26c6c3eb1b1935d61f58d749b0f0fac6c34d8f87d6363a938c015052e004c96d51bd8b6a4d22842c1b925a505be0dd816e9ca30f3472845e58d9217927f8c5fb23791ffe1d987fe91cf200c7868f2d0446372a3f4d45b1e6d0d9647387e92109052e0a58364923f004c46882bf12291fa67f8958b11c60e1447547e789264c6a3a1c76f123d0c8e3ba9364832b1fa43f3819506461d0a46cc1430ad22362926c013056e23427f8c8f903a2073c1bc815111ce09cc7f843518dda1bc4379962e867307440e683510671349e1f58d26a47f10b472151a3890e468c1954bcf82a606f49f548e7ab16238a2eac1430ba90fe63b485b280272344473943f0eae0fe447988e700262f3c0e781cd287e1d443ae874924260eec2eb88fd2d1224e428d8908979f2f3c4804fe1a02e0d6c7f05225839a073c90951fdad4a0e92009c013122146e60a18b74a36706fc593857b0e8a4f725e7c0b10cda2f3a009c1cf039a239c155943f0336484c9d780132d0d14ae244852a831b102c0c640138e9212640e581cf0b86523c00950858396073c7ed9085231f09d4b2150858396073c694d60f1ed91cde8898f6b06024212392c15d1a511c8e39287370e45456e3b69562a29b0ff4017831f0046520c3e851438c1e08e4950511f8a0631ba88ec37d06f2444632193faa1fb0604807c085265903b618b887b006203b27ecd06320d23a7c4588f369e4b14842c54e8d95f612344b644259d1a109482e842320913a3682c906508524112734c0150e061c1cb584ba38c0e2e8a72dc38f15ed37ae0dc81b7131534a60e881cf0e120e025bdc8b32cd92d865b596eb130924de2f983d0923f06ec24891e09237196c5bd491786e60bb2489c29127bd23c635e88f0921f148c24f490ba0a20ff482349078aca49aa401cd3d1a511efe40187be92071bfc95f48ffa0b610ac83648fba0e2355c82e48f5a9e6441487a8429222123c625195bc91df21dc3cb941c91db3c042678edc91d3454426d911a91cb2124a2f48e1804a117a46ec58909ed234e1c3855329e923067348e8d06023a4a45acfd91e5a09f481648398cb655e239dd021204a10ac81641c98d1e0722390c2191bd51c761ee93368cf724bc2c845dd881648fa2cbc21d043237ea222c1a70ec1110e2fb91b286731b1419c41c981a20d6c0e491b924f911060a883788797061404b434b87660d2a1e4c02d0c0e258a1e3c23304250f162fb81da83ff17cca4f40238c0e07fa00ec74f0e59005647f83c7120e0f24011801d002a463c1e283cf20910f1e1e3851f12250f261e5891f078e244c01188f5121e15542ee43c78796247c01188f5121e007400a891711d246944694023802a245c469801d11d2152c01194e71225008e1e5891f21fa243c00e8015231e245c47488d30146152c2c3858311ba241c24481b7028a03043ca922d02ce03ac47640158796247c3b988d30046005404b80990746110448385890e621bfc47d88e512260f1c1e5891f0b120f24aae890f003a23a42a795ed1206396c0d1819b27d511061e5891f074611040c088ed11fe))) (q (ReplayFast.packedGroup 6 0x223447e80f4922303c44778b9d0b4a2f8448284e51802033c607868b0e962fe427681b117ce00d42fb818303ee365c4778b9d03622f9c2d085a30e1a16440c2891117e524164778b9d0e962fe42d28be109da06c45f381830b42168c2c68161030a2fcc48287c503ee24461408bee920b060c3d1800289db136c60740f1920a244427681b101e116964779495173903c64778b9d0e9603c4633842b190903c6375813111de2e743a581830b42169448f8c2f0a4a332c26384e5044e493c0788d4c923f1bac0988ba1030623bc5ce85a10b4a247c1fe8525186a13946b38ccf044e03da48fc5f7026252d461e81832aee36246d48d9111f233c2488cd690b42169c24b8d76920b24146b488ef173a1d2c6a084311b01241623488ef173a1d2c0d88ba108462fe46338d3b009e247c6658183017248241418d5a91fb4974a67462b8ba618aa276c19f035a13b4073813a89db06c462e8bf111de2e742d085a5184a13c429288ef173a30942768d0d005a060c3698ba1237e34646848d070d160ff492548f98be633d23aec5f3256d06c60d8875311de2e7427892a88363060c3ae81b111f2011463985fb03d20ac496786272ce2244247cc753255123de0678bb6834f136ca4389368307060c0d388f7052653ba47bc1830262241462788f9030623dc18b85f5027230a46098c5911fa013c1fe84cf07a2207c3c88bfd00e523de0c188f7185323bc5ce84ef0b421694375852491ef313c1ed88f7034e060c4778b9d11fa4acc09c8c13192230a49a082732a95313e6308ba1189d31865d08c6c989f30d418b8d729827303c18b8be091fb358418b8c2e834f069c47e8c8b1a6e0c446094c29844e3382609cc29189d23f647e8c12986f00b4026821d00e5304e0d38c61062e304a614c131030523f60d38313062a23f260bc237186d23de4778b9d094213b447c4753847a0cf62fd94c4834f17ec0c1823d2989060e47b81830ea606b40d3875919ca34646148d0106260c5462e8c250bf64db4639833d182e4f22614c1831952317447b8ce51a320c5c61280d711de2e742789464982f0a3c1bf48f791ee0bec17c818305fa30a462748f7982e0c0c69b8c171952039c16888f6992f06142c84c1785a2304c60b8ca911ed305e0c18c17192e3174654c5fb24f5325e60b88d711f930a668c88d71915305e0c183010262346247ec18311f9304e6148183026234020c1c1830bf6304c0f68c17192e33f417b830924f60d040228759035a0cf498281cb0ea6069c6548ce899fb0d040c185fb192e011460b8759035a304c0f6833d260a072c3a981a724f634dc1788cfd1953035c9e4837f04be009c5d0941c992f0d040d68183260a067c09d4c91981e35841fe8d72982f0d040d681830bf64c140cf935c9827060c2fd8c1303ca4db41198ca9061e305a609c18311de2e74609830f05ee0c246cf8c731922549464b4d9f8bf61d740d88c17185208cc307828d03d2472400682109827060c2fd875d036232a463982330c1e313c0f48307001a34dca688210830723bc5ce85a10b46304c6cf8c8b061231840c1945c9b3f304c18683051a6e23bc5ce818328fd304e6cf8c8b061e304a6cfc30b061a313a67ac3031fad31ee11c85212599277601682290f3d0d461a8856b0aa22772639c5fb0466494a62ccc59006600bc5f04c59985e00ac5fc4c43863e0bcc65943c78c1e0f1a610c221296524462d085a7093a244260ec60f0c592ff61138c1c924349d4210491f923e351c1fe8bfc923f0fec1ff8bf891f3168c2d288f719ae23e4621491d8bea0c04a8b491986065a5248ac52106ad24464cc8cd4921b1a1c345868d253e33d2484c8770f2e008247ec8fd182524162d085a7132e125c63b4901802e01e247ec13118b923e66cf831718f523de47b8c4f18260c0461048f798b233f417f8c8a91e70034a5b48ef9ad24ba44778d810852356a477c435085a3502475c6a50ae21c7a46fc62325961a1246dcf4f062e3ad246bc5fb2781235634685ed0e2e18e4357889b0faa1fbc63948d1815602bc98748cf861e3142466c0cf09a212a2392c4e725c1178e907892e86bb159c2ad8b1286a3277c2af8b1286733ea4786827d1f71006e475801b2542006c0e8965525b2241419c835106ba237c00981ef00da23da1aec013119a07bc467401b86ba189c48c88d10e4a23cc1ae85e3003623f435d89b91222223e3bd87e58cc2124c342472583a207341a792c88bc70d740e881cd0682189c96488f3068a24622efc3171d510d76b1a81d10396247c96c83390bbe0d541ae88f3063e40741868f2a8bbf247c19c81d125b2004c46f81ef11e50ce60e881cb039a0ce21a8c1d103960d421aec1d103960a7e8178f2d06024042010c1bb0181006e00d829f00410d466e593d51bf50ce67d58f0d06023eea14fc47109062482123c1b70ae63eb2010c8d7003611ac46a401b80360084468969f11a2006c480930d0042004c3b78247112e4f5c21694e6848f21e4ad3402192220a7c46d8247123a178c00d8671004210741b2801311a20afc32c8383111e46cc486424791a20a7c46d870d0026006c15f8246853f0584b43429d9d4e3a541808e6a832b48b4b53401bad0e0ce448a801b11a20654123c3650706004c480891d07420e8c47c88e3048e579c14e84090fca557440493251219) (q (ReplayFast.packedGroup 6 0x26c4868c90986b00dc02b93ef037a30d2648cc911da92436041876102f2017c4865219945e48561608980a41b136c18b9496a1f306f47fb4f43a1760c5c75c4c8187760a943078c8085cb0b942f44d619ac24432793d0f91c660ff48774c818c52317e36085a4950b06d41584529a4be144424f427989ee497a13bc043013109a67a18285150a14a413982771e4e4fec2ec85d12c36320432185a70c5e09046ef808304d209e4aee8c5f1e9f4ba47bd4c5f8bb20ff42008f8718be3e6278ed2e91ec5317e3418f4f0b4509e6542852904e609e413b82851e4e32049064279950a14a41398c5f1eda09e478e920dac364fec2ec85d10c86169c31451e9808655227a1ca8504e63db413c8f1d27f617449f58f6725d63d0a8e8c277050a3c9a099c50b07e5048e099812317e1473e97490f4950b0a0c13a82810a5209cc7f98d2f2c364fec04185d90ba2190c13485a70c5e18a410b82411c722a14aee4fd780222c1a542c5d10bb22a1488592e90d0643d42d183fd21fe3d3e28483f7001a5522542c40121ea46fc02183d91daa474c26384e702c24454b85910f0bea2a127a1c42b1ec514a61398fd70a52473c7a1824323a2020c13493fb1ba256c4aee8f4f1ed24ba43418f630b460ff48f48f649e9f10041ff8f631e9e3d928e8c2831c7209cc041826927f656c4aee91d122164ba434190f50b460ff487f91e98a1231ba8e8c40107fe43d487f8f4f8086018c7a751cf84e63f5c8d9c0372a91463e2468af0a23b0c3c7b74f4fa7f6020c2ec8f4f04d13f5e2948fd71a513f7e9b1837e9faf463c294c28104ee0a142948f269f7f04947d6cbf101313ea609a8125036514a62948f429e9f0d94013821502aa0b7c88e452984e6020caa18273010609a49fd85d9050a0a04640852906ca090c7a78fa9012a46b40a8929b19c24c427d4c00d007e592c10a4f4f84e6020c1428281190206640cd87611cfe0c1cb004f4384e6571a294c52905020a147af4f13a6ea06ca6c4c0d7004d14a67a98283217113f638a871b207d063e43a887110b6218427d84fd0e7a063c294499f828a1bc44cf4d539b12354a782c77124561caa781c30b061e3cfa75ac30b1e6d3ab61a28b289d53568452c4e49a97250d26fdc15b0a8936a63a387570d09367e185830f1f35364e38d871922e9364615d8a9c9b130c5cab94d819fbe41526bbcf3b1fc609f48384cb98bea00c465c4d738be217d47854d699eb2409c10c8fbe9acf087c1128f128fd3490c3f44d61862e3b42583c91f05d511e646592510c1618ba239c479160e11d42394b0788f22c1c2458b049ab714fc32084208a7b14f42224d4f9766151a6a6c2bb157d351e1db8e69081d335e8fa867f19ad350618883131d4d34ee207872b076e0ea223ccaff15f211e457e415982b205540134cf18cc2563a08ec03f023a04a45f88cf1012e05c445b4d37a44e4f9482f8423209534669a1935a8cfb196415f867c9a1b066c99f4d0b8772043c0d94d09aa5a0dea683c60d199934061dd8111037a053c7fb813b00ee4dd2382ce491e8639c222bc4150e0a115c2334cfd84ca05649aa91c899eb0d9c8fa4cf180362fc4674c03f2622025a672c3011b25338602f805b036533560d19235232e19942324ccf81c61a643004c9d89b63272665c68b119932762fb94d299234454b8584db292d322e2f992e2990b0c0ca6b4c7b89b62054939893698ef184cb88954098e72e84636c1710365319e6338c6d1e0a135476f4c6d8992132c7724c679e063c22630c08b0365317618b95d898b3107420d86410a89315e2f881d8989f467c50e403d807a4b9a61ec03d2801184601e86108c2b00f430a4935807a24d261ac03d246130be01e920c985300f4b834c25807a5c12609c03d2e2505ce01e8172981f00f48e74bd7807a2f5a600c03d1a9d26be01e89ae97fb00f49104bf9807a5aca5f9c03d29ed053e01e814e97e300f4b234691807a1a425f7c03d2d152f9e01e8eac97c300f497f4bb7807a5aea5d0c03d2a452e7601e9520925700f462b491f807a4dba488c03d2811243601e9218920b00f4a0548fd807a4b72477c03d26e122de01e9254855300f41544761807a47a23acc03d116d1d2e01e929c8e6b00f439a45a7807a49622d2c03d24b5168e01e92148b4300f48e840d3807a034a207c03d0ec106ce01e81b2835b0aec4c34183807a50041fa40f189e6323201ec03d01e210c42118d691b0103c62d294b501e2060c61e40f1a96a03c420782732a2631dc09c8d0b044a33520c1c8ef173a06b427294b51b12033c263803d006603c420782732a2631dc6c881830f3e1c342d041ada96a06b2207d4b50b4a30f44778b9d035a13946c480cf01e23644345803d09b617cc01983bd0306168c2d38521116203cc63b879d0bf608fc4248c7b127e18bc5888c9d083217fc0e2840f1aed06b601e85a5187a03c409c8d9109b617cc0198d0b030606b43ac92cf0da631446c48da919e20cec4868c5522860c7c64e45a1807a17dc0c188ef173a16842d1892b23b9067e02b8239263900f60cf80f111de00f45ce44ed8bb6174c31641b18c0e21fa0cfcd691a82356ca5a84271a8d03c60788341035a067c2d2813a81e306c40c188ef173a16842d1874b01e22f9c5fc85f7006a16945f084ed120a13946078c01019e24443e287c30f46) (ReplayFast.packedGroup 6 0x6740f981ed075704c412143818d0611a4311861d0036026c0bd817f02ea53dc6868341069e0e043a79365293d0e063b6840f0d6626e4abd86dd12ce25d40c588a50ff60c9c16882d3070225ea1b6d4b3056e01c41398c93289e0db41d581c109265524b1c94f687570adc34182730c4e06d464980711226103c359944f06da020ca5793eb296611a465195dd0706580cb6d817b030a0e8498c94f71a1a0d044dc9254856f189caee8273036a188c342877b2c06521ca1186270c3a188c9b18273036a1a143bd8773290e1d340388083289e4fac1d5836729e60eb40c2931929ee0adc22f96392a910ade038818504e652bcb0195dd26e2140c974847f056e49d2a7bcd0b17ae53d6a5b8242a9e706f41d6542388fe1fa278ac22704423c5284cd2cd2845424670d909907fa4242a17c5f30bee50bc7d3524387021c0c92154eb810a119aa73c5fb26d9534e04086169583048456054d19d5e2eac1fe8c30a973547c93d8242a96f183c5f354b5932e50c2a59c623290d527ea2e83a6a92b135475d5383807e4e0aa43d27b00e151364898083289a303aa41c3bb25ee19b4a3fc913181d51e615282429ddf3bbc1fe8dc2a8e31c0c3838c06a8bb0edc207925b8b46496aa18ca8f05064c02a10c6470d8d50763818380a82f1d3ca0b50cfa18e38a41fe90cea82f191c366540f81b62c1aa05c7092afd2b065f8809c856f01c41c182b703762b24a078ac0a81305d45f88c2f2803003404c53ef8d224a4a9f2caf10d422e029ebcb5727ab2b9c3508b54a7831dcc1d65371987a0fda9b7c01f01654d76006959d19c14d56670820ca68f06d43be840ea687139c64651e98e4e47a299fd471033657bc2ec8be6a64b1b3420753218e9e0dac19d52ff80b6084a527c017149d3d067b08f41060639ba973c5950b22139449752e3862e439a7f5cf5f1fd63b1a96ec771176d4b3e3a58212a5670ccc20752a989ce039400a52a1a5423de426c8f7ca543135c26d8fa49ecf3d9c8be4f9d9f3a2d2a94fc4d718cd4a7663384db22f149d627b89671f3a2612939c4b70b153e765d58f9d18ce0bfc4db525b8e0617a2527c00d149d1b2e43286cb0bd13ab67568b80a4b32b9c4c08b5116ae2d5458f81bb1b612dce0388383169626045a88b5716aa2d3c3788b72a4af424417f8ee28b5f06ec5b9873d0b5d155e2ab8b78a4ab26444c58967131e26242a895f0a4a715342b18b7ca49b1a4427b524b80820262921c7070bd148d62ec8f6ca4630104aa442c5868a0b12910c691242b241494951e98e52103a1d5c36d02ea0eaa8e9d1d309ae136486451d3a18a136c8734eed89aa3b126e0ceed1dc20ff46e046cd8d9a1b242f451d1a3660ab2875c15b0a8d42c62f082ee9fe719042074fed8a3e127a793cf2716fd1de63bc85c29fd70bfc83f4f6d8bc21b427b3c4db09b244e2162c975058a2caa793c2c513153c7649a80e49e2f12144b74df3881e0e0448f86d09b073c9c6c18e2f07f638b26c1c3ff080243aa694cb1f068a2d52648cd0d25f101c60388273150b17ec0f54731a6ca1cc24cdce1f215e0ff4858490d9be63fb42008fea904b021c05947d19b0603d230bc121025a06ca294c2b1002a06a4043932104dd0a1630b899a850316442ca8bb32bb509a63b8872c80e309cc1408d2901061f4414280712a863742038c27304d20a046948f1d0a5201c43e8828523d23d8c9d783fd1eca1fac30683f1093a588428b8a848fa309cc6948083050255141398269050234a40418f1d23d214a40388f7b275e0ff47c387eb0c1a4a3c24e9621199a00349a385bf12220252038c2690a524ebc1398d2923d20a0403882851ec610ac8e58f6680e309cc78e82690a524ebc4aa92191a52020caa1824306821fac313921523d211a414082971e2e3dec6ef802f009a3e1c41286d70fa21e3c03880b716aa01ac5a885b52dea3e3a294c2731e3a34a48f48083050209a41b282a3054a47442948f6d1ec630d46e883fd1eca51d42158f668a5347441398269077634a4151890d19220a9478e91e901060a041b282851ef6183c61a8ddf07fa3e1c88f8ccd18de3e7c28484d10a521a0c207809b0c8653840a888ef06e624442f4817d0c463fca8e8c28123a209cc1348d29054a567c78e86830c1e3db48f48f632432188c04d842b1ece1914943919711de4ab28e8c285050209cc1348d2905460eec4868c91243208dc8e88f5ea35f084c9ba91af036547461838ae69e3b34a404182732a863c72527c019149d3d3e49f826e9e3b0a0478e91d11ba23d3c7b451d1850a377c7cc8f4f8172260278ec2811e3a377c7cc84011e9d3c761428dd11ed2100478e51cf8346443e0cd8186a1ff05f40bb81b29a530a048e88d289fe70a047ce84f71a7a25b41608a229f8708dc95d4c91850239fc1428e70921b020c48693ac84f33e7413c4c379b3e39e23b0c981090e2d42140c283050209d47f9826904e630dc3b091cf275e46cc71c83fd080243fc885860d07ea1fac6669621001a4d1c24e91d30b7e24423b0c08307760d9415182a5186a38e4a0b91cf0c1e020c2fb83fd21fe447c666910f0ec23b5426880cf01360584b8591dc986f0a0c14082751fe609a414b827319224ebc7e18219236638e44aa87eb21fe1b5c3e8878f186d32461b2808305460a9461a9417077632448f490f49923)))) (q (q (ReplayFast.packedGroup 6 0x2b3e2b7857317852b36173944105d12ace140952508892ab639993870b192a8e5678aad159a2a8c1b18ab2967f2cfc57a42e584c20b941be55258a6e164272dce5b15b90d7e3af835eaa472cb4b7445dd95ee177457755218bc2190ca8cd219081d0db6965836ca5af0d9494ed36125693ede5178ab903de2c7a6f7cdef1c163edc10e8f3aa2f345e494e92d718cd545e37583569bc70e546f1550dab821642a83c5670ac22dbaa7bd365081d53ce1ff90bc8d971b2c20754b79e1e29626a9c0e71aa53c3eb088a7e9bcb200c7968dcf04423c3a5bbc5a50b15200e4018b77044e08946f2535d869229f26b4c36b05d1359e6b48d6726b952d66708210a9671c5c72c4f15884e38f26f7cf151bde08646ee54af86d62fcaa4fc99b0e2e0a82a4dc52f0b15521e1d6901ea9071bfc95a54218e9e5082a3fcd0b2b564b228fed1fd0759516e1ff8f70a89f0af40ef544da8521304a05543183da083c3a5c19d0e9550ae2ec85e10da2168aa11c61126e1507e0ad8542a7f327d44eb53df8ace4f7a99bc709266d27de2b589f6a7c70baca9753df8ae6272299bc5470a9213949494fa18cc63e821afc35f004e241499b46c18d82351a9aecf371f66086c81353519e6241341809014a68f0edc0d9519f918e3802627d19f189d4c5628d9666a58300b4a154f6789ae3d9a467c02b119d4aa61869496a4eb00f4a2d5259810a14d420d4f9d807a3e725d1c28720cd28961df8ba29443190c2074a19a03e3cb4143902c94231b843bb81cf1926351c607864329c1246e5128a191422289c48d8a20826730f409981b2989f313caf48af49f3b3e748255255807a526a6c0c03d1b0245fc7ce83fd27f1486630586d0a3df5ae413551d18c4607aa8d9ce99062e40fa88dcdcb08023cc281acdcb1e660ff47984feba07a40d42159030872f0e5c57b49f587220e4c4fa4fdd8d0a19749148d369f3b00f47ee48b5807a22d2793c0331cd5367e6d4833a986f4ba469b49ad935a27ba5b9c5f12ae9253e61b8d9f061a3c02294c52905ee0c3c75845299e020bd485143ab8d9a0cea160c993262a3b7215ccdbf080236fc1ff91211db2134c88d41158c16183c08a89ae84f304bc1d541159226484a01ec115007a253a038c1a9239a0ac201ec11500e209ccae3827900790a0e31087770c361b8c2d28d47074d09e633183bb2a3652bc37582790572513497c403d8a5204dc09881270272045413995c70cc60eec141807124322dcc30796ab26ba17e460b8285007a1a0c207891318ee534450e82c112cd00f69b186850ee60eb41d3817500792dce08a9219108624fc2948131027209ccae3828300e2484c9d78b9912261fac1b38f270ef6147c28c920525d216d416a91f929a24a4c5b94f27822a09ccae3893f17324ebc24b811504e6571c909807106ce14a433186850e8e06d41ab452984e601c408a85292b8d30d6045957c8a53198c00d951b295e0ae48eb860f186a56bc94d809a857302b42d88d0c850709cc08a81e4836b4f8c8eb4115836a0d5431282b907760454038827324f6520c291849d13321fa4489944d181e090c8f782a71f5109e61dd947f055906d613c8273036a0ae408a80712a3652bc14189550a52090411b834f05624ebc156955b1e4e02b494792e929a114a613981b52a3601c4a57895517aa14647ce860f047231bc3148d0d0bf24724a70836729a2556a141c23300820a0a13cc2b904e606d413c8237056202a40d482ad00e247bc00d94af069e3c9c29485f900864aa41ec452984e60ae40da8279046e0ac405693af251e0454120823d0a513c9e1b38ca385d21784a70452984e612744cc943112a90b16366833e850755241564279822a3c9c13987cb194606d415c801b04f2019c11c803705624ebc156895517aa028424e8999106214a416196f084f301c413981b50572546ca578d0d23924f7c08a87cb2ab6328c1218201058a183c1dd895517aa18a4a7085f906ce53447f5911f18de1424141934723d209e27ced1d10485328e139951300e208cca5c42b9822a0ae215bd2ab2c9652da08ac2b7022a08e413991b32425216642c83dd03164d4208ac2b70776189c0388273022a1dec90284930fd63e7411e823723ae484c05491cb27be0d3c13981b500e24ba404d94af2a960b54593851f160e30943958ca29f3b0adc08a877b240a124c3f583bb04e6189c0da86230c3a006c038951b25d2026ca57954b013205ec0ba80410486080428c8d0d0a3e4be48e589131a9e103c5fe86d1123e4ae4651cb7329a23e725b9caf715d61944633856d1ecd099e3b692c12835045615b86270c461874a598ca3046e0d3c9d7849700e2484c48993af23ae588413981b500361a143a38773074e099c1b385e9022a58dca5a899724b104569d78273036a006c2929389022a12d400a8b73008652d2651c2b704e601c431381b52a3652bca5986230c3a090c686820125f24ba4038891304e606d4a8d94af25560eecb6d817b030a4a6c9848ccd19461a0c1c0840e9947006c9ff8997239650c46a78b49169e507c5a843818a2a493436842b7856e51141398071024a5b6c0bf817b006e544c0f98fac86db191c2f442b780e209cc15b92e929660db40e08493013605fc0ba81f329ee01fcb1c809886db0db4a5982b725d2189c65195dd04e606d403896030702) (q (ReplayFast.packedGroup 6 0x289c33289c0a057189c37086210c361ddc00d96ff0d02303c2d28bb320555bfe8ec9027148a4bc46f2502ba05a408421a859120555bc681f903d0e2a40eab75cff3243d0d8608c83609c970fec72554eb80fe53aab5dd0212d7637f2b0ec08f2c390d860578360add354bcb3e94052dd12d6e5ad8942add354bcb6dcf1b15cd3bb68e98ebb1dda3b22510cc9314425382b5dc401204d5ae634291d903122a0481356b38e9e4cea83cc30320f12536241847f12995ac62bf921ea1cb1bfc1d250c78ba646da85fd0c7217e435621a90d4a1af03f40b88c3d004d431e86390e50852435aa88c4b32a215aa600d945d0e9e5012b53c09301224cea85fd0c5085a42fab52cbf1012d56f6ade8a2ead3f38ac18b8db2ad331a4425e54a58cc652926e6d699061a0bdc6e656999c3a0bcc6f05697a8de0fda131c263012d5a2e85784352171591613085e884c702141318646ac4b08941158dd8ab53502c2c85313a626060486e54b58cc600529aed35d145d4c4e80782e4a0fb58945d24a45ac8a29144a6505f8e2e4c4a15ec2bd03b50b9617290c72b524302507c01b076e51743a7836d123e0dea506c42920bd282e321870a94131d2ca5a4a05ad1641f24a2ca0f140a28344a28a091272282ab43c467092d59b63069370a6bb2d541a48ae6a6634d7452c518ba31659b4b43903e8ccb4cc4332569588ca56b6057931c91cf3cdc7038229204d200e4738de5100656b2521c66d2d2925264a48487148550061fb801728015a5605882b2a80350041fb5693a6ce17a29d4c60f275145e68bc90208d63103c30886d08d57588c94545c58d621714355478d8f1a000a9ecc64d0ece4f620ffc04f03fd5a4618990b4a0ff43a47af831706023b1c8d0907ead1743841808f58ad13338498e4cc7a63a00646634f5385ee3caa7a1cf431ea55a1e1868f2eacdf036c1764a19807a2862b36d18b203d597e7f9841d0a76116c0d94f1789123c5a78dcb57072a279a460c8c11e360bfc18b8fe8871f27ac5b7838f166d594eb2983f68aa32d5c5a88551169d597659d8389170525e618989789ac335847b454cb89b63e6a73dce7b299559562378489133934f6898830121151c1669e8704aca749bc308565182b61522b24cf031fde288ab1bc31103ed54960bd81750365505e3ab9416a68f0bb452f8bf2a53f58dc73540db81b654928bcd4971e593ca6aac91d72b8d319e8bc8c6709b24a7a78dcf1b1e513d2673b8f9306063d2220ccff30831037e06f80db268e0ba2781cf031e5a3a5c18b902eac8f107c7f9c63d1fe5590e1f28f0cac7f58fcacc5613aca2584ab1fc52d1fdd58f629684be9e073c0c735830d1d4d58de18a8f3eac6b0bf41898f4a9d6b3ad474f49afa08a3cdc8348c5d1d3d257e4d7895f05514b3e5db92cea36746cc79756318b4a0ea2b17c46108be4ffc0cd81a9177d54f674f8d53862e41a214ecd53053927ee2b489faa8fb112ca3e953ca64b0ee4992561dadea57e2b09c867081d5846b8a93fe9faf15847eb42c1858244ac2659130a50f4bdc9439182ac1f17642e8862cac0715942b189faac030b1c4c555fb9d3e136483455f9981624ec60a55eba07e3a6426d90308497092c642462b8bb618aa9a4d34908c952969f99332892b4bdc24a4c7b98f63caaa1fc6cd267533960168ce49a8f1ddc6a34d77807a35da4eec30d13b930860268c20919f134c467540f821e58f246ac2fd11a917561c485d491d70e5447552bf8ed24afa9bfc03d2d31053e0de814ea41300f49044f0f807a5292567c569159d27d64fa8f0e835706aca07533f85464cfa33ec48f0cf931ee0198c7a802b50fc00a53178ba24dfa912d22526c9246626d89189fb700f47ed523180364c5a464c01b11910a2601e8288851700f414542c9807a0b22167c03d059d0b3601e82cc9ad31a5c6b45223851e48c2332c1b92445115e332845699fb02a467e5415806a5052986c47d261907d601e81f48bcf04342f341578e02055a3a5c1ed0e9557a60de9690910b16744424c5189a63142165c03d0595579e24596fe84eb09d4b4951c18eca47029e2c38927894d3e0e8934eabcb3a5c8108f2d18ba40ba0c4c03d031127f64ff8acf13f954b618883131d910b9617284312ca50b9686b842321bd05560aa82e4a1bb4374a9655e3ac922fc43a6868486db006c1b655ddadb228caaedd04d1e620c5c74d55d9aa7622d45375439929e50e2ae0d0c11d82136c87055bd93020aec55c55ab806e025c480c00f1201568e6758a32ab430ea414a5575aaea2e0a7a6c31305fa3d32acfca3507ba28c2ac5c6810d061112abfc43520c939565c1856d16d10eae8328e55044e3e5a19bc3ab039a0cdaabec77f102e0f4284cd0990c5d27ceb3789f2a53f133494f9136aabb557481355799c4a089c7ac50dda1ba10bc21990c6aaef3d649a090c0aaeb2bc41ca89eeaae72bac5b7839513d52cfe59f89e4aac74f945c1533bac3a4cea9b9cae926e62a72866d0c5219a0ff471350dda1be430421a90dcaabb40b42189020aab744ec8aa83fd1cc5280e5678a030ada27f2aa2cf53203e089c70f50d588564352a97d0b9216a10c485742e586ca0b941bf552da1ca431421890dcaa4b037c0d94fd7a25a3bf426d9172940323d41828f8e935b28044d641e99fae07a2a20ca3d145628b451f83631439) (ReplayFast.packedGroup 6 0x2ec131801b03560d842da971f01fe03e4a5a81210a32124c5d286830a3e09cc3408469012205c49888065035e4fbc3998c590b1e17ec19e828f0c3a5aa45f992c911ea191c1848bc08c8f191c5e082f10e223fa414c8fbc8c8f40748308fe720de0bc40e4458f9006090c5008a1c86df098c00d81ab2e3e05fc05d826306c216d495380f9024214642498ba50d06147c0d58681003602440b8931100ca06bc9f78c59217d0d8613181ab01760dbc0808525003602449888361092d0dbe13181ab00365c7a131c0bb0d0206ac2c783b904c64b2406b868317e6006c1b7862311961b34130874f201e191a398caf115ee275c5748d191539163e13181ab06de090c0f0858f0a3e529c082458f84c602ec1b7858f165a52e430e86230d021a0c432852509e21cc48078a0f159a23d25fccead15e12cb61318b2d0a4a13c480790be965b098c432c5150d8f529c8c0458f83560dbc1478242882f1db4aa9876d0da9098e1b794b9017606ac341868106de006c311861d04c64b1cb2581c10a4a232c36492ab18b64b2417691f52a2a13da131c58f003602ec341868103560dbc311861d2556316c647890d1a1a475c12181e1126a1b1c1318691165a105c234851f092616d443244178036149492684970b22025c20b8280965b04445fc426381761a0c3408c8f06de006c311861d121a06ac9558c5b0b1e24d43638d0d23ae090c0f08263191e343423485190382147c24985b5242a2196633838f10c9098e00d82630bd121965e087018e020c3c17b8eaa8e033f0476b426384c63fccb4342638e9e098a363c6c72cfa433ca4f8b41165a2bda363d0771d72266c85788f92175163e05d81ab06de188c30e8ccd0276070400d86830d024aac62d890d191e3f7c2f486830d021a4400d907f0a2a219436387012dd6163a7efc6830d02006c486907f0a2a1424281840f1fe62ecc2c7c58f18ce0e3c47a4fc185ea422262dc8ef2c8a516a1b7c1ab10863f7c1b79281100646441cf94492592313c62d4d17a75e1faa62dd2811be6345c6718fc118b546461b78fdf07520edc6f9505388a6060a6f9c12d0242414a1b7c33d1a1a475c7ef81ab10060dbc1cf8df31006210c8c892c91196592c17695152571464642182e9145e534450e4df3a32241fa1b7c0bb1006323c7ef88430d021a0c1d4922b244e4c4c6f9851506de5462913c8031196592c51786b30382489a6f9c3a9191e4c4c6f98a2f143a4b9c5ce5313989e28bc1508a49949228726f9cc8f255614545178df3143a4b9e6b494d0a4573f7c05d83a9100634348eb92ab10861834666813b03824644a3083f10a4a006422592e7266e4f0a8c8c515258e140cb248c4f19d657727efc1ab23224a047ef5191817624fc0d586811a1a475c8c8922b0c1624ac19e95fca45724fc31785fb120657f28c8d1911196592c23c86b3038217ec4018a2f244f28e450e8947147a099c3508a3ea323313c8c8833d189e200c51791d193365c54ac251918c1a18bc2fd880320fe145428195a2a0ff51bca30505397e24cb27efd6c1265924468248e0b07fa414a0d5c0bb0d06026c0de81ab01f203fc08094e7296a200c121893f1086571c0908fdf25924b1c46594490a4a1d3c48885b52bde1caca2594049fbf468462790111e5a40bc7e0c301143906ae04d81bd01761a0434192ab1a1a323c94d964b21f206acb3691d1189e3ca48088e972042408c47c902e9beb19443574de389260fc2669cfaf004641025d6d3fb1fb52cfe0e0964a95470ff4819490da4561cb234dc03d14dd02eeb91907f003602ecb9295d905260a3c9b18d290d3624340de809101f206040808171273e501498882e70a4a3b0c4cb8aa32d865a6c8c88af511062f8c5754aa39c06334c61e490d8d365c8c05d97252bb241fc694828f24260b0c149890d2d861a14b4d877b167e4f245668aa31bea3f048418299063e2aa259fc293232a4cb2486c69b2e4602ecaec8d290c3a380c666812d2bc64cb234dd72301765c94aec907f1a520a3c9b18da90526010430e85fb00364aac686971f1fbe2434b61969b159a360c64c869a959b279459f8de311052a8e05c848d2cf62a8c6fa82991bcd1a6e1b68bad20fa140c566869a921b187400d971f1a1a34a40208e03199a04ec0e08c99175a265c91340bba0fe5c8cb928293051e4d8ca97955d0ee61decb7496bb121a4c4c909801b25565c7c7ef8b5b2aea123405d8710ae4b2a1483f5723867a41fe12195d9189e4c4c83f53838d9a232a83fc24310064e0c50e801b2e3e529c6d488cb10860baca1c907f08622eaaaeccda911954e0e121809b05aa06f4aec8121270600fc04c94b500fe2fc4ae38d0b189e330aaecc09b25360434686824323ae24fc9fd82431a1a3ca44018da911965764701860d07ee14542818fef14655c86aba848d16b55c7e04980912e3b46b494d4d299a522b9a630c08718c15a4e23f848312b1516e47796929bab3754a2d8dd29bab0fec2008dd4a20f3b447b490ef01ee441a9d6cbf127595c6e06b8bf283f30fc41f985d903f15c56150831314395c4e2008c308e63006c398555da4261a14012955cae2306243425709a6ca47e2614c505185147468e882429b730fec6dc518fa31e259ab83c44f03655c16263929319d5282e1b98a0aadff24ec2c556bf8c865afa332ca291436))) (q (ReplayFast.packedGroup 6 0xe063a38380a35f07348d75421862e03da640c1cd19014cde3ab942083d351540f44c8f8c7e5482360c7770d810ade64782b6933f157c4cf488587662212545c751295d2a260ae933692b33d0c8d08ba692af2a2c4ab895908fa2a229fccddd1bc213546e94397a96e0e5c9fc4b41870a0e4c5a0414d830e05340a984c4872f0e5ca5b566983120ab4ad84449890e11225e9c66d01622f4ab32c03d14b15976b7693ea854f0a9caf75655869e592a549c5810985256e5498485090e256a549c95909122a4ab11c5db0d92588aabbc4cf299d191eabb864721c154b69f9820b0eae4cea7f0cfe1206d447615f897a8e6b07b40ce87349e873d0c5d0cba12a5a4474738552d86120c1c7404f439e8654b47b083151cdd593e0dd8966ac8b5914b878309061a3da2b26cd1913f94536111914cac8b5c3cb488f5898d306ec634563589362664a1c4ed7ac8a58d25d0c30b060a0c3476b47018e02599233bc76b0ced01160228ba0ac93407c81782fd20215916b228ea7060e40fab22c309061e3a62b1ad01f205e0c5474b49f393e62bd25d8c45f08c21d245d8511393ca44227b5ced31ed60c5c8895631a386118433483f6ac5b0c5c6e554d9a9b2418a492c9251e1119ee33d83a8abf71dbc5c2420da352460c10649a3ae425b6a4b5d5fb20c911d623a964f134511d64b5847512e146568ca80269d673acc5c3562ba0d63a8c2699072ac13080c99941c9a03a41bc7f381c920c146468c88356a83b232415581a3283957f62de877c977f2efc23350bb89b242eaaf9c29d148926fe197836b081d26ee4dd8485090e26faaf1d0af08c95766765831721ed568e26890449a7b34f47ba4b17ab4625c42468b16ab47123c245896eaae70edc173557182b61522aaec25b1d611aa635481d8a0af415cb398e0eaaa7436ca394ad98d762b62a91c3132ce147568ea8990a1b74bdc86d5519acd202b405883f2a93f23249958eb0a1b7436c7ae85cf2ae13eee79f8fbb043a383a9e1c51127852ec60cd85c2935759544d584711761435e0bc90d6a91308f4aaa45e38bc60ba2a2dc22104323762887c46519aa443aa25d6ed18291e363c68072a107136c8224eb1a4e20aaa181ceb11da244341819082837306e42d95401a1b655029facf0d27223eba484c9090b554f768fa84f6a673082c1ab53318b6a319a98ad1f117424dbc08253138a32228a687d6711a1e2d6a973d047209a132c82450ed945e43b44c052dfa5ee302c8c142a5ac121334b1541cf839e08141528c5ea4570244913c093004d47465758b37070e27aa8c8c6cd20fd452e14e8ae6a1db0b1c5a950dba5ee3d74464962d05553ac686d8eb1062a428a86dc2fb05fa3c0286ad57313ca0c6463350bb89aa3b2a26bced709ae43da85bc2ad11920aac3ab875124e2035c8a54e5ba4e247225e9c375088a06ca4f2cbd32a462792106d541041a563402d846697a7396c4f249bb937612245e950af81564f727eace59043a3f525e0c97928922f0283fd5f306ad340ea719706835f340c0d794230a622ff20abc15705cd2f065e09676a0ef2bfc2448968a0570c441898ee49fbf3dd47e2821d1c7d0e3e63e838e9f834f248d08f4d8d2e50121bac1b306ea59ba78bc9db0aba2c226f2c6fd2e2d036e173893505d2036c22a8a5e9ac3006452a4d198ade15b44e54d13ac9a2dba1bdd65d15e10c6663e831906f60de434a933898f34b7c7694c7386ba2c622abc55717051cde17c87368a57195c2954bc1ac6a59e217ccf4d1f4a0be485540df81be0baa4bcc9791ac1291678b96f292f325e47cd83151cf128461058a1094834cc45034a11821e053c94d46418c8248a24a2d31125351b1e0bc8fac8ccb05f40bb8c2e817702ec31386e10a422514310861b0d8e1ddc928801b142219949b0872d25e228bc1d182912426290434085a5294e46046474a418a46146c3bb969b23b24c5452284dd1235199605d8627067a284405d8627128a09cc36386d30cca067450980ef17da0f143e1880518f233ec1868a1c8ccb02ec370801b17821a046a38a110a4614844a2877724a224d433281bd01260244b8f80f9235a009c24b80af18e5199600d8d470c4e29045d386649783284405d86270a461b1c3bb868523b24c545228a2f09ba2872508c0bb0c4e0cf440149458176189c28d861b03ca25143409401100628445178d81140d251605d862703ca148c28d877724a2200c34291d9240a2514522961b0fd115265d98548965b0f3caee4a418c42186c00d8d472c611b1e36380410176189c93b46c781762904121851b00361b1c0de80912e3e5b3c0b8817f1bca0a5451791d12cda284c689948921a91b1e05d85210d8e02ec12185230a42146c9288d0d191e2cb48eb88032056577450e95bd19d6483c5c4d07f29a12cb605d82430a36200c517907f23a1290605d8627165a026c0de8a4101fe04847d64a41813606f405d8627165a148428d92ab1a1a59b45c481851e52200cacc902314812e263138b2d0a46148430d86210eee006c953890d0b162ecc607868114325ae2596c3bb2b8e330a566cd0b1a51220e4418b88941f2bac591834516d9280688088658862109c87641af834606bca114647a182133c86d458f83764fd21b7c07f08cd0d86b4590b684c701fc30b41ab882a1b3205dc01b0356098cb8f817f06de) (q (ReplayFast.packedGroup 6 0x37a2903c3a3256a481c90d858925c207cc0be8177012219841d183650dfe1bec29992570366119c9e5966ca4af02c4a49502ba0565762917c04d043a5212903c3a3200b06043994f1d847a5c3a3f3c3651219161e0a585870eea1cac3f38a8380364d823f3d31b02961f9c2df87750b0e2a0c399872b07461d5478e812728113c762c3931b0b7e4e840a5873307461dd439586f905aa1f9c3aa92b90dfa5baca6f8a8311e605d4617900527863094633810f1aaf283c85f427b84f623d2541c58724362a0a5edcbdb1aae410c21a905c97b745fcb168f8f18f60bfcb27909d0852495a15ec5f105792a0e3ba85870e661cac1d086f917b62a0c76dc2d505d92f6e2c3873302961dd4395922525e12a0e2c3814b07764ae43ba872b244a4c6c5ed8a8320fe3efc05d4a8397b6161c39983a102960eec95c87591db61dd4395931b27421f9c37e86f91eba0eec7df82d50a324f0c2628c67245e0a74a688a8297b7161c39983a102960eec95c87591db61dd439592250cc60ab4570c5f925990dbead8829c85670acc8c1414b95c20dbc98d93a10eea161c39994df25721cac1c183a307423c740ba8a210dfa1be416a96eb27862fcc6128c6724be2f6c2299525199a173c93d814a97b7497c00d8467203201040a5436f8eea161ca2d92e100860e8ca6f92b90e561444333809911e61d545ed96eb06dd401628f92e09def17e460e4edb8746538263dcef72af23b842168eda925b566463d427b9f1e481c496827b050e10a48024fbf8b7e00dc7df5511806e2f82a4ac72b0df61be46034f1d8eea161c3aa872a961b5a6478e4ae189324c6a550d4951d91052e14e92f714ba25b45508b09161a052c57052e78a0e06ca835d2e72a2241aa9d0d3a10746516e2c38732a74305fc2c393a11ac3048436346018ba6173c6b08600a7a700ec11f961e9f57483ca1493d28507006c1414721918e079c20083fb1baa1c8470145979e56165c7d541e7a8b6079ab93c23705095c9611c93aeae47102c98647d18d1a03343e842578c72095a354c5f50d515c862fa85f721915c5e18f824e83fb181c0fe5715a25e448c216912c924710d44915619886210ac89f53778c1a4dda373c6e70d0618c234fc69f2c3256eab87c233047e02eaa42c02d29095c1e0bf903eadff16d424b4b2d965a56f2b79c011003201e2b76c05301655ba627b93888a1f0ecc58f420da3520834614850e82cf06dc0b3553599c20a129c6d53520954ace9d7866d2565224632c8890a45f2bec6c08a5ca37748bc9c64bdb97b646ea888d11104d15766aec8f62ad7716d4acc4cd789ee140c66b45078a0e4852b5cc71909fa41d2a0bd0710e2e41ca505c91f1416103a0fec29900a207f2541c03d150506ae0d59416ab7f148c4cc5295a52a5bfa57fcb010c962bfaa2dd45b2b7d5aa637f96918eea1cb2308c61107ed5a2e6f78a22aabf557c7ba55f7abee1a7c514453f879e4312046c467011a14fc22251578dfe09a283dcfef1695373689e8e6507fa455a490cdd52d1624841868dcd05e6100484949218542248418083fb20f55a2e26e8a048c0b0e7c3024ac1807e2b0254bc70515cd2996af08a9714c9431e17382e90022431aa17cbab29fa10c4927c8db215a3e9c17f8f0aa3bf50bc92743af875e477ab43c1cd00c6009ab40c1ed033a592c9558be6a1cb1cac87287328a7f14fc20f567ba58e494429256798686299ab3bc6fd2b6d42162b29084ace7546496f55cf9c1a10ac70254f395ce52deb4089e69dd30ff477453a18e9a4e82903c27b050e3ff21c8c39114dd433e7ed8a5887230e444f349e1a96e2782866c1d9240e2f2a858d17f12221c5482b4a43a19e0a8438a90cc924353cc7104819805e2062159cc6f0566290cb3340e181c2023429d8920943f0d9c85895ce93c327842b48b189237246c50f564f9f463c1c17f90a8ac5b412ca4b8f3ca03306a407290ae9fc740ec8399071203209fc7f15625a8ba5c6a6c8cd9112cd56a6908832f127548fe217904aa33f50ac2f44f159e2a3912463d19f118e374c10c8de89c37399421a8e629c33386c21a8e189c7b391491f8e3caaf310d42158ef4846b13049498113046955ce04d817d1f594bd60c492f52b61541e6d7962d1c1d31ee14e8c7a9cab541c72a454f8ace153a1cbc9f5072d2c1eab98b06aa9b00f453946c7813600fc3634c7b98f63cc474d94ff202931eea4b8c7b1e7d548662c8542aa231354264906ea6df4be497f82ac86d30bb49b78368829b053427b4c7ba92e31ec7355117877a0efc88b53df92ee475434f929891cb13e44724c73ab520ea21aec35d18e52ed62cc859d0b3e2ed2473c8e7175f5894abc4b1585762b1a3a5c74b0429293600f815504e1272e2ad8b788a9f153c5be435d86ba153c58a49a9ac9e2bc24ced3df149a272a4b0c1ad12c111b623689a908e22eba236c46d090e2672a5bc5670ae6277a526c569149952be07e87349b23364450e53fd81f21cd2835d06b099e41ca2b0c561161615b458c45618ac2159c587482585462092534c78f14d1465616f9194a6033d0ca248ba68d83188436042b7833e0ada2c7c03d0b1d37566ea930099cb4ff47a14a8b8e8a2a2a46ac5f519c909fe13f88d496832d04aa654558afe544299fc1a3267d4c5e00d9316854f18fc1534d5b811a356a6c4c1d11b11) (ReplayFast.packedGroup 6 0x2fd40778737077659c25a2c3bb17ea1d343aa872f2d1a159c8ea4743a37e03bc5098bf50eaa1d341dd91f312361cbc3a1968d23aa59c42b38ab79b4a33dc17e8d2a92ff34cc38a8d2e8e871d343aa872f076e0eec66e8cc119b232ac66284d50e320d6c13f8b4512fe2d1c3a18ab6923746fc0778293123531466288cbd05fa2bda628c19d076e0eec14c835b156d2a6e1ad8a9a97eb06740f6812f237e04c405d4b4182fe403a52fc3b707762aba48dcc93034a05fc8fe46f58cfe4da498c42d995ee0e8c4eb41478dea0b640a34045876e065c0d181510089116e1bc939d05c217a4104c20927050e365a08af70e1a553c1c68adc82ab0e740aa437d8036024404991ac815702ac1db81210d8e148c00d80ab01f205441db861701fe42bc4cb849724e214840238131025e146c1ce873524a202ec372845b0ea2297c8d0837c88b70e740a88b0717ea0e741db8b07081e1104b5f8ded2312090c48d40ab8dd60edc0a8845b0a46125c6288fa90156550c291845b214e127a628c52108b6148c24f8c511a8f4b8405d4c51a5360434291845b093e06f4b25861b0c4e084a230d51927fd0a9e22f82a708c11e366338b4a88b7148428d852302a206f400d86e50dc21e341ce832b0122061c94a80930b1613048d68c7d125e4844609826108b648a23c6c52125c205440de83b70a3659b437086eb0a460d6400d86d30f1a4ffc4cb8c510312303c6a394712ab1314674f902720d241142f984db061e00cc6248c51202e1304831478d8dca14849708151037a0edc28d966d0dc21bac2918161056e1e34a8990b7215a42aa85bc01b0312351cad850ad932e476494850ab9d3e41a48228f371ace32e48ed96d28f1b02ec94895b11d3e413c8138e0720d241147d98e030056013c26d830f04461e32853c1bd02a20edc00d8091012646b43138be1253507fe9a08dcf1eae07fc7b045a582b24a2219bc643199a16945d98a0b066d428e3a3832f160d1ab634586aca13f26542438b948ccb23cc332809aa1370f5c78e5093825a0484b525081a5325a0cb384c8b89b6322a80ec5fb18393fa61198c1c8237046caa94fbd84525bea7a8d28f046e4bdc98e4eb7819e1e840794e1d89d24a5a67dc631259a02ea610c5f5005a0c3411481dc85930b242638c2125c2424a610c005214610c485642c9a03a3adc00290a305923ef485b8f5119f63fa484985f71842108c70e909f12525584b818459010a5b4400d95e89fd351141648fbd1c3a001485180b9216e3d4401e939b21593ade85b8f511d6e17c48564eb7a16e3d4400290a32136407401e82c91f7a086475b909300a22a5ca228e1c9d6f0fec9a04a97807a02e490549b784365332002d01d05923ef485b8f51007a086485685f1000a1ef40fa9593212646fc75b4005936e427c54b90b71ea242b42f882c91f7a086401e87d50f92212436b909b272a51ac22590931fd200d431c8255000a002491b89630a4e07e42e484f9095a140c8534a9785923ef414c8fe9052e26dc84f961d05224faa4dbd0ad0856424c216959521550b26b2782c9203a2a5c85690b71ea2089c01e92e921264d042158435098e427c855818521fa529c4db933d0bc2519a54bc2c919f655e484d8f5d152e473411b9541235226cc30991c92a4a244c14885a725664f043184a97aaf2426c031860f07ee3d74164901d007a33ec84091e528e6554c3368913052247946078ea88593183c80e803d216e3d44a628eb70e0a2a5cb168e1d044e50d43e087ed2af2426c03183f72e1e08dc8f29473052e0b2405c90a325d24ddc85690930856427ab87d62d1c3a42dca6287052e1d55e61fe9578ae1f42dc7a8901d2d5b089c50e4a97a16e531454b564f9c3a58b611c960f80ae16c2a62d0ad298a55e69749092a94305fc560c12d1581482e1ff920aa16f5284844d01d216e42243a99081007a296418394e71d6d42de84487532102010414790ad203a3fa498285fb067a08cc7de8299216e2a7418395791d6e424c97790ab0e661c6c5645579867a40741478fe904663ef414c85fb260a42243a99081215a010485b8a9d060e531475b50b78ea642dc68682aaaa5331bc8f29552a98b10d421590ab21fa427aa50d0ad052654a484984352a9642aaa49c23d24ed516e2968c0aa79717ec11e96aca787476c001505382f6414ca92486f806e5674480886f17c14eb60bf812b023e4eb294fc71b227548ce3b9955885af0d5c16b91f52b8946ce3a3907e9a8346cc6a0929ea43b2b749918aeea40f0e8cb0292e086570e8cb02832b0bf2495a195d2070b0e4a441d1873303024874919823d069e0d049e1890d0a96481c2c3897915ea259cae98af103760cac43a88a922b62b4a919c3a30e6605f40c0921d06ca024c04891ad2786243400e9605240e161c94d8067047208fc03a96a703e63d0c948852524662bd40508aeb2b8234a45fc883105854f0e1d18733240e4a12486c3650ee2187c312890ca74318349c4531b81f25282568c31f15a1443e8879228803b1d1c00e521d87465984903931b243a0a545bd85fb183a0ab290ed21d25d2481c2c3960f093e487c69b531b87461ccc0c0921d25d2481c2c3828f1816127c94889792df234da92bc09307b1481e90383a30b0e125c90dd3632569481e90d858925c2481c2fd8f1d298937a61f4804f00a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x324e01680311b7931465aa876d16a131365a8849116a52fd685a8f691da20c2cb204bed806e0d5403c4b45891a51440104b2f8cd2183422f4a43a75e18649ff4905a8ce14b42f093b509865454482492f87ca3c04785892f08623b921f2c92f1dca3c2c1f28a429637112cb7f4a5f8bf63fa2497c5f907ca0f4c4978f010a3e4a42497c5f907a60f947f646c18a3a18c21f2c6c11df23c2c1f2842b1dc90f961f2892e8dc7112c24b46c1810a0f947408f0b0d8231342fd92e91dca3c7491d84311e021a0c52f860d0896500431796130dc602ea52fc3e51d0217ec9748f1d010a3c2c77286c11b8a10c47808683097248ec7538c4d1de20ff421a8f090a662e7431795bd176e4dba1f2c3e525d23b921f2c6c11b8a074c7858c4d086210ac7808ef907ca0ff4778860d26ee51ac666805d11e651bca92829487cb3a9c78586c11b8a10c4780803d1ae6089c01681db08563be425c80850f7a1f243c08c4d086a3c242998683081e2c6c745804d07ca3bc49bb939700ba43fca3743e58c0e0f9467c8a5e96373a9c01e8d731e161b046e28227005a076c2158ef908623c0421a8f090f8a1e3c506937723fe3bc2582c085003600dcb6891ad21fd2b965278078956f56f401d94c92de62ada52fc43f14bd2adea5a90ec8d83511477286c11e0210c47854a5fa3963a4a360c6c1288a3b92360cf0b0d82290ea4684351e111b06b168f0b288a3b9452f86830d023a9c78594451dca2adc7788e8b15ca5bcc2f786c11d0200eca5a8a428d83240430380511d4e00f400d8219006a0f144b187bd052e0a643e48e9300461914138831d0d82313c09c8ec895cb181c028803d189a085c11f82410c3a188c7408ec9078a10ac3de8ef90f92008c67c831f1d260b2448f92ac956f3c2c5ec8a5f88563be2521cf0b1d4e51147728901165a10ac21a85211df23c2449f80372d62025a509c0371f8d24be1eb8e808bc70bcc1644157a41e178c497815693f727ec2b9856713f127ee4fd8ba8941b07b40ce946f00b6017c87f497f8346465cb18491b916244aa468c57b26991cdeae88477091a2c12286c50d024a595490c44fd83520cec97f445b93ca0964b3844418202026a1bfd31d01750d460a58d60855f4be4157861d0429098e89c8e6107fa454a0e4d0031bf20ff47fd41a5ade25ae4a0b40f1886a2832022c131025e03c40bc8171008a4db40f2801b0296547c6708263262103c604d8045826203c41498045203e40f481f81c920260bdc0d281810e660d420d2c03f05264a040788045039240fc80f901305ee078c0d2837f020a036481c8aeb099e132c93292ef20750dfe149891b029640fc80f82f70036185c28f8a4511a2127481b41a5829600fc0d2435195ee13f481d41c9a502078c1478293003600fc0e4835101ae4a040a5803f27920bb439b85e48393035c01f837e808b4a041478293007e011406b81c906ff52ec0488fc11486116a0e4c0450526052c01f81c901ae4a0401f837f27920bb44f280910bc90dfe94081e3051e0a4c00d803f06a30d440b880911f8252bc9b3943e86a34a040f1828f0526006c0a5803f06fe06960cb81a12d490116078828f052625fc0d2844118fa4b4402284c70a3e13c457b83511fc5069614981a5142604044f24a13829600fc0e4d6052125069614980f112fe2bac14980f112fe4a040f1828f03923f9483a901b142606941ad875f15ca1c6483841c9852603c44bf828f04e6297c7f3908906b62adc39990fd0ebe072255bc9e515ca060438d907294bf0a4c078897f2502078c48d828f0036052c01f8717034a27944b98ae5163606040b8925720d6122406c86171fc242bc24c41a585261ccc0c081a4808b01141bc40f182961cdc00d9281123603c4996814b02e205e40489311187a179a521c03f012250149fe96b2942741b426784cb20964bbc838497fac920bc418482c89237426c94048d7a8de4c72078c13101e2035c5bd81e3051e0a4c00d814b007e04840968bf1212605c47e0837f08b71794176411d829604721bfc37f08b61c0c8d0474d93e24c0c4a140f18e8603c404881710e5e59c4149801b029600fc08080f9025e04c430b931112ee42bc02e832b23aa1a9424c90d11b06290c17890888e87052c6f9473780fe534a397c18104ff13c40d2d4a728c9052e5fa91bf1426069439b8bed1236052c13f90fd09e21d541db83bb2d222d148ea897713ca59c43528d3284ff1d348df873717da246c3aa872f029647cc0778a1317ea0edc1dd827f23aa1d0c4f2897e84ff331466e8cc119b232ac66d84d504fd052e0c091bf0e6e2fb448d80ef11ae1d0c0a591f3033a33748448cbd05320d6c52f4743a37e1cdc5f6891b01de2fd41dd8cd9156e59c20a5c8d70e862fd40d2814b237e1cdc5f691f301de0eec38c8b2f23aa3302597c719033a2cbc18f8c51047a330a597c3b9165d235e8df873717da246c0778bf5033a0ee41dd8ce7198a235c67f831f0ce91d0e0c08bf5237e284c1dd8b7b0e851cde0e981a517ea06740f682790a4618c20d2c1a5237e284c39b90fd168b336c2158cd0834b069448d8bf5033a07b41dd827916f5069639b84f10e6e1d7c0c087550e9a069487e872d24c11d7e0c0803f23691cde8df8a130e6e1d0e66c843519b51cde39b817f0eaa1d7c3a6875b1a751cde5a28743237e) (ReplayFast.packedGroup 6 0x307c6da8eb9043e32b473881f50f7a1f246618ce31d9a008c18e831f1d560dcc1fd85d31a925bcc175437381de3b5474c8e7103ea1ef476680510c0e3ae410f84311da21f2467c8e8f00460c7c75585d929220dcc5ce86830b7a127a1fdce7118463a6475c821f03ea1ef43e48023063e3aac028860719f23a3c0778ed5000a0fec768948d2dfe1984341842b123e4ab47674c2398463b52671cc1f1b6a3a1474c8eb9043e32b473881f50f7a1f246618ed512525c0c30692c719fe0a647478d4919ce4fac6714cff9d32307c6da97031d7233fc6a4c6230c4a420267fc60d1d3200f45298ce7983e36d476a82952d825b24526864519c710ac7674a4d86ca17a413887031499330e7428297275e1b5cab08ecc995b307c9828db4983f0f341b28067183e39c465683fd08023b34768860d279617ec66080bb0c5a18a474c890d125e330c8ea8cc5ace21a94290897699874ebca8c85170939330607785fb279618341198a5f0c2631bc4d992cd23525504341850925f20cdc6074cb19a1a4722656ce99183e39c476a842b195a3b3a657c0bb16f532b6042833d046632aeb7a8004984f520c7a74c1f9daa3a642188ed1007a089c1e287c50f1e10ac7678c1f184710d47694c1f805e2c6ca4c8ecc98374bdc0024c1987fa00121c8c39115cd2b4603a813a95370964a4f4a698cc2175449343bb873e5aa20c6c55d03190ee603a807702b10ede1018eb086735b0455541f3807a0ce20ced5cd093d052e2fa831714d103be97483bb033a0edc1dc8a9b0296308c07781f3183632ac6608d6105f60d6c5688cc295370eec0a58c2301de07cc6b0814b033a2a6c60c8cad195e0beca2c43bb9ae606741dc83bb198a052c61180ef184e07cc6588ce71ac20a6460f8cfe9847052c6d14c1f863e0bd454c4a9b833a0a641db83bb183e308c67182fb1535307e0ce83b907763524554831f183d365e03a8077004d35ce0a58d729ac308f46b04d73995207ca6b0c3b92a2d29b62818ba48d57183c35543b3876629b269dc3bd009e0ff4abe463b8a0618ea699c04f0c0e088467c4d2f89ca2412695ce191c2533de0208c988c771394b1e801f0c750ebe06783ae99bb2b2451f82bb1321331e66384011dd1331e6dc8dbc992708f49c241b1877e06c2636cc931cf200ac6ec4c5b8c1e23223f3c6230fcd30a657a852314892e4644688c2951717c442988490f8e226c54581de81130224857841c95f30c74642409d81060614148809c94d300c465c946914d21f12566c30b045251a2560c0972d82026a545c651299d001ea34800725812856066868d1b2d08ee11d929a80030004866493ba40e0122495c3170bda1a2c2698b9310a621243e3889b1bea21ea2d2c3650b49248e0a58ac091df052c9d642b381620aca3adc43112451d563ad95348d8f052c36343758eaa0dd2103c775040d23ae3ab90a291bf042c98d482580b6209244ac75515150f061e091168fcb0f3469b47ab807e02540bc814b18d91d761c190d4870314841c0473f8eae597a39eccc725151ace01f90d6839f0eec0e745d798524fba160d3310581155e929855686eb1a5c1ba45d58c1a41f21dac30f0eb90ad624484711721081e37e82b4827b06445ba40058baa2d5486895bd2d862ae41da801b000a2d443bd87e50d0a188c30e8b4908d2167c32d813d13ce161c5ab93d70eca081c5a786f10ab65044af686b328ba2cca09ed0d1000a2d443bd87e52b7a1754b6186852dfe006c09e970916ad05a628f8b4a827b4344ade85d52d8600145a8877b0d0a11a43f28b491572081c2eb8b4e800b17545aa89810d3616a40dd8487027a279c1958b57000a2c7c6d88ae6827b2b9c4c085d516aa121c3d78873113a48b43b690d12b7a5b0c09e86b30e7a1ae45a68515169623ac4838b5712562cca09ec5691302121c2ea8b550f5e21cc9168875115206ec86895bd2d861a6c00d813d27ae105a09ec76d0ee6188c30e813d0dba105c187830902d1175686886272b7904f609e814316660e7c62d42078a462ae486885d50af628545a4865b0b3e2d543b28ae70e1a1a6c28f851916962d34103856d0d7259f4afa8b328bab2d543b2870d27ae4344ade96c313022b9c3bd8f1b13ce15cc0db81c10a3e2d2c2ea80eb166605b449783b7242205743d586b311521f9498a95832c722b32178c39f0645081e2bd839d27e1001638693d505e20e0c00282072cf90bc634d82f10de62ccc1ce820700090bc65a889810376159c9e34207a3261a6c00d820701264652002c70d16aa4344ade96c300362b9c4c08b5127ae06ec002873f070659f40a888ef11be11a46ae8b4d0d9e188c30e945c800b26045a881bb0e1a4f5c5738b5521a256f4b61869b003622545a585632b7621cc44e8005169e0bc49e3873d25850bc61a083832cfa24ec90883352cf500161dc870d0de24afc1c1967d060e0bc43428151125e0014311861d273a1b34b124895930206ec5aa8515169a1ae424384168e7f26045a881bb0e1a2d542d78b4b0e7e1544976473f93022d440dd8b552b7a434400d95b511be11a46ae85151699081eade82070e8e314a23dcafd15f211ec4b44447814a051420581670f4e20f443084470e7e225266dcb0f21622bea135c26b04de01c46304cd98a3e125a668cde30a490d7eb76835e997b10c4217842322c9)) (q (ReplayFast.packedGroup 6 0x1ac607786b097e303bc9f74bef81de59ba5f3c0ef2cd92f86077964697af03bc90a4bd381de4d1a5cec0ef2a492e5e0779612971703bc7f9441981de10625bbc0ef259d2c960778c8e8d9703bc3654b2181de508a099c0ef02652afe07791e8954303bc9b84a3181de49321c0c0ef0701185e0778616945703bc7d4498781de4d5249ac0ef21f1247e0778c5e91fb03bc67048f181de46ba0c1c0ef030523a60778c3c8c2b03bc30a48b781de24d242ec0ef185d21660778c2482e703bc0b9484181de2f5a41cc0ef18011d660778bfc8e7303bc5f9471d81de2fc2348c0ef0d2119560778bee8b8f03bc5f345c181de2f822d3c0ef277116860778ff68a9b03bc5ce453f81de30fa29dc0ef123d14be07788fc89f703bc45b44df81de1d62264c0ef0b4d128e07785a081a703bc069440f81de103a0d9c0ef0365122e0779220868f2e2c23889948437086c9d893b70a7617043ba821b0e4a0d1c23c80b1056d11e607792e6868f1dd4392821b0e92006c1a38479096e140caf180371c06171c4ca8b970912419a23cce1d25261304a5389b119520a7457543478e4a4edc1a38e1d2c7d0d1e39293b70e92006c25b85032bc600fcb1f42b7800a47544bb9299079e15b4b2d421b8926547461d818fa8de518a01dc13900ce2604a2296f3025e04d4092803b0dca1b8428d85210a4624a44c389851316086c4c484bf0946319c0c782b713060f744748eea856f03bc30d8621003619845bb418f8a9a128c4c0898d09da122cad28875031e216c1ee88f1130625d492882b725b1086e4c289810036086c4c684ed09161dbc9498c670a9616ac43a882b080d086e07786210c362ecc207868103dd00ee0778947007604bca22821b09ee0d1c28a89290c6211e4330893f026a240420f8467034654421a3c98f0a2a261c35c851f131626044688c6908fe0d1cabd421b807614544c3851f1316263c4a389810942086c1a3c34912cd086e35c876d0dba22bc42f84ff031611fcabd403b88f258b44218631131e04bcb799445128e04e44c2803b258e25d41a38ceb0986132426f91d3154100ee33096f30a4a4a4cb8284931d1258a410d803b1cf511e6b168843131e04bcb799445128e04e403384fb130a14bc94997051d120d1c10d89751cf617ec23c452f80ce263c27d89852c5a04bca22894702721464963899712ea0d1c24b95c089f7260c4c0851f0a2a262c4cb89870eda1ae442c44df825e5bcc4218139273226144c0853f099303bc09c866119d65c1464a852f0a0a14b42078683124d07be3bb91d903de137c2418471169107be3bb91d92d42189c291865503de5a842648627181e285a264cabf0caa148c3bb91d90c4e28ac51c81bb0c4e28c428d8a3507ba1c7441c8841107a217439c882b10e2148427d84030b5a13245194abf8eee5a843139363000a28bc55f94311f6e3eca55fc62706a62f4a515c2bb00da381a0f7d561033e146c92881ef14562c945548b1f16420aec1ee904e83df07bc55c8abf158624e455d41ef9b3607bc5188a39127228ba0f7c2bb03dd366e51a8d4d03df07bc7d946558eee1a1432a91d92d4226044ae8983014e366c0cf851b24a2261c9a589749b37189cb508947181f1bac5e9c8e7154749dc93c800d06fd297615c80051fdd1efe07586a3125d1cf6186892e8e0f360457d4397870e07d21bac1a92acd0dce2da907085c3006c1708375253a4944170852106ea4b645e9839706e6466c07791f50ee22434b308ef72e363fba1cbc7710dfe59845db437386ea2f4c9288a5d06a6148c8c58a4527b50b8696c925105c21b941cb8a5d06ea0e341a9831d0da60dcc10b862717a6407c81f8f2f231637fc1a687bf18410dce96c925105c21b941cb851b18de29741ba838d06a60dcc5e98ef7203e3cbc819918b1bfe40c402783fd277d0dce07792d924a20b84372839714ba0dd41c6852306a61b1400d862106e651249af92cb1a1a1cf4607864323910dce077891f031254cc330868106e640da1cbc0ef04725bcc1768bf31f4213b2170c2e12c5a4942170c37501560e5c96c82e124a20d4c00d8a5d0e0e301c9af8ef717a6146c818918b1bfe31bc5518ae68e0f03bc928837506a61c1c6078a5d031218fc8c590ce86eb49441ba8a5d846607921baca5d021e494496c8367233a54cc6cd83a7037a0dd496e4a5d81de528429092e10dca4b6428d84c10a460d4c6fa8189033a3c0c7f78b0b14ba3a343f44df581de4b645db836b05aa2fca5e9d5592aca56c215bc0ef17a60ada17ec2fb05fa24ba6f9c5231e4937b60778c0e9bc71d3c92d412381de048c5554dd9801e007c00a4d61801e35826e2c39d04b236d414a4db9845e0a526dac22f03c6078454d4da5837e1614048937b244d33a600d80a919d234326d1c0ef037a3c4a6b9c523092d358600f955c9a930a346c14cffa7fa4cb267cc23305550056b04801499cf4bdc24b4ce381de1dcca7b47e78c3a1dcc3f34a218dfe2882320d32f141d111607784b9089607e424b8641026614242de844483f3112c0fc4cc381de04d45f04cad81de04d40928be102a25a925dfcc15177d308e0778fac9503139499e45498346113c2a443fb8eb645742149170854f4ffc9f582a686e70a547ed8a80843f19849ff969483eb07d49748eca83eb307c6da962d183e36d409c8e991d0a) (q (ReplayFast.packedGroup 6 0x14642de80ed0b0e02242da82d50a3e0bfc23391cf0606103c1b5c895056d0c0e9d886d085ff487c7b68c0e85c702c48c18c0b243e303c3358f6c8167147c97080b3026605d40a885b501da02240de92370a3216f410d858726620ace47a82359a262baa059c0b3026616d40768089037a48dc28f85190b7a086c29188411a164cc46ab40b3826616d40768089037a48dc24c851f0a3216f410d810d0b0e05840d491cf25c21c7411a80b31a065bb400c8273073a0a4c99891df0d021ce41b596d9000a31ec7c7959329a24f0a11ac089026616d48e781bd0352147c97084990a3216f4076821b021a161c331823519520b54611929b00820e9c9988b4b15d653444df8b06846b02b43318089026616d40de81a303521c748e7851f0a3216f4076821b0036024c1ce8291004e2c3490988df05c658b4a4e8ce884371d6461284550932198c15940ed826616f42da810d01121464291851f0b0e06f40b0815313624b84181821b024e04e4420871d046a13045f880c700320b54139829305220adc24c885d242608dcb93895f0a72477c63d8f8f1d320bfc07682c8856f124c058836f056e5aea1b7c97706d70a7466d42358a86113ca90421b826602244d88587046a16d42de85190a3e086a181c75109722c9a11ac51f0a4604cc2da81bd02a64b8404489b10b7a14640b0801b04e6024c048829305225c748d691df19c228ac27d8027018e12ec162844f046a5482162cc7b1f1e42fc1858e98846b113c25c85390932217420792130402486210dc2d5074e5134a14867f2aa22fc2099c0890a32148c28f8587037a006c10d8125273204e4099857b02a626c4a0384fb0e8e1d1401b871d0b62009c2a28c2309761304149823521ba34a41618a0f079e120c5f18bab15ed04ce2c3851f0a461464044810d0266086c9cc8139037a049438e8bd5276218c4982841f097a34dc18182c51e8650e40c28c6713550b16575836f18cd086e10d81330a462f5490f851f0c624b840868d37058a0c0e96f88e0858b147c97081bd0b0e022408681330a464ec428c821b097a2f5490f836b030a18c4b2a836f060626ac69b82b914ba25544998d2905890c0e0de965512f20c0c11e954725350dbe5758c45237a0b041e78afe86d7086c099852317aa487c28f93b10a3212f4044858725c204345d88c6713560fec8988b6d15d5086e28f81330a462f542bd8153280e1d145938545043648a2162c2e5030a3714b3e8a0122290ace97d95c9097d04ce099877b2a3a4e7c08680890a32148c28f95950566210c25e82c506d64814aee8b2d05720b021b5c77b240a0012162ce0320f504ce3bd951d0a46147c0de939902660ace740868523b2572c69b41339d1e4e7a086c1bd0a322f9c0bb8519037a043409981a308a62c8a099c519021a07e42de80890a3e161c0de82c525c206cc0998aa111d2061c590810b092611442e7891317e2319c159854317e60e741b5927b06de2baa162c10d0b7a14642c3815102a60b141f8926f0ca90b16086852309262f5408685bd0a32161c0a8815317e60fbc2288089034206f402c813b18de006c21285e90a760b1428f8519037a1d6400683d50112319c1a08587101510960868451092602240d081bd0b7a14642c3815102a62fcc02c813b0a46174c93686b1069e5552086c51f021a4b84212410d8a3206f4086812500b2514c64385d912fe06cc22c8b2e884b0d040de85c30e921d1c28c8c6f0112147c2c38425003223a402e815102a61d6474491c3232e17842834e898a3e109402e8519037a23a40a9875902a200641a085c30e8e31bc044858707e2176c283d40f18ce202a212c51907e60fdc2ec897f0a46147c2c3851907e6049c0de939f036602c422c8424821b06f42e187450112146428f813b1a1a4aac0868ccd2a1617642ed96310a0e151490f408982e206040de80ff01f2185c938801b215e3a24098812f02423a840448523273e2f52044c01b0a3e03e407f861724e2161c2918e8901123a9c9cf8425856e1092753c01b01f203fc30b9271215e3a24098812f024206f4750c499017623f442e4b6d96da1a845b74e99806252c25b2c01b24e2096c5b24e93899224fa5dfd183177d3a3e01b81770b813a3600d807700ea368a745c01b08a601646d14e898202011a5b2d1ad0365202e4058aea964723a41f9480b96de2d945b38b3710162c8a4cfc1b7133d36d66da918c9d0b577431389769d035b0c3424e7191d24a3a70ec767264d093617f824c899b58ac2668ea1099624ba70cc189239256c22efd325160d0c067a08301125e0bfc16443018602177a335c66b2391384e4e681b712a537e65748ae715e62b4cb038aec899b58ac26684d920dd24160d1925929c617849a440ef81de2412135c0ef04d534be0778d2e866f03bc19b42af81de0aba582c0ef160937d607790929b3703bc829466581de1992630c0ef18c12c360778b0c9a0703bca044ce181de5442141c0ef050521be077886e995303bc7df461181de1842106c0ef0419141e0778506941703bc5054c8f81de53d24dfc0ef137d317e0779572987f03bcb5246b381de1aca0d7c0ef035d30f6077931481b703bc06d45d781de175a61dc0ef1a0530be077971a984b03bcb4c4c0f81de5baa600c0ef21fd1cfe077873e941303bc5044bfd81de5a225f9c0ef2ca5) (ReplayFast.packedGroup 6 0x31fa1f9c4eb086a302406d84352c5a329401b80e70be604e468a83f31ade0f8c41387c7136e4c1464143f385c6006c03e859b0b322f6464a8059125213dca0f83f281c33664070842489eb10d462544eb886a312c08e8c08884b10a46bf43ebadba3192181c3fd026647dc64542ff9af603846b5409d810a020c181407d81b60bfc6ac807d030a347438b836505c61cbc61685b50b3e166c2ce8599199200f404e809101260fac5dc8bd1179a15fc8d88bc31802134c85784b71a950fae2cd85990b022de204ec59b0b322a442c08a9480fb0bfc171872f185a16d406d8d590bda166c03e803700822fdc632809d0b2a1c3421287bd0f8221244448b931a9603bc69f8637199200f41f5442585fe036c65c82271991027617f872f185a036c0208c651ab2166c272892b1a9501f617f872f185a356406d859b084a13946a58b9310a6213442487c71066226c8f38d1d013a32d403e8d3f261609cc149845590f63192212c2ff05c616d406d8d590bda1654386809b012e09cc04280831a7e32d4427807d1042221c1f5cbe90ca50bfe39782e305fe10942758085163614cc1f58bdf07fa30ca1f5c2e3097216d406d859b09b60fac22a83fd18122ffc6f68b931256212c5f287830bf60f8c9bc8bea88ab0b8c58d80db0b3635bc22a8b9312562124635889b0082479c69081851af913ae21282ff05c616d406d859b09d610ac5fd8c3907fa136c6b1860d09ea35e45c9892b109231c444d81cb0bf633049e591e701763494a5c862c89eb16742cc84e50a062eea275c42505c60bfcb7f8c4b1afe30241fe8d6f08a618346668c0101b6166ca37809b28c609cc6cc8b9310a621343e3883310f601f464192231975109617185b501b6166401b948d024a04d462f8c3f1d1e189c195956285ff0b8c2da80db0b3a166417f83f7173e14545ca84db09d50bfe17185b501b616742cc842516be13d422a8b1b173e0bfc281842b1b3113d606d842516be0b8c2da850709ea34bc62044f589b6322c1f584f5102d141e06d842516be0b8c2da84eb09b6322cb70881709ca13d63c0813317fd13ae625842b1871115617185b501b630cc6b28d6f09b60fac2158d62884b00bc0198bde87ef5b445828057089e125a1f5c59b0b3213942968bbc85c7036c1fb842508aa361c1718d4509b61d7c1f544bb898e4b8222ac4cf2b2a3512212c3f71b1a036c2128d45008611546c396d510a6213442487c71066226c97084f507d6479c693809d030a32dc03e8d752a5609cc149887b18e911561fb84251a8a113602184eb07a910961fb80db1b1a109463a84551b0e11342158d7528ce1784a538a8088ab166c215892b1aea43f41f5442587ee363406d804108aa361c21283eb030237d222ac44d085633dc6ba444d82c206040c283eb1a4e1c5c48c8cef09ca53a42158d74884b0104b6a88490856226c6ba91e7010a349c14991fa87ef36346c582e3086a3512171cd8d01b6010c8df83eb07aa166c97585fd18ea24ac17143f38a322ef21f7c1311a090f8e2cf859d16b10dbe3068ccd037a06ca070c50308960fcc5da80e10b7e23a21b5c6910bd10c0e65a807d1a7d0bfe2ce859916be5b7c5cf42e389ce361a15bc12f18090a9628181f884db1f1c436420f89aa136c62340ed94720aec56140db9b5603b4644820f0856036c6c240ed81da337a099c59f0b3a013c1fe83e281db363c9748d5f0856361409985f101da35c421a8b1b1b4d086e01e822703b504ce6068133041f4ba46af4133806e363c099842b1b0a021421a8da707965b3c6978d35125e3674b1b84d10f7a2124b62413384e609f4aa48cbe81db00f401a859f0b3a089c02783fd03b6530c1f140db81b64c1460640db886a369c02085ef010a025c0178d8f030224bc6978d9d09a25b14411881b16360f441fe8d708167013c54b4089ab0e3df2032c15300ae06f42dc938907ee11642d040578a3e4b8409981bd0a3e14642de80ed04360224998826d011204cc28f851901da02cc249806501b62cfc08785b500ae228c7468977239e0a4c086cf0315d5015e1368089026616f4059849300ca036c59f8093198616c465680572d4e4b243ab94f881b7148c1a7863080cb09b409980b3092606f428f85190b7a03b410d85b5021a0224291801b0126024413d91ad2306019406d91cf1d1a18c206dc093173a05d41ce80db2031019608680b30a46146409985bd01da09ec8c1801b04da024404991ad092616d4044851f0b0e06f40328b9d073a0a4c06d82b680cb0224048809300365c7408680b30a46146409985bd01da09ec8c191ad0b6a06f40c391cf02a24dd42338bbf00ca19a46dc820e84f7487c2ec82fe84db04cc0598493037a0224291826d021e1c74aa196550c6109b647980b3026609b422a827b024a3a342d8427b826602cc24985230a3204342de80ed05c606f413688f323d609ec0208c23024e4ecc318427b826602cc24985230a3204342de80ed05c609b447991eb04f6090c318427b826602cc24985230a3204342de80ed05c606f428f821b011256c42da826d089a540c152961b08aa049c5ce827b14e509b609980b30a46146408685bd01da0b8c2c380890b6a0b5428f94eb2a86026402083030bb2176c20f826d08ce473c9f191cf0b0e0b541b54303821a02cca758099008204ccaa184930a46)))) (q (q (ReplayFast.packedGroup 6 0x15d439585890df6079401e8f030742161ca708a45093e1fa22c4c6fb03ca0e8400d936110de4ba4a7080bb116a31dc6c0935c8aeb061427a45078dd613d41d08575037a0cac0f281b5007a161c1ab893f1086043c2c485f90b320a742cd8507007a06144378b9d2b3226cc383459b865613d41d081bd06ae210c087859920fe061495c459985da00446114589821e24fc00d90990c5e1b348fa93a08af74b348c845758b120cac0f281b5007a13d41d092b925d223748fa86eb0272145414e907f127e31bca708d8115cd150e14e832d1e050a0e9b08dec836b0cac2a192330312556427a83a10706006c2c38a7912a629ac0da82d123ea22dc8d58a772e22485c234880d10f20a0c9b08bb685071ebc53e41b58656281c2a1955903ca29640c495c709ea0e8414185751e522e640da81a90ba21b1484c4575865613d42a195590312296491981e5140e571c141801b0742082c2ba8a4115c20c0419984df037a09ac7a8869b027253422bad36116ed0a0eb3c830105060d5a2a1c4f50a8615d4978829c8aeb13d41d091f50af615d4195852114e515d619589530a86166419585870aea29e22ccc4f507420cac263859923ea0a7402492452472566400885d31525166627a857b830a13322bac32b148229cc53e851514ea19bc537454386562962283cc6104dd13d627a87330b025984b02832b03ca546c16a85070a861cb491985459a8229622a1c6f90dfe0bb429cc70514b1141e04c804305aa079400e96611fb6141c3b88a2104d1141e7ed8c27007a35045758fef0c56130a27ac01d0656571c0f28d4114b23f6c9fd911109be2f72275cf371d3e536483444d7821e368a265c03d11c511560bf9004884b114c0d943f3a176135a1f7d09f08fe2e3a1f5c6632c46563405d43e98a8a06849558ad100ee37ea1f1c3e3175227e42b88b9487c7580c4fb8b9a85ff01fc0408840856f2ecc6668c010b2109d6600946e84db006c3068ccd01b64ba41f183e91ef241242f8803d056e04ac721822703b61f143d183eb04da5184668805d28de131c3598161173a3b8447a8311000509b61f580db04da4ba41f49049007a18dc1f18f79056e17c40958e43044e076c3e088890ce2183466683ef22765af487982e305fe51bc9968ffb1ea23b8413a8fc887df140c1f580db04da4ba41f49049007a18dc1f18f79056e17c40958e43044e076c3e088890f8a1e8c30690bf22663334338913b2d7a0c3487982e3265a511c77043eb81b609b497483e9209200f4341863707c63de415b85f10256390c11381db0f7a1f5433882bd0e1a1a0400d800f00f6005c00f808328c65184a0f8ffb0a12095c12a840f06b20a649368fc92d56554c39c91e487d310b413643e3a7a64f2c78e85fb19f509b606d860d25d2410c1f18f7304da085c11397031c790f8e2fd8f1d0c5d09b613680db25d2410c01e91270c1a333433885f1056e076c15e87c30b96213c44682ff11ea44a44618b8d098e4494181c50319a10bfeb5a82e382ea366a15bc02d006238f40978c7a84db036c97491270e2a44a206dc68326ee112c00b8ba50a12036a107c057012d04ce07e8098825703f408fc01b006e46b455580571d16125a07ec07f010228aa070c2872c6d036e5c5841c80fb4ba403e409d812e047c095871c80fb0b8c06d807d013a038407e8d591aa213642658c2d1a96011463281330f7a30841f741338f0204cc2168d3e8267036401f8fc7201e0a9439a8d3907c6326a07ec0e1013a01f417180db09aa133c1078da11b2a011463f80fd0f7a1e04099842b05fd03f661081311a21038603e80fd056e01141f580e1086a109401f80db0b3616647e3900f04e605840bf8d310e320c4c2ba826d03ed038603e80fd013a0adc02283eb007e036c6d0842b1af63f1c807827302fe34b490183130f7a4e4442483fd01c10ade03e80fd013a036c15b83e906062124070c3f32daa0b8c22a843501c111561718da11b2a10ac1528d7a87d301f407e809d005e036c2f9806700360b8c3ce87bd102e0f441fe83e907d60fcc2758da1085633049e584551af513ae04e80fd00ce006c171843508521d4c6bf8cc108ab02ec6b643f39ad610d46b743eb98fe10d464143e9862e21ec13996d700050ade27a8c4681fb01f406d859b0b3235646a88715085a34fc04280fd0f7a21a42ba8161201e025c04d8c2d008209cc22a40fd81b6356403e8d51085a34fc04287150b36166415b857502c2403c04b809b185a03f40208273114231943e3887a856f036c6ac807d1aa210b469f809d10da21ac3e3889f01fa0114807817f07d503f606d88492daa352c3c082e31ab201f46a8842d1a7e027461680fd054a34e207ec59f0b3a013c1f485ff0b9223143538317061e1b4c6328c931a09027600d807d05c6036c2cd859901fa35646a88bf70e2a0adc2168d3f010a284ca3e96d104e634e40b0809d0aea30b4434886d0f021f1c1f1887b19365324632409d8b3616640b0817102f215d427d88691042212404e96d5018a352a15bc0fd17ee01f46a880db09b25b3207ec07d01b603f426a82b7041d03f600d807d01b60fcc6d08c0509d6311c0228c7f085635ec042900f02fe05c40bc87331a5a14bc38b831301fa2c3a275c07d1b420b8c06d842b1af60214509947d04e635acb168ca107c6209c3e3887b260a) (q (ReplayFast.packedGroup 6 0x19c42ca858b163a06f449a818306ea14b425a836d1a6e3934aaf85e923be0614412803d005a3f34a42863522022a3c22e8717057901961af86270a4a188c30e801b0cc201943418737081e1b2c28486a708ae044c2c5435f8c46187400d8bb326ca162a032c6610a4a36a49b191d91d861dcc2ca858b00ca140c296892682df00c40b7435d8bae2fc442c8d4f0a0a14f2130cb07137e1ce20b7ccb90f8a1e8c3de8849062e1e7c5c9855f23c5055628a9460826b04d403a807704c2188c07e944502de1a143bd815482df006c330866306bd05561dc82612d3601dc03a801b01fa009c06382391b52314c092812f04e64d8c120823f0c46189c30e91df294e05840aa8e8d014205bc292835d287215841e58efd1d323e5a1e5c6690b1612dc56f435d87de0d74776927319d50d7669482c3091a2fe20b7c241294e188c30e936302aa08fc8ef86850ec65a6c06382391b52314c0338627042e1454a2a945307960ecc27b829101c605bca1d83010cde3ab20b7c62728720d7457890dd02de0b0a1e5c16100ce152ca4781850cd23d0cb17847b17ea1d1c1bd43b987721c1c4a98a6f08ee1234538888f14f10ee60978261047e0904a1c870714b109861308132858b014c5ce426180ee04d413085a304820494097807504e608fca2291df0d021a0c31186270c3a006c07e8027018e0ee434885050bd21854207945d1716190c1e595a102c20b122d1c23904824b1c34086830c4622dc54d85a28773237c61f42618772189c13085248773049409a807700ae30fa130c135025e1a0434194450472090411f86230c4e187400d851f077217a43a28c5325921b243a7873d04c247d45f784f70142152c234806729560a440898ba115ea575c578874782de259a1dcc125026a04bc03a807700361784348853b14620f2c630802701ca068c1dc91d704e10f2e14a80fd07951d16097807500ee09cc11f944523be1a0c12086230c4e187400d85e9243250ac592861517160a54ad080fd0796058401380c705891b2609a812f288a08e4120823f00ce188c313861d00364e0c62992c90d921d3c39e92ad04c22fbc05094ab0522044c7a18acb15ea59f41bd883112cd1cf600d9383262e04d414a836d01fa1cf4a3f45a38036187431186830a7617a458388b701be007c2d18261266e1cf622796ec8e6f149428286910c2a526c207471986161cf2383c27302651be67408fdc8da30fecb8a46cda11a2b32362cf871ef60ff46ef46b3825a048438e8cff024204b438e801b12461eac02d93108d632a2ca2f46a7892e115c2c6466f9e0650e44cb847f183511ee39b847a826700dc099466b81fa2aaa179c2f318c6315a334ca132da2512ca474655a2363cda13bd0631d3e09dcad194da8b932c5451e45b9844e088473345a1aab22dec12c82948b3f59c412c96648b3b28744e183871459166e1978335048516668b68f9921be3bfc8978fbd1cad004e14b801324fd16267358ea5050e07d21d9d2a7254a473c746407d80fa0eca2bac07d0f65141e03e87b489d701f43c344a380fa1eda22ac07d11010e860bf8fda84ef00f49c7426584ca3c9c7984265806a00c474d41eb808a473a0dac18120ce48fc8384181830241142199048830310c4abf414f9d363a742158ea482270cac0898181022606142c381b504ee053c08981eb2b622a1476b82651fb605f4aa493fb006e1764b40824284cb298452889511a36298a11dca6114a2254468f8a6283d706d43f38185022709dc39992b9074207ac08991f5265d044e95c81b504ee044c22a814f0036537c39984a32b623c0c2c3870d02c2291424f84ea83d7006c0da94df0e664ae425183a10a7207ac118d3b105d107ae089845504ee053c00d81b529be1ccc95c84a30b0e56c4781821702c2291424f8574822711540a78277036a006c2c3870d02c2044c39992b929be14e449d83a10946431cad8823105862fe40f5817b02ea173c2e3951f00ce34a451580a1106257ec5a24231a04240bc74b89192021044e22a8277036a1ccc95c83a103d6174c99782ed022608ea0a7c32b0b12141c13b81b50036161ca6f826525ee0ab48e48203035202a40a78945046212744cc87e928722962132c01b036a141c132853917aa5382132c1bd0a0e006c0a8937d074209942cc8187230e4c422ccc6ff297914e63b894948a0f141c9c585070a72118c19581850b0209dc2c389990b32010416a922324e259848e44599ac8a599482c90371e6e2e8c52d45398b0253c497b92d28a0f06140da9285244a4ad2251cabf2e1109de28383a104ee0614a6f83a30b120b5476d88950bb6174c25142778b3201fc28383a304ee14e22bac29d1e6e405c74f896b16e653fa29cc5750262166c14e8507030a16240da82170b0e058429c8b17093e4194822843520cd166e2cc8507074616242ba81310b0e00f4ad896650162255ca9b45998a0e049c5ce4539a3be24b2283c5390e661604b0285890aea141c09885991a822bac19582d52a92010c7f793b1098516662cc832b2cc916662ba81310e0a06d41a785890a0e0cac16a93b105d514e62ba8131036a0a549be8fdb05aa0d3c17385388b131dcc0da801b2e124d949624575847a06d2283c355036913d65208a5905c259e450342a9855228220dac455036a1dcc3b88630836b0cac27a81b50a0e) (ReplayFast.packedGroup 6 0x477c0ee87bd0f8a1f0c42487a3103a0f4424b83e10896415c208905107fa3822208c3170d164eac3cf91e30a4e49721f0c03507c20c5c208842b1d6e41b2208ceb720b50f8683a82b7885641820eec035078a0774139954b1a81060e00092e91e3a01948ef84e509e2131c09a818304ca3cc479e8e6b1e7e3ce406782b7079710ac79a42b79e6216d458d8497206a3ccc21f83d1076a205c7968781046e590a0c1c0010d021a0c9748f1d00ca477c27884c7026a189c10b818316360adc1e58e751b5a00bc1f043cb8c4e188c09a92e91e3a019400086830d02060c15b8b1b23be139427884c7042e00cc20883cb1f06376c1f0c3fd18050f2e58d803d0b6a0f2c1f04411806602246f08f8907a2207c3c894c087c3033c01983bd092e477c3458b111996149c27c967318160014362841107fa0f846e48c0f04f6071c31c859b0f7630c4a2b4411981e09ec18e859b1d5e31547a343cb806616d424b844f1636477c00d8671109a208c42488511112206c44d83d101121b1434591e707963d94aa58291030a021497b8f2128de14cc31c840f0ca61c342c881ab0a6a1d2c42080ba87970ef400d867107fa3744042954b052206142998dc925ee51bc20781c70c721ee432986070e1a371c2c881ab0e950ade2788e7309ca3ddc0678dd300562c6c7b88f7d081211a4263854b010a10dc2998835081e218428a83cb17260ebc42983152bb20adc0c294a68797374c01584090a4e4c8c13d8c490b363d1215bc02b042e1e943c880f323fe534429d859b05d5060e01e80010b6a1a0434192e91e3a01948ef84e509e2131c09a86230c3a006c33881831ce63ddc7be8f7b1ee61a2c0678637056e13e4254884d1112194cb5e870d1ec6552c1488185266e2aca15bce73019e1a2c1e18dd300563dcc2da849702aa3dc42338d0d046e3c440e28607144a1ee420888511725060e00085b5092e4ba478e86810d0601948ef84e509e2131c09a86230c3a060c2158dd71f1a3e4c73b82b702aa56248c18c1882ab16d40aa8496856f00ac2da8497003613e4665882310360f441fe8f7f08a60a66284840f19c60ada0c1c0010b6a125c9748f1d0d021a0c03291df09ca13c426381350c3a3e9c73f8f9f0066033c0c1885310461e9440d83d10d8a33342298c01294e51bca3080f30a120c5446d840f112a5c2a0c1c06509e24ba478e8e7f09ca3e7c0678fa7000216d424b84c7026a18745888ccb0a4e13e4b3980050d8a0556666845304ea5182000d2e91e3a0f2c0008f7b1eea5bdc0c180650c3a0a6466686271d021dec3b9815480030f2c03284f125d204d400083b9805a50da000c3cb0c3a0a64666862703063a043bd8773007a4ba478e806523be139427884c7026a085c0ed87bd0f8a21243c78419000244c489e892f226e02e406782cf09f2129c2938427077244a2167d461009601ba000c13525d2019426384f109ca060c01e83cb042e3c748ef81db08321f043f6867100023b7405c82ce800300f410b81db0f8a1e8c3e183171d6e44ac05c8000883336dc72088b11c8d0f2e30e8299199a189c0c18e810ef61dcc01e92e900ca139427884c7026a085c1e583c50f7a1f0c4248419096a10ac25b85c70b4639346de83b90a4e2e4a2e3c4c722be24bc1dc80cf0a4e15fc253946f0a81168e446868b1186106c7798c1f07720614293946f094a150627c9460883700d420d44b789ca05548ac44b5806a45b477f917508370c5c75b4419807a4d0421884011b8639744588e648797187414c8ccd0c4e060c740877b0ee64ba40328f1d079605547c843cb8c3a0a64666862703063a043bd877325d23c740328f9908563e2c0aac3b90afe51bc0aa43b9810a164420d845918010a9e898912107fe391a14cc62703063a043bd87732d864ba46d4806509ca13c42638f1d026a188c30e821700360ee41e58541124e4ffc2328905033634341a785c706820a9c14c83ef890611fc4c542999baa00f48ef867118da11745478df703b618e43de82bd0faa212438b8d83030a529c2c88c730752149c17583590d0e094c12b8299001212ac7e742a7854e302c148857f1b06268c4f9957516b625e456c89b887974ba478e8135077237540c186271d021dec03291df09e2085c338899718da0f2c14b82ca8797060c9748f1d026a019427886271d021dec3b986230c3a0f2cb559681037a265c278943926c64aaca8684090e610f2e0c1803d25d23c7409a83b91baa085c03291df09e2189c740877b132e31b40ed87c111122a3c22e877309ca02ec09b8127079619941488979193e441a1e5ca8f007a19c46fb86392d7a360c0c285910cf651bc29a885c8773060c3138e810ef600f49748f1d23be04d410b800527fe265c1dc862703063a043bd8997000a00f4974806509ca3c7431182172d560804694864687734ffc90991cb1c9a557c7e6948483074ba403284e509e2131c78e8135042e060c7018d3707960ee413982a72a963f6a1dccfd907de3a6c79883b920990fbe21893411e790f2e6d483cb132e472c3f489ae87971dec2bb8418877322c4823435f8b06265a0c1c61d00ca33340c1851514d2518422c827483071874032851507e1019603285b50c4e1dec974888f0df101969748f1d026a188c313861d042e0d7c032849703061dcc37c4183892e36a44cb85250036))) (q (ReplayFast.packedGroup 6 0x22243e1888d0f8a1e3c3de87c90062070c09f82370532000409a867105020abc324815503563f2489d90f303fa34cc36b802303623fec14b831d0d1a0a4484782d5143d07f600092e90c4e085ca7d8eb704da44cc896850301720b3a0d5c64925d23c748ef823703ba036c0008627042e10cc38a81ab0ae644c47e591dd04da002406780cd224207f489b82c919ea3ffa157c0db042e4ba478e91df03ba564c3e1888d006204fc11b82990c4e5b0c00086230c3a006c33882bd0b9618d431b86390d5e44ec8948fff08660214b7a921f2cba0a448988a4d176657e434185de827f077406d80e700024ba478e82170ce2477c09f90c51eaa432477687150062564c18b82bd0f86172c3c2413f80360004b8492e901b63c74157813f1ef24a847be8715061e2c3a09fd2e90532189cb6181dd01b6039c0008031061604fc1a5856d2bc244ea1a5d2e90002319c00d97090c46187410b8671057a18d42f486910d061dec58c8973090e3f5a09fc0db0ce2085c09a92e9000207741858f1d23be564c3e1888d05021f143d182af00365c2414c80e70c46187409f94a9000e000c06780b902c244cc89589fd134a16fc5d983e8850300c414042afa5d23c748ef813501760a6431396c303ba036c07380010c46187410b8671098e13dc15780312b260c2c3e1888d027e0a0672382811c8504feac987c111121f0c402888d0f8a1e8c185803129520934003834b0006032409f80b7016a13ac3d383c30c9215cc0aa816a87870af42e586350d5e582c16442af80024ba407384f7098e3c748ef81350c46189c30e8f791ba63e3c7be843300561c541878f75142a1a0c7a28a312c162e2c282833524310a660ee80db00024ba478e82170ce241248258f310be2039c13281db0f86223482695db05031c5446285cb0579077606d80e700024ba478e86230c4e085c139803d1f3a026c798904b02c217c40ee96ab20420c2ca6687c50f46566400141dda09259748e240dba5d23c740ee80db04e600f47ce8e9b007e55220eed2e91e3a019473940dba5d23c7403280da83571c5438d90f682ab0af4b5e929e81b74ba406d888f0ef6000409a8627042e19c474d8ee11b6e3b8c740802d18f6077491440dba5d2060c77192e9026a060c6db802d00023b840aa8c7b0c4e5b0c311861d042e006c33885f108663b740ed8683092e036c3de843f1db21e043e481ab2d563aec14085e914625c2438c8560850310cc76e81dd8c6a0af438a83e4835736dc74386071a6637a474884f9255a28c42924183a5d23c740324155a5d23c7474d80658d6609e2000c28125d2019427881dd030624bc77184e51dbe1a2c26381351b6e00b410b8f1d23be00041f081db0f8622344618ecb0f7a1f2474d85b50ce2125c34086830c46187400d81552a960a440c28ed91d224bdca3786391a660af4743870d042a16445d981ab081d0a0610b813525d2019426384e50002060c0ee85b5050209cc01e954b209641347008299240640c2140c183006200042da8671042e4ba478e8065098e13940ee84970d02477c311861d00360a0489e9137019e0abc89481550c6e119c15e85490e1a16440b0818523ba0c4487b42af83ba4ba403284e5050244dc06783c3227a085c26380010b6a060c3388627026a3c74278803123be076c3de88490832125c0e186810d06188c30e801b1636113c890804f0efe01ec299840f086e149c20a845709550a0600085b50ce2085c313813525d23c7403284c709e213940c181dd092e00c48ef81db0f8a1e8c3de884908220a04227913508321a0434186230c3a006c0428533081e10dc20a84270bd2430c29d86cc85034ba40ee806509ca44d400085b50306085c78e91df03b61f044448671092e1a04311861d0036449431b82bd2d7a1c348788155030a119c0d1828085331f143d187bd109200c48268411208d077609a806509e2077410b8183098e4ba478e800107c24d0414c8b1b1dde16d424b844f078a1f0c446892f006a1a0434186230c4e187400d8671010a14cc20784a728de10dc20a84270bd24c9405d8687055e230cb5a81f4894f0214278857f180205f420f85e10a190a6603284c7042e060c9748f1d09e207741f0813502aa0a621f0c273007a552c2c44299a6820a642158eee853336ec1fe8ee683bb060c00085b500ca139427884c725d23c7409a821703ba00f49a0829907c205546e6842b228a0ff472943e1826a019426384e50002060c01a821725d23c7427885b503ba00f49a08497078a0a641f087bd10921a0434186230c4e187400d86711636113c6e680850a66103c21b8527082a4eac22bc6870bd110de0428217083e18d42f082bd0e1a1644600817d0a19109e29a884087c3397c8bd83fd0856454422591628533060c10b813525d23c7403284c709e2139400085b503ba00f424b86810d06188c30e83e102ab00042da849708a6187434086830c46006c14c815487c300d41e287bd10921f143d1841126820f8421383fd1c9e10ac72e4427a29e10ac8a043e1806a0f143de88490f8a1e8c20887c111124d0400d867107c20ff48a78427082a17a429d824d2129109e90f8635057a5af43868c9721f50f8601a83c50f7a21243e287a308221f04444801b0ce239741f0863508ae0af4b5e870d192e38d21f0c5e90a76093470b41dd806a) (q (ReplayFast.packedGroup 6 0x29e40dd806b0d3e29d428a954c813f571c0c4809f149e16c204fc09f007a2ebc503409faab2571cb5095130bf6027c67d426d9a1a46fc05d4263ac1a37b2046c1a30119095e355801905d9093612687192d3d09366e7950f1b59083615384011c9507f630c806311e10776a31850300322fc43728524839345c438b9172835702c49944197a38e412a0c7d5cf1c0103b6076898a82f31304963920e82df57bc4204163844a0c2ca1a4147a04e381c74f90451f7a418a09fc7191cfa0c3c7d2413587ba20a4201412b957e14e2030c00100c10156a3780550589047e2a7837a80c31bac0308d728233125c48080571555019623391832b590186030868129d64ba4310861b0eee006c6f686e11766019496f84670346066c6708bfd0175018603091bf023a04640bc81710dd602ec6378f5d0a16109208cc74300c1039616f922a80c314849708061003e0064a53811f2baa189c3bb80190232103c00d801126ea186c0898ccd0c421baca318bb301760394505940080c3018497087770036575408c840f0256000430d8621251e1baca308ccd0176083419b940080c31ddc030805d28de2e746008523037a02ac970851b088a06743998bf118ce0aca08cc74f0d86184206dd1ef04dd014e029846681934c5ca1f409d87ea588408c827480cb103c5d98be0800f00fc04e4003886a10c47cb4001800e00049748f1d026a085c001803d00ca35dc79d907120e60a1c81d94d52b323a8c18b9497085606d4488946b20b90196001803d000e00049748f1d026a085c06480db027e051c0329598828f00f41399497086a03c48bf88f326ed04fe30e862325d23c7400180db0d061a0401e82730036060c14e8f0305aa23aca2e873881b7000c01e800125d206d2065c03d20ea09f47f340c9800600f400392e91e3a036a001c00700024ba478e80030192032c09f8435085e3e3c7c386e31f3104fe1ed813525d23c7400380030192477c10b813e819704d49748f1d000e000c06491df042e032c1ed813f886a3e9c6ef86c509aa00bc60140db886a3cf2065d2e9111e1dec00380011e3a188c30e84351f1e036c7c340c9800600049748f1d0c461874064877b111e3e3c0658f8501b7058c1f840cba5d2223c3138f1d00023cec7c7800724521784b61877b0c3a188c433840f246e021474085bf026a377400d83fd01965aac3598d0d25562cfc1f4838108f1032e6558f3a8193001c9748f1d026a000c0008ddd005e3e9410b80c91f0a0ff40c18e7d2916322a064c00725d23c7400180011f4610c47c786e31f2d000e003800125d204d431186270c3a085c1e287c50f46000c2158183086a0324218813f0196051c06d8ef50dc63bf20a3d1670dc645ca06dd6d311620584a379463251e4584225916a81970f143e29341086a1f04444842b0f461ef43ea803500363704aad824d062e5b4c06d80f31bd6002406581470bd2582c34996e8828f05843388635057a5af40b587a7100e509c12b81c92d6a1914881413f800e085c9a0800125d204d431186270c3a006c3bd888f00ae4cd428c81c107e21a04b2a8dc1049a529c06d853b233e0bba06dcd2b07fa425a064c0070c4e04d497480010006060c1e7843118ce131c10b8435078a10ac3e2878f006a006cb8489331cc6459c8b991ff054a4552001d2e91e3a000400180c900ca3c1a064c003042e001c06484d5268210bc0c1800700024ba409a86230c3a31ec7778eff010a07e42258683028d032600192e91e3a01944974003842e001c1e287c3111a1f143d1800125d204d430e8f672682000c06d842f085204fc6e6917522d2112c152808518b2065c064413f885210bc0b7813f213a428485282a5212104fe40a85731239036e12690a8819337348b496210889000e0018007042e4ba40008f6726820f143e287a31e3a477c00d9709026a188c313861d019210bc21480db027e37348ba916919a2112c3418163810a051e2848b96827f05bcb698e5d02c22b3c1fe946f111e0fd48a740dbac16130432e850303560c5c6e640c984c639848be8401116245c418191768007039c003800125d204d4311861d042e131c27b934101c6582c34c865d00061c6418b831123ea0bac70d911521d226fc200868322e9000e10b8007078a1f143d184c7000605849a0800125d2039c27b801b2e1204d4064818f04c503260b0851f13c1001e0ee80db00024ba478e8135042e0a6409f8f7b227239146aa91df227a564c26c83170f7a1f143e187d50f462234a3480070006032406580b9016e02d40b0857302c613ac283809b0d5e43d441a8809052210e40a3927d1ff906ae00d94690006031c567877b06b90556089809a827f04fc11b82990c4e5b0c0ee80db01ce00049748f1d026a188c30e91df02aa3de49508dd31f1e3df4788843300561c547ba868304da3dc40d585e10d2214ec90f8f770a4e2eac1d741ab803619c42f492ad0c6a3c7c32991ed1a6505569748f1d23be006c0009709027e08dc14c86272d86077406d80e7042e564c3de87c90356055463381fd2276578457b41fd8062188c30e8217003619c421984d90ada44c415e86830c6a0daa0d5c6272d86039c00092e91e3a04d4311861d17560c5c89d8e471f9610cc216913122521a0c136853b22424ab46998ffe82ab036c10b92e91e3a477c0ee95930f82) (ReplayFast.packedGroup 6 0x323401942cd859a381a07bd445025e03dc74f43b5a08a0ca63f2863b0369051e82290671e6e577c88f8147086a419487e87e484ef04c474f426f8262409a019d04520c6134406780f71c0e00cc07390690be60ca41da87531e6e070c18b83ff0ba2419c20c8e03209e536c13b8d3b04e649d464e903700f609bc1b39016883341a43a9904501ee106c10b8418883741a479b94212089106679b831709a200cc0f3924118de405c27c86b087ff03dc703906320d241142f9832907fe0d3470143ffa0d2418c07b8e07208a17cc19483b50ea63cdc18b84d1292e085c96681e6876b411483184d1019e039c8138147076a3cdc70183c78bf60d36306830a86531b4c37588cf204d03de982813901ee085cb078d6681ef41a409c9027061e3cdc82284430f8a1e8c83484db01ee418ca5480c7019a405c34c81b515021f92184c64b20cd0a9e80b82f5019a085c1538f3725d241142fb9469060f136c83442cd9c0647fc82742a7854e08cc7d942a7a02e0bd41a080cd042e07b418f82cd1c0e547c121800100560134153878b0f3a200403980f3069a131c3698c8d150d0b3680b831f019a085c11f8f370062093c834417989ca05e215ac4c72b324a8c83542638b6a0672118cc691bd627ba0ffc52325210686af0892e820b0c24183892e807300e408240b380221f5c00c83c7228606840ff8f611eaa17cc0778419018e02cc95b80f32b0a1e746379463109213e46658f5a816700641e391432d5e000410b81ff01663d647aa8dcf1ec203bc20c83011e86038c6b48f5b04c65614947955308a20d9c6f6823084c7322c40b881f10921e4466591ff09f251847ab41ff8c1e00641e391432d5e085c0d081ff007a02cc0778263219243849a082a128ea436421590e884c700f400c96af042e031c18b8e4883ff03bc00c80111e063cb48178cb90bea1f0c446826303fe4084811841b28c640a2059c1a100325abc10b9143078e03bc008860f01663c0c796902f1bfa32e42fa87c3111a098c0ff84012041098e2fc830b07b21b4c27386ad205102ce0d080192d5e000410b860f042a450c1e380110fae00f414b80ef083202cc1318dcf2e42564c3e084810fda120c166426387fe10048648f55217a518c18b97212b2652b486140b3807a03bc0598c6f09f2098c7b08f551916205c4248ccb28c63d6a131c0ef08325c849a0959321921f0c18b94631d6e430a059c46927fe0ad405941ff9e0645e2059c03d03fe38847aa90bd2e4202ca0d0c019078e5abc02f9143098e000407792e121c6038c180813b0382127c52295c08333183c185411b823631ba02fc121239a109c30795af042e08cc07781990342017cb3241a19e5a40a4a1e902e8333183c8e695af0332000408881a903422f5c28f84e5093e139c86e41a1821e483c3078ccd00be4734ad782330342066411c8c8f0002109c34a93b104c61b4c291928718525994615405fa39a183cad782330342066411c810f191e06a40e683290c4a48c42f0805f123e10b402fc60f2b5e000419484270da630a411c91cd046606840cc810f191e148c02f811128c21484336849d15ce4b84800442d8c1e56bc0008329084e1b4c6148239039a473411981a10332043c64781210dca148410b810b0222017c0d493292392122c91592e10522279448791068653473430795af021e042c09080010222109c08381ed06164ec42fc970515ea2bac56c851f2ba61b7445788a510f21fec1948adb15aa506c4b24427884e4734b2b823302420c02213c10f02160bac34b85d32cae08e41198001239a183c21686290242109a216c10f02160b9c0d08199191e000412c92f7021e042c17585d30c520484214c5232c69109e78181891bd910960148c3e883300cc0189580882317642e8830a841b083422e44078a9a0c2a1fbc7710ccd0fa6a408cb887cb37b418543e181fa025a1e2c01b2ca22b5ca3743c385ce3d34175438192f23e6c73c8f991ed2417c7ca436baa325242188c311062624ba1a5c34b25c10d764a68948869717e430687d7061600342899460866f0c342f1430b8c5e0004314430380862b0216ad23d03cd0b3eaa49668858b442c38a9108856751c46f642af98de090a153c7c90fde222c9f6429998c2396a077c2a701de565475d40ef9d8e0acc6d980ef08563afc74b82c51cde17ec1e682991d820abc52f823300c233ea157c2b31b6610ac75f82af1d2e021465542af854e0a641578ec0858b00f415382991d82089c157934085670a6476082a708560fdc75f42af87fa2c6c75e42a79d8a4ba475d84351d8d0a661538ebb08d20a62153c4311d8d0a966b096f48413006c2e785d904110a667638ec108665654762428186ce0c02077c4bb098e3aec6758eed085610c475f80ef1d81036e28a9672813f0554aac809f2b8e132c0c482810eee188430d8ded26de378c32180da85030b8404fc03d013e09d613e8a78813f00f453f8275007a29f44a981bb2b7621d44158a07013e11a4140822b080e1a6a140c03d12a606ec34f427d80ae026a13ad54d007a29f413e803d12a6015c53c81bb013e11a413a427d807a553413e851f14f109f604f8469007a384c53e954d04eb13d403595fe813f556404f97110ef600f4b49869a83bb131c0ee8c66813f027c375809f0682556401e971124661dec53e8a7f12a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3cf47528c9d2035032e0658f3e82df53bc0b7823b2a9635dc09c92550002027c974809b022605ec0ba8bfd03e60aa46c08d070c1a0b8a154ca2f16ae08747dd87151e7905be11d86eb082230d40b7423ba9de1bac208813904764ba400082a9175a477c04f867108ae372c7068e011c1e37fc18981f70e2e1f044448653085618e470293eb1be10aa611d868100e21bac00088430d06104422282ad25ee4be49d481a303360ccc19682a906f2125c2da87330e161b1c4d8809a88af29bc4a9806d140d111611d868100e211143758411092e02c4a708c130135111611d86810dd610442da85bf04d61b1c9de809a847708ec375841127f6577c9f4423babbe08ec22b84452cc20ab222bc4572bbe0624156956888af53bc7ed8a7a847753bc7ed8a7b2bbe59a4a778fdb0dd629f4a778fdb2bbe08ec9d78457093908eea778fdb08d208ec22bc5b5034a29fa11dc34114a629fc44886a104751116a778fdb08d2044c53d8a530cb21ccc70985b5268a29e21f8c3f127d50fee006952c843f000410f43b7997a0fea0e2c00d076d06c60e281b0877311c42224163807a058a10dc02d043500d601a83b884130d3c104444ba80a054434b837886d30da4174436586ca4652223c7490e7d11162ae84468887131cafb44398b723a0a21bcd4d12c110be0e68a1085030a047a142f785ee0c3c736442d925e0b2417a8300884f514c63780ba8837134c1d741958b1e4d6c0c8819510e510662b392ae882b31f4a0581851f550e961d3811307490ffe3258e1c87e30a44afc43eb9fa6402c9f0915c87cf0a5c98e43b5861e0c3473f433795522a741a28ac686632cac579834517090ca624e8999003d0c1e24f801e859b18fc32184c8853f0a7c19b8f531e7d0a9e19882a303650a661588331036509de3a79321185e0cea108c09f04b200120c1c337140905e687283ac81f703ec7148179052209cc70f828f1b9e388401a85ef0ce238ac189871724021f0c3e0888d111210acb5e84351c46172c713900f28b636fc35741798176183c7108001086210d4a378e251c4e0844081d2f72dfd03ee00080f7813e37f206ed0792191033604f80cd06aa1f2a066d66501ee037406640f781ee00f44a981bb14f6124404f834f1b62299a06ec09f069e00f406e80f70682044c709895b0b6621d4454915b14cd03de01e8a7881eb006c081930f01f60a62079d33f23f903763b58a7a819b00f453f405d94ca2a32029c09f003d00ce02c8052803f41a406691bf006603dc701801f00ba409c703904f009e50b479b405d82620332019c033019a017406e401f819a00cc06e801f00bb13942818ced0a62518c02e8616803f03d4822803301ba03340989027003e03dc703904f04663ecc8a68179202d033601980cd2686033401980dd09ca3a7c00f80f701e6409c15384c10a06413c27c8e070056085c1668e030f161e0411983e71f65033607b8e07006603742728e9f003e03cc81382a70982140c827804f1e6e3ad406690451c064efa079c0cd1d3e060c79b801f042e00cc07b904501e6110c3e2881d20d2322c1948e02830708f400f40dd836a03363928032803f00cc392801f0a3603348228033098e037483484d520ca210c99e87e481bb00cc06684c70022036474f83d5060e411200fc033019a131c26082770022031c00f801901ba03640c1820f0a49060e07b8e071d3e00ac80b86eb178e41a40c190272d5e3cdc47397171f6509de06684c70066130407b92930d2a210c2768ded0dd61c941f541d18c1a140ca3183f100324a4c2e98695108633c46f641839d3e033483480f5210503360668e9f237e060c940803301ee07441da8e0283a3409c82280f71e6e239c95490688307033413b40f39aa63cda066c41b006603dc703802b03061e8419e8f3701ce54f407980cd202e1a640e880c7082a106479b803301ee139c1ff44158c1a140ca3b85e9098a2e9420a8a68883703dc703802b03061e8419e8f3701ce54f407980cd202e00cc20d85030982139c1da441b9e6e00cc07b85f907ff411470183ff292d106651183ffa41e079c19688e68307060c8348f3710361f0c07b8e07005600cc65c81e711ce1bac5709045126e447c7014183903603dc703802b006641a49a1803301ee411449b8e030bf6447c9e58147817651da07ad343006741a407a80f71c0e051c0c18f371842409c01984f31d3e32e410b830983ce1bac570426f8c024aea0a3c14703070f5c019c03301e9051e07a8f37028e00ce0198e9f09e206d20a3c5f501ee381c01687c3111a1f143d187bd1092418c34580f5098e13cc2778e9f2a7a204483240f5a0c603dc70390690d160ffc79b802d0bea051c74f953d019e134c0c187bd0f8a1f0c42487a3111a4eac07a94cf0a4e05842af870d0b2641920c1c1471d3e0ffc79b906901ee381c6108cb9204e085c0f386eb15c200ca0a3c0f71c0e0ffc79b802d20d2418c0a3901701a2060c7d981e7049e0c7c137418381ee418c83483ff237e051c80b8131208a133c79b8e07204e239c9548c211c061ef44728c6e828f418c83491bf208a133c1ff830901ae46fc8228f3720d203dc01f8131204e239c9548e03028e018c7ae968703064c7433696c6861341a48df9045099e3cdc07b8e0703ce04c481380bb048627741848a4687ff0ffc0228e9e87ff) (q (ReplayFast.packedGroup 6 0x404f94ef02621512065c2731fb609d49fd94e10cc601c4065827906e20a241518c17036606f492342899fb609cc13a80cb26c64fec6d48bc9007a007c9d78996819709cc06542799fb609cc13a94e127f6198c3429193013509d67ed82cd082103269d2825b0191093e1278cb322dd03de1ca80f6830728140c1840c84d70c04216830d05ed07964ff8a0283ab06dc1ff4193a2022194882842321e904ce09981130279062e02e81bd030d04f651f85671472015c099c133021634644e28573149504ce085851f1339042e099810b147104ce099856f0a3e28ca099c133138a15544e3810b040e2722099c10b0a3e2722085c569138503de3b4813d27ed02f61a0807580ba5c7a019c05715e200cc09980f68067044c07b8139017a015c0198a3901ee017403a8b8304f22e040858b291d5a0d8c0778b3b05f60e74380410b84724b2205ec05700ea09e4ab182c880eb015c5c180f7006628e400d8037012246b47468075245609e45c0805d05a2038c05e834f04120b7c59d837b25d2042c0c594bf1662149446884f68317507cab8818503c63d0a085c6f316f2272c8d39216817b03dc02b80331472006c01b8091235a3a34050898b16a2120c033827917022ca475686bb2b0622bc45287990ff602f40c5832681ef015c0198a3904f22e044c5805d037a006cb2a8b290d7603dc1228083032629e4049971d02260d045c18af106c6560c59d88a504b21f8c56192690215064e089805715e2015c5c180f704f22e040de803314720174b2a8b290d760d14ac18b830726091445387dd05121934085c00116fd03de02b8279170206f40198a3900ba595459486bb0216068c686834115e203dc9be8b832b06229445387fb113a064c53c81d50a2a2da420a8b8316f2155c378928283ab015c07b937d170600cc51c805d0216343457881bd2caa068c1a0827917022ca435d9583114a1fec0c98a79114e22745b893bb05a23424a0586ed13964a0a0c9d37d00ae2ca402e81bd073a061c1bc8c7d05a2162c9dd82748217015c4c58b51090606f40198a3900ba595413c8b8115e203dc9be815118262e0c085837d14f20e4c0c983c306f103de02b8279170206f40198a3900ba59545948af116760d8c135403380ae09e45c0803306922bc2019c2170066027c02b8a7904f2262c5a8806d01ee04e457881e503a903de10b80f7042e21bc318816f143100ce02b898b0066120c5a840338516085c02b8033003e03b4331809304f2262c5a88ae500da0ad497484111c7e48a472840338516024c10b805704f2262c0de8b51033a125c03682b50b8201e40198411232d0ad602b82790226006c0488093235a01740de813b06822e044c583572ac61b7c45788130f32101405f83db01da4b7c05885a729490a2e02b898b16fe5804244830684f3015c4c58b5103de2dfc2478279147258041834279851601741aa83b304f2044c6f941ef80c207ba13cc153015601740de805704f20e0c1bd8581030d09e61458bcf00ae2da44c58b5125c2120c1e7827921dd0a2e290805716d206144c58b5102264ba472a8483079e44b413cc061093d09d628a8b7084d7044c5c1419384ea194401e87650e1a0eb402b81bd00ba4f9457881930e4622ec45f88bd11521e643ef80bf26fe019c51c965517f255b459441938e1a0eb402b8af127ca0e9c02e803d0eca152c4e58e550a2a50a45b884a10d72064c3f088af05161c6436c419390be1e6427f81930316030211ac2c5221907ceb38801e82ff114c24c4171800a4a648ea96710d420832090d1df1dba3a647ba40df92f2364400f405d81be011407c805c82032dec00f40ffa5d202ea07cc17f0529037e02e80f901fe06f406f817116c9037e0bf80df182a07cc022805d04d6040402b809129221bd408985d10bc2495ca2488f5046a047c15a82f91b21037e098812100ba0e740a880f901fe06f4938928d1172342c38180de824301741ce8121008a0a52090c1010156044c02e815104d603e402b81bd0036097c988852f11fa09e452481211a8e2dea13cd28110050486817967b189d017613580f9020203fc0de801b2a72027c0908131022609e40a880ab182642bc02e83a118c2209429788032a7e28f451984432e0d017604f805d09ea40ba13cc27902260e9a154d3cd119509e61358121037a03e407f8171036649c441c81130262027ca9c838d203e0e8427a426b81f20d44022873504f108ee352820c83e703e4080946482f3128c43e416f80020792065c15501965234375823b019657f40bc811580ae127a065c001013e4ba409c80cb022a115c7004115827208ec00080cb2a96027c08a84571c15045604f843508ae3832065d2e904761bac208813902de032c61a81f329de08ec9748001013e04543758411027205bc0658b991a2e0d9ca6a954b2cba56646f78bda822b08ec375841102724ba40b780cb186a000404f94ef03e62e641b381151e624d4480a904d2096231c34694d507d23a6a08ac23b02724ba40b780cb0dd6104461a81f31a2e000404f8115086a45fa0f9c2a31081045621a823b0dd6104409c92e902de032c61a8001013e1a04a7790751e7a383426a9415103e1f1c420819b054609ac7dc836711aa406a065c001013e1a0c34094ef055a436c97c8f9d2a9623bc08a8d8100b635dc52a80cb086a) (ReplayFast.packedGroup 6 0x80411c820d1baa08dc10b81cd04e61c34369890d0c4a1b8409580130d0e1aa4490830d279202cc1734117813a020c04e8117036631ba08bc09d0c621dc452f81cd2aaa1b8417c800d00320bdcb308269022e578c37f8bd30d550bde04e955509da297c1cf82df013a0bda17cc09d14be13b4aaa931d022e0e7c16f82f7adf2380a16fc20d1baa24841868317289203ba08bc09d2aaa0cacb308d83230a59d42ce848111cd0276157969b013a000430782af05ee4e2c98f954105f24b342fc85fb10864a2c98e81170032240c16f82ed1b221fe46cf42f980020274157860f27164c7400d8621141a3c1217bc001013e0274157877305ee4b342fc82df0d090bde000809f013a183c157801b0c424d847828ded0cc655bc16f801f001a0f64330835e85bf00047d086131c050276157809d2d350b167268e511e290276000811325d20b1400086eb108604e497482af2436198c3308757013a380c04f890306ae41fc087940f026e00641b4409d8cbe537c330809d2ccd0b568fa907e855f0abc97482c10822044c340877300021c34a37809b294e16c405d8903059e5ad414982ad23be0d5c39c80072b8a41fc087813728c22e2495c84251b2216d4b7f8a1d20ae149461d8597029e131c50a42cf8582032a157c1130136183c481800102261a043b9946f294e084c98e8739055e479416796b5270e1cccb3996fe859f472497b84fd2dfe4ae2157c9030226529c3b986810582000496685fb28de4c74a8d932d0e72583c97480cb052231dc97b94d1092e0abc166c51f15d50b16ad580ba85831a0400d82828573176c2f085d3123e210a157c0010a3e161c3ba85190a46210c157933525c215e425e946f04fe16c4a3082b58572083416084db198d0abe34092e90a3216d428f85870eea529c3a18bf118cd0a2e3b48567234501e602e929a80ab00dc02a80788513448cb728fc4850b0174a5d4279a522007a044c341049a1c64044830f1cea0ff47394275a452065a138c1a326d508fe239801e84230004041420b948a07ca0fec929055d065e0cb88fa8107020c08ec03701fa083a041c0372522127ca2281fd0bd617ec00f821104720904167811d04160474a1c8037003e0b3c10b801b01062aac0b09671054a557cb318d97018e5902108c49f2522007c01e81fd0bf617442f58037288a587c0298b7b27fe047491496630da2557cad58161291e06f40c2817712f22d940638e9883fb58b424f9291003e00dca2282cf03fa084408e9305052a01545f6820b87c2007ca4786d1054a082a108c1fd093e4a4400f8631023a4ec411f82411192082ea1c967083fb00dc24f9291003e0b3c00d94450106488c1488aab02c2044c105877d082218c408e830b2c2a101c10b82410c1a08442998d9705ca557c0c99663018e0c140fe4211a21e1b42105c49f2522007c01b820b00f22decac78a4e8417127c94880830482085c08e8aab02c2488c00d94451b2e02ac063944b2872557cb3181fda49259020d9c51b0c6100e602e8038832f03c40cb4195894224f20c7c56b03290486006801704164cea08cc5431489037e0009541043d032e06f812100020d5c06f80cb031e0a54b608843111e015c0e0810f213217e408c88250a32342c0d9936306ee356ca53815f0a3e16d4b3b89e511e906ce000835701be032c0c78843021e42642fc81190666015c3bd840f179251bcab74119821e015c447877b052a5b04ae2833f0e9e1d5c6d4961d02324cb4a5387050a3e16d45f895b718ce3c5cb45418f81be104400d80010bf615ea06fc00106ae023419780011086104406596c1052a037c3bd888f00ae063c90d8685266a481428f85192cd648a44988592831f1dec340840f294e245a06fc32f01b601c406f82710d061a04ad48a0a824302340908705000201c46c8807115ea036c0c78a9f12d22bf458080a30eda121c2b38908831f259c03892e9011a032c000829507e204e450e806d031d048604681fd0195037e04680cb2d820774000808d01960a5403884112922048455380df03663504108847f01d906ceaa080df052a11ec8ec91b31b220dc442084591a6d0486000808d00e2037c000808d02425aac300821f0e0a11ea090c001011a032c14a807108225244974899706ba198423280af0b621c841088d4115cd0236000833c80e3000419e81310242125c03880cb02420a5412c92e92d821bac20886830cc600049d780b1294e51bcb55953110820a14382815f2b16023429e8537036501c606581210cc601c4375801b0002024c24b93af01624ce46d141fdad82077602e932c82431bac33180db019600049029357024211849d7821f01624bdc52196ab2a622a9c12d8c930a0604c438281370a2a077404981fc83bb16540d9c1dd09ee2baa090c7eb0242036c375866300e2032c90293570c1e324c14a82a304ea000457096ab2a6204e400d835702624fcc382922b036509d63078c9300022b84b5595310272006c00880191b4604c438281b393ca360c5734121a3ae02b40d180cb1ac2198c15681390fd648149ab93630dd6000442180db04e6006cb7a899703660584915922325d20b5402e80c723be2f04726955f1f9a59040908cc7290906cea868547135a444a06dc0cb25ae000490d849708221dcc0898903155a4e1c19e829501b65242065d4ef0196))) (q (ReplayFast.packedGroup 6 0x95c00085e7042e4ffc88c8087003e00f41a080311c7e090c027948504ee1ef43ea84dd018a014401f80931a1a01bc148800b08b643ba037c297003e00f47fc91c9115658ec89140519c7e007c7ba802d042e013c13b87c50f1e01bc05b80b522621ef43f78257007a52141a0824303860efc00d8d43235a009c0288079018e039c0968d8901b2075c069908b2256093c151868f06425b2c7fc825102920d6c43f84eb07be1e9c0b289d8818b0a5c043801f007a096c04282ae80a3007c01e91311eea3b74458912b1c7e00b410b82770f8a1e3c03780b7016a1ef43f7834104ae006c6a191ad004e04ec06380e30382075ca34964121162bc40a084d9190a0c840bc85ac80633dd412b8217052e006c043801f007a00dc11c8fc51ac2181c02891ad12c6031401881291db90abe7fc88ab224500261868087003e00f41488ff90c7222ac12a912300122d0476e88b128d2590489584c709b20584653912c84f309e401b82af0cc62b92157c08304f33dd400f8279218208949ff9119007a38fc016804f225e17c4a4282af0c62146cacf42af803e089414b867105950a7e02e874284f309e414cc1311db909e609c8e3f003e3dd489883172d5909de10d82578be244ba043c087003e027c11b90c104663dd4b3281d9861a44c20b1c203251d021e00f809f042e062401e8fc5150a3dd412b8297275e0ab4158819b035202b404380c50482492471f804d005a258c303928f223103169d7829700363dd47e28217003e4304121956122321b5c3e787c90fe61ef40b18edd007e0764062908b188644aa12bc01f013e0004ad8423fa61a4f3c933421588e24e4a109caaf223a2cf20efc2592815076606b8d8918c23ac20e6d4a705d500d601a81de83673a9475184351d3504ae2f8944e822f2d4c23e8980821b270c15d89428207266491486d081d3466472b40b3886a389a047c60f0616018e1958025046e235c014c0630052009411b808f2aaa4bdc19985f90ee602743319205081e2afc66c8497026214646f2878c80c70a440474029804a08dca8b4025811e17e42e8810d004a0004014820105224bdc91490bf01660b92014c08f0522018c07480250472000408685f90bf6174c13995e50016408c014952880c703a4012800100c617ec2e980052ce2002c135812b05d103a6086805f00c6174c307832b289203a495c833b28de0852074c32b04fd0096012809d0ee6043402f808f00c617e42e9832b052203a434093a9020647e495c827706763bb48fa84f71695040ea378103263903a69c58da904ae4c72012c10d011e17e42fd85d10c62009414892f701d248a4b7f82e481d34bdc318877100be537cb4e93a90a4612744cc8277287203a2086c063021a002c08b81b30c420094291851b21da118419441b3822e4d720b9c7191cf5045e2fd85d3000208e43128d290402001400f811728920a7c83b4117967e3c0c105410d821a045c095c201000217e42fd85d3291a00a495c932e822f023c148811700c24f9c01241178c620abc9ae410d821a000415786212a75043604782910c1e0caca37849925ee0852059c7290e4e283424c92f70e95023e399808f01660004a4640b38bf6018c04782370ba20a54a4882010c4a17e4195800b29e634a4a97408f8166023a074d6f9047d02ce031832b01661ccc00e85d30c1e2834a53821305da4cba059c5fb0e660a5419585d100c6524415196c10c1e283410994a7016616ec06d849e8167598414c815f0dfa081c95a849e811f17ec14a96612d365b04047832b0bf217ec99687052df2007c69b8a450646302a047c0630ba60cacb4240638bf6463403183bb12060014034c49f04f1018e1dd8903093e002a014c029073e52343994029a3ea5124a468c6709ee25dc08640258ba61dc4312931d25165c6400c860505d9004e13183e480174ba404e8a5f022e08dc005801304023d7423190db04ba32042e98025011e0cac148873328ce43f4a3680970a4e081c2be8029148a2bac1e78edd2256106c8984025a1b60a444ac4013801631bc08b8237013a297ca3980130a360e7c8f291f50d9e02749d89449004a3c0c28c820a804b009455f8c6709ee25da009c23718de51cc8f2806314be243414a841129220eec9a7803f1e86082a005c1170472027452f8dd5041a002c009890d1b060a54208831329220eec10540138026002c08b82391c06083404e8a5f1baa08dc1cf806900fe59c4186831705be03bc01f85e480d30e7c08b8237001608e4701820d013a297c6ea81cd00d24ec416f967080d314e4b38830d062e03bc278803f025a05ca009c00b022e08e4701809d14be08dc30782150032004c1cf82e7124259c2009c20d1baa085c8ef82730e1a24346c1829508220c4ca4881d906b21f0c40783988017027452f8117047237540e18e03046e085c8ef832b04e61c34100918d27fe004c9d884110166598400e8d8305d22564914967515ea07641e0876b0f8a1f0c407812b005200fc23a9001151e0b14b31839b058619cc0348ae91bf2145428c864117f203a400593d082570caca5380148167045c11c8237065602cc6ec8097007e0a4465840b3822e085c04e8a5f047237548ef8273046e004c9d8918d05be07643de87d508224ffc14b9479245211d46fb88ab058a448c1fe913e8027045c04e8a5f231a) (q (ReplayFast.packedGroup 6 0x17ac0ef88c1249e2eac61884210c72094c21587d51e921ef410d41178272042606481090002045c55b92790175045e00280c90002027c084921304b2475c57381a904da5bcc09782a905ce09aa084c0c9000204240e080570c1e56bcb0787430275042606480050cc6006c084828316ae032400081090a422d2c002866302822b9c08b8147145d045e06480010212148430795af022e04b20a3c77700360d0c4c08b51163e06ec2b18bb70dda4f1c734944282832d2c5ab86a515cd04b61f18b4b15ce04b43528b56825b1654873411781920004b07807882130324000935d01920004b0780c90002027c0028029003601d4573965916a900a601492cc819304245aa80c9163e26044aa800515ce34a408b8b51189a06ec6d887af16ae21d4439811302c61ff491689e71666348c4838b4d0a2a2d2a08bc109000a25540648d2915ce26045aa805713ce04b40b193d716ae2d4c24481170a3e2d2c2b89616825b06dc02b8d29163e2ccca7982d3028605045a48519014a1ffc5a6411796a604245aa876b01922c7c4c0895521da0014573814716ae4f5c1b18b33274637144f396db133e2d3c0ef920f270217840e64109a1da0d5408b8b3313022d4c084811300ae00cc5ab8c4d03761bcca218418821343b4312812d0466045c59989e7028626040db81ed01922c7c2878955000a2b9c169810904ba073c1d48ce482134bdc28d8b49169a029435e810902920c9208bd0ed000a04b4101820512aa006c12c93a31692045c11b82330c4a51c494689e715ce14845a580eb02f200fca5d8159248505e60778523093a253a096c00512aa43b4312898116a62b9c096803f15362ccc02e89e7296e050c2918b510ede2dd2096d0ed06aa00144aa9317003643b46038d61025a2ccc12c932b0556365c686412d82f2279c573800512aa4c5c00d90ed0c4a187c9d78b4901922c7c4c08b5303322d5c48f86b7025906660a181b70cae02943b386f30f5222145a88519169905e6573800512aa006c87693af1692045c6b08057093a50e40f093052e39059612c96e72519058e1cf86ff26ae1cb2064d0ed12aa001400d820102c60324041824282c70d3c87641479302000408989e7068225540028db506aa2d5428794f3036e2ccc0a18b1f05a605045a48147014a0c9c0a4c7fd0ae9051e000811313ce25540028db506aa2d5459994f3163e050c0848b4d0a322d4c3b5811313ce2dd45a84141a75e4bdc0f682452c4e0b72096c355000210a457340c983c2078c10080c8825716d433f4129850e1c5c09540e3a5ca03ba06cd2e90011035eb3195271df9034e87490c908564362068c39f22ad00be01783d0818f364c0e440c5a37e002205ac5f90331021e72b94b31c6501be00483d70063085c0048031288a0022028c01f044e00f410b88e703ce36f49458e59063a0cb443d824b1c2900c618488e6805b3e6c72c822921c1002601880870012436c12d951900a2140c895806f2c224ebc1f6831d005a3dd42fd8a5f2d420d32016d131003e002402897031c7e00f40e9802d044e17d40ed87bd0fde02d405b88b11db902de01f8d88816b44c4345908b1a7a034416d406f801200c4a8c85032256021c86d825904b6007c02897031c7e183401e8f5d0fd60fd47e2862d09da555400c83fb044244bc2fd82ef21823dd4845831f05e50146018829700121834043801f042e00040288e3f00de430411e82371eea44c49248fc5275e086c02687bd0f9221240fd831d016a13e41fa90db003209643758503276244ac177908b28be134c14c40b5806201bc860823700124ebc5d2406f80120d04037823303fa00c404380b525ee096c231800900a238fc00f834100de08cc7ba825704361ef442484f922620314b4380c7016e035c06c908b22561a34256852728d902de1a0806f001208cc7ba9131003e00f405b40c5801244c41a0806f04663dd400f803d007e02de76e88b1223e44aa05ac00900620d040b1806f810e0024018805104860a3c86d4051ae4a5582018c05100623dd40ec801f001201441a0806f000259c2037d7032a8232ba028c0510002430489880311eea007c0989671062e3b72028d0c100623dd400f924900125c0c71f821b0f8a1e3caa08fc5009a3f7c1ed803d245e2f2c20186eb105a28f443b87af2aaa03b44478519174900c6004803127964302018c00927a617ec1a080312a82051a018c051000207ca004c01f006200245bd806f22620024018801f02623b746c8833d062e3dd2037c0090062007c860806f025e44c476e830f1b2101be05d800900624c7400b800d2182006c04380bd012d002600080830002002411e90c10062007cb388051a2620c3c0228edc8013085c8978f750be2007c01e8e3f005a076c3de87c90faa1f1c0e180012232013c01880871a8601441488ff90c7234cc7e28237218244c4037870d0e1e1c543898009225a0a6c05a80b7018a1a744bb40c5877e1eec301845510e216ac291968c816f1c349ef40b589e2139448d8edc80df08dc8609131061a021c00f8e3f00021b6c904800b12e501467ba801f000200c48779523226100c6018833d00624ffc14b9119010e007c01e821704663f1498b86d70f9a1f641479229051100c613c82171eea0a5c88c801f007a095c01890c1046e09047e28e3f009a0f22018cf7504f2) (ReplayFast.packedGroup 6 0x529c481809d00021dcc98e80130cce015403f86210bf201bc002935d000e1cea03fc7730052044c04e815512061c9ca378001263a5ad4009866700aa15341b6802d0002006c33082b880e33eeca838317087101562a6946f294e000400d8413134e43f491b80bb00de14fa009c54d294e519403780550cba004c3424055a5c251bc000931d0a9a529c00d8055134e021420e853f017501be2e982ed000a452a02ad2e10b1a51bc000931d0a9a0db402a83c5006e02ec29f802c80ab1a44330802c80531ccc000801b00aa044ca53809b005247e495c9361112a41fa02ac0550226026c07f8029803647e49b0808e8043000c010849313022d24002807f00ae279c10a8795245a2b9c014851f169615bc07590cb077205b45998b4f05e20e42014cae700ae279c5ab96db0ae605b40758168804300841a08001000602345a889e704624d7496c802910e2148428d886116962d3426082c116ae0ec497e8b33127a2d3a010c02102820084037808d15ce0d4c5aa805d021e260403f8b5100361a846ae8b4d0a2a2d2c2d782fd288600b41648c13015e0392037c98100fe2d4401082e116aa01bc5a68d5d02264f5a037ca6f00422b9c170807116660e145aa898100fe2d4405e893502a62d3c37b811300de2d5a05ecb510226028403f800505162d5a038cae714de044cb1993d700e100865a889e7046200843cb8877005231440dc40298a42570c5a54021805a279c5a88981000a000c01080a10322028c55c806118a22dd400189e700c231443308b5100020e449d7932900522cca046c10f00a201e203fc1bb022e015c5a8407196ae2d544c0812d16a216bc5a581bb1aba2d34af8854b2b221542037c55116ba4d6202cc51f00d1012614980490082567404c807f14550126149809b03960104149816f008a012402c806f030a01c4042819680e30a4c925406f875a5c740c4803d14f6546cab4405985260552029d2e920410146000811d005a198402881bd0b62016427d841104e1014608e802d0cc2000403080372c5100b64cb849700070004001802d2b55000e046802d017a000c00093631b52239c0f3807111ad00b60298001067a024405e806f00a2031406b917322ea05dc0be842b22be14cc74780bd000600040168fd50eaa01c45fe40d7817a01bc029800100ba0cf4001897904e603140fb87c50f46058406c80d72da607d206cc0bd00de014c000805d067a000c4bc8273018a07dc3e287a302c25b4c77f40d7817a01bc029800100ba0cf4001897904e603140fb87c3111a0f3492492b10122014433881290e2e052431a957709b6035c77d40c580a6000402e833d000625e405e806f079a4924958832b02c201447cb8f9b1f323da473c8381018a05dc38b842b0fa22c3c7c58f4b0afe5a8c8fa4071979201c205ec001067a000c05e800112f22872062d4cb1cf102f68df8009017a1cbc3ad808503b902f6028872f22e101462a5800300a6000400d813300de0f341db8435010a01447cc87530082437404b80bd0316587c66a4051800204cc03784350a960312001c0510332014c00086710522007c06c80030bee031421a9009028e03a41d5821b0f821fb400283fd228e436caa08f0f1fa1051e0008054818b007c00091710266089c10c8e572c1e3f4a001c0d900a206640018f9880a303640298da9003e0614062814700a209cc1e685f702f2089c10d87bd109209fc77f842b1de624bc0e1946f0a4e14b477d88ed0d164d042528541198d05e61e6814700a236f487e82c4818b01440cc8e79018a43f40bc41998526014a0bcc3cd00a60a4caaf41478002051a028c00100a2051e0c295aa80a305e472b80e700a60a4c0c28f99003e51bc113805125d245d40048599028e518c8a4405182f2014c00f82931f320614a37829120160004139917510f61ef402887d50812498c1f383ea82f30e0c029829305220614a3780e700024ba40bc80bb19224c720bcd2e9001210ac0bc85f11b52007c0738c6d0a96014c00082730ce20d043758051201a39648af8639044e086c0e182bd147a1ef4293852d0eca1b7c424916f114e13449d5889d0dde1c7a028c6eb25d20024a37801f00a609cc62e841100a20b1411383fd227e5084a31915880a3014c139887b0f821fb43de884928de36a400f80e7000219c40e1922928ce149c97b8b9300a24c748038f0f1f9d05e6a378da901ce31b479181c70c724ba47cd80092abe02140bc81c30a5a06647ca41c3a46e487c44784df0b21066634584db077a477c29385351726208c40d85cd07a217fc6ea94bf108105e67cd800909b6039c6368001017650e460885270a5a0ebc7ca40c7818e08d20b1c0011545052690081290f86172c5c8414789b617cc1fe8819298105060898b56825b00049ae402987160ec4537802916ad045e0db89e680a7000402941098a423232064c52125c100160648001013e001408481170dd6210c0658c930bf60a3462d4117819200040028109025a045c02b81370262198c04f801b0dd6210c0388411073a0d5c57393f302822b84a4e8093249e2eac9ba84d7054e02c4a4784972d6e1d6a0a0c09f00ae01c41489212825b027c9c582c10052484c14882ce822f042409881170192001433182970002027c01e86eb08220d5c57380cb0752546c148835925ee484cb558ae1065a)))) (q (q (ReplayFast.packedGroup 6 0xd541a792e9068202bc97b8034815f266424d81030da2178491b82eb281501ee1fe961880e70bfc04b4071a5f2125201ac74d23aa59c4b4695972531008697480350042001c04d82932d6a529c0398013073e01c45bd92f70dd65bfc31582ed285d01ceaaa809b052601cc01a807b0d02018434180212d6a16d41ab83a9137e31ca03dc1230dd6000c00284111baa02bc1138721058a087c9144073804251bc94794612aaa223c009970080e3004cb7c4035a5d201c45b980350042048c003809b052609cca53826503b61ef4424807b00e6415c70195550dce16d413180130b2a164426384e50a4e033c4858aa51726098474a407380f600d404d827300e22dcc003829304ca076c3e2878f0f7a1fbc01081232d6a51bc06f8149271a3fbc0a980731c02317470740739f6201ca0a4c27316e609940ed87c5103a50540a78e0080f700d404d827300e22dcc003829304ca076c3e2881d0042048ca37807b01be0524a0a8e0104e62dcc13281db0f8a20740a49415029f052c8264149898e07447f740df9d4a3a6c21593411d3a3fbc04280de80f701ec6d78e9b0802007c58d814e80f701ec7068e01086210ac0a4801e80f72dcc0ed87bd109201ec83a904d0802007c58d82b680f7518427c807b28c605568238fef28f501eea3084f90802332c00f8b1b28c623fa038c0350042048c003809b05265ad4a53946f1e7a3c6473586391e7e4ba479880711e1a4c7460b8f2b11f2436c81a40719e7e3cc46e58f3d009a008c038865516360f2a038cf3f0056069a011cf311e7a17b47999035191623e440b8f2b0f9206c40118687156100d604d8293006a3cfc04d8293006a3cf409180071cd65ad478c802104e651bc0388155010a3cd40ac92e900f50566226842b1e61055604d8293024600d4a37827300425ad478c80071cd601c479e89b51e6201ec1e580dfa8ce14cc31e8e9280f73cc41de8dcb02aa3c3479e85ed0c72071c73582731e721a2c03d87db0f7207c430388ab1e663cd49bb8431003d01ee7988dcb10a22074466802f085613e481a865503f23cd2038cf3d0c72152c1a081ed263a305cb57822d052e3cac18e87d3190a20bc3fa87f110a21f64455825504a63cd4991807b18222e4c2968f38806b4ba4a37809b04e60a4c003812300425ad406f92f3271a3fbc2638b7300e2074401a87bd0fde055498e815325ee5bfc70141558872231c26d8fba82a7333c98e96af25ee0c74b7f801f08623a6c8268c5d190a405206fd46f013609cc0918b73019e087403880350f7a1fbc06f93f527223a6c8268c172d5e2be480a40dfa8de048c04d8273019e037c2da96ff291a4bdc009859509ca4c7410e843902a63eea06fc01f1c061004aaa928f21b6037c463415391623ed2067cb73013609cc7068daf1c02541c7078035086210ac3de801f1c0a21242da948d1a5e004c7048591019e5b8a0a4cb1b1c0901c60388c17053904de24c92f716f502be1ae96fd08d6120c447894a80431bac010809b294e0ea41ab8013257218aca0780631f85008600392e90246026c14996b5294e51bc1cf80af026e049c38e86eb06ae00840a4959918ce07440a9867f2816111c2eb8ccf2aaa00143418721129a000a0a9c843098505260f28a331bde0cb498e940b25ee51b423684970da10086a5396b501360a4c09192e9000e02bc3758357026e51bc28c944d28c2555425f877b26a6319c2348681004226fca688aea8037006c1594075803601d20a3c01b0a71050600d8da48267006cb8e41298036056208cc01b21d5045e00d96508203006c68040fd8036056a074c01b26e9039600d91ac804f006c01340db803617a2057d2e9000e13dca5385150a42147c4219555098a00b4057815d151203662278840815f036402e84f7096612bcada811302a602bc1d28a890e1211849f593e3069e027c0da40af803648ac057884081b30364b5a80db01ca502c1a7920e81cb026c06d800101b212c427482932d6a4bdca5382ed07060ea437e82070e5603943b1874d2d1a236410940db81b213a404d82932d6a4bdc06d801307ee0e7c10392b902022dec48a811905a9036e09180d901360a4cb5a92f728de518c98e80da81cb57cc00f40db8a3e5554001835d0e4227ec6f740d9800e13da06bd2e903250316b478ac4817b27a44f18005017a27bc49c851b13d902f64f485172c0e27b203fc03701fa025c028806f80ae01a202ac74d12ee084c0758396805356c404a93af00ae1272008c01125d238b2008c01100aa0184014401180de00440008dff013e4ba471696c11c7210446e88435085638dc71894672d9e487c71a81f50a4e24ac71d406fa5d238b402ace39005210d403740118bf60cf4119823d0002379c6ff8e1f00aa38ec1e393b11c5e01140fa830f017a01fc18f8e1105d60ba400891b71536420203fce1f061e37fc6f38217004601fc3e78e110fe6535a05ec5fb0616182c0009615047a4e9cb38407f807a295c19882e912ca078454d82bf153101bea468e3680ab0cf4000890f00534ba47168e33086238e2009c0290026015424996fe80ab044c0148013013a00142c192e1294e15e4001921b2946223c1a38fef0a3212fa009c001067a055408980130606486c06d833900c2023c05d401382261dccb5a801319ce4812009c15502265ad4014872728de) (q (ReplayFast.packedGroup 6 0x27c00095b1034606a405680a90052343403c803f1b12539cb328243174e08040794029807a027c00095b114f600142408239015201dc014805481930f3c00440c3a5c2002205cd67123aa1a8494c40b587e631e2057c491018500ee38c970d061e39ca01cc183287200fc1424011815e004401d82bb057e28ec053801100760aec01c8a1d053e3d0a01dc9471166027c01d805100e900ee012803b017202d493c8802817322cc035c8d7017500464ae80250b92285c0088b7b0072364406580a71006004c0288cdd139e0e54035401196f6285c01c8025033e172405780b90022364405383491b9e0c4c71540b980da0012057c0250072032c5bd40399b2202bc05c8b7b013e00e401282bb131e044c66e839d12f60d8c06489748173027c01c839d02262dec012895d0b923374557836301922aa201ccb7b002602bc01c82bb139e02bc01c82bb004a2b1c057834900720aec5bd8cdd0d421d94acb80ed111e146455d8005086e01b423b83dd115a5032035c2bb00d62aa41a4959701da223c0e0851f023a02e459f406b80d61aec3508349086e033c45288a70ff61fdca0c93bb04320b4418d80a701ce09aa067c3492b0500e64ae809f01b200e41cf8990814f4c140b14039804a2dec057898f019e0e0c1d4897b028600e4aee92d501da223c28c8983035a0014596865b014e11ac09a403992f60d2428a851f035a37ac076803911a6537c2be898881b300944c780cf01b21d9435080af06922dec0d6940d115e217c422959701da223c4c180050cb611acad940d9815e033c035c3490a3201aa067c10d128102be5bd80af13860094089809f073a5104064c021011902be5bd80af019203b40128a3d000a033c350809d147d033e28a8a35004a28f435c8267128d032628f80af96f605840128a3d013e577435180eb015e223c064839f145a050c08595dd165a138c4a388570f62059a064d5dd004a28fc0d081c1017300fc61e40afabba03ac0128a3d0d4605841c1809f01da1db496a8565257a05140a18875145a28dc42a839f032a1382035d59701d900e6b4d846900d500960f78b7b0dd602bc0f796f9004a4ebc04f8d6124a200e475987710a361484291849b133200145d280b9260a49e494085fb0c1207a42949000817350e40c191f1016d00e601293af0a4207bc27680c90a365be45b086a501724c14b798039252605ccb8240b98a362e9400281ef0192126410640af83de5be401293af02263acc28d852100ae0324adf800509362e945b080550475009601281ef14bd01ee50d8a2913820ec45134025813e02bc01280f90e8500960f780af2df209ac0128eb301064ba403d402583de027c0128c1c815f02bc148809e815f07bc04f96f9067a1684b6093011e862e9c67286bf007e04846c4407ba5ee07bc00290db00f6145c09b81ef0a3a2d8426082b480f7001424b8999175e2a3c3258a3a80cb127c9ff40558006020a01ac00101f602e44c28947044e038a016c12f237e04c405d85230a3631bc10f802c806303ac0fa402380aa59c2010c02100ae008401886eb0002008c04f817b02ea0d5c685839d052200d434092e90ea6061402e8005005a338497b844f08a601946c882d729a24f7429240358062008c0018001013e0a44002802d08fe4bdc076403180460084089818500ba05ec01a92f1013e2dec14892f72df200c409b8eb30ef22664a768567027a58045bf4031806a008c010809f2df22dec14892f702263acc978818500ba5bbc35080571332126ca769175027a10d40184035804200d4089807b00ae1df203dc6e9006b0d540108035073a0a440118113030a05ec11b807b0b8602bc97b931725d2040a057c21323aa59c494c8363069e19d203ec21323aa59c494c83630ce901ee24f8057004100d6011802100ae0332011c02125d206140ba86eb0822065c0da80d904e90086974800701360a4c01a82650246008410b827328de0d04000823723be01a4011807b03b61ef43e187c9111a02bc82b8e0322fe5aec2da81b312220c5c21a88c50e2a3ebc8208cd30b961a2415e85c50dae1dac32c807c815f000403494610002518c2888fef16d6120400f93770b6a065a03dcf3d1e6240d432a93770795008e01a8021000201a404d829323be08dc00382650246085c13996b5294e51bc03d8f3d1e3239ac79f8f0d0c72008c28c946080f7076c3de86eb10924ec40578e9b209a01eca30946309f20552057d341098e3fbcacc96bb267a34da03dc1db0f8a1e3c82091ff1c0100d604d8035073e004c9748021000e0a4cb5a94a728de048c11b8005069e0b9c17f80af2ce2037c03992f721b65bd424c807a815f2eac927942f29a210d4a469377124a3e3c18b8c7a80e7120c2408970806b01cc01b800f25d20084003809b05265ad4a378035019e02bca308005046e000437581490b6a08346ea8171198e0c5c97b96f5188a01ee162807b151d052600283cf02920edc15281708293126497b851f12ed02bea53800101be02bc5d540dface24bdc62284990011033e01a8073001e4ba4010800701360a4cb5a94a70752033ca058c73135a502c000823701be131427b8c6715d625dc24a942e81bf502c2f085d3083e50747c78c7b2ce20c5c49240cf8042529c00080af869e0bac37593b0806b008400094a72d6a008428c97010752) (ReplayFast.packedGroup 6 0x275c0098af715ce259c4478ae908ee15cc57583cf2bc24b844c9406d80ca2b9c02b89d712ce223c5748477011e000a032c0ed13ae2bc40098af715ce463c4b3818f14b2000c080935b10ee1e5c4b380bf00da000450e406395e6037c3278a5900ca02044b38ae70016040cb3893af25be018c1a6410392ce275c24480c38a3e2b9c57583cf011e030a06fc96713ae2bcc24480df2cca2b9c33c8897107610f416640df95e6275c06f806512ce06dc0408af309122b9c0058af50ed647849898a9c81bf259c4eb81b702062872032c08112ce2bcc57b80df020e275c31981d500c9041e01985a901d9040e44c8ae681bf02045778af315ee296406f8a9d12ce4f644eb92f71816045423140df92ce4f644eb91a5006502064b38aef15e62ba4b91883d10e2537457888470f3620fc4318837245a102c244810315ee161c4eb809b036e15740a280df02d64874b3883830101040e325855b0875032e042946c814b0294065408f8206127c0818af302c2026c4b381b7020e023c57b81d515ba042c9d18ae882170294295408f82062bcc4b381b7011e2ba410a8793107a5c8c1038aee811f058408181070136259c573800b011e4eba083caf312ce06dc2348a9d014618cc0608af70f32225c573867d00162bd2081c161013651bc4b381b708d2004c57b810309262ba410a87930f2a20f4430922d0bba091c56e810726e6102409541078e12198c12c8bc90002077c15683352d5d040e0098af712ce2bc49fb80a302062a72080c49f0ce20402081ccf302c2529ca3793330082546c9968aab15e211a40098af707622b7412c9329052a066c0d4802102750406578846915e6004c57b83b115ba125c0ce81ab00020042076cae700ba06f44d48af112ce463c07680870b66040443a806700da216c09d964b143a041c0888ad315da1af428083fd25d20024000849e8203021c57880ed231e26a44b380fd00a216cc43b8797017e01d400d40fd805201a2032cadd27462a72014caf315e203b48c789a912ce5994b3885b310e220f403283db21b6539412c8ae915ba4ebc01489d707622bdc005808e80cb03f4033810115da044403289d7010e01e2032c96715e25be4b32967101fa179c076918f135216cc438883d15e601942cf93a315d2126c32b94e507fa00240218129284a59fa032caf312ce2bc4b7c967101fa179c076918f135216cc438883d15ba0ec457b806515d2126c98694e508120ff4004804302062bbc37e8117089a0462081d72312cd04064b38af12ce22bcc983806515d103f6b3880fd02062ba2014d6f92ce24ebc10180b1010e0404014410395e626a457895e707b6019207ecaf101da463c4d485b310ee1e5cab5896681db259c3b6876915ea002c57b4081a98e0964040829501a3010404b40c98cc23c0c23d400b8a46002a05ec3cf0185002e241800b0a422da41e780c30026127a005c09d01e6123407e800b073e15a42908b3701e60e0c859400b8016032424680fd022608c43b890e50a9616b443b87970a42040c519400b891a02740898231001602f42b285ad10e648b493580ed01a2006a05ec025013a000400d80bd0a422daa05ec0f3073e0e0c3b7810b017a0fdc8dc8b3682171dbc07983832825032600080c881fb02740898231001603cc1c180fc8193123404e81130462002c0798383019214845b580fd8aca03ac2d695b910e503260a395a710e648b404e800b01e60e0c2a58789019203b406885212b3629ca076c0f307061484acd8b368193152cad38873245a0274079838301d902f62908b66813b044c07e89e71286123405e809d13e2569c08589c3028e1484aca89eb093e0322085c8770f2e040e03680be813b044c04e89e6817b0094000811313e21d3424f8943004a146cab28461017903f608989ee8017044c00589d70ee209cc08990e50a9603cc1c180fd00262bca07ecaf10f12259a005c00b14b2044c3b88ae701fa277c08581030a961cac37e8b130ab21484585410b813a2912081c11301fa277c079839f15c6050c5138ae712de01b401283830f5903f60798ae7073e0e0c38682d901fa5a742a58967231e42cc56e40fd8dfa2bbc2a9814512ce463c7c0400b94b22b9c000849f01e61bac108800b297103ce4868523004a09a4541806881db050ca1940e7837a015c98440df836e0852003c05d000d036600c81c481ab0094b7740cf998a4202066c4850831032e237818c8153017409940878226015697480870dd602a402b81bd00ba104424f92910da2465c02a40ad80ae4a42043c0a900ae02b452280cb010e5be2056c0a9291202b4054805700ba061494889788197007c056c0a90229021e054948d2b2a00240938185037a1c7405683550272017400f80b9010e1d4c4bc4087879e2bdc57580870afe14541fe946d2a3258648a440ad86aa04e40548057037a01740c281772b2a523410683c72bbe39c44bc93af041502a6010807780ee0d4c065408b8bc2053203bc6eb00020d5a02ac021030d006e04f8001007a006c04f80cd00ae27341aa87cb2cca147c92f80eb0d4604c44974029aa32019200dc09f00020624ad880291c324bd415882330406015400d8ca304d6599200dc029013e000470c95b103120ac4101805504664bd401e801b2cca3aa41404055807e017430b808b01aa03f4094815e8053))) (q (ReplayFast.packedGroup 6 0x401a8031067a008c0208293045e2f3c01f91d4806b0cf4026822f00690136000802700624ba414991d51106032c5654035804e00c497482930ea600d44418aca806b000404296f523a9009e000804f012200c419e8023051e01041498035009a4bdc06c8141004e03a41bd89990936014c08f805500a200a202acb6300022e1c4c88b7d081608fa029c57f09665482028c0010d6a159c1c4864b166a25ec8b8823f0afe102c59c404d800259c402691d4806b013c01892e9067a078c147829318fa112c0a8803526ce5a8c06d861f000259c4020804501720414a4980d2809f000401880410526025c4f28cfd1a1d00c69748041009e32640cb804b0b6a00c2027d2e900460a4c000804500d216140df89b1032e487c288808a8063000400992e900460a3c0208293003e30dc64c8431030210cc93285850afe05dc4dd8a452d46192c1c48030809b0e24109404380020162018c00116862d1c4be84870ed2007c48484b90142028c8e48ab480470a3c0208293008a008c021804d038200c40278c8d2bd63fbcb5d85b70a3206bc18c93051c0653ca027d5990bfa500a018c2930086008c1478041009e00c46468c99032d00c60208c8d0061013e02682930086008c02096a9191a32648e88fea809b008c025c00100d1010e000802300dd00c664c8593071e3faa016c00112ed008e0118031008a000406a8b612df21a8c49780eb138600044f882c71285008e016803100820114011822f006e00fe6b08096806f00043a6897725321efcb38402380024c141498031051e01149558d0d006e25dc0119425005d00de1478cf8805b0004018828f0526011401280f3005a164c1aa81e3260a0f4c0028c7d1a1a523428d802313ca0aac6378d82806301040488031004a03941aa930500f100d6225816526ce081406d403182260114002930500aa039a017c0012ce2343c018874c805b0a4c3998045191a00b4acc81a516dd00b60008c8d005a0a4c399828f008a4c14017875d016a0d546868cf912ed00be00082930e660a3c0f5802f23aa243c063402f8002297c155402d800207fa015c0012919004e0158e0d025e004a015c02b002600bc79e802d209641d4003872f205a41c411484d5255100be0228012805700ac825802da37e004a015c067079a10048bf801f0002004c1e6948d008a00b40cb4013800201fc706801325d2412c015917f0802183400f86eb06160924a4681968057000403f8e0d25d2004c83a904b1d4a1d4c79e920d043a3ee410b8c9d0dd609bc80d4013a5d20004015902d00fe3834752904b22fe100400f80131e7a3ef4836911f14da140c034817f048611442df86c10b7a122a015c00100fe3834816802f0056085c111901d1f7100ae017902d00260004752807f1c1a00ac83a8a5f2686434c1878fb920da133402688f6805f40b479e807f1c1a08a47529075285a052c269804b009e41b4a319054805b00fc042900f21fa026407c946b0369004e0098001209601a41b980f1010a010410740138002412c00f87e5008202b464c400d8e320ed47d3400387de1d82000c001000600dc480809700a2000e0068077000500360108003801a01842918003000200943bb802d0d0a198c05380c8801b00040328013002240b4006802f010a40942158052801b0004009800d00860dfa017c03500ca00bc03a8096802700d4032802f0cc6546c049803500ca01ac01786630176016c8e4829100be004c00286630176016c994860f0a2a109c4f2899a80d7198ca8d89b480bf198c01780130176016c99491c90522279480f405b833606a402d80f51a1900be05984c70026000400d816f088214548168f2d1a1a4aac07785f100be198ca8d91d72a3201ac00680432042408c017881f0f8e5abc070842f290d017e02f809a80d702a404a4065a5d202ec0968035000233ec30785fb2b5e01e428a829f2d2e02240144035800200d414f92ab00be4ba4035405f800202340de898701fd00d6331951b03ba00d40008d0d25f248f47818064806b000400886632a36027c0498001013e004497080bb0c1e198cad7805f006a0a3c0228cb080bf070404740358026165497080350026017c112822b1bba377c6f093f90e2a2dba02fc001002200d4331951b002659349968001027e287201ac0010022198ca8d80bf01a202fc00080110cc6546c9968001013e004497080bb00be198c0098d0d02764be499481c10522279401a8f432a8a01ea05fc0010022198ca8d809f0127024c05440338066273a058c1c10161020e04180510cd502f618b80ee816702cc9748e20816738a41e68e21017a02cc710842b0862388c712805f2dfe52342278c0101f502f605d8e21086a10c4713948d1c4902c6087808f853e04ea040cbe1246a107a039c0730902120c35189bc80db2d4c244898080c75184106402995ce018c575896700ca2bcc014847d087e126405e40638a3e018a014c06515e6259c244802900ca2b9c29180fc80c72b9c03280fc80532ba4573806500522bb428c80fc80532b9c04080b10cda0194036966500524ca4031406d95ce020427c846100ca01b424f408195ea01945798967153a59c4051867d112e1e6408389d7036e0302036c1070186275a031cadd020e275c0328af312ce0754031820715ed0196032851f00da0194000802500ae) (q (ReplayFast.packedGroup 6 0xa4003800100ae000c3a98004800700a40058003001200ca001c0030759002e001801a8013000c4fa40078006006c0254005853e009a001c025053e004400392e9000600a40058241046e003400280410c1a0c2c0078021002a25e40228013001201a400083ee80271834001841100a247d417682e9009e0dac00c832f00ba0dd4031400f97565c4ca7e400d80423502005c029000e4ba4a1c8f03000a020c1268401007600d2003c02b0006003c399800d0052001c005800900d2013400e801f0e36005a005c003001e005400682370822013c005400f80420036041800325d2016412180470072173c14880291e06001400794750236019c17180030056335c01b400b80ba00c2001c02500260d5414f800301de148c290851b00524ba4011800b260a08cc9558d0d24a20034150831513360a3401e806b19d6136c90780dc801b01841b7806b01d6014a005d2e9004607f4006805b001e00b411c805c8007000c0328029021208cc14f805d260a3434291851b007a125c03081051a91000e03293050052000c03a80f3053e148476b802f0059000e032823324a200a414f85230a42008c024800300aa01341d1839f013a002c118805f028600fc02140558a4200b4291804900aa4f14497805f01d602ac02940658052020c007851b03f9003e974829f01120192004c009001d00de14b8036805f0a5c0174069852e01a2006c00d01c5017e14b805e80d70a5c7424055852e0152029c29700a5019e86d800e809b0a5c0264065801a5612031d509001d0186a8c800e80bb4ebc007402d852e00b2024c2970091013e14b9490808b00347f84041801a375201ec2ab001d00d60068f5480670034797401f801a3e9200ec00d1f4d005e7b7800da5d20a7c014800d03a60c4400b400d853e00840068013800a018402580130002013a006c01d03a6007c01580290e320034077843525c5007e00e808303a600a412684012871007601481d30e3202f4b864017802e5c2c21a8f6b03ea0c5c218802b2219005e0e9902a801f0074563800f0002019456485a900522ae400b80330ae6470200bc01d158e003c0008ac90d4201940208767002e257200ec523001f2b0c007838312ba010401e876f003a00d41d1839f139e46e4557401d92ba0074564800b15710076561803d001e1c34022839d139e00a400e8ac312ba0104248803d001e1c34022839d139e3fd4014400f9586003c4ae804109221c34022801f005202ac4e78ff5003b03ac02e400f801e2b0c564802900821dbc4ae8aaf02262f144e7400f959200f456180f3158e2574012800f15520cdc35d89b91571003e37f800f069e043c00e872d067654141b280b703c200e2022cac912ba0114020405d8a422af2022c1bb155e1bcc38880cc802f22f444988bb1152123c96d400f801e005c12f85a4806b2b2400fc95d158e00d400f81bb00ba01042488063008a00940338aa91b6200a201ec03d14a5019e02e81bd021e3a34b254063810e2ae2022c0a11a1a019c05740358082011443a88a90069011624881bb07f100d624887690e1a1ebc43b889300d21c3436a874100ca19da00fc1bb008a275401a849113a2007c20b87412aad01160dd848707f221cc44e806300820114325856b238200a2031c0f70051009e0138f02809f192c5ab403f807e1dbc079838307ee013c0368984808703cc1c1803f131226143b792bd237600a2012c043004a012c291804280b7125c4d09438801b00347af80bd21d1011e135802880733d0c014401f8d4200a2004c2590029000600085b50e6600842c3806f053e02c400f87750a32148c28f82070012355c05887750a32148c13d401f8eea1464291851f00024e64023834b07aa081c01880b11a1a537c007808108cd00263958de518cd000628f85190072148c038858700020014035801e80030f3c9708009000251bc031403980b61dd42c3809b294e00448c08519266a15e40398afb132a122401c897880e7529c8c0809b0022016c240803912f21cb4b308b0912da276c37686fb014a487c58185d508bd00e604d8011004200e457540718b0e01be0e081250e3a2aaa036c0eb210900f6139827d007a012a000c00100e501ae000806c80d3000405c406580020312030c00116a5017e000821280b700045b540598002540202ac001019d014e000874c80a300049d8404f80021122026c00123a90126000968c808b000494c4043800218c2020c001158900fe000898c806b00044e9403180021262003c021000e3502011c023004f1d4c0248ed6804735040108f02802b0a54008c0110086008a008c0230a3e000424f80270226529c018801105260104147946f0b4a326400a80d68063009c14780410d6e396a00ac1130062598400a4031800259c43a683870425009e97480410526009c018846903263264a49930500e900c60188521004500c619e81e30062082418540318082524c0008035004e00c49748023051e01041498045007e0134325833115960d840428c9928da14cca02807c809b000488590b921024c14686851f00e100fe0008035004e4ba4011804105260134198864b22162f3c00082930082008c9748031004e013402281f5051e326447a81570aee125c84392f705ea59c201ac02725d2008c0208293006a00fc441804d95960d842bf8c98807f) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40505 : (runProg 6 (evenMask 217) (s40505,get4 s40505 0) p40505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s40505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,Z7454,(R u1 Z3 1)⟩,⟨Z948,Z5186,Z948,Z948⟩,⟨Z1831,Z6008,Z1831,Z1831⟩,⟨(R u49 Z2607 49),(R Z6796 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3771,(R Z7577 u122 122),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1087,(R Z5374 u100 100),Z1087,Z1087⟩,⟨(R u38 Z2042 38),(R Z6226 u118 118),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u116 Z2891 116),(R Z7052 u122 122),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4522 u32 32) u96 96),Z7705,(R u76 Z498 76)⟩,⟨Z1297,(R (R Z5550 u90 90) u100 100),Z1297,Z1297⟩,⟨(R Z2214 u44 44),Z6452,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),(R Z7157 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R (R Z4849 u32 32) u72 72) u96 96) u100 100),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1499,(R (R Z5748 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2384,(R Z6624 u118 118),Z2384,Z2384⟩,⟨Z3318,Z7258,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7502 u88 88),(R u65 Z29 65)⟩,⟨Z976,(R Z5227 u90 90),Z976,Z976⟩,⟨Z1923,Z6120,Z1923,Z1923⟩,⟨(R u116 Z2684 116),Z6819,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z300,Z3849,(R Z7616 u118 118),Z300⟩,⟨Z1155,(R Z5424 u90 90),Z1155,Z1155⟩,⟨Z2083,Z6279,Z2083,Z2083⟩,⟨Z2978,(R Z7089 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4558 u100 100),(R Z7740 u122 122),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1344,(R (R Z5600 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6499,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3201,Z7193,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z747 79),(R Z4879 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1536,(R Z5777 u100 100),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6695 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R Z7282 u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3683,(R Z7522 u88 88),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u116 Z1016 116),(R Z5270 u100 100),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1978,Z6147,Z1978,Z1978⟩,⟨(R u113 Z2743 113),Z6842,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z377 u6 6),Z3879,Z7645,(R Z377 u6 6)⟩,⟨Z1194,(R (R Z5459 u32 32) u96 96),Z1194,Z1194⟩,⟨Z2133,(R Z6350 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3049 127),Z7111,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4753 u72 72),Z7770,(R u15 Z620 15)⟩,⟨Z1394,(R (R Z5662 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2342,Z6540,Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z7215,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5059 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5847,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2499 108),Z6744,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3491,Z7346,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R (R Z7545 u88 88) u122 122),(R u65 Z129 65)⟩,⟨Z1058,(R Z5336 u90 90),Z1058,Z1058⟩,⟨Z2025,Z6192,Z2025,Z2025⟩,⟨(R u127 Z2840 127),(R Z6879 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4212 u32 32) u96 96),(R Z7672 u122 122),(R u65 Z450 65)⟩,⟨Z1274,(R Z5525 u90 90),Z1274,Z1274⟩,⟨(R Z2159 u44 44),(R (R Z6400 u88 88) u122 122),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7133,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z671,(R Z4807 u72 72),Z7804,Z671⟩,⟨Z1468,(R (R Z5730 u32 32) u96 96),Z1468,Z1468⟩,⟨(R u38 Z2359 38),(R Z6568 u122 122),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3263 127),(R Z7237 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z902,(R Z5114 u90 90),Z902,Z902⟩,⟨Z1773,Z5960,Z1773,Z1773⟩,⟨(R u113 Z2534 113),(R Z6763 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3533,(R Z7404 u88 88),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7470,(R u1 Z12 1)⟩,⟨Z952,(R Z5198 u100 100),Z952,Z952⟩,⟨Z1871,(R Z6023 u118 118),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6800 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R Z7587 u122 122),(R u65 Z233 65)⟩,⟨(R Z1100 u6 6),Z5393,(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨(R u38 Z2046 38),(R Z6231 u122 122),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2917 49),Z7062,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4530 u32 32) u96 96),Z7714,(R u15 Z531 15)⟩,⟨Z1301,(R Z5567 u90 90),Z1301,Z1301⟩,⟨(R u108 Z2223 108),Z6460,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),(R Z7169 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4854 u32 32) u72 72) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1507,(R (R Z5752 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2393,Z6632,Z2393,Z2393⟩,⟨Z3335,(R Z7264 u122 122),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3652,(R Z7506 u88 88),Z35⟩,⟨Z984,(R Z5234 u90 90),Z984,Z984⟩,⟨(R u38 Z1929 38),Z6128,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6827 u118 118),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3860,(R Z7628 u118 118),(R u79 Z340 79)⟩,⟨Z1174,(R (R Z5432 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2107,(R Z6292 u122 122),Z2107,Z2107⟩,⟨Z2987,Z7095,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z602 76),(R Z4574 u100 100),(R Z7747 u122 122),(R u76 Z602 76)⟩,⟨Z1366,(R (R Z5604 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2318,Z6510,Z2318,Z2318⟩,⟨Z3219,(R Z7201 u122 122),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z751 79),(R Z4885 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5785 u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2454,(R (R Z6710 u118 118) u122 122),Z2454,Z2454⟩,⟨Z3452,(R Z7293 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,(R Z7527 u88 88),(R u65 Z71 65)⟩,⟨Z1031,Z5296,Z1031,Z1031⟩,⟨Z2002,(R Z6162 u118 118),Z2002,Z2002⟩,⟨(R u38 Z2761 38),Z6849,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R Z7651 u122 122),(R u1 Z408 1)⟩,⟨(R Z1203 u32 32),(R (R Z5463 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2141,(R Z6363 u88 88),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z7117 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4774 u72 72) u100 100),(R Z7780 u118 118),(R u15 Z632 15)⟩,⟨Z1409,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1409,Z1409⟩,⟨Z2347,Z6546,Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z7219,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5069,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5854,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z6749,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,Z7358,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z148,Z3742,(R (R Z7551 u88 88) u122 122),Z148⟩,⟨Z1070,Z5345,Z1070,Z1070⟩,⟨Z2030,Z6198,Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z7038,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z466,(R (R Z4328 u32 32) u96 96),(R (R Z7687 u118 118) u122 122),Z466⟩,⟨(R Z1283 u90 90),(R (R (R Z5534 u32 32) u90 90) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2166 108),Z6408,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3116 108),Z7138,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z694,(R (R (R Z4816 u72 72) u90 90) u100 100),(R (R Z7817 u118 118) u122 122),Z694⟩,⟨Z1479,(R (R Z5734 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u38 Z2363 38),Z6586,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3267 63),Z7241,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5140 u32 32) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1791,Z5966,Z1791,Z1791⟩,⟨(R u113 Z2540 113),Z6769,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3542,(R Z7422 u122 122),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3604,(R Z7489 u88 88),(R u65 Z21 65)⟩,⟨Z966,(R Z5208 u90 90),Z966,Z966⟩,⟨(R u38 Z1880 38),Z6102,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2632 113),Z6807,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u70 Z281 70),Z3828,(R Z7595 u118 118),(R u70 Z281 70)⟩,⟨(R u70 Z1110 70),Z5408,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2050,Z6244,Z2050,Z2050⟩,⟨(R u113 Z2952 113),Z7072,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4538 u32 32) u96 96),(R Z7728 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1305,(R Z5573 u90 90),Z1305,Z1305⟩,⟨(R u108 Z2269 108),Z6479,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3186,Z7178,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1517,(R Z5765 u100 100),Z1517,Z1517⟩,⟨(R Z2398 u102 102),(R Z6652 u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3359,(R Z7270 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7512 u88 88),(R u1 Z43 1)⟩,⟨Z999,(R (R Z5260 u32 32) u96 96),Z999,Z999⟩,⟨(R u38 Z1936 38),Z6134,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6831,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,Z7634,(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z5447,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2115,Z6306,Z2115,Z2115⟩,⟨Z2991,Z7100,Z2991,Z2991⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4660,(R Z7753 u122 122),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1375,Z5635,Z1375,Z1375⟩,⟨Z2328,(R Z6527 u118 118),Z2328,Z2328⟩,⟨(R Z3227 u118 118),(R Z7205 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4890 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5820,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,Z6735,Z2478,Z2478⟩,⟨Z3458,(R Z7311 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,(R Z7533 u88 88),(R u1 Z104 1)⟩,⟨Z1043,(R Z5313 u90 90),Z1043,Z1043⟩,⟨Z2009,Z6170,Z2009,Z2009⟩,⟨(R u38 Z2773 38),(R Z6861 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4006 u32 32) u72 72) u96 96),(R Z7659 u122 122),(R u1 Z426 1)⟩,⟨Z1235,(R Z5509 u90 90),Z1235,Z1235⟩,⟨Z2145,(R Z6370 u88 88),Z2145,Z2145⟩,⟨Z3068,Z7121,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4785 u72 72) u90 90),(R Z7786 u122 122),(R u79 Z647 79)⟩,⟨Z1429,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1429,Z1429⟩,⟨Z2351,Z6555,Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R Z7226 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5092 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1736,Z5865,Z1736,Z1736⟩,⟨(R u113 Z2526 113),Z6753,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3505,Z7379,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z164,Z3758,(R (R Z7562 u88 88) u118 118),Z164⟩,⟨Z1075,(R (R Z5365 u32 32) u96 96),Z1075,Z1075⟩,⟨(R u38 Z2034 38),Z6203,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2859,Z7042,Z2859,Z2859⟩⟩,⟨⟨(R Z482 u12 12),(R Z4420 u90 90),Z7691,(R Z482 u12 12)⟩,⟨Z1289,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1289,Z1289⟩,⟨(R u108 Z2175 108),Z6424,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3127 63),(R Z7144 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4823 u72 72) u90 90),(R Z7828 u118 118),(R u70 Z702 70)⟩,⟨Z1490,(R (R Z5739 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2367,(R Z6599 u122 122),Z2367,Z2367⟩,⟨(R u127 Z3291 127),Z7248,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z924,(R (R Z5145 u32 32) u96 96),Z924,Z924⟩,⟨(R Z1812 u100 100),Z5984,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2548 49),(R Z6779 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3557,Z7437,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7497 u88 88),(R u65 Z25 65)⟩,⟨Z971,(R Z5222 u90 90),Z971,Z971⟩,⟨(R Z1918 u102 102),Z6110,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2636 113),Z6814,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z3832,(R Z7603 u118 118),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1130,(R Z5418 u90 90),Z1130,Z1130⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6254,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2958 113),(R Z7084 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4546 u32 32) u96 96),Z7734,(R u79 Z556 79)⟩,⟨Z1311,(R Z5583 u90 90),Z1311,Z1311⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6492 u122 122),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3196,(R Z7188 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4865 u72 72) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1522 u32 32),(R Z5772 u100 100),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6667 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,(R Z7276 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7516 u88 88),(R u65 Z63 65)⟩,⟨(R u116 Z1006 116),(R (R Z5264 u32 32) u96 96),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 (R Z1947 u6 6) 38),Z6139,(R u38 (R Z1947 u6 6) 38),(R u38 (R Z1947 u6 6) 38)⟩,⟨(R u49 Z2707 49),(R Z6837 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z372,Z3875,(R Z7641 u118 118),Z372⟩,⟨Z1186,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1186,Z1186⟩,⟨Z2125,(R Z6342 u118 118),Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z7107,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4696,(R Z7764 u118 118),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1389,(R (R Z5658 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2338,Z6535,Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R Z7209 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4898 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5834,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u108 Z2493 108),Z6739,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3465,(R (R Z7318 u88 88) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R Z7539 u88 88),(R u65 Z118 65)⟩,⟨Z1051,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1051,Z1051⟩,⟨Z2016,Z6184,Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6868 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4034 u72 72),(R Z7666 u122 122),(R u65 Z441 65)⟩,⟨Z1254,(R Z5515 u90 90),Z1254,Z1254⟩,⟨Z2155,(R Z6386 u88 88),Z2155,Z2155⟩,⟨(R Z3094 u44 44),Z7128,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4795 u72 72),Z7797,(R u79 Z658 79)⟩,⟨Z1447,(R (R Z5725 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2355,(R Z6563 u118 118),Z2355,Z2355⟩,⟨(R u127 Z3258 127),Z7231,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z886,(R Z5107 u90 90),Z886,Z886⟩,⟨(R Z1762 u100 100),Z5915,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2530 113),Z6757,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3521,(R Z7399 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3762,Z7568,(R (R Z190 u72 72) u100 100)⟩,⟨Z1080,(R (R Z5369 u32 32) u96 96),Z1080,Z1080⟩,⟨Z2038,Z6210,Z2038,Z2038⟩,⟨(R Z2882 u52 52),Z7046,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4470 u32 32) u96 96),Z7698,(R u76 Z486 76)⟩,⟨Z1293,(R (R Z5543 u90 90) u100 100),Z1293,Z1293⟩,⟨Z2189,(R Z6442 u118 118),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z7151 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4836 u72 72),(R Z7839 u122 122),(R u70 Z708 70)⟩,⟨Z1494,(R (R Z5743 u32 32) u96 96),Z1494,Z1494⟩,⟨Z2377,Z6607,Z2377,Z2377⟩,⟨(R u127 Z3296 127),Z7253,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z935,(R Z5153 u100 100),Z935,Z935⟩,⟨Z1817,Z5992,Z1817,Z1817⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6789,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3566,Z7446,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,Z7457,(R u1 Z5 1)⟩,⟨Z949,Z5189,Z949,Z949⟩,⟨(R (R Z1839 u44 44) u52 52),Z6014,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u49 Z2608 49),(R Z6797 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3773,Z7581,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1089,(R Z5375 u100 100),Z1089,Z1089⟩,⟨(R u38 Z2043 38),(R Z6227 u118 118),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u116 Z2902 116),(R Z7054 u88 88),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4524 u32 32) u96 96),Z7708,(R u76 Z500 76)⟩,⟨Z1298,(R Z5559 u90 90),Z1298,Z1298⟩,⟨(R u108 Z2217 108),Z6454,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3163 127),Z7159,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z716,(R (R (R Z4851 u32 32) u72 72) u96 96),Z716,Z716⟩,⟨Z1500,(R (R Z5749 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2386,(R Z6626 u122 122),Z2386,Z2386⟩,⟨Z3320,Z7259,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R Z7503 u88 88),(R u65 Z30 65)⟩,⟨Z978,(R Z5228 u90 90),Z978,Z978⟩,⟨(R u38 Z1925 38),Z6122,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z2686 116),Z6821,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R Z7617 u122 122),(R u15 Z308 15)⟩,⟨Z1167,(R Z5427 u90 90),Z1167,Z1167⟩,⟨Z2084,(R Z6286 u118 118),Z2084,Z2084⟩,⟨Z2981,(R Z7091 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u76 Z599 76),(R Z4560 u100 100),Z7741,(R u76 Z599 76)⟩,⟨Z1357,(R (R Z5601 u32 32) u96 96),Z1357,Z1357⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6502,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3202,Z7195,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z748 79),(R Z4880 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1546,(R Z5778 u100 100),Z1546,Z1546⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6696 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R Z7288 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3684,(R Z7523 u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1017 u88 88),(R Z5273 u100 100),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1989,Z6148,Z1989,Z1989⟩,⟨(R u113 Z2744 113),Z6844,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z378,Z3880,Z7646,Z378⟩,⟨Z1195,(R (R Z5460 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2134,(R Z6354 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3050 127),Z7112,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4757 u32 32) u72 72) u96 96),Z7772,(R u15 Z621 15)⟩,⟨Z1396,Z5702,Z1396,Z1396⟩,⟨Z2343,Z6541,Z2343,Z2343⟩,⟨(R u63 Z3247 63),Z7216,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5062 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5849,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2504,(R Z6746 u118 118),Z2504,Z2504⟩,⟨Z3493,(R Z7351 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7546 u88 88),(R u65 Z130 65)⟩,⟨Z1059,(R Z5337 u90 90),Z1059,Z1059⟩,⟨Z2027,Z6194,Z2027,Z2027⟩,⟨(R u127 Z2841 127),(R Z6880 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4270 u32 32) u96 96),(R Z7677 u122 122),(R u65 Z452 65)⟩,⟨Z1277,(R Z5528 u90 90),Z1277,Z1277⟩,⟨(R Z2162 u44 44),Z6402,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u116 Z3106 116),(R Z7135 u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z690,(R Z4811 u72 72),(R Z7807 u122 122),Z690⟩,⟨Z1470,(R (R Z5731 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2360,Z6571,Z2360,Z2360⟩,⟨Z3264,Z7238,Z3264,Z3264⟩⟩,⟨⟨Z903,(R (R Z5116 u32 32) u96 96),Z903,Z903⟩,⟨Z1787,Z5962,Z1787,Z1787⟩,⟨(R u113 Z2536 113),(R Z6765 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R Z7407 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7472 u118 118),(R u1 Z18 1)⟩,⟨Z960,Z5200,Z960,Z960⟩,⟨(R u38 Z1873 38),(R Z6026 u122 122),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6802 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,Z7590,(R u65 Z237 65)⟩,⟨(R Z1102 u6 6),Z5394,(R Z1102 u6 6),(R Z1102 u6 6)⟩,⟨Z2047,(R Z6232 u122 122),Z2047,Z2047⟩,⟨(R u49 Z2920 49),(R Z7067 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4532 u32 32) u96 96),(R Z7716 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1302,(R Z5568 u90 90),Z1302,Z1302⟩,⟨(R u108 Z2224 108),Z6468,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3175,(R (R Z7172 u118 118) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4855 u32 32) u72 72) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1508,(R Z5761 u100 100),Z1508,Z1508⟩,⟨(R Z2395 u102 102),Z6639,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3351,Z7265,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R Z7508 u88 88),(R u1 Z37 1)⟩,⟨Z987,(R (R Z5236 u32 32) u96 96),Z987,Z987⟩,⟨(R u38 Z1930 38),Z6130,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u116 Z2695 116),(R Z6828 u122 122),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,(R Z7629 u122 122),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),Z5436,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2108,(R Z6294 u88 88),Z2108,Z2108⟩,⟨Z2988,Z7096,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z603 76),Z4628,Z7748,(R u76 Z603 76)⟩,⟨Z1367,(R (R Z5605 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2319,Z6518,Z2319,Z2319⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7202 u88 88),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4886 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1550 u96 96),(R Z5788 u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2475 u44 44),(R (R Z6711 u118 118) u122 122),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3454,(R Z7307 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3699,(R (R Z7529 u88 88) u118 118),Z88⟩,⟨Z1032,Z5297,Z1032,Z1032⟩,⟨Z2004,(R Z6163 u118 118),Z2004,Z2004⟩,⟨(R u38 Z2767 38),(R Z6855 u122 122),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3885,Z7653,(R u1 Z411 1)⟩,⟨(R Z1204 u32 32),Z5486,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2142,(R Z6364 u88 88),Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z7118,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4776 u72 72),(R Z7781 u122 122),(R u15 Z634 15)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R (R Z5710 u32 32) u96 96) u100 100),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2348,Z6547,Z2348,Z2348⟩,⟨(R u127 Z3251 127),Z7220,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5072,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5857,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6750 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,(R Z7361 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z154,Z3747,(R Z7553 u88 88),Z154⟩,⟨Z1071,(R (R Z5352 u32 32) u96 96),Z1071,Z1071⟩,⟨(R u38 Z2031 38),Z6199,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2850 127),(R Z7039 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z478,(R (R (R Z4378 u32 32) u90 90) u96 96),Z7688,Z478⟩,⟨(R Z1285 u90 90),(R (R (R Z5535 u32 32) u90 90) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2167,Z6410,Z2167,Z2167⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7139,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4818 u72 72) u90 90),Z7819,(R Z695 u6 6)⟩,⟨Z1480,(R (R Z5735 u32 32) u96 96),Z1480,Z1480⟩,⟨Z2364,Z6587,Z2364,Z2364⟩,⟨(R u63 Z3269 63),Z7244,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5141 u32 32) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1808,Z5967,Z1808,Z1808⟩,⟨Z2541,Z6770,Z2541,Z2541⟩,⟨Z3546,Z7424,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7490 u88 88),(R u65 Z22 65)⟩,⟨Z967,Z5209,Z967,Z967⟩,⟨Z1897,Z6104,Z1897,Z1897⟩,⟨(R u113 Z2633 113),Z6808,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u70 Z290 70),Z3829,(R Z7596 u122 122),(R u70 Z290 70)⟩,⟨(R u70 Z1119 70),Z5412,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2064,Z6246,Z2064,Z2064⟩,⟨(R u113 Z2953 113),(R Z7081 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4540 u32 32) u96 96),(R Z7729 u122 122),(R u79 Z550 79)⟩,⟨Z1306,(R Z5577 u90 90),Z1306,Z1306⟩,⟨(R u108 Z2271 108),(R Z6486 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3188,Z7181,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4860 u72 72) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1518,(R Z5768 u100 100),Z1518,Z1518⟩,⟨(R Z2399 u102 102),Z6658,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3392,(R Z7271 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R Z7513 u88 88),(R u1 Z44 1)⟩,⟨(R u116 Z1000 116),(R (R Z5261 u32 32) u96 96),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1938 38),Z6135,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6832,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R Z349 u72 72),Z3868,Z7635,(R Z349 u72 72)⟩,⟨Z1181,Z5450,Z1181,Z1181⟩,⟨Z2116,Z6310,Z2116,Z2116⟩,⟨Z3018,Z7101,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z608 76),Z4668,Z7755,(R u76 Z608 76)⟩,⟨Z1376,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1376,Z1376⟩,⟨Z2329,(R Z6530 u122 122),Z2329,Z2329⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z7206 u88 88),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4892 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5823,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2479 u44 44),Z6736,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3460,(R Z7313 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,(R Z7535 u88 88),(R u65 Z115 65)⟩,⟨Z1045,(R (R Z5316 u32 32) u96 96),Z1045,Z1045⟩,⟨Z2010,Z6174,Z2010,Z2010⟩,⟨Z2775,(R Z6862 u122 122),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4008 u32 32) u72 72) u96 96),Z7660,(R u65 Z434 65)⟩,⟨Z1236,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1236,Z1236⟩,⟨Z2146,(R Z6374 u88 88),Z2146,Z2146⟩,⟨Z3071,Z7124,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4788 u32 32) u72 72) u96 96),(R Z7792 u118 118),(R u79 Z648 79)⟩,⟨(R u76 Z1430 76),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2352,Z6556,Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z7227,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z864,Z5099,Z864,Z864⟩,⟨(R (R Z1759 u100 100) u102 102),Z5870,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2527 113),Z6754,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3514,(R Z7381 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3759,(R (R Z7563 u88 88) u122 122),(R Z165 u12 12)⟩,⟨Z1076,(R (R Z5366 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2035,Z6206,Z2035,Z2035⟩,⟨Z2863,Z7043,Z2863,Z2863⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4426 u32 32) u96 96),Z7693,(R Z483 u12 12)⟩,⟨Z1290,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1290,Z1290⟩,⟨(R u108 Z2177 108),Z6426,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3128 63),Z7145,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,(R (R Z4825 u72 72) u90 90),(R Z7829 u122 122),Z703⟩,⟨Z1491,(R (R Z5740 u32 32) u96 96),Z1491,Z1491⟩,⟨(R u38 Z2368 38),(R Z6600 u122 122),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3292 127),Z7249,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z925,(R (R Z5146 u32 32) u96 96),Z925,Z925⟩,⟨(R Z1813 u100 100),Z5988,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2549 49),Z6781,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,(R Z7442 u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R (R Z7499 u88 88) u118 118),(R u65 Z26 65)⟩,⟨Z972,(R Z5223 u90 90),Z972,Z972⟩,⟨(R Z1919 u102 102),(R Z6114 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2678 116),(R Z6816 u118 118),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),Z3842,(R Z7604 u122 122),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨Z1133,(R Z5419 u90 90),Z1133,Z1133⟩,⟨(R (R Z2080 u72 72) u102 102),Z6255,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R Z2961 u122 122),(R Z7085 u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4548 u32 32) u96 96),Z7735,(R u79 Z557 79)⟩,⟨Z1314,(R Z5585 u90 90),Z1314,Z1314⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6494,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3197,Z7189,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4866 u72 72) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1526 u32 32),(R Z5773 u100 100),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6670 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,(R Z7277 u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R Z7518 u88 88),(R u65 Z64 65)⟩,⟨Z1010,(R (R Z5265 u32 32) u96 96),Z1010,Z1010⟩,⟨(R u38 (R Z1948 u6 6) 38),Z6143,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u49 Z2719 49),(R Z6838 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z373,Z3876,(R Z7642 u122 122),Z373⟩,⟨Z1188,(R (R Z5456 u32 32) u96 96),Z1188,Z1188⟩,⟨Z2128,(R Z6343 u118 118),Z2128,Z2128⟩,⟨(R u63 Z3025 63),Z7108,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4710,(R Z7765 u122 122),(R u76 Z612 76)⟩,⟨Z1390,(R (R Z5659 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2339,Z6536,Z2339,Z2339⟩,⟨(R u63 Z3234 63),(R Z7211 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4900 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5839,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2495,Z6740,Z2495,Z2495⟩,⟨Z3467,(R (R Z7319 u88 88) u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7540 u88 88),(R u65 Z126 65)⟩,⟨Z1052,(R Z5332 u90 90),Z1052,Z1052⟩,⟨Z2019,Z6186,Z2019,Z2019⟩,⟨(R u63 Z2826 63),Z6870,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4146 u32 32) u96 96),Z7667,(R u65 Z446 65)⟩,⟨Z1259,(R Z5517 u90 90),Z1259,Z1259⟩,⟨Z2156,(R (R Z6394 u88 88) u118 118),Z2156,Z2156⟩,⟨(R (R Z3095 u44 44) u52 52),Z7129,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4796 u72 72),Z7799,(R u79 Z659 79)⟩,⟨Z1452,(R (R Z5726 u32 32) u96 96),Z1452,Z1452⟩,⟨(R u38 Z2356 38),(R Z6564 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3259 127),Z7232,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z887,(R Z5108 u90 90),Z887,Z887⟩,⟨Z1765,Z5931,Z1765,Z1765⟩,⟨(R u113 Z2531 113),Z6758,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R Z7400 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z194,Z3763,Z7569,Z194⟩,⟨Z1081,(R (R Z5370 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2039,Z6212,Z2039,Z2039⟩,⟨Z2883,Z7047,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4472 u32 32) u96 96),Z7699,(R u76 Z489 76)⟩,⟨Z1294,(R (R Z5544 u90 90) u100 100),Z1294,Z1294⟩,⟨(R Z2210 u44 44),(R Z6446 u122 122),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3152 127),Z7152,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z711 70),(R (R (R Z4838 u32 32) u72 72) u96 96),(R (R Z7842 u118 118) u122 122),(R u70 Z711 70)⟩,⟨Z1495,(R (R Z5745 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2378,Z6615,Z2378,Z2378⟩,⟨(R u127 Z3298 127),(R Z7255 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z938,(R Z5156 u100 100),Z938,Z938⟩,⟨Z1819,Z5999,Z1819,Z1819⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6793 u88 88),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3572,Z7449,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R Z7466 u118 118),(R u1 Z8 1)⟩,⟨Z950,Z5195,Z950,Z950⟩,⟨(R (R Z1843 u44 44) u52 52),Z6015,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u49 Z2609 49),(R Z6798 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3774,Z7584,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1091,(R Z5378 u100 100),Z1091,Z1091⟩,⟨(R u38 Z2044 38),(R Z6228 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7057,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4526 u32 32) u96 96),(R Z7710 u118 118),(R Z510 u90 90)⟩,⟨Z1299,(R Z5562 u90 90),Z1299,Z1299⟩,⟨(R u108 Z2218 108),Z6455,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3164 127),(R Z7162 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z717 70),(R (R (R Z4852 u32 32) u72 72) u96 96),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1505,(R (R Z5750 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2387,(R Z6627 u122 122),Z2387,Z2387⟩,⟨Z3324,Z7261,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R Z7504 u88 88),(R u65 Z32 65)⟩,⟨Z981,(R Z5229 u90 90),Z981,Z981⟩,⟨(R u38 Z1926 38),Z6124,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u116 Z2688 116),Z6822,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R Z7621 u118 118),(R u15 Z309 15)⟩,⟨Z1168,(R Z5430 u90 90),Z1168,Z1168⟩,⟨Z2104,(R Z6287 u118 118),Z2104,Z2104⟩,⟨Z2984,(R (R Z7093 u88 88) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4568 u100 100),Z7742,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1363,(R (R Z5602 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6503,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3203,Z7198,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z749 79),(R Z4881 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5779 u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6698 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R Z7289 u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,(R Z7524 u88 88),(R u65 Z69 65)⟩,⟨Z1023,Z5288,Z1023,Z1023⟩,⟨Z1999,Z6154,Z1999,Z1999⟩,⟨(R u113 Z2745 113),(R Z6846 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z379 u6 6),Z3881,Z7648,(R Z379 u6 6)⟩,⟨Z1198,(R (R Z5461 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2135,(R Z6358 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z7114,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4768 u72 72),(R Z7775 u122 122),(R u15 Z622 15)⟩,⟨Z1398,Z5704,Z1398,Z1398⟩,⟨Z2344,Z6543,Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z7217,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5066,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5851,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6747 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3495,Z7355,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3738,(R Z7548 u88 88),Z139⟩,⟨Z1063,(R Z5339 u90 90),Z1063,Z1063⟩,⟨Z2028,Z6195,Z2028,Z2028⟩,⟨(R u127 Z2846 127),(R (R Z6883 u118 118) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z455,(R (R Z4272 u32 32) u96 96),(R Z7683 u118 118),Z455⟩,⟨Z1280,(R Z5531 u90 90),Z1280,Z1280⟩,⟨(R u108 Z2163 108),Z6404,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7136 u122 122),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4813 u72 72) u90 90),(R Z7813 u118 118),(R Z692 u6 6)⟩,⟨Z1471,(R (R Z5732 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2361,Z6579,Z2361,Z2361⟩,⟨(R u63 Z3265 63),Z7239,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z5127 u32 32) u96 96),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1788,Z5963,Z1788,Z1788⟩,⟨(R u113 Z2537 113),Z6767,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3538,(R (R Z7409 u88 88) u118 118),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7473 u122 122),(R u65 Z19 65)⟩,⟨Z964,Z5202,Z964,Z964⟩,⟨(R u38 Z1875 38),(R Z6027 u122 122),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6804 u88 88) u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,Z7591,(R u65 Z238 65)⟩,⟨Z1107,Z5401,Z1107,Z1107⟩,⟨Z2048,Z6234,Z2048,Z2048⟩,⟨(R u49 Z2921 49),Z7069,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4534 u32 32) u96 96),(R Z7717 u122 122),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1303,(R Z5569 u90 90),Z1303,Z1303⟩,⟨(R u108 Z2225 108),Z6472,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3177,(R Z7174 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4856 u32 32) u72 72) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1509,(R Z5762 u100 100),Z1509,Z1509⟩,⟨(R Z2396 u102 102),(R Z6647 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3352,Z7266,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R (R Z7510 u88 88) u118 118),(R u1 Z38 1)⟩,⟨(R Z992 u52 52),(R (R Z5247 u32 32) u96 96),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u38 Z1932 38),Z6131,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6829,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3862,(R (R Z7632 u118 118) u122 122),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z5439,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2109,Z6298,Z2109,Z2109⟩,⟨Z2989,Z7097,Z2989,Z2989⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4632,Z7750,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1369,(R (R Z5606 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2326,Z6519,Z2326,Z2326⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7203 u88 88),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4888 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5817,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2476 u44 44),Z6731,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3455,(R Z7308 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R (R Z7530 u88 88) u122 122),(R u1 Z91 1)⟩,⟨Z1037,Z5309,Z1037,Z1037⟩,⟨Z2006,(R Z6166 u122 122),Z2006,Z2006⟩,⟨Z2768,Z6856,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z414 1),(R Z3982 u72 72),Z7656,(R u1 Z414 1)⟩,⟨Z1205,Z5504,Z1205,Z1205⟩,⟨Z2143,(R Z6366 u88 88),Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z7119,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4780 u72 72),Z7783,(R u79 Z645 79)⟩,⟨(R Z1418 u12 12),(R (R (R Z5711 u32 32) u96 96) u100 100),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2349,Z6548,Z2349,Z2349⟩,⟨(R u127 Z3252 127),Z7223,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5077 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6751,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,Z7363,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z160,Z3749,(R (R Z7555 u88 88) u118 118),Z160⟩,⟨Z1072,Z5356,Z1072,Z1072⟩,⟨(R u38 Z2032 38),Z6200,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2852 127),Z7040,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4380 u32 32) u90 90) u96 96),Z7689,(R Z480 u12 12)⟩,⟨(R Z1286 u90 90),(R (R (R Z5536 u32 32) u90 90) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2169,Z6422,Z2169,Z2169⟩,⟨Z3124,Z7141,Z3124,Z3124⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4819 u72 72) u90 90),(R Z7821 u118 118),(R Z696 u6 6)⟩,⟨Z1481,(R (R Z5736 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u38 Z2365 38),(R Z6594 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3270 63),(R Z7246 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z917,(R (R Z5142 u32 32) u96 96),Z917,Z917⟩,⟨Z1809,(R Z5974 u88 88),Z1809,Z1809⟩,⟨(R u49 Z2546 49),Z6772,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3547,Z7427,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7491 u88 88),(R u65 Z23 65)⟩,⟨Z969,Z5210,Z969,Z969⟩,⟨Z1911,Z6106,Z1911,Z1911⟩,⟨(R u113 Z2634 113),Z6811,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z3830,Z7599,(R (R u70 Z294 70) u72 72)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5414,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6250,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R Z7082 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4542 u32 32) u96 96),(R (R Z7732 u118 118) u122 122),(R u79 Z551 79)⟩,⟨Z1307,(R Z5580 u90 90),Z1307,Z1307⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6487 u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3194,Z7184,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4861 u72 72) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1519,(R Z5770 u100 100),Z1519,Z1519⟩,⟨(R Z2400 u102 102),Z6659,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3393,Z7272,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R Z7514 u88 88),(R u1 Z45 1)⟩,⟨Z1004,(R (R Z5262 u32 32) u96 96),Z1004,Z1004⟩,⟨(R u38 Z1941 38),Z6136,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2700,Z6833,Z2700,Z2700⟩⟩,⟨⟨Z359,Z3873,Z7636,Z359⟩,⟨Z1183,Z5451,Z1183,Z1183⟩,⟨Z2121,Z6311,Z2121,Z2121⟩,⟨(R u63 Z3019 63),(R Z7105 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4672,(R Z7757 u118 118),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1382,(R (R Z5655 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2330,(R Z6531 u122 122),Z2330,Z2330⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7207 u88 88),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z758,(R Z4893 u72 72),Z758,Z758⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5824,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u108 Z2491 108),Z6737,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3462,(R Z7314 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R (R Z7537 u88 88) u118 118),(R u65 Z116 65)⟩,⟨Z1046,Z5320,Z1046,Z1046⟩,⟨Z2013,(R Z6178 u88 88),Z2013,Z2013⟩,⟨Z2806,Z6865,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4010 u72 72) u100 100),Z7663,(R u65 Z437 65)⟩,⟨Z1247,(R (R Z5511 u90 90) u100 100),Z1247,Z1247⟩,⟨Z2153,(R Z6376 u88 88),Z2153,Z2153⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7126 u118 118),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4789 u72 72) u100 100),(R Z7793 u122 122),(R u79 Z656 79)⟩,⟨(R u76 Z1440 76),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u38 Z2353 38),(R Z6561 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3256 127),Z7228,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z875,Z5100,Z875,Z875⟩,⟨(R (R Z1760 u100 100) u102 102),Z5875,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2528 113),Z6755,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,(R Z7382 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3760,(R (R (R Z7566 u88 88) u118 118) u122 122),(R u76 Z175 76)⟩,⟨Z1077,(R (R Z5367 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2036,Z6207,Z2036,Z2036⟩,⟨Z2875,Z7044,Z2875,Z2875⟩⟩,⟨⟨Z484,(R (R Z4428 u32 32) u96 96),(R Z7695 u118 118),Z484⟩,⟨Z1291,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1291,Z1291⟩,⟨Z2180,Z6428,Z2180,Z2180⟩,⟨(R u63 Z3137 63),Z7148,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4827 u32 32) u72 72) u96 96),(R (R Z7832 u118 118) u122 122),(R u70 Z705 70)⟩,⟨Z1492,(R (R Z5741 u32 32) u96 96),Z1492,Z1492⟩,⟨Z2371,Z6603,Z2371,Z2371⟩,⟨(R u127 Z3293 127),Z7250,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z926,(R (R Z5147 u32 32) u96 96),Z926,Z926⟩,⟨(R Z1814 u100 100),Z5990,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2550 49),Z6782,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3560,(R Z7443 u122 122),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R (R Z7500 u88 88) u122 122),(R u65 Z27 65)⟩,⟨Z973,(R (R (R Z5224 u32 32) u90 90) u96 96),Z973,Z973⟩,⟨(R Z1920 u102 102),(R Z6116 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2680 116),(R Z6817 u122 122),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3847,(R Z7610 u118 118),(R (R u70 Z298 70) u102 102)⟩,⟨Z1153,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1153,Z1153⟩,⟨(R (R Z2081 u72 72) u100 100),Z6268,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2971,(R Z7087 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4550 u32 32) u96 96),Z7737,(R u76 Z593 76)⟩,⟨Z1341,Z5591,Z1341,Z1341⟩,⟨(R u108 Z2280 108),Z6495,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3198,Z7191,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z745 79),(R Z4876 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1534,(R Z5774 u100 100),Z1534,Z1534⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6671 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,Z7279,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R (R Z7520 u88 88) u118 118),(R u65 Z65 65)⟩,⟨(R u116 Z1011 116),(R (R Z5266 u32 32) u96 96),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 (R Z1950 u6 6) 38),Z6144,(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨(R u113 Z2738 113),Z6840,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z375 u6 6),Z3877,Z7643,(R Z375 u6 6)⟩,⟨Z1189,(R (R Z5457 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2130,(R Z6346 u122 122),Z2130,Z2130⟩,⟨(R u63 Z3037 63),Z7109,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,Z4718,(R (R Z7768 u118 118) u122 122),Z618⟩,⟨Z1392,(R (R Z5660 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2340,Z6538,Z2340,Z2340⟩,⟨(R u63 Z3237 63),(R (R Z7213 u88 88) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4901 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5843,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2497 108),Z6741,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3488,(R Z7331 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R Z7542 u88 88),(R u65 Z127 65)⟩,⟨Z1053,(R Z5333 u90 90),Z1053,Z1053⟩,⟨Z2022,Z6188,Z2022,Z2022⟩,⟨(R u127 Z2834 127),(R Z6872 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4148 u32 32) u96 96),Z7669,(R u65 Z447 65)⟩,⟨Z1260,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1260,Z1260⟩,⟨(R Z2157 u44 44),(R (R Z6398 u88 88) u122 122),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3096 u44 44) u52 52),Z7130,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4802 u32 32) u72 72) u96 96),(R Z7801 u118 118),(R u79 Z660 79)⟩,⟨Z1464,(R (R Z5728 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u38 Z2357 38),(R Z6566 u122 122),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3260 127),Z7234,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z888,(R Z5110 u90 90),Z888,Z888⟩,⟨Z1770,(R Z5947 u118 118),Z1770,Z1770⟩,⟨(R u113 Z2532 113),Z6760,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3528,(R Z7401 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3764,Z7571,(R u1 Z213 1)⟩,⟨Z1083,(R (R Z5371 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2040,Z6218,Z2040,Z2040⟩,⟨(R Z2884 u52 52),Z7049,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z492,(R (R (R Z4514 u32 32) u96 96) u100 100),Z7701,Z492⟩,⟨Z1295,(R (R Z5547 u90 90) u100 100),Z1295,Z1295⟩,⟨(R Z2211 u44 44),(R Z6448 u122 122),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3153 127),Z7154,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4846 u72 72),(R (R Z7851 u118 118) u122 122),(R u70 Z712 70)⟩,⟨Z1496,(R (R Z5746 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2380,Z6616,Z2380,Z2380⟩,⟨(R Z3316 u96 96),(R Z7256 u122 122),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z940,Z5174,Z940,Z940⟩,⟨Z1822,Z6004,Z1822,Z1822⟩,⟨(R u113 Z2577 113),(R Z6794 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3575,(R Z7451 u118 118),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,Z7468,(R u1 Z9 1)⟩,⟨Z951,(R (R Z5197 u32 32) u96 96),Z951,Z951⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6022 u118 118),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u49 Z2610 49),(R Z6799 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R Z7586 u118 118),(R u65 Z232 65)⟩,⟨Z1094,(R Z5379 u100 100),Z1094,Z1094⟩,⟨(R u38 Z2045 38),(R Z6230 u122 122),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2912,Z7058,Z2912,Z2912⟩⟩,⟨⟨Z512,(R (R Z4528 u32 32) u96 96),Z7712,Z512⟩,⟨Z1300,(R Z5563 u90 90),Z1300,Z1300⟩,⟨(R u108 Z2219 108),Z6456,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),(R Z7168 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z720,(R (R (R Z4853 u32 32) u72 72) u96 96),Z720,Z720⟩,⟨Z1506,(R (R Z5751 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2390,Z6631,Z2390,Z2390⟩,⟨Z3325,(R Z7263 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7505 u88 88),(R u65 Z34 65)⟩,⟨Z982,(R Z5231 u90 90),Z982,Z982⟩,⟨(R u38 Z1927 38),Z6126,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z2691 116),Z6825,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3859,(R Z7622 u122 122),(R u15 Z320 15)⟩,⟨Z1171,Z5431,Z1171,Z1171⟩,⟨Z2105,(R Z6290 u122 122),Z2105,Z2105⟩,⟨Z2986,(R (R Z7094 u88 88) u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4572 u100 100),Z7744,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1364,(R (R Z5603 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2295,Z6507,Z2295,Z2295⟩,⟨Z3213,(R Z7200 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z750 79),(R Z4883 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5783 u100 100),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6699 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,(R (R Z7292 u118 118) u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R Z7525 u88 88),(R u65 Z70 65)⟩,⟨Z1025,Z5295,Z1025,Z1025⟩,⟨Z2001,Z6155,Z2001,Z2001⟩,⟨(R Z2750 u118 118),(R Z6847 u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z406,Z3883,(R Z7650 u118 118),Z406⟩,⟨Z1201,(R (R Z5462 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2136,(R Z6362 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R Z7116 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4773 u32 32) u72 72) u96 96),Z7778,(R u15 Z630 15)⟩,⟨Z1403,Z5706,Z1403,Z1403⟩,⟨Z2345,Z6544,Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z7218,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5068,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5853,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z6748,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3496,Z7356,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R (R Z7550 u88 88) u118 118),Z141⟩,⟨Z1064,(R (R Z5341 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2029,Z6196,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z7037,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z459,(R (R Z4326 u32 32) u96 96),(R Z7684 u122 122),Z459⟩,⟨(R Z1282 u90 90),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2164 108),Z6406,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u116 Z3115 116),Z7137,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R (R Z4815 u32 32) u72 72) u90 90) u96 96),(R Z7814 u122 122),(R Z693 u6 6)⟩,⟨Z1478,(R (R Z5733 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u38 Z2362 38),Z6580,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3266 63),Z7240,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z913,(R (R (R Z5138 u32 32) u96 96) u100 100),Z913,Z913⟩,⟨Z1789,Z5964,Z1789,Z1789⟩,⟨(R u113 Z2538 113),Z6768,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3540,(R (R Z7410 u88 88) u122 122),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,(R Z7484 u118 118),(R u65 Z20 65)⟩,⟨Z965,Z5204,Z965,Z965⟩,⟨(R u38 Z1879 38),(R Z6028 u122 122),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6805 u88 88) u122 122),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,Z7593,(R u65 Z239 65)⟩,⟨(R u70 Z1108 70),Z5402,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2049,Z6242,Z2049,Z2049⟩,⟨(R u49 Z2932 49),Z7071,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4536 u32 32) u96 96),(R Z7721 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1304,(R Z5571 u90 90),Z1304,Z1304⟩,⟨Z2241,Z6478,Z2241,Z2241⟩,⟨Z3182,Z7176,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1510,(R Z5764 u100 100),Z1510,Z1510⟩,⟨Z2397,(R Z6651 u122 122),Z2397,Z2397⟩,⟨Z3357,Z7268,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,(R (R Z7511 u88 88) u122 122),(R u1 Z39 1)⟩,⟨Z998,(R (R (R Z5258 u32 32) u96 96) u100 100),Z998,Z998⟩,⟨(R u38 Z1935 38),Z6132,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6830,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3863,Z7633,(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R (R Z5443 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2110,Z6302,Z2110,Z2110⟩,⟨Z2990,Z7098,Z2990,Z2990⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4658,(R Z7752 u118 118),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1371,(R (R Z5607 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2327,(R Z6526 u118 118),Z2327,Z2327⟩,⟨(R Z3226 u122 122),(R Z7204 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4889 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1553,Z5819,Z1553,Z1553⟩,⟨(R Z2477 u44 44),(R Z6734 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3456,(R Z7310 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R Z7532 u88 88),(R u1 Z92 1)⟩,⟨Z1038,Z5312,Z1038,Z1038⟩,⟨Z2007,(R Z6168 u122 122),Z2007,Z2007⟩,⟨(R u38 Z2769 38),Z6857,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3998 u72 72),(R Z7658 u118 118),(R u1 Z415 1)⟩,⟨(R Z1208 u32 32),Z5505,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2144,(R Z6368 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z7120,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4781 u72 72),(R Z7785 u118 118),(R u79 Z646 79)⟩,⟨(R u76 Z1428 76),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u38 Z2350 38),Z6554,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3253 127),(R Z7225 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5091 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1723 38),Z5864,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2525 113),Z6752,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3503,Z7377,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3756,(R (R Z7556 u88 88) u122 122),(R Z162 u12 12)⟩,⟨Z1074,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1074,Z1074⟩,⟨(R u38 Z2033 38),Z6202,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2855,Z7041,Z2855,Z2855⟩⟩,⟨⟨(R Z481 u12 12),(R Z4396 u90 90),Z7690,(R Z481 u12 12)⟩,⟨Z1287,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1287,Z1287⟩,⟨(R u108 Z2173 108),Z6423,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3125 63),(R Z7143 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4822 u72 72) u90 90),(R Z7822 u122 122),(R Z697 u6 6)⟩,⟨Z1482,(R (R Z5737 u32 32) u96 96),Z1482,Z1482⟩,⟨(R u38 Z2366 38),(R Z6595 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3272 63),(R Z7247 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z922,(R (R Z5144 u32 32) u96 96),Z922,Z922⟩,⟨Z1810,(R Z5976 u88 88),Z1810,Z1810⟩,⟨(R u49 Z2547 49),Z6775,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,Z7434,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7494 u88 88),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5211 u32 32) u96 96),Z970,Z970⟩,⟨Z1912,Z6108,Z1912,Z1912⟩,⟨(R u113 Z2635 113),Z6812,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z3831,Z7601,(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1129,Z5417,Z1129,Z1129⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6252,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2956 113),(R Z7083 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4544 u32 32) u96 96),Z7733,(R u79 Z555 79)⟩,⟨Z1308,(R Z5581 u90 90),Z1308,Z1308⟩,⟨(R u108 Z2274 108),(R Z6490 u122 122),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3195,(R Z7186 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4864 u72 72) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1520,(R Z5771 u100 100),Z1520,Z1520⟩,⟨Z2401,(R Z6666 u118 118),Z2401,Z2401⟩,⟨Z3395,Z7274,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3672,(R Z7515 u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u116 Z1005 116),(R (R Z5263 u32 32) u96 96),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 (R Z1946 u6 6) 38),Z6138,(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨(R u49 Z2706 49),Z6835,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z370,Z3874,Z7639,Z370⟩,⟨Z1185,Z5453,Z1185,Z1185⟩,⟨Z2122,Z6323,Z2122,Z2122⟩,⟨(R u63 Z3023 63),(R Z7106 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4676,(R Z7758 u122 122),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1388,(R (R Z5656 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2331,(R Z6532 u122 122),Z2331,Z2331⟩,⟨(R u63 Z3232 63),(R Z7208 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4894 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5833,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u108 Z2492 108),Z6738,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3463,(R Z7316 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R (R Z7538 u88 88) u122 122),(R u65 Z117 65)⟩,⟨Z1048,(R Z5327 u90 90),Z1048,Z1048⟩,⟨Z2015,Z6182,Z2015,Z2015⟩,⟨(R u63 Z2814 63),(R Z6867 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4018 u72 72),(R Z7665 u118 118),(R u65 Z440 65)⟩,⟨Z1248,(R Z5514 u90 90),Z1248,Z1248⟩,⟨Z2154,(R Z6378 u88 88),Z2154,Z2154⟩,⟨(R Z3093 u52 52),(R Z7127 u122 122),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4791 u72 72),(R (R Z7796 u118 118) u122 122),(R u79 Z657 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5716 u32 32) u96 96) u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2354,(R Z6562 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3257 127),Z7229,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z885,(R (R (R Z5104 u32 32) u90 90) u96 96),Z885,Z885⟩,⟨(R (R Z1761 u100 100) u102 102),Z5883,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),Z6756,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3519,(R Z7387 u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3761,Z7567,(R u76 Z181 76)⟩,⟨Z1078,(R (R Z5368 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2037,Z6208,Z2037,Z2037⟩,⟨(R Z2880 u52 52),Z7045,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4430 u100 100),(R Z7696 u122 122),(R Z485 u12 12)⟩,⟨Z1292,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1292,Z1292⟩,⟨(R Z2187 u122 122),Z6434,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3140 63),(R Z7150 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4832 u72 72),(R Z7838 u118 118),(R u70 Z706 70)⟩,⟨Z1493,(R (R Z5742 u32 32) u96 96),Z1493,Z1493⟩,⟨Z2375,Z6604,Z2375,Z2375⟩,⟨(R u127 Z3295 127),Z7251,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z934,(R Z5150 u100 100),Z934,Z934⟩,⟨(R Z1815 u100 100),Z5991,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2551 49),Z6786,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3564,Z7445,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7501 u88 88),(R u65 Z28 65)⟩,⟨Z975,(R (R Z5225 u90 90) u100 100),Z975,Z975⟩,⟨(R Z1922 u102 102),Z6118,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2682 116),Z6818,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),Z3848,(R Z7611 u122 122),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨Z1154,(R (R Z5421 u90 90) u100 100),Z1154,Z1154⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z6270,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2977,(R Z7088 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4552 u32 32) u96 96),(R Z7739 u118 118),(R u76 Z594 76)⟩,⟨Z1343,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1343,Z1343⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6498,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3200,Z7192,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z746 79),(R Z4877 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1535,(R Z5775 u100 100),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6672 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3413,(R Z7281 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3682,(R (R Z7521 u88 88) u122 122),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u116 Z1012 116),(R (R Z5267 u32 32) u96 96),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1977,Z6146,Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z6841,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z376 u6 6),Z3878,Z7644,(R Z376 u6 6)⟩,⟨Z1192,(R (R Z5458 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2131,(R Z6347 u122 122),Z2131,Z2131⟩,⟨(R u127 Z3045 127),Z7110,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4732,Z7769,(R u15 Z619 15)⟩,⟨Z1393,(R (R Z5661 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2341,Z6539,Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R (R Z7214 u88 88) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4902 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5846,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2498 108),Z6742,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3489,Z7336,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7544 u88 88) u118 118),(R u65 Z128 65)⟩,⟨Z1057,(R Z5335 u90 90),Z1057,Z1057⟩,⟨Z2024,Z6190,Z2024,Z2024⟩,⟨(R u127 Z2837 127),(R Z6873 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4210 u32 32) u96 96),(R Z7671 u118 118),(R u65 Z449 65)⟩,⟨Z1273,(R (R Z5522 u90 90) u100 100),Z1273,Z1273⟩,⟨(R Z2158 u44 44),(R (R Z6399 u88 88) u122 122),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3097 u44 44) u52 52),Z7131,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z669,(R (R Z4803 u72 72) u100 100),(R Z7802 u122 122),Z669⟩,⟨Z1467,(R (R Z5729 u32 32) u96 96),Z1467,Z1467⟩,⟨Z2358,(R Z6567 u122 122),Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z7236 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z889,(R Z5111 u90 90),Z889,Z889⟩,⟨Z1771,Z5959,Z1771,Z1771⟩,⟨(R u113 Z2533 113),(R Z6762 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3531,(R Z7402 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3765,(R Z7576 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1085,(R (R Z5372 u32 32) u96 96),Z1085,Z1085⟩,⟨(R u38 Z2041 38),Z6219,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2885 u52 52),(R Z7051 u118 118),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4516 u32 32) u96 96) u100 100),(R Z7703 u118 118),(R u76 Z496 76)⟩,⟨Z1296,(R (R Z5548 u90 90) u100 100),Z1296,Z1296⟩,⟨(R Z2212 u44 44),Z6450,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),(R Z7156 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4848 u72 72),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1497,(R (R Z5747 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2381,(R Z6623 u118 118),Z2381,Z2381⟩,⟨Z3317,Z7257,Z3317,Z3317⟩⟩,⟨⟨Z941,Z5177,Z941,Z941⟩,⟨Z1825,Z6007,Z1825,Z1825⟩,⟨Z2594,(R Z6795 u88 88),Z2594,Z2594⟩,⟨Z3578,(R Z7452 u122 122),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40505 ok40505)
