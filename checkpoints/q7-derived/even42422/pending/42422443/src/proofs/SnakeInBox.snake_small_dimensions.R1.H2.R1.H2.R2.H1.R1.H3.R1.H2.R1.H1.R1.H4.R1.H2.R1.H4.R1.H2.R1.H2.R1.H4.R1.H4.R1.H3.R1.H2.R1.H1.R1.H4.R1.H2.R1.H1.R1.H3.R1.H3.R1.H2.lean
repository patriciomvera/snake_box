import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s28236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 1044956073788506204) (lf 57349)) (node (lf 128105521160329) (lf 92369177509912) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 909817291058266148) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 936859784173928484) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268844169) (lf 1116982327987077144) (lf 10268844169) (lf 10268844169)) (node (lf 62125695688749) (lf 8265123213309972791320) (lf 62125695688749) (lf 62125695688749)) (node (lf 1117015867253227672) (lf 7231754255613330292744) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615707) (lf 990885382684377130) (lf 8389615707) (lf 8389615707))) (node (node (lf 114909770817677) (lf 927848737299611694) (lf 114909770817677) (lf 114909770817677)) (node (lf 1116994424628641944) (lf 1135039055815114780) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9445746397716005126304) (lf 9003001974662858768392) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105569) (lf 936849889508655154) (lf 2105569) (lf 2105569))) (node (node (lf 221207) (lf 7822104113566684741648) (lf 221207) (lf 221207)) (node (lf 14027382921) (lf 8855401020266358947884) (lf 14027382921) (lf 14027382921)) (node (lf 16175145189) (lf 891789699281633292) (lf 16175145189) (lf 16175145189)) (node (lf 3506491) (lf 945866977925742652) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 734170311808974864) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 954855490180513816) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410819158163) (lf 114361155444786) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641320661) (lf 765703203366191142) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476885643) (lf 123151745048604) (lf 11476885643) (lf 11476885643)) (node (lf 4094107699) (lf 131952670539804) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956933029609626) (lf 747672308961034248) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 114361155076144) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 237587) (lf 1135014320695902262) (lf 237587) (lf 237587)) (node (lf 4094124061) (lf 1116988376374771758) (lf 4094124061) (lf 4094124061)) (node (lf 1990851) (lf 8560036924712169029644) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 8117459203021131530290) (lf 3227913) (lf 3227913))) (node (node (lf 2214797329) (lf 1008885487810871312) (lf 2214797329) (lf 2214797329)) (node (lf 7181295691) (lf 9150539919346505515054) (lf 7181295691) (lf 7181295691)) (node (lf 16846250187) (lf 9003001976861882023948) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 134148204101692) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 981891930814890000) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 6862972505321892069400) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852433477) (lf 107759387836479) (lf 7852433477) (lf 7852433477)) (node (lf 7986667575) (lf 1098969576328626214) (lf 7986667575) (lf 7986667575))) (node (node (lf 94567664820362) (lf 116561320149076) (lf 94567664820362) (lf 94567664820362)) (node (lf 499749) (lf 1116988373152940060) (lf 499749) (lf 499749)) (node (lf 68725987057693) (lf 9002812823478508863496) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 7248248880) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 1135020368882270286) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 1117015864165466208) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1044912086343614476) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 891813885987225656) (lf 3359007) (lf 3359007))) (node (node (lf 10773348923200854310916) (lf 6862963493724590800912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241689613) (lf 9150666042126304673878) (lf 6241689613) (lf 6241689613)) (node (lf 7584210991) (lf 90167201628196) (lf 7584210991) (lf 7584210991)) (node (lf 3440987) (lf 8117513256112264724548) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 878297595049787416) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 8264979098121896673304) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134471) (lf 13959528511) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259417144) (lf 9003001991155533185062) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892968591) (lf 981891932693938220) (lf 13892968591) (lf 13892968591)) (node (lf 1107986675685277862) (lf 1117005965339246620) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778319) (lf 7453367386077380771848) (lf 778319) (lf 778319)) (node (lf 1153058960071049438) (lf 1098989367538040880) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 6107144219) (lf 1080987066810892384) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 8264961094718503436332) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 114358605021196) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 990906279579582520) (lf 3162411) (lf 3162411))) (node (node (lf 100616656707719) (lf 8264961079325340647440) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 1098953083654496264) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084153393) (lf 882795691481989156) (lf 70926084153393) (lf 70926084153393)) (node (lf 3178857) (lf 1044943972449714246) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 1099005866386817128) (lf 77978150488493595035746308)) (node (lf 8560118005452542083208) (lf 837753097467166744) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50033483997203) (lf 1098968476817285156) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 9002920925262728740900) (lf 16846315699) (lf 16846315699))) (node (node (lf 1138699) (lf 1135014318682636312) (lf 1138699) (lf 1138699)) (node (lf 1369155862660497452) (lf 9150593950447406153752) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 67626072629275) (lf 8559919828922833928200) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255266907) (lf 8560172049193664806954) (lf 8255266907) (lf 8255266907))) (node (node (lf 936836693155217544) (lf 1008913530592428078) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 67623924883483) (lf 837764099965665324) (lf 67623924883483) (lf 67623924883483)) (node (lf 106994141370981130044981282) (lf 6272631652368769122316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 990889780730888242) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 8855121781696298680336) (lf 1319067) (lf 1319067)) (node (lf 15638077637) (lf 9150566939844758159404) (lf 15638077637) (lf 15638077637)) (node (lf 136905372803241) (lf 8560199054298754662412) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178821) (lf 1098989367538040892) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 92369916657680) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695816810658) (lf 1134999475275661336) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8043744303020015894674) (lf 1044936275599810616) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 891803990382477350) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140957195) (lf 131954482479132) (lf 1140957195) (lf 1140957195)) (node (lf 4094058533) (lf 819749693805658140) (lf 4094058533) (lf 4094058533)) (node (lf 6510321755) (lf 801715503818473480) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658419772) (lf 101159096746032) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 696345) (lf 981891933633462330) (lf 696345) (lf 696345)) (node (lf 4094009373) (lf 1116994973444538426) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 765688906493804556) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 9002920932959310135346) (lf 3244301) (lf 3244301))) (node (node (lf 1319065) (lf 774711504548495376) (lf 1319065) (lf 1319065)) (node (lf 1053962173398212802) (lf 9150666020136072118318) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194667) (lf 747687702123823140) (lf 7584194667) (lf 7584194667)) (node (lf 3408207) (lf 8560181070686570725444) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1006706695) (lf 1116999919636250640) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 8264925054926368129048) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 114362497622086) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 8560172046994641551398) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973579) (lf 131952670957680) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 954863182198259740) (lf 1499191) (lf 1499191)) (node (lf 105181121531399715726983196) (lf 936849886690082824) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007735) (lf 945863679390810160) (lf 1007735) (lf 1007735))) (node (node (lf 1253401) (lf 1080980471888609364) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 1135043456814514296) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 801717706734059532) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 990893079265771576) (lf 3522847) (lf 3522847))) (node (node (lf 774711505958748292) (lf 8043555114444149587984) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1495254454881517580) (lf 9298276037806919712880) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16175194319) (lf 7305712384087305895972) (lf 16175194319) (lf 16175194319)) (node (lf 3375457) (lf 9003002007648207601732) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1188959098322862084) (lf 878304192119652376) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941189349415) (lf 8265069170114444247064) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101255893) (lf 115455969452114) (lf 15101255893) (lf 15101255893)) (node (lf 136905775456441) (lf 93462515286058) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 26939175854089) (lf 1080958479508570156) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 1117009263874179100) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 882780301003620360) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 13959528496) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 1117024659922944112) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 7822257251347178405932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 1098955282677465100) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 1044936275868319800) (lf 3359023) (lf 3359023))) (node (node (lf 8486322024707362447522) (lf 8264979093723850162192) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 828739303625916428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188991536) (lf 1044925280483246116) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3244397) (lf 114362766164042) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1044950569519480914) (lf 1335429)) (node (lf 32438747488267) (lf 981868287690506264) (lf 32438747488267) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 945847187588923430) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131123) (lf 1098992669294493732) (lf 8121131123) (lf 8121131123))) (node (node (lf 5033385995) (lf 107214061027356) (lf 5033385995) (lf 5033385995)) (node (lf 3959873587) (lf 9298275989428408090648) (lf 3959873587) (lf 3959873587)) (node (lf 121510733439179) (lf 6789140484234552836104) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 1044949474168602666) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 927848737836482614) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 981879288041783340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 7453223273088327909388) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 7305793456577180106802) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 774698303697944592) (lf 1269911) (lf 1269911)) (node (lf 15637979273) (lf 9150666019036560490540) (lf 15637979273) (lf 15637979273)) (node (lf 1925227) (lf 990906276626792460) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 134154378182716) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 878297594512916496) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 7822194189957278826520) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 13959422012) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 801731997163995174) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3020038157) (lf 94569274638371) (lf 3020038157) (lf 3020038157)) (node (lf 7852154917) (lf 1008900880973791260) (lf 7852154917) (lf 7852154917)) (node (lf 51133398294557) (lf 114358336487432) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 1098979471933243440) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691192343) (lf 1135009371618508858) (lf 3691192343) (lf 3691192343)) (node (lf 516155) (lf 981901278274338900) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 801717702841729036) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 114361155551282) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 927833891879370768) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 9150666024534118629430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 765702103854563364) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195219) (lf 8117477227315245695044) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4765048839) (lf 107212584484888) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 6863008534118911098904) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 108858899685446) (lf 16443482325) (lf 16443482325)) (node (lf 9150697582724241866934) (lf 891803992932794406) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723143) (lf 783720904101576748) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957927) (lf 1080963973643681820) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520916) (lf 882780298319200264) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105595) (lf 1098986069003108400) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462601) (lf 1008923977362178134) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 7305739392490930634764) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 7453367412465659838520) (lf 3260709) (lf 3260709))) (node (node (lf 1026915284114751620) (lf 9297933711458680799248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12322920488879339946054) (lf 74773166424072) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040911055) (lf 8560090981101837107236) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 936859786455629894) (lf 3490145) (lf 3490145)))) (node (node (node (lf 84122371432583) (lf 963859940656201752) (lf 84122371432583) (lf 84122371432583)) (node (lf 91277957943849737030778894) (lf 7896161310237346398232) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2040023) (lf 1098999263142862940) (lf 2040023) (lf 2040023)) (node (lf 16712114409) (lf 93465736511530) (lf 16712114409) (lf 16712114409))) (node (node (lf 10035244958226898321416) (lf 1116999921515298860) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8120639513) (lf 1117010363385823260) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 909801898767892488) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 1098993765584617520) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698373275) (lf 1135043458626453624) (lf 14698373275) (lf 14698373275)) (node (lf 15503909063) (lf 8265069181109560524844) (lf 15503909063) (lf 15503909063)) (node (lf 1621361843598311524) (lf 8117450174931155845132) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244337) (lf 945863679390810172) (lf 3244337) (lf 3244337))) (node (node (lf 101716168335525) (lf 9298113855443775946768) (lf 101716168335525) (lf 101716168335525)) (node (lf 132506252353743) (lf 909804096918732812) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731804368) (lf 936856485638996004) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3539313) (lf 990902975944425546) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1099005860212736104) (lf 1597575)) (node (lf 102816082665643) (lf 1134990677302804504) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953392339) (lf 107758515421232) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121131109) (lf 990882085223497764) (lf 8121131109) (lf 8121131109))) (node (node (lf 11476770955) (lf 113262784528412) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620322978) (lf 116559507521564) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 8560027915313891016712) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 1098971775352274986) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 1008913531129298998) (lf 14161240211) (lf 14161240211)) (node (lf 137451504287898) (lf 1135001675372658732) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892547) (lf 9002749775282748817420) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 882803390747803698) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 927820693310242832) (lf 1318945) (lf 1318945)) (node (lf 1908873) (lf 9150404811357684154414) (lf 1908873) (lf 1908873)) (node (lf 8255266859) (lf 8117513225325939146764) (lf 8255266859) (lf 8255266859)) (node (lf 3293511) (lf 120953527566396) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 878304191582781456) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 8855211858086892765208) (lf 59926672416811) (lf 59926672416811)) (node (lf 7852433491) (lf 909834883244310596) (lf 7852433491) (lf 7852433491)) (node (lf 2023543) (lf 909818389160493094) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743109) (lf 95668787241006) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852236857) (lf 819750793317302300) (lf 7852236857) (lf 7852236857)) (node (lf 68725987057749) (lf 7231925392399170682888) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 13959135280) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838921751) (lf 981897981551394894) (lf 5838921751) (lf 5838921751)) (node (lf 2097336) (lf 1135023665605214292) (lf 2097336) (lf 2097336)) (node (lf 7852564549) (lf 891789696731316236) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 9003001997752602951730) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 1116985076229275664) (lf 1368227) (lf 1368227)) (node (lf 7315628107) (lf 8265105228598277226574) (lf 7315628107) (lf 7315628107)) (node (lf 1957999) (lf 882795691481890852) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 990906280384888900) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208417415) (lf 774702703288090648) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723149) (lf 9150404799263056248856) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 1098989367538212938) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 1044949473900167206) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745239183) (lf 878304193461829676) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 1080966172666970140) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553499295956) (lf 990866690986704904) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056439) (lf 114362765885488) (lf 2056439) (lf 2056439))) (node (node (lf 828750302635278472) (lf 1008926176385433690) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11953940565910645915652) (lf 7600878308063751618604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 828739304498331660) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 936857586492817464) (lf 3211559) (lf 3211559))) (node (node (lf 10847144912192639614982) (lf 8855220860888101011472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967755) (lf 945830694914506760) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 936849888569131044) (lf 1974385) (lf 1974385)) (node (lf 3195235) (lf 114362497728582) (lf 3195235) (lf 3195235)))) (node (node (node (lf 84122371432581) (lf 1080947480969109528) (lf 84122371432581) (lf 84122371432581)) (node (lf 130853629149350) (lf 9150539907251877609496) (lf 130853629149350) (lf 130853629149350)) (node (lf 1745049) (lf 6051162634893771505672) (lf 1745049) (lf 1745049)) (node (lf 17249018041) (lf 828755793951522858) (lf 17249018041) (lf 17249018041))) (node (node (lf 79724190736521) (lf 1135014320024813612) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107875993) (lf 1080987063388209180) (lf 101717107875993) (lf 101717107875993)) (node (lf 17248821469) (lf 114358336978952) (lf 17248821469) (lf 17248821469)) (node (lf 17249018097) (lf 127550597431344) (lf 17249018097) (lf 17249018097))) (node (node (lf 51131384569869) (lf 6420151563962208682000) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630405) (lf 8855392013067104190508) (lf 1630405) (lf 1630405)) (node (lf 16175145191) (lf 7453376395475658784780) (lf 16175145191) (lf 16175145191)) (node (lf 3506487) (lf 1098986069003108412) (lf 3506487) (lf 3506487))) (node (node (lf 128105521160359) (lf 9150593946049359642640) (lf 128105521160359) (lf 128105521160359)) (node (lf 15101206673) (lf 1044912086343999500) (lf 15101206673) (lf 15101206673)) (node (lf 7718199347) (lf 882795694166409252) (lf 7718199347) (lf 7718199347)) (node (lf 3449251) (lf 1098989367538319434) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 120960238583900) (lf 155653)) (node (lf 828755251310133384) (lf 774702701744455704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 50033618231379) (lf 114360215920676) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 8117477209723059650596) (lf 16577880275) (lf 16577880275))) (node (node (lf 11342585993) (lf 1116999920173121560) (lf 11342585993) (lf 11342585993)) (node (lf 62125695688721) (lf 8855419023669752184856) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 1044928579018129450) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 954870335063883822) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 1135043453861691420) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1044909887589253128) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 9002839868166017318962) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 7895891089861657165840) (lf 221199) (lf 221199)) (node (lf 1908935) (lf 9150548925446248644652) (lf 1908935) (lf 1908935)) (node (lf 132506789388457) (lf 936859782563315724) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 990902974870536252) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 878285499884830736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 1008898685709058072) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 882806688410271800) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 801731996492890150) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624369291) (lf 123151745310748) (lf 13624369291) (lf 13624369291)) (node (lf 3825623077) (lf 136350717116444) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956382669815962) (lf 765686707470549000) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 1044932977064558640) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 237593) (lf 927848738104918074) (lf 237593) (lf 237593)) (node (lf 8389107771) (lf 1135002774884286510) (lf 8389107771) (lf 8389107771)) (node (lf 1990819) (lf 747674511205515276) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 9002902918560800620594) (lf 3293449) (lf 3293449))) (node (node (lf 6509830169) (lf 1080943082922541072) (lf 6509830169) (lf 6509830169)) (node (lf 5302214667) (lf 9298113871936450363438) (lf 5302214667) (lf 5302214667)) (node (lf 16846250155) (lf 1044912086612508684) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 7453376426261984362564) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 1008913528579162128) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723179) (lf 7600842268271616311320) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832804051) (lf 107759388057668) (lf 14832804051) (lf 14832804051)) (node (lf 16712130775) (lf 7453367402570055188518) (lf 16712130775) (lf 16712130775))) (node (node (lf 94567463469188) (lf 117660831776854) (lf 94567463469188) (lf 94567463469188)) (node (lf 7852236837) (lf 1135002771930857500) (lf 7852236837) (lf 7852236837)) (node (lf 8389369941) (lf 828737102253850632) (lf 8389369941) (lf 8389369941)) (node (lf 1056887) (lf 134148203708464) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 963886881576763476) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 1135030262674980960) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 76973062094860) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 909828284765143096) (lf 3440927) (lf 3440927))) (node (node (lf 95119098552453) (lf 7600833256674315042832) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315431437) (lf 9298167939321234718810) (lf 7315431437) (lf 7315431437)) (node (lf 7449731119) (lf 1098968476816900132) (lf 7449731119) (lf 7449731119)) (node (lf 3473755) (lf 9002956971651933814852) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13745036271623) (lf 819738698689306648) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611226252) (lf 8855274908481676066840) (lf 11611226252) (lf 11611226252)) (node (lf 16577650899) (lf 13959528543) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710125199416) (lf 1044926380263669798) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7600842263877932630150) (lf 1008900885470511148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107986675685277846) (lf 981901273039798300) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1843423) (lf 936856483759947784) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 115462680231984) (lf 2105473) (lf 2105473))) (node (node (lf 6107127819) (lf 1080987068958376032) (lf 6107127819) (lf 6107127819)) (node (lf 47834057990151) (lf 8855256905078282829868) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 990868890009960460) (lf 15503777959) (lf 15503777959)) (node (lf 3195179) (lf 1044949475108126776) (lf 3195179) (lf 3195179))) (node (node (lf 100617059360903) (lf 8855256889685120040976) (lf 100617059360903) (lf 100617059360903)) (node (lf 8191291231262545068174) (lf 738667311078342668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992432) (lf 909817289648865316) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3211625) (lf 945870284513755210) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 134154378182764) (lf 1106053)) (node (lf 1044936279962468488) (lf 927825091356753944) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63227623530515) (lf 882796792805621798) (lf 63227623530515) (lf 63227623530515)) (node (lf 16309182643) (lf 990906278237405220) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 13087604764) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914795126800) (lf 9298167903037351002136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 104575551798932480008470554) (lf 630578721870413832) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 882798992701292586) (lf 8255135803) (lf 8255135803))) (node (node (lf 221203) (lf 1080971124630487086) (lf 221203) (lf 221203)) (node (lf 94902964506261946789871642) (lf 927836092513239084) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 738667307924226060) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 1044932977064640562) (lf 3227907) (lf 3227907))) (node (node (lf 1319063) (lf 9150269686876188377104) (lf 1319063) (lf 1319063)) (node (lf 14027366537) (lf 8855446056262632734764) (lf 14027366537) (lf 14027366537)) (node (lf 16175145129) (lf 909804097791148044) (lf 16175145129) (lf 16175145129)) (node (lf 3195205) (lf 120960238452796) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 107213659176976) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 6420241640352802766872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929188018558074372242) (lf 107758515421244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 114360349753382) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946263563) (lf 136352529055772) (lf 1946263563) (lf 1946263563)) (node (lf 499763) (lf 837764092583575580) (lf 499763) (lf 499763)) (node (lf 68725987057755) (lf 828737101985349640) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 882806686598234160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 237573) (lf 1008913531397734458) (lf 237573) (lf 237573)) (node (lf 8389107757) (lf 1135009371954053178) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 936842190377009164) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 945870282903142450) (lf 3457297) (lf 3457297))) (node (node (lf 1319057) (lf 783718703803252752) (lf 1319057) (lf 1319057)) (node (lf 981897982089117834) (lf 9298276001523035996206) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389501035) (lf 747687705345048612) (lf 8389501035) (lf 8389501035)) (node (lf 3457359) (lf 891820485607211076) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543577607) (lf 1135014318145765392) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416805) (lf 8855220865286147522584) (lf 59926672416805) (lf 59926672416805)) (node (lf 134705007206611) (lf 945864779774967878) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 882796793678037030) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 131954482937968) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 963870381587218460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 8560117987306438590472) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 990899676335603760) (lf 1007727) (lf 1007727))) (node (node (lf 1677910025) (lf 1117009268907638868) (lf 1677910025) (lf 1677910025)) (node (lf 1614019) (lf 6715398563727063498796) (lf 1614019) (lf 1614019)) (node (lf 1099005867796758692) (lf 9002812825677532119052) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178789) (lf 101162318004280) (lf 3178789) (lf 3178789))) (node (node (lf 1026915284316102818) (lf 8264916043329066860560) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1495254456089526284) (lf 630578720997998600) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175194287) (lf 7453286336677250744356) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 1044942872938086468) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188963496369373188) (lf 927848735823216664) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189349391) (lf 8855364980474223640600) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761493) (lf 1044956066809110620) (lf 1761493) (lf 1761493)) (node (lf 16712130745) (lf 882798990016774186) (lf 16712130745) (lf 16712130745))) (node (node (lf 26939175837705) (lf 1080958476085649452) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655833) (lf 1135023662652096540) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 9002893888271801679880) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 134154378182704) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 1117024662070427760) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 8264979109117012951084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642341) (lf 7305793435686459179020) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 891820483057057852) (lf 3506479) (lf 3506479))) (node (node (lf 8486285992611741450374) (lf 9150422809263519252496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101206735) (lf 76972189777932) (lf 15101206735) (lf 15101206735)) (node (lf 140753663541480) (lf 90167201726500) (lf 140753663541480) (lf 140753663541480)) (node (lf 3457393) (lf 1098992671844630602) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1044956067077619804) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1008889885857382424) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102158438002440724053245970) (lf 1044926379995160614) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566579) (lf 945846088949710884) (lf 8389566579) (lf 8389566579))) (node (node (lf 5033517067) (lf 107214597963804) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 94569274638364) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 738665109706276872) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 114360618680362) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 954870335600754742) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 1008900885806055468) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 936838891842076684) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 936856486578520114) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 783705503086903312) (lf 1269903) (lf 1269903)) (node (lf 1908945) (lf 9298239971626505338924) (lf 1908945) (lf 1908945)) (node (lf 7315742795) (lf 1044949472155336716) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 1044950569250865212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 303109) (lf 819744752043212816) (lf 303109) (lf 303109)) (node (lf 26941055131685) (lf 7895981166252251250712) (lf 26941055131685) (lf 26941055131685)) (node (lf 6241820755) (lf 7248535612) (lf 6241820755) (lf 6241820755)) (node (lf 1117027414004498644) (lf 9002812839971183280166) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3020136461) (lf 94569275613228) (lf 3020136461) (lf 3020136461)) (node (lf 958515) (lf 1080958476085461020) (lf 958515) (lf 958515)) (node (lf 8389369947) (lf 990866690986606600) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719069) (lf 107756703416368) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838675991) (lf 1135014320964337722) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 1008922876038611028) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 828739301008605196) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 1098992670234017842) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 954855489643642896) (lf 319523) (lf 319523)) (node (lf 6241738821) (lf 9298239977124063477814) (lf 6241738821) (lf 6241738821)) (node (lf 7584194605) (lf 801730896981262372) (lf 7584194605) (lf 7584194605)) (node (lf 3227987) (lf 8560199085085080240196) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208302727) (lf 107213659242520) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 7822239225953552613400) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416773) (lf 1098987168514957382) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 936859784308146214) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 819749701120606252) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 1116992771199516700) (lf 135802102669491) (lf 135802102669491)) (node (lf 123160135155924) (lf 891787497708158984) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105591) (lf 990900775847247920) (lf 2105591) (lf 2105591))) (node (node (lf 12416393367) (lf 1080981571400237142) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 9150368781461153497132) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 7453313345080875483148) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 936856486981173304) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 6715398548333900709904) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 882780300131205128) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 801730900873592868) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 8117477228414757322822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454791) (lf 963877532842246168) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218744414351) (lf 8043735262827291246616) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761433) (lf 127550597431391) (lf 1761433) (lf 1761433)) (node (lf 136905641238713) (lf 1098971775351783466) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10035244966473436872716) (lf 1135001672419213347) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639145) (lf 1008926169741606940) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695200) (lf 945870280084570120) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 1044956066809086000) (lf 17249050865) (lf 17249050865))) (node (node (lf 4093878285) (lf 684626310076760080) (lf 4093878285) (lf 4093878285)) (node (lf 14430036103) (lf 8855364991469339918380) (lf 14430036103) (lf 14430036103)) (node (lf 1621361844068098150) (lf 8560172032700990390284) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3309873) (lf 990899676335603772) (lf 3309873) (lf 3309873))) (node (node (lf 92919941079177) (lf 8265105194513416765456) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085573265) (lf 114358605307916) (lf 123709085573265) (lf 123709085573265)) (node (lf 140753663492304) (lf 7748515306650433257508) (lf 140753663492304) (lf 140753663492304)) (node (lf 3252619) (lf 9003002010946742485066) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 96218878664843) (lf 774711505085366296) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605092925651) (lf 115455096930352) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131093) (lf 1044925280752042020) (lf 8121131093) (lf 8121131093))) (node (node (lf 13624254603) (lf 116561319460892) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177395601554) (lf 117659019165724) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675210) (lf 738665112927502344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 828760191729549360) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 1080963977066709046) (lf 14161436819) (lf 14161436819)) (node (lf 137451504222362) (lf 954858789789138990) (lf 137451504222362) (lf 137451504222362)) (node (lf 1892515) (lf 747674507984289804) (lf 1892515) (lf 1892515)) (node (lf 3383707) (lf 9002893911361545863218) (lf 3383707) (lf 3383707))) (node (node (lf 2214830105) (lf 954842291477118992) (lf 2214830105) (lf 2214830105)) (node (lf 1044949476048404616) (lf 8265069182209072152622) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7181262891) (lf 8560235083095773691916) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 1098999263142838332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 927848735286345744) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898341) (lf 9150359763266782461976) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045637) (lf 114362363404356) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 114360349851686) (lf 8121147479) (lf 8121147479))) (node (node (lf 774698310208405636) (lf 107214062026798) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 466981) (lf 954858784151683100) (lf 466981) (lf 466981)) (node (lf 53332555767837) (lf 936846588155150344) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754468946140) (lf 115454224334896) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12282175639) (lf 1008919579315667022) (lf 12282175639) (lf 12282175639)) (node (lf 17181376672) (lf 1080981569588297814) (lf 17181376672) (lf 17181376672)) (node (lf 7852564517) (lf 909804095509233676) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 9003056040948131495986) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 1134999474738790416) (lf 1400995) (lf 1400995)) (node (lf 6241738765) (lf 8265123242996786741326) (lf 6241738765) (lf 6241738765)) (node (lf 7584211051) (lf 891802890870849572) (lf 7584211051) (lf 7584211051)) (node (lf 3424599) (lf 1044949475913433156) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 878296495538143256) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 9297978751853001097240) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248672278) (lf 115462680338514) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113643749955258445950943288) (lf 114360350244902) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892722831) (lf 927848737165393964) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 1116994970222805020) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 1044909887320457224) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 945866977925742640) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 1080983770423492698) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 7822239236948668891180) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 9002839847275296391180) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 891813888537444408) (lf 3227943) (lf 3227943))) (node (node (lf 100617059377319) (lf 9150368766067990708240) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 990866691188293640) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 8117396144929766834212) (lf 62129856946281) (lf 62129856946281)) (node (lf 3228003) (lf 1098992671576195142) (lf 3228003) (lf 3228003)))) (node (node (node (lf 92918464454789) (lf 1080953530968047640) (lf 92918464454789) (lf 92918464454789)) (node (lf 130853629149326) (lf 9298113859841822457880) (lf 130853629149326) (lf 130853629149326)) (node (lf 2040033) (lf 630578717843881992) (lf 2040033) (lf 2040033)) (node (lf 16712016057) (lf 882798990016872490) (lf 16712016057) (lf 16712016057))) (node (node (lf 114908697059469) (lf 819750800632234030) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416524441) (lf 1117015860944044060) (lf 12416524441) (lf 12416524441)) (node (lf 15101304993) (lf 1098992667415445512) (lf 15101304993) (lf 15101304993)) (node (lf 2105593) (lf 1099005860212703280) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280076) (lf 6715299469142098378768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13356277897) (lf 9150539918246993887276) (lf 13356277897) (lf 13356277897)) (node (lf 132506789404841) (lf 936857583540027404) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 990900775847247932) (lf 3522871) (lf 3522871))) (node (node (lf 101716168319113) (lf 9298167898639304491024) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948497) (lf 76973062479884) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 9002893903664964468772) (lf 16577896691) (lf 16577896691)) (node (lf 3506553) (lf 1044950576230367314) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 1098999269317050460) (lf 286725)) (node (lf 1044936279962468516) (lf 783709901133414424) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 47834460741651) (lf 990882084351082532) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880243) (lf 8560199067492894195748) (lf 16577880243) (lf 16577880243))) (node (node (lf 11342651529) (lf 1134990677302861848) (lf 11342651529) (lf 11342651529)) (node (lf 62125695672337) (lf 9150566928849641881624) (lf 62125695672337) (lf 62125695672337)) (node (lf 51133398278171) (lf 936825697433911304) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255332443) (lf 93465736609834) (lf 8255332443) (lf 8255332443))) (node (node (lf 936836693155233932) (lf 963877534318641198) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33539064487979) (lf 783720904437121068) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 9003056017858387312648) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 882803388063383602) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 8043465042451602014224) (lf 188431) (lf 188431)) (node (lf 1630345) (lf 9298122878036193493036) (lf 1630345) (lf 1630345)) (node (lf 15638241449) (lf 7748542315054057996300) (lf 15638241449) (lf 15638241449)) (node (lf 3350935) (lf 1044946171204288572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 89619861569552) (lf 872488965) (lf 872488965)) (node (lf 129204361715851) (lf 1080956279747117080) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953375891) (lf 891813887665029176) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 91263492030502) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 123158389325852) (lf 13624500363) (lf 13624500363)) (node (lf 466995) (lf 138549740404764) (lf 466995) (lf 466995)) (node (lf 1810525) (lf 8560054936911655288840) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 97863783039024) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5704491033) (lf 954870335869190202) (lf 5704491033) (lf 5704491033)) (node (lf 33539064438813) (lf 954865386858905658) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 765688905688498188) (lf 1597603) (lf 1597603)) (node (lf 3326217) (lf 936859785113452594) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 1116971880478375952) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 8855446057362144362542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 9003056020057410568204) (lf 15772246187) (lf 15772246187)) (node (lf 3457357) (lf 936857587298123844) (lf 3457357) (lf 3457357)))) (node (node (node (lf 882795696314450053) (lf 1080971122617221136) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 59926403964941) (lf 7822203197156533583896) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916741) (lf 1098986069003329604) (lf 14295916741) (lf 14295916741)) (node (lf 16712130743) (lf 936856485773213734) (lf 16712130743) (lf 16712130743))) (node (node (lf 94567664820356) (lf 119859855032410) (lf 94567664820356) (lf 94567664820356)) (node (lf 958525) (lf 837769590141796380) (lf 958525) (lf 958525)) (node (lf 6241820701) (lf 7231952413996934955016) (lf 6241820701) (lf 6241820701)) (node (lf 1056879) (lf 909834881834975280) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 981901280086278228) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 1117024660258488432) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1098955282677366796) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 114361557811256) (lf 3473695) (lf 3473695))) (node (node (lf 125905692598437) (lf 7822194185559232315408) (lf 125905692598437) (lf 125905692598437)) (node (lf 7315628045) (lf 9150666047623862812768) (lf 7315628045) (lf 7315628045)) (node (lf 16175194347) (lf 6789203550022498926628) (lf 16175194347) (lf 16175194347)) (node (lf 3244381) (lf 8560280149878373056580) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13745036271621) (lf 819738699561877528) (lf 13745036271621) (lf 13745036271621)) (node (lf 11611177100) (lf 9150422813661565763608) (lf 11611177100) (lf 11611177100)) (node (lf 16577650887) (lf 134154378182751) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554793) (lf 1098969576329019430) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187857) (lf 1008913530458210348) (lf 1187857) (lf 1187857)) (node (lf 1107986675685179542) (lf 1008922871206674460) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827035) (lf 8117450172732132589576) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 120960238452784) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 1117015865977405536) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 9150404810258172526636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 1044912086343712780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244331) (lf 114361558204472) (lf 3244331) (lf 3244331))) (node (node (lf 127005875364007) (lf 9150404794865009737744) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297806) (lf 76972189679628) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323242032) (lf 114360215633956) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3309929) (lf 990906280787542090) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 990907373990936658) (lf 1138821)) (node (lf 1044936279962452104) (lf 954846689523630104) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 63228026183699) (lf 891803992060379174) (lf 63228026183699) (lf 63228026183699)) (node (lf 9224480056519836713138) (lf 1044949473765949476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 94568939094044) (lf 5033271307) (lf 5033271307)) (node (lf 1369155862660481040) (lf 9150666008041444212760) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 104576584825608357357961242) (lf 738665108900970504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 9002893906963499352106) (lf 16980599027) (lf 16980599027))) (node (node (lf 417811) (lf 1116999921649516590) (lf 417811) (lf 417811)) (node (lf 94905178124558541550665770) (lf 954857690277511212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925349) (lf 738667308729532428) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 97863783120946) (lf 3260675) (lf 3260675))) (node (node (lf 1319055) (lf 9297843639466133225488) (lf 1319055) (lf 1319055)) (node (lf 1908933) (lf 9150593961442522431532) (lf 1908933) (lf 1908933)) (node (lf 16712016041) (lf 9002920912068589207564) (lf 16712016041) (lf 16712016041)) (node (lf 3227973) (lf 127557308317756) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106501) (lf 774708755769425936) (lf 106501) (lf 106501)) (node (lf 8633913990596238000266) (lf 6715389545532692463640) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206032956583854226) (lf 108858027065404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 990883183661023270) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 24740957921293) (lf 138549404860444) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852236851) (lf 954857684640038940) (lf 7852236851) (lf 7852236851)) (node (lf 53332555816989) (lf 74770817613832) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 114361557778480) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 696349) (lf 1080971125435793466) (lf 696349) (lf 696349)) (node (lf 8389107741) (lf 954876381975183438) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 8560054939110678544396) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 990906279176929330) (lf 3490065) (lf 3490065))) (node (node (lf 15100813457) (lf 819747500822282256) (lf 15100813457) (lf 15100813457)) (node (lf 1053955576127045770) (lf 8855401025763917086774) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194661) (lf 765702099828031524) (lf 7584194661) (lf 7584194661)) (node (lf 3490127) (lf 936859786321412164) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 83565232750616) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350157) (lf 9150368770466037219352) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704470319301) (lf 990900776048754758) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 9002893904764476096550) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 136352529449080) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 981884780365135900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766869) (lf 828737105475076104) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 1044942872669356080) (lf 974959) (lf 974959))) (node (node (lf 3825410057) (lf 1135023667417153620) (lf 3825410057) (lf 3825410057)) (node (lf 1630403) (lf 6862972516317008347180) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 828739301277106188) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1098979471933276216) (lf 3195173) (lf 3195173))) (node (node (lf 8412490009117514285188) (lf 8855211853688846254096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1495254456089477132) (lf 747672311309844488) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16040943823) (lf 936846590034198564) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 9003056050843736145988) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188963496839159814) (lf 954852741401444376) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 91277957943850287122169870) (lf 9150512885654113337368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1843415) (lf 120953527566399) (lf 1843415) (lf 1843415)) (node (lf 141303956283625) (lf 909820588183650346) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 26940249612297) (lf 1080971124496269356) (lf 26940249612297) (lf 26940249612297)) (node (lf 8120639543) (lf 1008923970718318620) (lf 8120639543) (lf 8120639543)) (node (lf 1585337444088922204) (lf 936859782294880264) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658034785) (lf 990907372917112880) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 1135039058432458864) (lf 12550627467) (lf 12550627467)) (node (lf 14430101703) (lf 8855274919476792344620) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044900) (lf 7453367388276404027404) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178801) (lf 909834881834975292) (lf 3178801) (lf 3178801))) (node (node (lf 8486322021408760414342) (lf 9297996761853464100880) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16174948559) (lf 882782499154460684) (lf 16174948559) (lf 16174948559)) (node (lf 132507124957392) (lf 1098968476816998436) (lf 132507124957392) (lf 132507124957392)) (node (lf 3482023) (lf 8117513259410799607882) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 9003056064037875679324) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 1080947480969052184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 882798991828877354) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 9002956954059747770404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722763) (lf 102265520603164) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 95668786282524) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 7231862342004387381256) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 9003001993354556440618) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 963877534855512118) (lf 14161207443) (lf 14161207443)) (node (lf 102816283967642) (lf 1080958479844114476) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925351) (lf 8560027917512914272268) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 8117450195821876772914) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 819734300642738192) (lf 1237135) (lf 1237135)) (node (lf 1712265) (lf 9298276000423524368428) (lf 1712265) (lf 1712265)) (node (lf 7315742763) (lf 114358605414412) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 1098993765584617532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 878301992559493136) (lf 565253) (lf 565253)) (node (lf 33538393350187) (lf 8043555118842196099096) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158341) (lf 134148203995196) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 882796790993616934) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 80999653353768227677749252) (lf 94569274826796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094107685) (lf 1116987273641295900) (lf 4094107685) (lf 4094107685)) (node (lf 6241869853) (lf 74774038839304) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975708) (lf 108856349261872) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3691175955) (lf 954876383787122766) (lf 3691175955) (lf 3691175955)) (node (lf 516143) (lf 1080980470076670036) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 76969840869388) (lf 7315693637) (lf 7315693637)) (node (lf 3244315) (lf 8560280139982768406578) (lf 3244315) (lf 3244315))) (node (node (lf 352291) (lf 1008898685172187152) (lf 352291) (lf 352291)) (node (lf 7315480645) (lf 9298167921729048674362) (lf 7315480645) (lf 7315480645)) (node (lf 8389500973) (lf 828752495148138532) (lf 8389500973) (lf 8389500973)) (node (lf 3277139) (lf 909834884116725828) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 774702701744513048) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 8264961083723387158552) (lf 59927477723173) (lf 59927477723173)) (node (lf 134705007206597) (lf 114362766057546) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440295481) (lf 8117477210822571278374) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731956875) (lf 878301994438541356) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 1135007169977434140) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 909801896486076424) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105583) (lf 108858899480624) (lf 2105583) (lf 2105583))) (node (node (lf 101715631349897) (lf 1117010368419266646) (lf 101715631349897) (lf 101715631349897)) (node (lf 6778691653) (lf 9297942734051098345516) (lf 6778691653) (lf 6778691653)) (node (lf 16040927463) (lf 936849886958518284) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 8560172056890246201400) (lf 3326245) (lf 3326245))) (node (node (lf 10846928735012479320070) (lf 6862972500923845558288) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12322920488879339913230) (lf 891787499385962504) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 9002812838871671652388) (lf 16040714415) (lf 16040714415)) (node (lf 3539297) (lf 990906280519106630) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9731907719) (lf 981891931351760920) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 8265096191712208519192) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843413) (lf 1099005860212703327) (lf 1843413) (lf 1843413)) (node (lf 16712114361) (lf 801734196187250730) (lf 16712114361) (lf 16712114361))) (node (node (lf 10035244966473436872712) (lf 1135001675037114412) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416639129) (lf 1117012562409111580) (lf 12416639129) (lf 12416639129)) (node (lf 1585337444088922144) (lf 990906276358357000) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050849) (lf 120953527566384) (lf 17249050849) (lf 17249050849))) (node (node (lf 6241361933) (lf 756688309945827344) (lf 6241361933) (lf 6241361933)) (node (lf 8486466157489704943750) (lf 9150512896649229615148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361844068098148) (lf 882782500026875916) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359031) (lf 1044942872669356092) (lf 3359031) (lf 3359031))) (node (node (lf 128104447402149) (lf 8265123208911926280208) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178595473) (lf 945832893937762316) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 8117450188125295378468) (lf 1990771) (lf 1990771)) (node (lf 3375481) (lf 1044946171472969802) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335435) (lf 116561319460899) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 783718704340123672) (lf 129204361732267) (lf 129204361732267)) (node (lf 118211795902611) (lf 134148203995184) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389566549) (lf 9003056033251550101540) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476787339) (lf 117660831105052) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376418857106) (lf 119858042454044) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191345281055680184474) (lf 9002749773083725561864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 97860561813552) (lf 2072701) (lf 2072701))) (node (node (lf 945853788618670227) (lf 1080971125167358006) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1126002723126591642) (lf 1008901985317683246) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990891) (lf 7231871351402665394188) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 7453376416366379712562) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 963849490866077712) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 9150512897748741242926) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8560280119092047478796) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 127550597431356) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 954870333050617872) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 9297933715856727310360) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241820741) (lf 990899676537126980) (lf 6241820741) (lf 6241820741)) (node (lf 8121147447) (lf 990883183661121574) (lf 8121147447) (lf 8121147447))) (node (node (lf 79174300680324) (lf 107214598897718) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852204069) (lf 1008901980485435420) (lf 7852204069) (lf 7852204069)) (node (lf 8389402717) (lf 8117369107938839773192) (lf 8389402717) (lf 8389402717)) (node (lf 139105000128732) (lf 120952453562416) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12282159251) (lf 1080977173353726030) (lf 12282159251) (lf 12282159251)) (node (lf 2097312) (lf 1008926174573494362) (lf 2097312) (lf 2097312)) (node (lf 6778560549) (lf 114358604922892) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 1098976173398786098) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 6420241635954756255760) (lf 1466531) (lf 1466531)) (node (lf 7315480589) (lf 8265123246295321624660) (lf 7315480589) (lf 7315480589)) (node (lf 7584211047) (lf 114360215535652) (lf 7584211047) (lf 7584211047)) (node (lf 3359067) (lf 114362363510852) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 783709901133471768) (lf 13356032135) (lf 13356032135)) (node (lf 95119165653132) (lf 7600896311467144855576) (lf 95119165653132) (lf 95119165653132)) (node (lf 12618104422856248573974) (lf 120960238477404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 9002956955159259398182) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745222795) (lf 954870334929666092) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 963883575726948380) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 74774038937608) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 990902974870536240) (lf 2023663) (lf 2023663))) (node (node (lf 1946378251) (lf 1117012567442522202) (lf 1946378251) (lf 1946378251)) (node (lf 1026937276495052932) (lf 7896026213243641315372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 882782497342455820) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 8560199078488010473528) (lf 3309863) (lf 3309863))) (node (node (lf 96218610196615) (lf 9297942718657935556624) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 1044909887320743944) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695729) (lf 828752498637864996) (lf 62129722695729) (lf 62129722695729)) (node (lf 3309923) (lf 990900776921169990) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9731907717) (lf 1080947480969371672) (lf 9731907717) (lf 9731907717)) (node (lf 130853629116558) (lf 8265105198911463276568) (lf 130853629116558) (lf 130853629116558)) (node (lf 1843353) (lf 6789032397843495747592) (lf 1843353) (lf 1843353)) (node (lf 9445854497302812360888) (lf 909820588183748650) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88520417976457) (lf 878301994572759086) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622825) (lf 1135030259721961500) (lf 16711622825) (lf 16711622825)) (node (lf 141302345474257) (lf 8560280116893024223240) (lf 141302345474257) (lf 141302345474257)) (node (lf 17248952545) (lf 134148204101680) (lf 17248952545) (lf 17248952545))) (node (node (lf 270359) (lf 6862873421732043227152) (lf 270359) (lf 270359)) (node (lf 1712327) (lf 9298113870836938735660) (lf 1712327) (lf 1712327)) (node (lf 15638257833) (lf 8117459182130410602508) (lf 15638257833) (lf 15638257833)) (node (lf 3359035) (lf 108858899480636) (lf 3359035) (lf 3359035))) (node (node (lf 128105521160357) (lf 9150666003643397701648) (lf 128105521160357) (lf 128105521160357)) (node (lf 132506252353681) (lf 1098955282677751820) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846332147) (lf 891802893421166628) (lf 16846332147) (lf 16846332147)) (node (lf 3539321) (lf 115462680445010) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 127557308350568) (lf 90119)) (node (lf 1044928033423917192) (lf 819738698689249304) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 63228026200147) (lf 90167202013220) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 909817291930681380) (lf 16846315731) (lf 16846315731))) (node (node (lf 6198790635083801870468) (lf 1134990677303123992) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1369121227842879504) (lf 8855446045267516456984) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 50033349713947) (lf 8117197971152999383048) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255332411) (lf 936856486041649194) (lf 8255332411) (lf 8255332411))) (node (node (lf 936836693155233928) (lf 981891932828155950) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33539064422427) (lf 819749701456150572) (lf 33539064422427) (lf 33539064422427)) (node (lf 876647) (lf 1098953083654602760) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 114361155158066) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614215221262) (lf 8264825971336519286800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1712325) (lf 8855419034664868462636) (lf 1712325) (lf 1712325)) (node (lf 16712081641) (lf 8117477196528920117260) (lf 16712081641) (lf 16712081641)) (node (lf 3547567) (lf 111057922768956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73733) (lf 107212047613968) (lf 73733) (lf 73733)) (node (lf 6862972516324592599178) (lf 1116985076766146584) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056162730178) (lf 114361558097976) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 882796790993518630) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1155085) (lf 131952334995484) (lf 1155085) (lf 1155085)) (node (lf 7852204083) (lf 783720896249823260) (lf 7852204083) (lf 7852204083)) (node (lf 53332555817045) (lf 765686710691774472) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 1098976173398310960) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 204805) (lf 963877535123947578) (lf 204805) (lf 204805)) (node (lf 68723570860061) (lf 1008908582387449914) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 6789167508031340363788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 8560199075189475590194) (lf 3195149) (lf 3195149))) (node (node (lf 10805780625) (lf 1134986279256293392) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 9150593962542034059310) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126030764498567338) (lf 1098955282677858316) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359055) (lf 8117459212916736180292) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1105927) (lf 1116982327450206224) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 8043564126041450856472) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443416787) (lf 909835982755938374) (lf 16443416787) (lf 16443416787)) (node (lf 16577880279) (lf 7748515307749944885286) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 123158389915744) (lf 1171471) (lf 1171471)) (node (lf 958501) (lf 927841584031383580) (lf 958501) (lf 958501)) (node (lf 8389369885) (lf 7453313342881852227592) (lf 8389369885) (lf 8389369885)) (node (lf 1056831) (lf 114362363183152) (lf 1056831) (lf 1056831))) (node (node (lf 7896026202252887867526) (lf 1008922877850550356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 1135039058768003184) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 936846588423585804) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 945857082320977976) (lf 3490079) (lf 3490079))) (node (node (lf 125905424130181) (lf 7895981161854204739600) (lf 125905424130181) (lf 125905424130181)) (node (lf 1495245658788495372) (lf 9298240000213807661152) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16175194343) (lf 801730897652367396) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 990899677409542212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 878301993096364056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 9297996766251510611992) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 1044950569250971730) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 828755793683021866) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26939175854093) (lf 1080958476085461027) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986125593821334) (lf 1080980466318344220) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827031) (lf 8560172030501967134728) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 127557308317744) (lf 8658067569) (lf 8658067569))) (node (node (lf 85232590957988797898440714) (lf 1135030264486920288) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12027664488512300269574) (lf 9297978762848117375020) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 76973062193164) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 1098992670636671032) (lf 3309867) (lf 3309867))) (node (node (lf 6715398561535624495238) (lf 9297978747454954586128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125265038) (lf 801717705861644300) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323209264) (lf 990882084149493796) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3342697) (lf 1044949476316086346) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 9003002015344788996178) (lf 1204357)) (node (lf 1400875) (lf 963853888912588824) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 114360350138406) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 114360216027172) (lf 2007157) (lf 2007157))) (node (node (lf 2885902347) (lf 95668450738204) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 9298239960631389061144) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 6567779555349635563528) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 990906278640058410) (lf 16980599019) (lf 16980599019))) (node (node (lf 679955) (lf 878304194132918326) (lf 679955) (lf 679955)) (node (lf 94905178124558541550665754) (lf 963864889532268588) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 7231862344203410636812) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 1098976173398392882) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 92368640638992) (lf 1826977) (lf 1826977)) (node (lf 1613961) (lf 9298167914032467279916) (lf 1613961) (lf 1613961)) (node (lf 9150666052579048063144) (lf 945870280353005580) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260741) (lf 13959528508) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 878296495001272336) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 7600833261072361553944) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 111057050353724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 1098969576328527910) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946296333) (lf 138551552344092) (lf 1946296333) (lf 1946296333)) (node (lf 417829) (lf 963864884028997660) (lf 417829) (lf 417829)) (node (lf 6241869909) (lf 882780298319101960) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792886373586534460) (lf 101162317971504) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237015) (lf 1116999922454822970) (lf 1237015) (lf 1237015)) (node (lf 68723570745373) (lf 963886879764824148) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258181) (lf 765688909715030028) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 1044949474705473586) (lf 3522833) (lf 3522833))) (node (node (lf 1843361) (lf 837761899331797008) (lf 1843361) (lf 1843361)) (node (lf 1053962173196812426) (lf 9298122883533751631926) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389533805) (lf 765702100633337892) (lf 8389533805) (lf 8389533805)) (node (lf 3162451) (lf 7748542345840383574084) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 83567380234264) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 9297942723055982067736) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832804037) (lf 1044943972181205062) (lf 14832804037) (lf 14832804037)) (node (lf 16577650871) (lf 8117459196424061763622) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 138551552704636) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730988573316399126) (lf 1008906378532012060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103322218709) (lf 9002839845076273135624) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138689183988937637950) (lf 107759387836464) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598984) (lf 981902379597906006) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1663171) (lf 7822203208151649861676) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 7231952416195958210572) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 7305793459875714990136) (lf 3227941) (lf 3227941))) (node (node (lf 1026913085091496068) (lf 9150359758868735950864) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 765686709819359240) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 8117369123332002562084) (lf 16040943791) (lf 16040943791)) (node (lf 3473761) (lf 1098986069003436100) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1188963496839159812) (lf 954870333587488792) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 91277957943850287122137102) (lf 9298086838244058185752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101255833) (lf 120953527591004) (lf 15101255833) (lf 15101255833)) (node (lf 141303956283577) (lf 1044928579018031146) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10035172900632860393480) (lf 1116987276527599660) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136281) (lf 1080981565829988380) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401457348640) (lf 8117477194329896861704) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8657969249) (lf 115455969345584) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 1135039060579942512) (lf 14698111115) (lf 14698111115)) (node (lf 13893165191) (lf 9297996777246626889772) (lf 13893165191) (lf 13893165191)) (node (lf 1621357445551800420) (lf 936856484028383244) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211569) (lf 114362363183164) (lf 3211569) (lf 3211569))) (node (node (lf 8486322024707295297670) (lf 7896134284241535614992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448465) (lf 891789698409218060) (lf 14027448465) (lf 14027448465)) (node (lf 140753663541456) (lf 7453367401470543560740) (lf 140753663541456) (lf 140753663541456)) (node (lf 3506545) (lf 8560280153176907939914) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1098999263142969436) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 1116976278524887064) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222074355730) (lf 945849386612178986) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389599349) (lf 8560280132286187012132) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403029131) (lf 107214866432028) (lf 10403029131) (lf 10403029131)) (node (lf 837769598262853778) (lf 102265856147484) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139083) (lf 936838891573641224) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 1044928579286925354) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 981891933365026870) (lf 12013756563) (lf 12013756563)) (node (lf 137451504287914) (lf 1116987276863143980) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990887) (lf 738667311950757900) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8560172053591711318066) (lf 3350935) (lf 3350935))) (node (node (lf 999887088542466190) (lf 837748699420655632) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15638077577) (lf 7822239238048180518958) (lf 15638077577) (lf 15638077577)) (node (lf 8255266891) (lf 1098992667683880972) (lf 8255266891) (lf 8255266891)) (node (lf 3211591) (lf 1044956066809086012) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 837759150552727568) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 8264916047727113371672) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933445) (lf 891820484734795844) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982748884) (lf 891803990382575654) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 95117487743115) (lf 107213927809068) (lf 95117487743115) (lf 95117487743115)) (node (lf 499769) (lf 1135001672419213340) (lf 499769) (lf 499769)) (node (lf 6510321749) (lf 1098953083654111240) (lf 6510321749) (lf 6510321749)) (node (lf 140754468946164) (lf 111055640952880) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5838659603) (lf 963883583041880142) (lf 5838659603) (lf 5838659603)) (node (lf 1507488) (lf 1117009267095699540) (lf 1507488) (lf 1507488)) (node (lf 7315693605) (lf 882782497342357516) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 990889781804892210) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 1080956279210246160) (lf 1351843) (lf 1351843)) (node (lf 5033730061) (lf 9298276008120105762874) (lf 5033730061) (lf 5033730061)) (node (lf 110016824881924623630630956) (lf 90163980402724) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359063) (lf 9002920942854914785348) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 774708756306296856) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 8855256894083166552088) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364932) (lf 111057922941002) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528306077753) (lf 990906278371622950) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956871) (lf 837764099630121004) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 1008908577555300380) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944788) (lf 114358336585736) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105567) (lf 1098987168514752560) (lf 2105567) (lf 2105567))) (node (node (lf 12416393353) (lf 1135024766928781398) (lf 12416393353) (lf 12416393353)) (node (lf 5704818693) (lf 6863008545114027376684) (lf 5704818693) (lf 5704818693)) (node (lf 16577798375) (lf 8560117989505461846028) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 882806689282687032) (lf 3162407) (lf 3162407))) (node (node (lf 10847144907794593103878) (lf 8264925050528321617936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912858300615) (lf 114358336872456) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855513644349823500462) (lf 828752495416639524) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162467) (lf 1044949476047650886) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11342520455) (lf 1008913529116033048) (lf 11342520455) (lf 11342520455)) (node (lf 96218677297294) (lf 8855392002071987912728) (lf 96218677297294) (lf 96218677297294)) (node (lf 2040021) (lf 134148204101727) (lf 2040021) (lf 2040021)) (node (lf 141303956185273) (lf 9002812842170206535722) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10035244966473436856328) (lf 1135001672419401772) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16711622839) (lf 1135026961187029020) (lf 16711622839) (lf 16711622839)) (node (lf 15101305041) (lf 1044949471886901256) (lf 15101305041) (lf 15101305041)) (node (lf 2105597) (lf 1098999263142838320) (lf 2105597) (lf 2105597))) (node (node (lf 6241624093) (lf 6346364587667236257808) (lf 6241624093) (lf 6241624093)) (node (lf 14027382981) (lf 8265096202707324796972) (lf 14027382981) (lf 14027382981)) (node (lf 136905372803303) (lf 9002893890470824935436) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 107759387836476) (lf 3424567) (lf 3424567))) (node (node (lf 101716168335497) (lf 8855446040869469945872) (lf 101716168335497) (lf 101716168335497)) (node (lf 16175079633) (lf 990868890211549196) (lf 16175079633) (lf 16175079633)) (node (lf 7852679251) (lf 8560172045895129923620) (lf 7852679251) (lf 7852679251)) (node (lf 3424633) (lf 9003056054142271029322) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597579) (lf 117660831105059) (lf 1597579) (lf 1597579)) (node (lf 102815948431499) (lf 837761899868667928) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361361107) (lf 882803389875388466) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028083) (lf 1098968476817391652) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 119859854393372) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 123156577386524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 747672308155727880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 882803388063301680) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 204819) (lf 1116999922186387510) (lf 204819) (lf 204819)) (node (lf 4094124077) (lf 1080959579355742254) (lf 4094124077) (lf 4094124077)) (node (lf 1925315) (lf 936839991353720844) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 936857586090164274) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 981863889643995152) (lf 6509830173) (lf 6509830173)) (node (lf 6107553867) (lf 8265096203806836424750) (lf 6107553867) (lf 6107553867)) (node (lf 16040943787) (lf 990868891083964428) (lf 16040943787) (lf 16040943787)) (node (lf 3293515) (lf 1099005860212703292) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 963877532305375248) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 6715398552731947221016) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852499029) (lf 1044942872669577284) (lf 7852499029) (lf 7852499029)) (node (lf 7986896951) (lf 91266713354278) (lf 7986896951) (lf 7986896951))) (node (node (lf 774698310208405636) (lf 107214867333178) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 958521) (lf 1080959575597105180) (lf 958521) (lf 958521)) (node (lf 6510321693) (lf 801715507710803976) (lf 6510321693) (lf 6510321693)) (node (lf 140754468896988) (lf 127550328635440) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 14429642899) (lf 14429642899)) (node (lf 17181376672) (lf 1080987067146436704) (lf 17181376672) (lf 17181376672)) (node (lf 16443580645) (lf 990868890009862156) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 882806686598266936) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 6715389541134645952528) (lf 1351717) (lf 1351717)) (node (lf 7315628101) (lf 9298167936022699835476) (lf 7315628101) (lf 7315628101)) (node (lf 7584211023) (lf 1044925280483147812) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 1098992671441977412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7305658333200028598407) (lf 783709902542848024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611226276) (lf 7822257240352062128152) (lf 11611226276) (lf 11611226276)) (node (lf 103367511432038389123694614) (lf 127557308317791) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466164280) (lf 990883184735125542) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745222791) (lf 963877534184423468) (lf 11745222791) (lf 11745222791)) (node (lf 828762948696850582) (lf 1008919572671741980) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778327) (lf 1098953083654209544) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 111057922768944) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 1135026965952036954) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 8043600165833586163756) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 909804095509331980) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 909828287046959160) (lf 3326247) (lf 3326247))) (node (node (lf 127005338443943) (lf 7896026197850478526480) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717199) (lf 74774039224328) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926084186161) (lf 9002839860469435924516) (lf 70926084186161) (lf 70926084186161)) (node (lf 3342691) (lf 9003002008747719229510) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11342520453) (lf 1080971123154092056) (lf 11342520453) (lf 11342520453)) (node (lf 26941189365777) (lf 8855401009271242670104) (lf 26941189365777) (lf 26941189365777)) (node (lf 2039961) (lf 630578718649188360) (lf 2039961) (lf 2039961)) (node (lf 2056315) (lf 114360618287146) (lf 2056315) (lf 2056315))) (node (node (lf 114908697043081) (lf 837765199141748782) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 1117024657037197340) (lf 16711622809) (lf 16711622809)) (node (lf 123709890896033) (lf 990866692060708872) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105585) (lf 828760191998033970) (lf 2105585) (lf 2105585))) (node (node (lf 270351) (lf 7600743184681767469072) (lf 270351) (lf 270351)) (node (lf 15638077639) (lf 8265105209906579554348) (lf 15638077639) (lf 15638077639)) (node (lf 136905372803301) (lf 8560181039900245147660) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 114362765885500) (lf 3391803) (lf 3391803))) (node (node (lf 128104447385737) (lf 9298275985030361579536) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080987069898670224) (lf 882795693293994020) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16443662547) (lf 9002902910864219226148) (lf 16443662547) (lf 16443662547)) (node (lf 3187075) (lf 1098993771758911570) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p28236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8be0dd822e86eb0d341ba43ad869e0eb21d7c34f075d10b61a8842c89471394251449f89ca127a24ec4e50939128627284a089c7138c28050e1869a441286ac35121a9430e0dd90c28a4b149487041cf836e073a831c1bd20c5445629f862ea2270e1c08447318f9a1fe4398511183ce07b42ae827aa21f00d41ac510d8a7e163c885c5170c5d1dde3fc8776a213172c2f54e5d834e041a723ce471cb9441e0d4833ca20b01742b18374a207037c06e802286b30d0c1ac51018026144406250ff9d7a05cc69f442b86a210aa723c4390882391a86bc1b70076435c28580c4a1fb10e47e047b98dda137c87d84030f7a1efc40888070f921ee4278817d08b51cfe3c3873ea1f705943458403091943e60d38158a1ef1a4c18b44f589b613d287ac5c70b8a149a879c7cd0fef1fe43fb50f189b6067c25d84f0a1df15642c750ed876a0f0c6c647698a921da2875cfc9086e403a215c60b085543a637986b69cbb397421b8e4c9f2b3e5421b8f789de33b4421b8ef08857046c21550e78de641ac8698526a1cb02bc4c550e3869e169429350e18a3200640f650df831206440ac50dd8076014c04350db80860d7286cc0130032021a86bc05303d9435627284e7084d434e2b0855d0dc1434612782591a15433e3498318a0d71bcc835433b8dee0cea866c3510855432e03590c98fca1c8e3e38722a18f033413750c58d260c6a861c5a5014a08b2860c6e50c2e1aaa85fd0bf1a5e34a411c8d669a5f407411a8d2ea17f349469a82431a853c061268f00a17b14bc2b850bb84f242e62e985cf0a4d085e0da808b042d42d650b898b015a28ea6c3cd87216a35c41da8d9ea16b361c85a83b31ae942de2978358a16b0ee46c3cd8b1b0e0efc6b643bb87760edc7e350b38bfa180418b50b1836a024c10b47918f8e1e420e7c5490086073a857c5470c5d419601f81c883a300fc0e847db88a218c23b4c04301891d961df83c119151c662b187188e571c04832463f8dee1aea09ac1a50dde136c2e08335019a0c0c3e487cf10221fb43a08769101e1cac3f590a904de03cc07a85e50bce083c2a8804d011600942ca852b042e1d9c3b287c70fe61c443ed875b001214240ec81350c7e061c367815b0cfe0c6a856c701215706bc19e50a98b820cd414180cd04d9429e06c8104a14b1bdc19e50a389b61bbc27950a183560cf233bc1ad210d19a633486770dc1427e0498214a13b16cc2d78b8e8a77427429d85371f9d42766fc85331bf5426e84d8fbd0a72402a84dc5330a6a3efa84cc11b085d0b2e19982caa12f1c7c3c55095869a015c0708374a1270b4438c5091807e0312847c09b075542364088768a1171f2c39cc8070e711a36347868d0a4d42260d5908781b2041a0e6c59d0bad03160db81cc8183030400680c483d706e40f5508581360eb238cc1b90e31420e77483b51db1420637d82f7067d360e6c18fbd20f23eb26c1cd83076e0ed46ca4d839fd20f0c6c14ced99f20ed4676507f8a7e19cc2c7507d869a06ac083805701b60dd2084c1ab021141ee0b0848ea0f30ef41da8d6e87cb13a407083e4a0ef026c1d750758d2a107c24f5073a0e63ef41e08d94a0e70efc1e28d6ea0e3364480183c31f711f463e987d0a0df06ac083506d8d160594187506b8b8a1b82834c4e50d361b82833c6270d7141960d7833ea0c7182c08d829aa0c3036482fc1ab020541762a9805106d5416e0e0905980d2415e3a6871f90021c7a82ac5cb0bdd414e07f80bca0a30524035504f8e0a1e223f4c7f30fd14136327814505c5412e304869b053919b60cf818709e21d0440887c88ccb199433686e0a09317242f75047831a062c13e86dd05c941162e5827ca0871a4424f50418a86072a81fc099017517ce1a7903e8bdb17b436a85f2a07f169405283aca07b3d2c0f88e3ea077141c2b747e3870e3ba23abc7e30ead0f962ea83e48d7f13a42ea83e88d7b1af436886be8ebf13a41f247178e2e1d7a3ccc7c70f311e763da8ec48f2b1ffc3ce47058e0a1e5281cc1b7039d001600280010aa2075a81bc7950fc71ffc3f047a58fda1e923b0c7ff0ec11ed61dc8eca8e1f1c3c3da479f8a9e0da2384c7090fc51e5e38487968eb320043ac47138e261e7a81ac75910021d8a819c6eb0cb940c63ff8756a05f1fcc3b2502d836e0742815c5510ae140a607b90278f9e05063f6872a827f04fc0a18022827b050409e80229ebf139406d80d70046108424f849d0b420eb238dc5b501620f2a38cc05d03d901ee2e086ef09ba03340d284f30f921f3c38d87190f7a1cac3f5848f01e60ef42f2407380e601ec0114637843609ea318c6370a1e18c27a8cf451a4a095c7384f45849609241198d2e9b5b342c6e082451b593c0612882371d0937661df8cf49b8b37147af83c31ea137161de83b71ead358e1e18f6c85530aa46b383c11f310aa61e183bf1ac507060d881c0854f06e428b829503dd0a8e15482a71b890a866ec82a305420ad46e642a39e0e0a8c6f242a7854e37b41518f0e85530aa415c82a1056a3752153c2a7057a371a6e2cf0105530aa415682c31b890aa66ef82a91e053c066eb8eff05623d326eccf011bb20aa47a2502580aa01640cb502383e20992810c6d70da205c424f501f80820d7263cc027005a00cc63c501d84b2093c1218d24a037090c12782551b59) (ReplayFast.packedGroup 6 0x44148e5d1170d55203e26f83310c820a44165877b101d2e7606780cd1739446e374911a83c709f40ee81e306014726881827ca38f0d441a7849ca38b038413e51c38c820b2a8e0c16b032d45a6179833f0da61b548b4473f8e7e05ea88cc5b1050a1ba485891191a5f1f3c3658d2e89e7130427951bf8e1214228b4c1db04fa0654172502182e245a4810511d81c244728dec06103a646ee2b3820aa3731c0427151b7a22e44128dac193020d46ce2d2875ea363035408251af82e20c628d6d0831d8d46ae286851d0c6546a62a381caa34f07240e5800d0a1a08aa149c21f052546963dd87cca3471efc3e551a1819e03ca8b6c5470c65457e8af83588e5f033c397480d901a086419e8189031a45b28cfc18d06791ede3db87c909e90a4e1498022a33b1f44882519b8dfe42828ccc21921890c460af83270621465e0d590a485b30b6414d519582821d0a3d4c7bf0f51461e2e080cd0f921f3c84681410fd642a48c380f2a3271b4c36c86baa3230edc76746478c8e1b828c7c39f231b170c1e9518b8c0a1b828c4c6ff0679461e12285e4a30b15c48c1c7090e99460636a827ca2ff168c117517d8b5e45e28bdc69109961aea8bcc0cd0b821cba8bbc6f322eb162c8845173a0c6128a8b8c6e9220945be37b9106901b086436886d50636064c4064135850604d28b6c80d0db60c6a188c683062145ae2519169a0c60c628b3c70122a51cc627a8731029d446637791192161459603081d3040d458e13b827d0b9e08b28b0c15f02f61ce43e584eea2bf1d543c9515d832a05628adc68b073e123a8acc13d05c9455e06983d4a2ab1a6c251515383520bec19f5151833e0a1405690b10d8a1f3c0c1814101e5453e05c80b70045453625184a1083213628a5c00f0535452606b8106a28f0eb46c1480d843209ea33bc0830ced1cfe39f880ca28b162c2f6514382ca1a2c188514182ca123a89fc05303d544f62ac81eaa26716fc1e95125870a041a362c19f226517a689285e48bc717a436285e2a277067c88251398fa213d289bc0d904f544d601d9038a26742c4845817aa2631f443b5512f82be05ea896c09b018544ae0bd9129a1164412893c03b21f5449689084f4a24705843408403091944863e887eea23f172c13d511d8baa09ea3c7c70f0f1d446e88291198d5a445e3f987caa2231e443a250fb8a8640e2873c7d70f91434638a87c8a0530694058902922091fc638887448e5f03cc2f2872f0fe1431e2e483e6a16f02ec84fc015010d41ee34087aca0e717242f8507180760722835c6e909824412833c27d208a174c2c74e6f9a823be41228e6e9ebf037413b4d2f8fd6179240dc7830fa9206608d860b0539205e0dc90e6902b03547af466d89b619b203dc4a900f5204e0dc91108f7318ec3dc48118052416a403c24d1a5d13c637684f0900b41cc838480189ba43ea1ddc3bd07751ffe01590b68ff31a3c835425584aa43423f6c335218d1f4e2cd909e8f8f1bfc2f747ad89ba41ea3cfc3450f3d1e1e378906684db0cd41364215836a08521d2c34707490d961a2836486d70d141b542cd86660b320ecc1b303b1075e0d981d683ab06cc0ea426f866a09ba167c333059d0c36198830c84e30cd41384213836a084a209c34908250d9e1a2836686d30d141b4440f8692103a20bc349082d10461a4841089171374245448f89ba123a1e9c4e107a51d063c387408f071e1c3c1477b8f0e1dea397c7870e5d061e3e981868e7b1f4c39e47858fa61eb2396c7d30e591cce3e9873280131e1400447558f0a1d52392c7850e491c463e387108fd71fb43f547ab8fda1eaa3ddc7f90f751fce40388048f7f201c3df47a3900e1e8a3bfc8070efd1f5e40887d68e2b204438a47bd90221ef23dbc8110f6d1e9e40887a68efb20443be477590221dd20b3c7f302cd1f163f987c48ee31fcc3b847298fe61ca23b7c8010edd1d263ff87488e071ffc38147af8ffe1eba367c8170d9d203e40d86ce8fbf204c36747dd90321b3a3ecc8150d9d1f5e40786ce8a131f6428447498fae14223a3c7df0a111d163ee8508830f1d1c0c347438e8a061a3a0c749030d1cd63a181868e2b1d040c341678e6a059a004c71500111c4638880088e1b1c34004470b8e160022383c70700111c0e381800889e7067c26d84f30f96201c0af88050d061aac3e488110efa0acc187430b86620c2a187c331061d0c461988310891b1374246445b89be116a22fc4df08bd117626f845c87a313841e843d589c20f5220ac3490829441626d84f089db136c27644ef89b613ba86bc1f321ad410e2729042a1bb07cc86e501f8696407a86dc34b21b5438e0dd90e2a127158c84941d1836e0742832c1b720c942c60d290a2a14f166c85850998356429a847c34f211d42163059098a0ef0d3c83b504b837a412a836c33120d941060db9040a0eb0d3c842505d868a4172280c4e520e907260db81c8839706dc0e543e989d20fa2113c1bb044d08ae0dd822a845306ec114449b89ca126a1aec34b06b90ec61a783b087570d3c1d543a9869e0ea21f1c4e907c50f8627483e087cf13a41f3442786a2109a0f6c1b903d907a60dc81e883df06e40f7422d837608b214bc1bd052d0a6e0de829a885f0d44217442986a210a20f3c1b903cd119e2738466853f06f414f4299837a0a6214ec1bd0539)) (q (ReplayFast.packedGroup 6 0x12c489144f189b613c29a2c24526893e0e3278f82a69700a495c5233864e48ca3ffc3430ffd1f4e0da87d2a24f07fc89343f581b60fd29a4c27f11654d1e2ee8b14a68b022c2ca8214a68712441d75341a2c6089a99fc5550aae1b82165c63d05954cf610c92caa677026404a827aa67344148e883d4a66f1bbc2d7921f23b94cd600d800f020202f2999c6dd0db6183487a405780ae065a998c55103ad4cbe15782c71e654cb615782c71e45482e15782c71e7513a627480db032d3e0e223920a90e712b4882487190e221cc2934f6d9eda0efc1da8f829edb3dcc1dc8f6ca657285c0948ae8a653382c1639004a64f173429351e7850603348f390b0a64b16c437385e4a647033c2df83d4a643028c98fc499075d4c7604c822c8d6b1b5436d86b4a38313948e052c58df64b1298dc4a921614c660b09314a62f468c2775231834a48c298ac19f02f54c4e37692088f6f1bb40d187b724494c4630092a4a61f1804317530d88a2134a985c47f0c654c262a381f120714a562a39294a60f1e643a9526b804e49aa982c78906b14c0e01c809920a54c060f881cea5ff08340f652fd83ae4bee818871ca5f306d411a82690fa54bde04c822aa5eb1c943cd52f385a20a6292ec1b50a564972978d1bf0ad9435622390d4a5df03941ff529f84d24a7a976c2d103cd4bae0268810a5d300bc29882490381436e2a490daa5cf154402681d6881b1c0c2068748a24344842f250a7860a429a972c547007640b2971c60125290da6028855306d11c36387870ca5c3068c376910525bf43cc330417982f22ada1d8c0a50b4a0ec296ec60105394b6e22886b6a5b31fdc33052d78a8e074296aca8b0c2e2a22969d1210bcd4b4682b806e8e5f1e4c392872f24dd4b3e13481d68daf1b5c0c7833ca1ab17fc86a508586a2421294bc56f252e01a2397c78b0e121e4c39287890e0a153c956804f0ade01a42df828503421cba966c6e90d5d4b2e34d817106354b2625e865d258f43cc88252c583520bfc19f52c3837206dc10252c189b612e430a84f1257f43cc32e5277822a49da153c2d1054e0a6a95ec05103ad1dfe3ef877f061d323e15982c7191d4aee348849aa57314c40e052b7870e17b295ac22b256714540f552b18b4a0eba957d18303814ab62a7804f06d14aae16881eca5531a4c35b47478aa2478238bc7170e8d4a9e94c81c08eb31d6438352a585a20a6a951c0a3014a0c6a950c64f24154a7e0eb828b253b1dc43ad529b8036030a94cc7590e994a5e14181d6a50b1c8c94252958cea18ca949c7170f254a4626b847509a94a3e81881d6a51b003c945c01b01794a260269096a50f09a41445285809a01aa941c25703814a0603490c90add49fe3f0856ea4fb153c2b7527b8bfe433293cc51d045d457e01b915f0381425e0158359212e01a293bc447219949d622184a0a4e71ddc39a52718922109a937c04f00d549b628e862ea4d7013c0a6806aa4d30a6414b851724cf005c0f75265813208ba931c51503dd49862d280a5045d497e2ee856ea4bb16543a4525ba19a003c1ae5139a2721de203dc1650d1601ea82bd057038149663cb8706a4af158c02e81eea4ab005405e43658a9e0d92929c49120ed494622083588fd315143f4524f8bfe18b23f4c455203d16de3f485b6a49b180414c524b8a7e18ca924c54f009e0daa923c54f2179491601d91d98a8e40e2863c5c123b10fd61fa90c6a4870cc434187d6a48306ec0dc8278a3171bfc8a946fd8df216242f546098c12462a31bc6830d59138e01191030c6d01ee141807a835b1bf40d683fd09c548fe311862b217148f613d827d043a077c293518d81a6463291dc6d30dba17aa91cc63b02661172835c4ab0d021ba40cf906b065a472a8e9c1a5019e474c27a523783520cda91ac1710d36127a8e6c6e92399057606a80d7004501e603c8071004502ae055815d02f548ce0af8683061d46e60d791b8a4631ba42559104a45f12a41cf8fe4a34306948d0522d8c8204e4166522b8356487617e921ca4530cbc1938b6ca44f13040bd5225826618ec22d522383560cda910c53d06b1487e88b86aea43b1bec19f521b89ea1dee909877b0fa9486600580c2a42f026406152118c7a0bbc32d509da42242745c54ff185de3fc290acb6324270bbc098863d0599484684e85b5178d483e22584a2a41b16c4357520b828a119a904c63b0cb9481e098813316b93fc609891f88233361c1dd8fb107863fc208ac119022a065a902c5b30b5e2e5257bc4bd097e12a457b5203947a16bc51c52018b6a16cc54751ff897a12fc50c51fd897a12fc25b8aeaa3f741841ca9098a3f31bb4398c1a30e6147de005801501850b6615382d8a36708ac2e691b2a3eb175407083e6a3e736dc69a823d1cd1470e09c91c2a3e31a2c8a051ef8c0218ca697c4c70b5e1b9c0cf906b1a5e446a8bec19d0dce02bc8be51eb815e47aa8f6c0cf23d706748f4d06b23cf409c07951e5827219040c38779059540863689020a32b465407951e3807202ea868c4db0266434427a51d5a3aa05ac14b51e1809a07628e2c5d52389475683191d50531477e1be83e8a3bb067c83551db8d021ab28ecc2830bc9475e25e84c715f54756304849ea0971b6482582e2a3a70f4c8e8c7ab0f9d337e7618d6901d6337a407c139101d473e1428b16a39b) (ReplayFast.packedGroup 6 0x6240d580bb22960c625a6c6db0daa1adc2a181c7169a093411a8da31d2e0cf40d5903e969b150c0fd8d03038e07c436a833d03562d3481f8da301d62744688c32d13212d360c681891cc61b6c13b8e97063609a45a6832316a923ae36d86d50d6e0c14309935d060a23ac3094d0f873e2c42475c6db0daa1adc9b746139f3a150c6f545ab8daa0ce2182c6d5060a0ce21efc2750bad0c162b3850d060a36ac1ef824f047216ac9b18daf013208ac13a820723c637922d5cdab060a0f7c12782510a1a1b6c2a481f1038e16ac309937926ee239e6af83b51ab9184e9be93508b5708e412782510a1a16ac93b8f5f076a357c98e8e7c8b5739ec98e8d5c87bf17742b3850d07be184c2d585450e2e4d549a6820711ce23ac9bc8d111bde0ef46874d1187860ed468848eb9be20f0c68948e78db600e49bd8099232e02fa2d5c6130ace143436d86d50d6e152c5c985ab0d4238449bc8e09077a3464020937b1cca02648f182068c27143430985451d321c5e6f083c3076a34346f1936d1bc9184e2b386db0daa1adc2a58b93245216ae6f6869f0c3a379c2278b7887bf177447388eb0a1a14a436d86d50a92151c0f881fb26ca1adc5c985ab0c264d5c81e92a326f20eb438b85d507be46ca81ec5290bba23ac47386db0daa1adc5c985ab0c264d5c7af903c8c273de471a86130c2e154497853578b560ed471c8f890aa2184c8df925ea07b14342948717263a430c6c147178b56177447388eb19ae38ec7c88e7f009a154430982690e2e4cc26d5c3050ace14346d5903d0a8e37ac9b182351b6202641158275040e00e404180bea07b36ac18285670db61b5435b903d1bd64d8c2a58235008249fe90b8db0a07b14342a481f103f6071c81e927f26f24ddc9a3824d26ce348c6ba8c8b050a0a049b95347a68e3dda93fc5491f1e4d9c14282811f7a33e49b98e5aa07b07ec0f8854905d2143493b903d049a08d49b38285050249fc98e8d231aea4dcc645527f9c423a2c9b98ca6a07b152428685291eee40f466e93690aa23a14134927f26c149de93b931d26a136ae18285671b564d5c9a68207072a383a9a6c50f0a1a142c36d934d05a20a6c00b816903de09d418d53579b56159c7079357072a081a9abcdeb0a1e4bcc1558dd2a69f0cb45554e99a69e2db2732c6db00824d5c9bd4dab838e15242a381f103f636ac7328e990db61b5435b937526ee14349bc82c526fd4e2630e861b17294e160c4819302054e0685683fea6ff3f3c7fc83b71b4d4dde36d937ca6eb1434294900b19f23ef402693751b2a0424075937713a14dd69ba937a9d334dfc7af938127063a649c283b7270f0b147e75385858a369a9c1c2c51a0d3d7e286850b07b2430c2eb8f5f07593a66286931d26da4e049c182c51d314e0e13492f9206a4b9a9c0c2c51ff14dfe162900a9ccb0b14732537da42e4dee18d816d018536ae0e381fb0a920ba47bb903d19ba36ac7c753778c3a425a6d5c50d1b563a149b493791f0e0edc6b39375813208ac05f826701ca4dca9b4d31d21864d1e6b383b71f0d36ae134936126e61d6c07280eb205e359c3e980bf01363e1a182d347060a17746d5534f86422aca6d5c50d0db61b549b58b150d6e4d8c12782390a8a37846d783b5263a378c9bc8de4860b4d1c7078deb0a1a14a436d86d5060a4d8c11a8db1269e02646d5822b0aa2099c9b486b70a8a37e48f18c9b25ce49fe9b99031050a49fa9b9c02b009a4b9c97dd2fb00d14da69a3935d1bd50c169a38e0f1bd6143436d86d526e61adc3158545161a37e41ab83051b564da4584937526f2381c1db8d1701324ddc64d91e381fe478a9bcc6db07b24a8c1d65377809a0264115826725ce1d74391806901ca03029bacdab1b620c6c134819304ee2c129b4c32115250c166f5850f0a1a1b6c9a78db126d24d2458483051ba54dce9a3936f1bd54dc607589a8a6d74dc458a5347a6d6177436d86d50a8e1adc9a393718b6a2d1a9b6c3d920e94dae36d86d50a8e1adc9b6936b26bb4d9c36a935ca6d7151c2a485291f1e3ddc7d0803508820d643c4878b20621c249b58e3f0aa24d84140856ea6db1b6c36a85470d6e4db49b7cb19065a2a4a9b6cf8f162a15247bb850b0a8e3e8401a852908820d643c490310a1a4dac71f936104ce0a0c2eb83ef13514dae2a38fa126d64d241598f0ca6d7143c28686db269e4da69a6831b05a2045c14d536786560ca458053658db61b542a386b726ab4d545c95363a6c6093c1268d16a6c734341288deaa6c34b9c9988cdd00a20e047be534f8a1a142c9a7535f968e0cbc550535d850a0cf40d589bb065e263a9adc17315254d660c4833ca6af09d497b5355865a2aca94bc04d0f121e4c3c590310e4a1c2494b5353850615ba9a8d351049e09346ca53519ac209447c7534f84ea07ac00a822aa69b1b6c18b831904ea02841155229956648a45c953498a1e142c16892ab002e0a7a93bd277049e08d474952779f1e08e473f48158326205286ad0d524ed138e92084e2a47b42e491e51e589be4792868c1a321a1078e06f81e2a2f30a0c8bc5187850a461a960c6e52581497e295925e85b3016416c520d8dce4832913c19f244d13ce19184f290534d244144873833e21ca8f3c1a523cd4c662569318a50700bc941518f8a5e443a8adc0d3231d448e0b2915a8963))) (q (q (ReplayFast.packedGroup 6 0x22c283821486f70ba417982fd16c62e44978937686d309a472d40e7828a0b9206ed3650daa037419c86d522a617540738061079e161429481f705e60bf474c8d150b320dec2ee8e591b264a0c3a5870506d20ef47eb83dd1fcd16661f5937d050625dc7f889ca86f714a46ca802f03821d2c38283cf1cb60da41c28fd881cf0f3c2c281bf0a1e14a4285820d040e0ba417982fd03a607bc74c8d15002e0dbc375829b06f6039c3cd8c790eaa07021bdc63d0a960e6c30783eb0cba1fec3fa87d10eea0b34909817d09ea28da073c545191e482c956932c81bb161428685290a16175c133861301ba177407381f704ea1cac1bd92830e961d849a283ff1d210dee1ff8d9281cf14a407392830e961d84818934506f60e041c583c31c924af47d4437b9cb23a4495e85f31fae3f9c1bd907881cf14a46c98d2107020e2c6bf928f25324af206ec6130a1a142c2eb82670b0a1b540df85290b720374102872b067e09d40cc938f005e07043a5874f0e9a1d843b88709050e039c1ff90071a12318c6308e930bc2022c3e982150a0e16642b886550fba1f443c284f507a62dc206ec2670b0a14a40fb8c89005e03741c0939081bb14a40e0874b2062099c8038e5b1bfe3f641bd914701ba09dc652c5f31b0532262948da31a4636541c0838b1b0235d49538dfe8c27143428585d704ce16140df8529040e09d430985dd19121d2c3a787610ee2329469685951b11184e286850b0bae099c294938d03821d3c3b882872702184a9c9d21316b1451e2869146994b099c13a8287268a03ac652539183821d2c818939127260e5480353939bfe0e5472d5391872a3f629c7c3951b294a3e0e09283006e35ca73ed28f0e9532260e09283005232226c4d3450fa6085473e8d88a71b00a40178c8aa7170a243b7874d26f14df65158ff116a1049e31e8131024d4dee36d86d50d7516de2db874ea54f00dc9535027a04e03ba95ec55325794dbe14783189feb3fd46d183b71f954d7636a90a126dd323e0df8c8f055e330239ec6d521411cee30b86e70e761cf43fb880b21821abc364935ca6f300cc0e0536f82f203049b75377a15a2e2a9bac47d16254dc60918a1aa6df1b5419e81a926ca4da650d936782462a4a9b2c247049609246b353618982477488b920ca6bb177432d49b393662c329adc98f050a2a4a873cb1f21ce2c52870c6e909e54256870909504ed4d5e4f282851cc94d560b48072a6a32ea413f89fc93cb279417882ed12f527964f282eb13153d8e4dc82851689399673282f105da295a732cbb105d62a324d9c285136534267b285dd1ec51cce3998d089bff01449984dc99bfe0acc6e440bf813602fa58fcb1f050a0a044d54e199c1e09446894e0783f641c2681cd031c0e37e41d98e189a2f01740f54d099b6208dc68b4c9d81ba39923abc55125ce1d5c2b7473384a208e4684470b991e32720a7c617029d059e31e861b029f4afc27a41278c2e1b9406784e1034219743fd87f50e661e140c392430fae053c1e9810b01221a04091812700c6059c3854b1f936e09fc58f534d82462bfc9788ad0a5fb278c978c1a30c7a04c437684f50f9a4b663bb87f725b1203e341880ea5b30b2c159865ca53b17747de5277a5fa01a2914c2910595485637286170cb9484668980eb192d473e37681a309e946ce949918ea06b1e143fd41d7a06a075a82ec75d0f32417289cc1d7253a0a1a873c9a905062c1281ece0f0bba38327afc977050628aa74ccb4b050626fa741c04f212d32560138c949cfb02241d6478d8ee21e32732c09904ed385e8e789ce9c1318f432e4e0383a6076c90a4df58aa215ba6f7c195020536ae86480689b4b06ac19f4d5f8baa0ffa68cc68b21cd34564e78b5385062d4a309cd9501d633e22efc3ef020d15065be861716f50c1623b8b0c82f31b54182861302f20ce20e3c14503b60b920bcc1c70a8e14fc6f4824f0daa15042ef82fd05f60cf40d580c11a2a05e43ed862b02e632665018b4d82522ab20bccde90db61b5435d81791c2d1c5e1ec85f28bbf071c2a0853f0a8e37a41278b19232e03049ad8d148a8314fc2a38de90d3a1a9470b854105fa1f6a2a0c5470a7e37a4706824f0daa0cf40d580c11a2a4dc41ca8c98838f1b6c36a86b7038e150412787170bbe2d345c945df8db61b5435b81c70a821c5c12782e90bbe0bf4856833d05e606645a68b95171e2d9c5aacb5509e92d363508b4c9a2318f43304d039a0637d41dc8dee9a070ed41df8e0296ab1f3431e92d8969b161470e4717849e1b5458c86a11c3a384419e81ab01820e5c68c9371193915060e38de90a82143438b41c78db61b5435b850f0a1a150c5a681c704a2093c11c8d651d060264681931c838f1b6c36a86b7169a0ba40e393650bbe2d5435082ad05fa0bec856833d05e62e5451e8b8f03322d9c098913905952d562ef8b4d0daa2d5417e82fb215a0cf41798b95147a2e3c0cc8b672422341687984f496ab2d340fd85431a0a071c36a833d035603046d280eb1a21071e5a681c703f607c42a186d51f3e336c17e833d031a06ac5aa8b930c2e2e425aac5af13a20a0c0758b551aca09dc286937726392d362a188eb04a2093c8328d6491d72c542d78b188c270c1447586130b5523ae29f85471c35184e182861311d62d342c28e1a9a071b6c36a833d05e6) (ReplayFast.packedGroup 6 0x1b548a9810b146e04a42358b7682cf451c7f891bd1a21042e08586eb00ca1b740e386d522a6175413385b908d6343c5178a2d1462059c3e487a726460a1c4bb876d1b4a40c41748e169a1f1b5423590a11a1d37fe1c982069a1f019437581a309ea1f243d387cd0fee042c36e81c70baa343c0e98dff1fe2018489282ef23763442892cdff05d24bc26ffc9bf26462d62085c6eb00ca1b740e384590daa454c133931f224a28dc5b0810b08d618f49098b770eea1fd46ff512588b2099c98f846b1a1d385e30d93cc9a1f1b7403281c70daa0ce4375915305d2343c5168a310c7a059c30d92be9a1f1bac8a393929367215c42d852691e323bc478852691cb238c4728526838f0bcc0e346638c8204e436d86dd0f761ddc33149b186fa4492361c759146204b4501466388b6470c200828f0c19059e82c90f10346280a032c6d5214201949ba86d503520cfc17a82e90b964b140b384791619059e70b86ed13522c1c0d2816680cb42b4032465f8cc61b0c32f4065936611dc4d9806516251ad633d833880cb172c2ea85b91c2e1bb44598b15136226a445b806523a648fc35a84cd1a1d01962e593cf0346175470b93a90f921bb426d85cf0ba6099c06e86d50b7222cc58a89b1116e2c64293846b161e18ec9218b0901221edc20081a327521f343fb86db0b721b7498980650c1e0a5430649b38b9626ca9e7d163147126ce58a89b31435385e70b8b90a7971ba49e553a38dda186c25b93a2a79b1bb431e865d0ff61fd43e887850eea13d40bf817d07aa4af41664e098f9a186c70453cb897a13b29e4c61b0c2e2ce206ec6d5220e03729e3c09d04551ea689187a922b54f160918ab527874bc455453c196064bc456a53bf82522a62186c68306194ef683e839aa36f46dc31b43a38c2e0e8a93ad27509454eee1ce84a2a6fb185c9be53b98886128a9dac1330dd21cc29d1d2bf09d92d560cf8b54a65b1b9425e81a3259b473436492c887471b9496640dd81ba466c1d152cd897a068c96651bf88d641f27a2c5490a8e3f3a399cf450e65217e8df927c874703749d1932d0746217c9d9d3911315217e85693b310be0e8c06e85c90db64ed44bf898712e64eb6376819f01660ca425f91050f921f2c3d387390fe646348ad9315275a0e744c2812d02b6263425084cd13014ed61d193a30daa4e2c9da93b7824626829dac2f1271d4ece1d193b192ee048c4c8533985d20bcc32e863d12f5217e1d180dd0b9625e42e5812313250e8e1d1827f01ba4e8c2e593b110be4cb4526485f874609fc06e85cb276204ac42ed0ad149104ae2e485cb1486217442f85b90dda28140d280cf01620ca425f9339220a1f2c3e78739028202ac09580eea7634ec41d1827f01ba172c09190ad15794ec61d1827f274603749d881230b964cb456053b187464e8c13f80dd0b961b5417892f102464e2c55c53ad8dda0cac2da8617097a1aba9d4c6ed09e90e8e9d480dd27464eb41d193afa15a28da071c01b002e038a1d1ca03265a28ec37681a50b9228bc42c8855019a16e405784bf220a4ce43e487cf0f4e05048c680ef074604ae027812102561c0c38e926ea75b4e8c06e858302464cb455a93ad27562ac2996c583265a0bf42a385ed072a08329d6c6d505e24bc49c58aa8a7570fdc2f653a981ba172c51585cb02462a9a9d3c14505cd4e8e06e93690b964e8c4ba93a58246263a9d1c27f143a4e860918a94a73f12849cec4a308861362966d1b7259932763768617193934260408d089c131fdc704539b8daa441a90fca1b050228728b1ca1b050a25d264ec4c123ba0cb490f4b4d993a458a573c12302522b9a3acc1231699042e5c682ef16c10246174833880cb068c37784f50f921e9c26d89a9116222d458391d3019e4c8c19981311fe2451c38a92bd00a2019408580910eb14e66978939782462b428b2d1651fe14e56978939382462aa29c8c12313494e3e978938d824626524d9c12913654e2e1798338974b2e945c5538185ee19f24d8c9b1050a2c2a9aec1a3034226d27b1cf631c2d482e3768b4495932b949788ac89c3b482c9ae8e1ca65f4cbc70882b31b994bd60279249191f4bd4034470b991e1c2a9bec6a90d9219729bbcd930cae365a5d2c9f704fe2e929aec2b3058e3742996c6d50dba0bf433e4d159a2a3a66140828513b52d4674c8281050a274a4ebc9d7050a0a0c5a849d793ae0a044e5531fa0ba4af2968c14902464caa953c6e90972441294cc14101dd4a3e09882ca8e0f1c7c383512f833e0c9489752838942126c0b590cca4371bb48a3c1a32435416637784f49b934cb46e44e91899612826ffc61b0cb9184e309927c9b8b013c6c4cdab24f935fe31e82ef0cc1037639e80dc9aa712f45be4d4f89ea1f343e487770f4e0f549c98b749a13036c1f78e5c991300a49684c6184ce07ba5b8c36d0bad19566e28d591a9e0ed46a9437b84d21f4a0d7c17102d210b20bcc0292696013c82c40dd82f203049b2935d02f2030406e81af010a28e436a837b0671184e3f0836fa0624af20d7c17926ba030406e8585037e142c36a8207041a0ba430985d522a60bcc17e8a3916c607bc5c8801500aa0dbc02c81af25e22e2a0d7c50d0dbe0fac0d791b907c64c7c0cb46138a5205e49ae80c101ba143428585d704ce4e2a2ccc1c105131d3c3b882888a0f)) (q (ReplayFast.packedGroup 6 0x1ada39ac5ab009209fc9c845aba15a1cd48cb85ab133216ac4cf82f1009209fc9c7499f809209fc36a833905e64e923b9c4db1a3221ca2efc0db0106177a39ac5ab0e6a1dcc8cd8999809209fc9db47738e6a1dcc33186d521422e9239ac7730b56048c4d185c50b92171c8cd87348fb3185c37692cc8e6b012413f80dd0daa16e439a833905d21f6417989a70dda136c13f83351043265c4ca86830c7a484a3ecc27f131d1cd637681a309b609fc19a85b9104a269c4c788271332149c178812901a64b7c4cd89950c7a04c441087cd0fb21cd4882868102b61294280899e93471b54850804904fe268a336c4ad02c219b297ec0a727094b7e36a86dd05e60a5419f818b05c54b660918abca44f183c2e74d15897e44aa2d5cd1505d216aa68ac6631a2a048c55e92f11571484e41087d8a253130489492269a2b048c36a938b15291dce33186d5214234543b990ad13ad1dce2ec90e70daa1dca331c6d52142484c33185cb25b242b454352d9a426198c0248285257f42b44c35213a426198c2e592bf08ea2b9a95fc5cb245b048c57c52138daa428433190ad00920a149db5207a15a210a185c19f02be416440d830aa37b00fc81f51bb847236ba780cf01217d458e20f84a2a273067c88287cd0f961ddc39c82cd03024c52423c2d1265d198e36a90a10cc5019617780648cc716ac2e588470cc62a345b9c12315fd198e423913905d2172c33192fd13112086098863d25b1198e423913905d220842e58b7314ae18f43768a2f0f9a1fdc331865d14fe186c2358a7696e70ba42e59398908f012414293b30dde01241429139108e0ba4410916312f60ba436a8b731306198c3e684f503320cf25b9c97b0c7a17544bf82e904ce16e422c8b732672186c235898096e71fec3e884f502fe05f45b95163850a4e3a89cc1c7108f172c4238a250b96211c7b1c1231541211e8b1812326b520867b1873d104120ce9d4863b25bd20862e5804901ba1b540e388212172211c2d582e91065211e4b58285109120ce419891d25e221fa419c285106a4bc44114821837606e413b818d10660cfc1748820906725a414288469043208448d92f110f52086142883325e220827b1c73d01ba172c0248f630daa06ec0dc919f04ed3d8e85c882b050a232a70bd35b154132667b18b4486c706f41734305968e0a144dd404980920d8c024847f14360124094830496a3162c1064a2f834a13d2024d39b0091205e28b851d0bad108e2c593aa88371384891868b16a101268568048818b4244062803b0211059e36d86df0dba43d440b81bb037a059a024c73d00910c760ca810682cf0c74173406583464ea4879806480931b540248b1706720ba41798a3b278a2e32024c10b0daa012419c40658dda059a024cc9922721bb426d80650092037451c89771456215c42d8a03143617240d280cd21ea0bcc5178e170836108c3e484bf2209108e19a85b90dba1e9c8ab842306be1c540978466a2730ba40918a9305e64f0a64cc6d519320ce2892c37d0bd9411e1be846699333264704ca3b02462ad264cd36905e6042c64c86ed05d2048c5188a2d1c1243c27f8c6e5033e2e2218ec19106393d7e0dc81bd05c1380e2cf92f69a1f43cc32f4b89865a130430b92cc9707490c341832710061aaa5a8c7bf0fbd2d3e2aa858e80cb1cf403248ed85e63692032c06508ee23b423a806491db012468a86d50bb2439c8a98f5f13ae1dce2e8938b16a1174617792f088b71744993406580921b542ec90e722a63d7c0248129169e0a0c4e2404981ba0194024845b1a1e11dc2e58b890b961b543b985cb17221bb447488ed2172068c5c14d0f8b96012403286d50ee6172c6874d4f88e628e2687c12916f12e2633b8b8a88b7172c02480dd00ca1b5422d87730b962e2423a8b8a971311dc2e589cd034223a447690b917221bb45c1d3a90f9a11ac5c081c716c60bbc331445ba15a116a5bac6e50c2a19725b9c7fb0fea1e143ba83d5263e0b322e9c2e90e55116e06e80650092116c2ea85cb16e62e2c4e680cf0b722e440d286ed09ea1f243d383d50f9a1ddc47488ed21721b5436e85d30ee7454c51c45d386be2e4413381491c06120422c931f24262d8c0a285d325411cc6009801f018519de1fc8676809342b402446638fee198c30792088ba7182c17344238db616e40c1815b02c20f4c51a839d0846128a2e7c6db0daa1ada244d36f0595012636a806506c2012222dc06506c71b541b0c2fd0671012603280490daa454c085ca3702462ac2024c10b0baa01940e386d522a6099c2dc84db0dde01245c18a3b16ea2d9409981a30666190427a87cd0f921eec3bb87d708b61174200836306c212244e791391b4a0ba4916448989b61b6c2dc80cf23a61c541ce848902b6128c5c440498dde042c2ea8065038e1b548a985cf0ba6099c06e85b91a1e03946d2828705d21db43b990310e4601245178a2d136628cc9e6860f0cc61f3482c819f140501260d192070e62009c0348049009e01346a74d0f8dde042c2ea8065038e1b548a98d0f1c2f136c36d85b9145e28b44bb8a33066604e431e81a5019e13d48e987cd0f920e743dd87d70e2a116c244815b0802128c51a4d0f8daa0ce403281c705d24e520e3c2f322d2076c823410b88e2042c03286d522a628ec2358b7b024a2ad2085c65300ca) (ReplayFast.packedGroup 6 0xce439e91d691471cf49f546df8e7a4fb44cf93ea81df03bc36a91528baf3cfc7a583b51e85155606780cd173503be85686d52716228c0778a890daa04ac4e985c90aaa1cf436d85b924aa175c36f8b83067a062418d825b0132081c567c0390179228e85689d30e7a04ac07785550bae451c09189a115fa2af419a86d5024f0bc42e48adf1142228c2dc833905e6049c56751638132097a5dac32d1769451e0778afb82462bea2ebd25527ca1b542f683390bae0bcc12f86df2606081a20dc4af0835274e36a915313a52f1680584f7202d274e4e9873d01de42b49f44b738fea48524e9c0ef13a62dcc856922c96e742b414192d893a71cf407790ad10434edc9f440ef8daa0ce409580ef04b61b6c36a833d03120c6c39e84eb22d606dc2aa85ed0bae0bcc174882122a62dcc0d286ed09ea1f343fb80a713a6185c5c492150c7a281c8b18ac493a7274c53391ff178a28624e9c123278103be17982e91042069436a915322d617245b986ed0aaa029c39e84f50f9e0504077806127a9208636a83390daa04ac8b58b7309d6155439e86db228e06dc12d85ed067a175c0cc818906361b548a982f305d21bb42dc933909ea1f243be89d3066a20828a3c2f30daa454c5b985550e7a4ce48a3938ca44f18f490a51f9834a4ea2521c37d254103be0d280ef23f2033c0668a42a2c70c8c99645d78386175c8b1516b8daa454c36a916b067147e637684f523f21f3c0c29298a2d745ac17482f327222dcc5aac73d034a1bb45aa84f50f9a1fdc9cb8a1514ae2e2431e9227151d4f5692a93aaa72f069437684f50f9a1fdc14185dd140a28fc64e863d149e489e913865ca7232dcc9a6d2f1269a0a0c9cb534da5e2048c55c516b8e7a2dcc8b5933992e6067c17491d78dda2e2427a898d0f9a1fdc9139338a2d70bcc174938ea2cb1fcc35351478dda45948a34b738daa454c5b951638b8a4db436d86d50386071487486bb017a43d404b916296e71554053873d0db61b545b9898b27da29340d285c50b9229b48b08a910bda18fc2e78339067a4db425282f30312495436f84ef019a1b6c3e487cf0f4e05048ad80ef150a018425182070bfe4f528b0c6d5142e1b6c374832d09e6477453287c90f961e9c39c8339067a463498c82f303120e748b58a8496e7438c5b99161025615542e48b9d0b8a068c27580a70e7a1b6c36a85ed0c7e173c19c833d26da1294179818924aa4f9436f84ef0f9e05040778061040e070c0e280bd003e43d48b1c9990bfe128c2695161a1c62dcc36a938b0b922e742e281a309d6136c2aa80a70e7a04ac36d925527ca41d436f812315c222ac5608b0315a60cd437491d70262409c882812900c21f2457482070f4e1c540e2915b02b643d48b18af496e7438c4cfc99f16e5438e39e9390a04f409c88245558daa155419c48338dda20ca5e2c32122c127561cc82028cbf046c21645558b1615522ebc01f0179155617d82f30b0a07f4174873d178a2754856838d07060e4c2aa856702561b5412f833d269a02642cf81990312063424085d7279e0f8c147906321c618044cc8457094a197c5aa93e88cbf197c5d7d2d9050648b232fc6ed27de44143e687770fee4a3c32f8617175d275639e81fd0b0a0bcc17d8bc505d242b41c68383072604ac4ea934d8daa1b7412f833d013206240c593cf20c6119a4eac12b13aa1202410c6ed09b6048c41089a693ab15542b386d504be0cf404c859f033206240c685d7279e0f8c83190e30c02115c25293f10dda27548824bc585d242b49f593ed133e4d345e2499f8506267a9f5d39127d9275687993ea93a7264c4ea89d313ba48ce1489232a7e34edc4c353ef8dda068c4194b558dda2d540d284f50f9a1fdc6888a57050628fa5aac6ed12e62d544bd53ed951a2934141898aa0af415c03553eb8cc234444efc63b13bd4fa65248a870506261a9f3c25f067a02640c493cea7cb004400e80bca4ab002c92a4b839426295453492d51516298431e84e10dca2e0a8dbc31b05393da626091b69aaf3da46ab83c31ea94d560b69354a7c707ec0f982e4a7c302849d653df8b5e405a5c1c4c7170514062809076a7bb156c1ba53db9f1e17747c64f57809e425c7ab535b8db61b5435b935b0c65108621084a2a7b316bc88d53d79c3e0acc6e953d58db61b5435b86bb08a24a5267bccf70bba33e29e9c60105354e6e06d83e2a6574e6c99544218942108426c53d181ae017a9e7c6db06324eb29e6c54f24bd4f160278810a7870bc47f84bad8c7618f45d653ad8b3e08ba6f7c18b1bdd34662858d18a7571b7c10353a585563c0a77fcf4d05663bfa9cdd2d1273304b453c53958c36185c53d49998db61b544cc431d83160c729c9c1c50a954dbe0dd81b704c14d6e36d86d5099a1aea999c263063208ba68cc50d0bad1b7e36d86df0daa3462993c59d07594c7e30090aea5bf025c04a819682571b54883812aa59b025c06152bf8b3e08aa909c39b08e60dd28dac0a1032d346686981ee974b18ec5c1466d827219b24d1c12d142521760c491b48cc7167483a412b8e7a04aa2d5c45108864cca095c0490b5604ac13f82811316262495f89730b9225fc36d93ac8257198c2d58a4d0256217239ac6db0daa1adc8c486010312433a095c97900920a140958a4a8b57198c2d58735133f048c56049998c46)))) (q (q (q (ReplayFast.packedGroup 6 0x39f673e81c096e73d8c51242cb85da0a4431e868305962dca3bac6ff0bd50b2e3ba877d059544ae260819f239918a60c5833e8c4318a4310852682df067c895416b82de05aa8d2c03923494ce604f83ac8e7f1cfc355532d8d661362983d19709b14c0e3298630a5ab05c48aa842b25a94ba60b892d58d360c62964cc69086e310a958c2c117fd05ae0b58022a5371b548cf43e387c20f8c36e819508cd4a660c984a2a51f1a44251515582e2455234ac6950d32149a93ac0db07cd1e3e29c878ea4cb465c05e442788c2110c24893430a3a109a916c04123af026c05e51d188da0dd28e5c2310181470e98383648f1f10d41ac878f09ba137c2fb840ea35f0b1461551a58136008a8bec09501361d7a1b2c4e109be0d928b9c78f22d7137426f810f082145863829248a2af013c1b351478eaa4d2a890c6f70671438e29e81c0a0b700a406180bd0462039482d50598f361c143aa87e1269616cc93e404380861524816445da0b2469422e506ba26a142c89f45df8356177a81bc6450dc140d605292b0a04b40940f7501d8c120a6206fc27b01be07b280dcef51dba0ef469f46038c0e180c3704f65a06e49f2144c24905124ba22acc55903d917ee2fe85fb0dc13d460ce832f015a05ea517c5470c69187637484b90c3a1a0c8e584ec889b1bec6d2406f8dde28ba036c44d06b90006037800100d9157e2af86e09ddb4f247764ef1a482008c881805304f93bb659b861d16913b2609d81589d5717fc213455d8aba3b2c2208ef69d233b2c21b8eec9c531b6c36885ea9c3315e42c0868c9c2b499412f4e01814e098a6fdc6db0da217ba2bfc57f0aee1a322c1c57b0b061a326c4c04f0bba14ac6c442d982260b623dcc28322f91cce25387b8847b1ccc11e43df8b3e0f7a5cdc53d173537ce3488e909b5b0bbc94740e78c9e039a68bc5631a2d361e2ce936c881b0d242064d5b8dca4b2268aceaf1d560f0c6994d119eca35541e18f52975f0e642f6423d9b5a2ebc7a8823d1a85100e4a9895b08062522682c4b5097e2ef257ac44115e9157621f843d1da107a62ae81e890371bbc40d4ccf888a0d721efc55d07bd2ebe6d6823f1ea12e760d5833a973714d42978e1a971314c429b853d1f952e0e2ae81ea96e3383c1da8e0096ab110477e4afb80a206cc04987f095eb10dc70a4af19de210e42208ec895d3003c94d4ae19be610e46fd4ad38b9a41dc9cd41cd87ba0732566c04f009a3942565c04f009a38a232fc60b0cbd2b1e29a853a950338641258d95049238624e9c9d3203639c411d8dc094fb39a41228ec094d3090480e8e7093a739a4760823f1b6d221e8e8918c910b36547c782411d25217e29b92ea9043004400e80c28bd31bbc2f4481ba24213ba407c21904bd1f663d187ca8f0b477440d8310884305ac210477f8ab62dc239ac44f21b51b7e66780eb1ab5186631e82ed029f1bb40a745978dda3414989430f8b3a0f641d440d38daa454c06942cb859606041874555834a165a279c615097247321ddcd8702320eec1e283c11f69049e8ad91d109dd03be88b90c081a71b7c069812b01de098c09390ad0db618fc9b785c90b8e17142f984f3275a155400f84d31332149a279c6d5067a062419c82f3215a1cd427990cf00420a6a2cbc0af1a2913ce9b785c70b8a1b6c09390e909e6149a2aac12b01de1b6c09390e904c64d6c9f085ff094513ce36a86db0d76266430091af09a5034e85680d287ab35540758cc8824f071413240d38dbe172439e86d501a6049c5448987142629a454592d5149215540ce833905d20cd4270832d0dca1b6c36a85b906720cf417981890316295431e83d514fa13cc831831914c2057c34182910efd13ce2dc86dd08ce0d7c32e903522ad0f5652a86db0b720f5418c880f14c10f5652a86db0b720a3c83191c323ca1de40b0878515024eec1e941278dbe034c1ea84f315f61b540918abd066a049a279c12315f90f56069873d276d034e3ec80d307aa13cc36a859701221b543748a2f0f9a1fdc90a863d2716281a2cbc6d501223fc2279c6df0b921cf450b8a4d14da43948b043d581a61b5436f85c90bb22a445278a6f066a03340488885110e1b542dc83d52716296a1eac6ed145e1f243d383d50f9a1fdc8e984db0c7a34443eb865d0a9e165c308861910bd034e36f85c90e7a25cc4bc898b131a25fc30b86ed01a61b5436d85b923ba13cc83587c912fa26143d3817107a60ce418c839d05e645ca3ecc9d310422b4c37686d50dbe17242dc93c305e24bc456380cf23a60e749c585b903464ea43e487a707aa0d7c37687cd0fee0bc430b920915961b6c36a86dd067a06240c5846720c60c6456283230fb2129425584a115992b1e36a938b158d2b4e41086d502460bc49c593c09043274c36f85c9173a2d540918ac1066a172436a812315c21ba436d85b923a60e741cf8af5104204c40998ad315e20bcc8a68189067d20860d186e909ea1f2426d81290e2a20845744b5582462c0a4e9c73d21c6274c5aa86d505e24bc49c5899496ab1b5404886ed03462e224e9c6d505e24bc49c589e6914701440ec482182b649d236fc6d527161b7a31bc5af0c6d1b7e85686d50122208439e86df175e4fa236fc6df10422d54410934d0dbd208639e88a31041267e1b6846691471cf44f288a3271e25cc36a833d0332) (ReplayFast.packedGroup 6 0xcf4368831a8c87190c32783009e231bdc9544e018456089c10ac5a30631001e11c82690b2a4cc4003821486f70dec7434d2d83f64912690cd2104d234b26e8d3bb1b25373e24884d49b97108426a4dad85563742202c51d080932ee0c6827c9973036c06a83ac95234cec0614a858b96034a53dd16304c929e612d92f694ef099c68b4a73a6763bc2534c0d904f9201e85f880714d1095612a824726c5095612a8dc104a6350a538c0490bd529b632793a694cb0abc7534a598922197a284c1a91d91101610e90ba8117013c2a78349004a14ac0da808b0b2a14243a287970e221014924435d86ba0f0c789839306ba0f0c74f8f1707860d74789837d072a3c443d58cb88eef112c3bb47638ec61dbc1454881875e1b1495947ab804a4d3238dc5a1092e0eba362d035223a0eaa200c09f07b60eaa1aec38706ba0f142278f2c86bb0ef41e286c5001e006c1ae850d0f5610041c38a588d8b220436283bd078a1c6c3d5c6c521b600b43d5838706f237347958f1f0362095c9a58349021e013c0bc874b01521c0a38dd0db219a11845328a6d0e360e347934a6d870e3cb2532c52b219a1164532871b14da373a532c52b1b96299478e4a6d9e42299682c924891031b1486d851d0a1e0d74006888094b33cb479293431e5522061de87ab070e3734792825726960eb41bc874b079e3c7c3ecc70525591f0e1e792ac8f570e1c1c68f2e8d8b0e3c36247778bfe1c6e248842c8d8b0e1c65d46af855e0b0478746ad83b609f2323cf9b08823dca2dac13124e636b22bdc2fb246d139e19686170d5d13960af832702f50b3e13492e6859b0b3c8cb82cc859f0b3c546898b050a28ec4068a1714ca42b4872815f06422a2425f86c48833139c32342cf859e289a16ac18d23110b3e8bb82cda15a15ec50b87cb0fe61f243be87cd0eee1eac20c898b01b209ec1078a91215a2a2437484c106220cb4532880d147616d48ed86ad150a05c416687ab01b209f40e981ab0d921a0454284e5032e04bc1678a5922d2289a166ca910f5610644c580d904f6083c3e4877d062229944068a3b065a42b454484c10f9609f40d586e90e361b243408a8509ca065c09787cb0fe61f343bb81d3054a0acc166920d14b22a3416a86368e370cb43f982b30d55106654890ad151210644068a650e361f243e5877d0e72285c260832702be0c4498a820f1c011c6e856857b9512285c8ee8a90883342b45448a3b050a2a345138a17152247748458a911476285c19784c101ca42d40e386ff0f564c648978a8514ca41a40968a7908321c6c328857b22111c6e27284c10f56180c38d44198982106438dd155073a47743ec871a8f571eac8568a888f571eac54884bd0f562a4453885cb151a1bbc2dc87c3103644142d887cf147605043d58a9114e2175453686d52142285c4c58a731c0246823e1c19f142d1eae4408a1682ff0e7c345816522460d843e1817f0f560f4a440c8831102173c91f939894e313ac53b8a9114e212fc50b4a778256285c40690e114c929ce10782190f0a2992538ca89142e04ac2e58a8d232e262c4068a6502be0c8487286c49443115407bc54506b903c6078817f01ed1ed619981310e81123e254839f06c344148d1848e83030ed43da40919442024453c817d8df60d82048c17d1302024453b8181146228348568a7514bf12fc529c32922a102468568a0d14ea05f44c08181146202b40ce93a90f9e05044368a450dfe1f343fb8a21038e294c31e80910dda19842b3910890db09fc06680f28cdb1bb433644898dfe0ce20c0ca210ca628348568a750dda29c452f880d03020cb453d86f70d260cf40c490cf0dee05f44c08a45019a42b453a8a0d033a02bc25f91e7220a29dc3e790e902821804079924b204106065388a5f215a29d4376886d05e6294c1748a0d02fa26040ce8555097e06040ad8161220a29cc3e6869b0eee122297ec6930c7d408606985ea94e342b453a86ed02fa2604506815f10df0c842aa486da24229ec395865302fa26045068631272a0cb44368a5f101a291419c8ec30dfe0a0c53b486d941a438453a48098566370a31bc6ff1b4905f60be81ab066e0bcc510417d82fa465c53d417d835628348cd8a7702fa28c431b8327067a297c37d88088c6f18dc39dc6fb214118de8cd8a7702fa28c439d93ed0dce202431b8a5e901342b453a8a79141a20243e491dc901342b453a84db101a29142e081ab067a294c31e86e70d3a0ccc3eb868114e61364810473b941a202c3e890ad23ba29d20bed3ed233629dc3738a5303562834436886f04620cbc2d893e905022884522922b01b229e4095863d05da46d430b827d14be074c39d86af10121ddc166817d030229c40bd935525f94fb62638a0ca7d34fa451053eb8df60cf29f4ca0d065e1a749158a790c62185c76153e1809a4f56297909694e304bc09c8a71032d44661959118a36b0c8c1654a7189ce29c28cec6ef23390276113809d23694b4e14185c10dde4b4c03751878dde461c03753c1a782365a9e4c34b26d94f067df83c320154eee7dd83c3200d4ede36c8466a72f14d4297853920314e461e18e0ea40b48145c885b517914e3e28a850d0b1d4e3687a85eaa6db360c27b83baa6b705d40bb8d34a69b03ac6c451e38132478a20ac10f087217dc20a51cd808202f20ebc1d70429)) (q (ReplayFast.packedGroup 6 0x441239ec3ed07c10fce1f7939a87e30d341a785c907e20f82188c3f3273504be0978311069a0d440d5873f101a1cf4856833d066e1bec17487791156214445788a50e82185c0d192a10b2e22723bcc1ab067a1b5489b820f215a1de409188768ef320343bc812310d11de63c293548e83225c45791b511251cf629080210e7e203414e80d90032146409d857b03da1cf413e473f8e6247ea188d197025d04e626592ba825f04bc18881388e6f0b1c35743119116007c009834f06220bf417d88ab10a21744452846f817a4f22188c3370e5622940d488510ba204a4455847711350b2e17e8488831f1bec19c4139825e04e20bdc2d703d904e644581c7112504be9f6818f024605ec406877b255204bc0678941124621ac9628139236a24fa097c17b101a1dec252812f0272219c0e390d910d2057c44483270d06067429080210a22004c14e90392102220c31786e50c2e1c2c39f80eb14ca370a09cc19d094a148401092c5053a04e409d891f1242243c37286170d060c9c057873e827706a417a813b20d20b8a09cc021069e0d440ad816102be24a448784a305ea04ec825412fa55204e4406834f06a204bc0ad816102be24a443484a30da2441a09cc4db09be138449d886b08de24da097c80d033a04bc3ea87fd06224b1439b81390e8220cc96290ad064e0b2c8ee89648e6f1ff419981870ef21e0439b8741926624bc17692268e6f48cc4b882ed24510c4644490ad23ba21da097c333059220340ce85210032144428f8519069a0d443c18741025e04e439b81ed106620ec43488710622119c10786dd04f120ee9628473124e46d44aa4833911211cc4ab473790661cdc41d884ba15a21da41dc34d06a2459c8a9883b12a120ce1a683511112255c41d91528e6f1cdc87088688e6f0d341a891530da6119c870892682f71dec0ce92a90a42144428f8519069a0d440bd88db11f213840678737038e235419990ad11ca47743e487d510661ed438a885b025e04e48a988df10771b4c2334833869e0d440b0815f11c2455446c4737916e05ee3bd90ad02f6231c25280ad033a0d3c1a888cf065e47743e5873909ca4c6445f9155118905ee8ba817a8a4b21d48aa886882f71dec056801f002602ec25292a90a4a071c0bd82850b66350a0bdc0ad069e0d4449e896f123a0cbc0bd895b22aa42b449689630d0647b488d82390f0905ee19980cf09c206740b0817b0e6e1ce438a87cb026248c443f916712c5149600f80130176440428f801f069e0d4411e822d22aa4a420c7d3ed003e004c8568833017620ec42588c70ef6007c00980bb1076063c42584a506521492425c5210042144400f851f0026071c14d902d269a08b411e483ba15a448417486f70a42144428f851911ca22dc0e382fd22a6235447892f1136514968a888ca831f122437b85210042007c28f818f038e0a6c9a6911e831f1bdc19e85cb031a063c9d490450dc20b5c29248338dee144400f801322420cf40c68833208a44240fc9039173520ce00f8013017a20ca41cc91925422542419d0ad25520d2c1a783ff1b051dee90380190a320d341a88827033e20ec42286ff0ef644242b38839109644841749189031a41140fc81ed25420bdc41f8833109120e640688390f0a083c9d3477b9076211437f801f0a3e1dec88fc22d233e447a3bdc83b108a209c27580190a320d3c1a8915510824624244818d208a1dec9558835a69a13523bdc489038e0bf441a877b109120ee413819f255220ec25285bf0dde44143e587d10e724fec4249249105e44bc41c832906a20d3c8aa884102c2129498a512f894a44ba924c6fb255220ec270834d06a2203441c833127fa1f7431c9249067a20d40c5864108ce20fa9fdc6ef094a209c0cf92a9107644143e885bf09c20d341a893fb10720cc49fe87dd0c7a18ec9ffc835254220fa9fec34f06a219fc341868b1096210437b9359094544be059912ea7f7209c406882f06a20d3c8aa884102c21bbc252819f220a1f2c39c84a527f30ca498ac0b326294fde37684ec8ef742b442186ed0dfe4624883818d104641140e9877b10e54fd637d9248a7e74fcc4b286ef12d54fce37586ed12c54fc68018fb927df0ed47f253ed803e004c05e926ca7d3224c950889ca7771b4419e53a9803e147c36d8693045a09ea95dc34f06a24aea9d3c2d5223d45d637f9174a73322bc9aac123111116d614885b4a69b1bdc9ac90cea687069407a92b382821f3c03752a98baa0d341a780e107d14a762e483e0a3730fdc8dc5273898612bc4af526d86960d3c1dd4943a15a251a35fc0e10d7d244e48992a11285492617b8338a1030bdc32282e3031642022bbc50b0a2e15dc9c6520d8dda21cc3e687c90fee1df483682a50566482279bcf370566405a8edc5af103545de6f582c71f4145a68b482c30d5d45a615582c51ba9458e301842ca1cb439459f4fff886e3ffa8afccb91b052b8e25484bf096e2b8a88dc4c1033e446a872c9b505062c7285dca1d050625d265dccbb067942d629e915ea0d31b4c19f505995ce04b450a4f2fa38a4c9c79750218a1a49b27b9c18d0daa09ea797c5f304f13cb610e825e973702f41324b898bfe10b2312cb89173637e42958df68c3f187c31285269e57063413d4f25a53a3eea5ccc2eb17313c868e285f29e3f2c8414189b89e3b) (ReplayFast.packedGroup 6 0x5fc0c3807b025e007c181851f045e09b40b2868b094e106c24744a78de6033c2908511069a0d448c584d3067a18cc0c586b9276e1202247c6ed105e0694247873d11b5106e45d882b07eb06948fc80b10f9e0504436426d803e004c8cb80bd04c505fe03d80cf128e12bc097890902fe1d043d4893a82ff04bc48484af0f520fb449d408b8c7618f4489407ba32e061c067834d06a205fc1fa92a900f625244b1895b1216211439984db02ca03340d2895323f24a843ea891d0f6a11cc43f407b82fe0fd495493f30662061c067808b09ba1a2c03d8839128e242446288430d9e1f7c25780cd050605043f587bf0bca450440083bd12a203cc23981a110ed01ee0b2868b09ba4aa49f98331030e033c1a6834f095213b43ea87d100f61f742dc85c107d2240c41880c70e66069446189050f6a11cc430407b8c7618f4461807b122d022e1988187019e0d2c1a6834f06a225144ac890707f6210425b84db09da033414192d30b8206948f387c90f9e206c84687d702820ef41e1826d0d0e03d47d1808b1f5d05fe9f980cf06960f3c1ff812f083616fc0bf894512b2241c42084b7050606948e991e71036029c83c441b92c6256c3bd890a87f70d341a8863b0c7a237a0bfc3fb095205fa1fdc331030e033c41c841b128d0fd69f98331030e033c49a893b127a24e426d8733094e1a2c48884ed0c7a1f443ee85c1025e24020c3c83b215a2594455819f107e033c4a584b7069a0d3c1a8897109b24a9c0c387c90f960fd43de8739127e21a44ae9155238e24bc0c4819309ca029c1fd8104907f42b44b280cf129612dc2908511003e0d2c0098351109220ec31688ab017a13640578d711b3210d46d0483b819e252c8b788ab024a220a419ca850eea0e4c3e34119817a046240fc34f06a2136424d46898682170c09a4487850a1792234c4351b2d061e06785210a2218b44b580cf12960d2c1a88971098616bc093d00d1f8e10d480b40cf819e255c067848710921a2449f812f121a11e444181a108d2061c4ae8833024d1a2627586890e7a4fca344c0cf08f2220c2438849034213d4067848710921f3c0a08689127e20cc40f80af1155207e0678487109204bc48680cd08f2220c0d0834d069e03cc8f388cd01a623f2344c7c90f4e033c097890d08d2061c8ad895c819f11e406741338dee454a067c46b08ea212c09984690a42144428f851910e2033c4a98187129e473c3e487a70952227434492a907e62414451883e8d1324dc8ad88be819f11d4425851f0a3204cc288852110e2068c2348187129e207c376843106820d2c1a6834f019e0e543a0893709520e7c8828fd11f5a1f2444e83990f7a1eb47f386890d0a14bc8c7854f2221033e23a884b0a3e146409985110a4221c40d18469030e253c376883b094a441444e87cd0f9205843fb87a710a20fec1f6883f126e033c1cf848f0d960f4a428c6ed06960d341cd85670b1635fc45e483b830e253c218834f10761d04917893690770d2c1a6834f07da0e4c49b84a9073e3f4c7d88cef10763fba425c1331231209e0d491889047034c1f0413388f204ca3dbc32124191c061a6834f118d13c63768872890f465c2344187899a4aea099c13308d2061c1a5835110a2115c307884b257621d40b086ed10e61f343fb93130dee0bb4429886711da208c242c2b70aa9061e09984df08b211a425284cf099a214443b8875033e13c40b087c9025e1e9c4308335232e208c06680af0e2a456c8f387010e7a21fa099c4690dee465c4358123104e22943db812f02462244066833502660bc426f834b06a2121c22b92bb0c1e227c98987fb0fa2061c24284f0890f1bb409781231122033419a82f1069e133444f92f10b2e434444982c5090e222c1798f42914b42ac452486b83360684413446988d211e49cc4781869a0d4431d87808b8706948c3446988f211a2292c2f5246d11a647c83350a42144428f851912aa247c44189210dca48543fa896f10ee11a443884df0b861f5c92185248b8717042e1887f07e221aa4b7cff110a1247e4aa85210a2218bc09188ab123e068c4b7483b90761ffa4b7c6e506960d444728457242a1294963491f8246247a4abc47512c925564aa8883024622aa4aac2e90c2e0bc4395887710a20cb489586830a4b1a0429248f988f223e4097886105e2243247cc8f908f2185c097886108ea11ac4848905034618ec6ad49218a42144428f8519069a0d4431d863d10e24a8443346ad81b21ab248fc47511492466235895090730d341a8863b0c7a20e2380c86b026624da292c34f06a21492237c701003e004c1a790a108dd24461a6835112224a8449b4917869a0d449ff48fd87c20fb44b548f9825e2432478d2ad24711e0631e878091870d341a888fd2542241245ec34d06a2230c95088bc91cb0d341a8863b0c7a4fa246fc94f2542245a467d1650f95232e8ce87ee918f036c1f448c58b7e170449d92a9121122fe0978904916f455426948a3815e479a434c39f20f51e8632282e0882f137c26e8416801300243d083a490b700a42a98e7c907745843c44833894a12f42548971257625723fec55311451e0e36c86b68f03248495089568ef712a43d443f3869a0d3c1f94779869e0d44947473d8b920d3c1a6873c8e830d341a7929c8e7f069440d44b18982067c37484b12346))) (q (q (ReplayFast.packedGroup 6 0xcea009c07b019e007c0b2801f002601ec06785210a22006431684d900410066009807b030e033c290851106960d3c31980190c363eda00cc5110a42033c319812700320464136401980f6004c2888521019e18cc010808b003e00641a78351116e2362045c231069e0d4404587311b0a3b6c1268f80811708c41a784350e623634770824d1f1100861a5834f06a23ec47f684351fe5007e00980cf069e0b5400f81390042022c7f2402187ee049a00fc2d50026049c03d80cf0a4214441a5834f06a218b400f83f71f5a10d47f1401f869e3fac27b8ff28027049c03d8019030e033c2908511003e0d2c009834f06a2008416a817f22aa04e431689330c2a04bc05e83fd1ffe3efa0bfc02105aa049c1f8807b030e033c2908511062218b41a68615025e007c00984d7035a02f2097c34b025e13dc1fa817e869b257c1cf89408623008418880cf01150c468dc812685ab049c25291b8804301ec067802102cb12940b292bb07c1008603d8019069e0d440109155025a225a010c1270e7a0082097cfc9076e368208cc69321d10086067812f023224e426981870dda01ec06785210a220d2c16a862d1282185434080211f910b5600c8923024e033c2908511062104660938019019e1484288839f12520b5408c83118d261bcc31986b88233061c1fd86ed09da1f343fb812700f6257c5ba82e90c6e046216ac0cf09a5046600f834b00260d3c08c412f92b20e7c49d412780f6049c1a8834f003224b48aa895b095e061c06788a902c204bc4b182d5127a0e7c236840312a6122c3e087bb08fa489443f42d5824e04bc4b18351069e0064496915500f6033c16a834f069a0c4216ac8a9003e004c1a880bd108a02bc16a83e3080613dc6c743e3869a0d3c1a884f707c50b564ad84af05aa11b4201412f824e0d441a78019125a45544ad88a900f612bc0c380cf003e0d2c00984eb0dda43c426987c90f4e04bc485915b127a0fcc05e884505aa02bc21b8d7087eb0edc7df417f86960d440bf43e18d9e130c45742d586960d3c1a88fed1f820edc6cc412780f60064093846f05aa0fd495d8929095e0f8216ac46f024e01ec00c8187019e1484288862d05aa24ca1fac12700f60d2c1a88af10d660fd49ac877887eb033c1fa446f824e11bc1a8834f22aa033c85684d288df01ec1f08351069e455425784c5113d0fd61a5834f09a60fd476284f721050fd61fa84f71dd10fd61a583b509ee3b1a1f0c34b069e060677a81811db90d5637b86b685ab18542d78efc824f01ec00c8187019e1484288834b069e0d44093863b0c7a0d548aa83e124e618b43c086150b5e0b547fc8fcf0e0213421f0c187024e0d4400c863b0c7a0d5431c834d215a0f841fa88d5122a119c0c890c50432230c1419197122d0fd6067834d06a24a848b7848086ab0d341a889272542243a093c34f06a2049c8aa8019112e04b403d4127830e1bac856812706aa01ec0b284ed0f9a1fdc0c380cf069a0d4437b84d3224245bc19e82e90902062c32e84670c1e1b6435c43e185020a14097919710610d560978909232e0a0c4214165896e12bc4ac4127a15a061c375807b019e1484288801f0696004c1a783510c5a05948aa927309a20eec16a896709da1f343fb81270bba19841748341a44602f2093c34b06a2049a16ac61527bd05962908511019e18b40c386eb00f600641a5834f125624cc25e86150b5e3fe47e790170042134433f881e80f7033c4a180cf0032249403d8949030e226c1a8834f22aa251440e84f10f921e9c097890322b61a2449a83f31079022e00f834b00260d3c269926526d901ee067807b129a00644928693030e04bc481919b107a059404588dd07ea250a045c52121d2122494a826480f742b40678019124a061c3728351069e45544a284b30d021374045834d128e01ec27887c90f7a21a449a92a912060cd43eb85b90b820fa416a894880f7033c44d4019819e123c00c889a804312f41da88cf2795006625385210a22033c03d862d0606061c0108019003e147c1a0834b0a320d341a783510c2a130c1f0829f025e08bc0f7835508de1cca1abd37f21da3edc1de8d7686ab3fcc8078fc91fbe3ce474a8e610bf204441aa83570aa6166c57d43e1894e130c0c386150a421444067807b0c5a0d2c1a890eb0e0e0d341a892a1094e061c3728683091e0cc4399889d09be174c3eb85b909ee13e41f088a90be2162c4454733819e01ec26c4707830e123c4724701876a2f122e9c6150dca1fd42e99208894f123c03d88ae891f1c0403d80cf094e135c36785210a2218b40c3870708de1c0419381870dca057c0678947033e44a4053848e8e0f0d2c1a8861521d51c0603d80cf094e1b3c1988187003e004c3c0895f0e0e259c37684f10ee61f242dc87bd2246250438080bd091d1c1e067894d08fa049444446cf898e13144a644a7a15a129a343c4df1749129e03d80cf069a0d4426c881f238e1b64368819108ce129a2f2cf6d1f0e3ddc1d98f98894f033c8838480891f033c03d84d924d911a6383806a80f701ec3bc841b83124292045c187019e0d341a8808a87c30d341a785b90b7e0f8444c407ba15a01ea0bfcd6f08d2363a0b2c01f0026499203dc303030e01ec0b2895902fe2384136c01f0a3e04bc117826c82ff466c42083f5025e241a0b2c07b2336) (ReplayFast.packedGroup 6 0x36f469e82531d71214e36986dd0bdd2146089814690971a94351900a90930b1c53246098c120a6a0b6c16d02d2008a422c88723b9210e0c6915c90831be42c4910886971cdc1a54699874e1a6494c83e880b3016402a8196907f14b4928460b8236182c952483d84b64b5a2fbc44b1d55104e2fb8412907714b481548398626065a036c54500d920de33a8300906314e4887482f8aa24a5a416c645270120ae341832722551b5e1d683ab0b42127a02bc6d700ad157e36b855e90531b5c80e48258dae458a04ec6d70139208636b92de8c071b5c30145fb8dae17ea40fc6d72049207636b9036902b1b5c99f46098dae182208ac6d702291fe636b87f88cd31b5c33446658dae1992370c6d70dc1065e36b81969013154c3a448018e9a1c2493e47f58a1e163a3efc25b25ee14340e847d584b641923e0c5f724b91efe28b86328f6b17740c347a1947217445b1424185921e820b1c16304811ea68d987fc8f43052432983008447088c18d47818f9e050439e4413821e10dc20947798a7e19cc987469b82e21a6c96583190d72418c8aa4773815a47a23b1c3c51d9d1d0637385af218d1cf60d280f28e6712fc45147318fa201ba383c7391ea1016e29f863480af016c02b47018dde44ea367c1710d3648d421583188d7302942d2822a8d5f1b5c869434b869637b2279c1a509e51a562ff81af219d0d860b0819f06c11a3611b8763268919f634886b68c3f1b7436a867c8aeb12f48ed4573a0ba1ff2281c5750a0615ca2afc55b0abd004e009861e8aef004c2bb468980264722202c0130809188600986208cff004c8d2466180261a5231bc013271905ae009816a8c5b004c77845838026160a2bfc0130afd18a600991588be3004c70c429380260a4a22dc01308b5059e00981668b57004c2d545d3802648fa271c01309c50576009815c8b6b004c91e459b802642e2293c013229d148e00990f48a43004c346413d802604f228fc013102904fe009813e80e7004c03940238026008a28cc0130a4d144e74c935080fb004c03e8a73020914464048db28a130ef41e18e42869b067c1a644f181324f3a26bc03721c5129e37f9054891f0bd4284443583e641aa201c01304ce0c4488143e385e22b221f0c6e526f90d363748f68864b2b4c93a42d5865e4d82148c4bd266d09ae2ff90d484830ccc8f2423b898a3412093d11d212901ee377807a8177055c04340218dea45ea00ec18b05cd0046856834d037a06ec16a90f70022235c00e84350522234c27888b2803b06f40dd82d521ee100a008c021024e0b540db801d002209ac11d8241232e02ec685426b90420f82010c127004208d411984a680430c44093826b037a06ec16a90f711ae2234471815f033e136c0109197105900860de81bb05aa43dc46b8311066a06dc0dc80e5050620a447484f10af60084469848f10ad049e0de81bb05aa43dc1888335003a004419286f7232e0cf48838339024e20b405d819910ae235c44688e3019a057c26d83e3105213c417e88d3091f16d447743e3911a06ec0578d24864b0c9411881bd03760b5487b8311003a004428880bb106e123c13f8d24864b06ec0db84d7064a36bc118851310420f8a289c1bb09ae0c947344511a32e0b5226bc4d7046206f40dd82d521ee100c188919b114e0a040dd8e6889af08c40de81bb05aa43dc00e80110176135c4128403037602c469444d7864a0f82253c311036e06e40dd8db71b5e09a46d44435862206f40dc81bb1cea3a741348e3087fb162c10343a38772339216ac3a3069a0b5445943f3837a06e425342d5886a0e8c16a919b11910e8e16a919b069a06ac0de81bb09e248ac856857b067a1b4418b83fd09ae0e8c16a919b069a25b421a88f4874706dc0dd851113a610d41f9887b12d2258412583a28a2323bc8da88d6886b0c440db81bb0869135e18881b70376246c46984358502274a16ac2d50a4606f40db85130546063c31742d589ae144417e85130a4618bc0de81b7024e45a416a84350c2e23ba288c127115a23d4194843489e306f40dc82f305c1135e0938311036e06ec41489d31165129e17b87a0891f2254056883688df1ba427a44358462007400880bb07c1100e20188d706522252201c31f064222321fec3fd06460cac46b43fd91ea0c7c49843fb836e06e41ca8dfe87eb473c3e687f705664c4a188c311037206ec920929b04ed08fe8018e0b047e3a3a1f9c1b703760fc68dd8dea87c306dc0dd83e107c6343411b8dae87c708cc1248d2887c306dc0dd91f2869f11e4985431186220d34468431187c223ec1a7831111fe06f40db81bb0522371c73a82331d390f861f082f311710f860de81b905c30b8416f86d30c510d4637385b10d510d3e18888ff0642223a1a6c1b70376097a1a5c2b31b8d0c460de81bb05ff0c540c493bb062d0b560de81b70d5e37b203cc2ff0c6101c600981a705aa01c403c914f23610b5600981091cba035c8a7426d8baa4c9a0d6c04f0aa64a7a0c3c239253d05fe2a885310ae105d676c8ee507663b1a0b2d35b21fd04e66b081751f1504be0cf84bf015e409a093d3e526dd0496251849d0d22136208ccd3b1d8a0f0c76f40cf8a720d62045c04f27a901ee0d2917880430bf42c48204803f1be48844013802605f4009847f002611dc42988c1024a222a00cc1a905ea)) (q (ReplayFast.packedGroup 6 0xdf49e840dd873611842404099813201fc118857b01ba150c0fe858b0b1a488c19b8339025606240c5818d0da61b4413e82e503a240b4006800f046a4d5c11b4235a68208ac18c81478a3a0a6a06ec57b0132051c11a823909120cdc19c818b0da61bec172935701b908e6118807f008607ec0aac099048e09fc0aa824d04a23e7411c8f76846b01fc118808320c2488c0d5938505e60cf408186d101aa3c04113822b0632143428e914b2059051e11880c100fe00fc2bd90ad013208c404192230356465c2ef922b259a0bcc19e812b008607443688a690a1a4bdc06191f715d241d44108147229a13542f28235049e388474b8ca704723a2a13fccdd04a231fa126cd6504723572123c24f049a322c6d18d231aea08e6446828104fd055668d82511c7d026603f8231013207d482040c580221bcc2f886b6815b187c37e409982aa026403f8231018a02b458f88671e021dd411c8015257d02b60628155013202b4116c5cb0ee902b6856807f0462385c116912106720c1437d832f1932037405691a9048d02b61978251015a3e7432b89b705aa26d2116c07f04623c041f883050392072c005800d0a161434955934d04590fc6194807f046207240e5800b0a16151c0f693f51932185c6b482511f410a1639787fe82f715840bd40c582aa026403f823103e207cc0218f0101ba10d435c8489224248dc19b833903161b4c37d8513018a0a141288cdd1f3a03ac32b89e508e23e82142c15507e1031606282851cca11c698f82e2886b055403f81f101ba02640ed8489246e0ce437d935687e30fc46b34285849a093c15c8da681bb0374127824d1ab1091e4368d64846f08dc11a824d1a4d055604c91ca818b0a141408993065e277204cc07f0462031404c40dd9a9a09447a54099846203740aa80990356091c08180d501ae4ad478043f184a2239a11bcd4d046e39e21c8c4d509b219849dc424b88d61184124c12509a5091e03f823103e641c2062c54303ea0e4c062423983e207ac95a850b001a40b20aac07f0462419404cc09900fd03760aa8395046201fc8308099007e424406e8a9084673d5c7ad415580fe055421a807f046208cc04c8768846701fc0aa839b0132345a0aac0d9020a036403f8011046200fc0aa81f321ae03f4062850d01ba4cec3169137027a4c740b4819682ab01fc118804304620e6c2b18155226e049c238812a82ab08c403f803f242d02660f8922280ff08cc04c823100fe01040aa8deb0472485c6d741558466010404c8231046a093c93f407f848e02640aa8deb1bc208e46d7807f07de17cc1254155848e03940aa8099049e326c1c8807f0726093c6fc802b0c4a386c6e2824880ff055403f9089048d0e4604c824f02aa326c119807f048e036407280a7211204041c98df90c4a386c2f0802b06fa37f497a804f0e5e116484b883f086e387c1358e1284970ed46f1424986fa37f2123c231018208ca0aac247049e08d41198039013208c412480ff02a90926123824f0132383a123c099048e08cc07f83f0848f02646f24233a6c6026603f80110462091c119824b0492359c742887b10e20364445827d01ba166c06c827d0db602649a088831eee0e241c8885d063218048bb48839c7e039413380371106337402680690e3a40c495e8f7d06fe3e3a441c0ff1f1d21ee125824700fe099c1188f9d111638fc43d80d904fa04ac329888320621f840bf4883a5ce4af466e83851ef921ee1258247111638fc03f8f9d04663a141248d6704ce08c44418f7710f63374446c27f050a4dca43dc24b048e08c41248d6704663a148f1887a9117092c12382491ace08c4574917705760abc7a593111e1921c6123887091130b1c7a64887858e3e4243ac6f7197506c61f483fe80ff01fc0d88875049e0e4c7074883808240fa43ac07f046206c46f582391b5e1ae46f18de507120ed46f045918bf614621f8c2311bd608e41f88dae80ff06c49b1807f046216444438235049e36c470192f70a2a1dd443a919711064d7c1408b23065e2a52443c59103624d8c03f82311bd237ac2ee82391b5e380c97b85150eea21d48cb936b1107081c179887fa3ee07ba43ac23125ee145458f820705e607bc005903e8b230e540d88591049e383a2c8c1b11bc9055681f8db082a305540a8882084ff01342a8802b0a5e09fa0d8c1b1072621ea0d8c24b0466091c03f823110f606c41799365072a081c74292f70132145490c81ee836321ec1258233048e06c4118887526ca3a1466e8f9d0d72380c97b80290a623e1c3ba85910a2a143428e834721ce03940d59197067a1bec43f8e3f0aa20134034871d0e4a18bc3a487e71f4218442b8487fa3ee07aa13fc7570ade09fc6d54875a6ca03fc43a487b8496091c7c74875807208c458f9189035242da082c1ab020921a61689256909301342a8928087e300e481f407fa4460fc443488490462219c43a807f041a16142c6912126c64bdc28e862f10ef0afc6f6407f90ea219c1f8823100fe40fc9b1487590d221c6118824b049203046b3486d8cae35a21f8c86d10d20fc2436c8690466092c742486b8d5e07ba434c2b71091219e2448b1e90932124123824f1bb921266eb824b1e951a9634f86a51d851446424851090c32184094812d12e521864c0812313350da61b48ee890af0aec6de42539502) (ReplayFast.packedGroup 6 0x3e405b9197002242b48508527027a1c6c36991c1114a22040ba45139d860acc74e407d9286014c2898ae900a603e407e80ff2336012403e894b00fe4d9a4a6d223010d252e03f921f1471251e08980229287021c03a805315d2004402980ff0cfe46b2477c38525410dc61b88520810f014c01c9255010d144e47780528867144c21f84329277288c5008a1f21c228a2497c531230a0702491c07f2169211e13f83a88ec70a7418982628e3704f48e084d48227045c089819680a70e54029466984fe0eba2d0ceb105663a6a0aac2c102a916762ce8d370ec63b2a2cec59d077e0f046a1459d9dea11361e18d3e86d317cc08c4155855e3a7208cc923023104166db90b51d65014e1c7893b121a239c0299099020a24bc65285150a1a44fc89a826506d20554226436980fe374458a8b050bba0da20bdcb1705e2286a0aac59d0b4219a49c7405391ea239c49d890d100a014c688872b02aa43748908f2f09b2250c23b891882ab344415d894880a7239c47a893b121a014c86e8f2f128d014e47388f5121a014c13290e680a724ec402871b070a47d4797826d075a014c0bd815504fe1bdc42349499be24e44689494796e642ec091898f05062a524a2c2c71fb519f633e84d8889b11349c7892e92870bc4499d0bb144924464998910915f1bdc4574941902e17ea13fc59d04fd041606d8104927f24fc2ae403d807a288249fc49115e124f676b82c51d6910a62488428922700d4489493b871e360a49cc6750fb524de2358a9a908f0c043ed88468ae3194c2b8487b858a370a0bfc17f0a624aba2d1c87b1b6d167e1638eea84a3168c2cf8250923f247c35c49358a123472499c441087a4052498cf8b02e63642497d15f020924b6797891c86d30da4749492b9e560cf2494d2e92069248e49191911a8520d69748834924f17cc1314923876a248a492c39511cd248e1de8d36853f0c4c93c829e924312048268a592541247e8fa85f287630ec4930491da06a4ba4930491b9d86110475943b1a5d20ec23fac5170fe90c2e1858b2a92333c7c5a2491796762d1c59f93b51449245622d83e6922700b469b49119f9a10fc7e2490f9d420acc775462989b2157216ac2d50c5124361ca8bae8b130b041578f0a815b16240564361895a0d82485c07f250d242603f8e6e920f01fc814461f84e6187a34ac44b0d291a269208688920b01fc53844058a1a1012481c07f13a5240603f93248b6b00442da428780fe0a1a146c07f05190a2e03f828a91ff096c8de46998b9a1a6247ec6ed21e123ee01b922091f301fc26b466d80221462004c34700110fd617883f48b3301fc2cc44878dde121a30ec3330cd9139e37284e685270c8c30e41bd837a0a4a024c07f009123768fe88dd15c9007600e918891eb003484f48ef807242da476cf5308823d9a45fc601117d20fe1df8ee485bf20fc0dc82de8893128c250844909b123a63819304886710cc21e8fc291cf34f476383c31dd12396110825e8c533d7c3144871951229844388a8a91c7237457e84c315c9225e44b8e5a8ef72c945988b2d16361dec59948e195ee22720c3c04d0aa2061a46fccc50786333212ec5f304b9237626284c7177d236e46685e122fd1a36134868c91b3284c0968a7491af1af433ec67d09a52356315852291a7495c103423982d6008c26a823891a3234464183b5191523461e183b719e1233e050822e835b3af47bd8cd91c7a06b47404513a1d6144c87e48cda73a1352464c13f08c2017a463c6e9119e44122c1c5830dc115de2c492c30de648ec2bb80ad0ff2004a20cc4190dc1231637c8576869b0c9c1a648c3858a3b42460c6f30d7522fe2ff811c917b004429048bb81460eaa45cc5810a3122de4558b76916717ec92548af8d221b8221cc44108723dc2456c50f236e0b9a455c4b71aa521262968848915305ac24e48a7895212fc54e464b897a192a452c13d0046065c08b82e69147131454f489f897e12dc54c489d967a12d454f464b898e2a7a1b8c64b06e1226e28a83749133114c31848979c8a0ed47294245848a09641218d2a912b013c0268e36848b35841228e7e91270044011489191ce0ef46b1488f83960724286800d0759223603f8e671d5e090c754488b9a663abc12c8ea8900f201c03f8a7d217d220e03f8d4104b23be243dc2c71d85095603f82551b6e34d412b8ec090e346d452a486d8a5e14ac76748678342268241fc2d505c51cbe39782f117311cbe3978a4c905b205483f482180ea452240fc129025a281240eca57151e2a348da8a628ed314e429e8ac71c3d10be08a842e8e5f0bb451f46798de617aa061c8210185089e1138229001a1434816466f8df620b2335c5fb0c66142c32846678dae0eea326d2670535192622290da8c3f063430f462d820203ec0cb461fa78e145440f45e189b2135422191548b1b130489c45618de22072127c24f202d144e22090ea89e7047401144198832192c28c437186e21592238c1a509e61b249604127824e0e6a21ad00b0cae401a1f8c44725290c1608a90cc85ab19343248518850305ac250427f8b421b82128c6670cde1b82127c441087e3f1a126c6510dc1091e08a860c8473045422b423795ce416404841558cd619e43704099a6ee355203fc07f046202643b4906520e241040aa4235866e0ce40c691808257))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96c9469255007e46245c190390312062c456488587261dd42e783f7110a0c3c26a83ba910b0e4c3ba85cf1c520fdc44292cb02e21c5c9cf488587261dd42e785c50dfe442471483f704c61c5c467939e848b09144424d27818217bc02488e686d301fc1b4823c9a4b2ac45c7832716d534761ce8b1713522c2c58986ed23a5346e6ca81731f1d32a66568cb7055a32a2670cce11ee9343637f9048997b32f47e482ad1e2932f665e8d0d1a36405265eccbd1a360ab479a4cbd855a32f268dc64b1cbe0ed472a4d0d9a0e0efc6804cbd997e0efc65e4ce19f9a0ab478b43a399d20e8c6704d0b99d233841de8c8096a72d4c4e74bc388662f0a565cacb212d2d4e03f8b53172134166a282b31a611a9e36486a696fb0b1c6cb415582aa36da5bdc8ab0987130c5c74b69904e0c025adcb5b16f62df48da8b68863f0ca418f8a9699e300441c8d18903120e42677c80103812ee626d84df09c22ee257bccfb1b2e03ac775478d8f1a0d624f5cdbd05823ae2372c45321b51a9e37286a6905f31fc6b28d1b0c9714bc41744b38c9627ac552429f853e2bdc57e84b315e53366229839a84bb41d412e4b7596ea3e6a4f5c4bf1685245647789fb097e282204fc09f122923168ff8a12905f00ac417477380fe1dca33fd2550cfd0a7e25f89ea8143028414f461f8326187a28dc51b11891016008840496cf12941dd4239831208e2464c00b119119ae369866a849711b412541878bba061a581c57d0a3127865b38a3c86570ca419589e11605158e2be839b0ac6081a661c3391ee60cda653c96709e9320e1908b0896cf2e545b385d1171d252e14d894b053124c603f8aa705062aca09cc139126131f63978e65050627925e2c0af1389259e0d18966978702445bb8b5b24362dea595c6f72715222679086b885f30be476446578cae20ea201c4030b3609ea3ecc7d90f1121de44482bb056e21da444c88905820b146ef4a7d8da629f20f3c1e716560c845524bc1862a23721bfc37f07d1255e4ab8dd6976f2b843af421b97822eda011c21b004529865308efe97830afc15b8ec2976f3aa41628eb0976b044c14b49eb898e27aa38ccde7058e3e6a02ac7190d7e015209cc1770271138e0ee84e283630ddc0d84bb189c607ba5d6c00f174b4a9428b92aa973742b426c4b99858e3de21f1c12307c64b425a3cecd216a36fa158c2b11be127864f08afc95b7086c56d467f80224a3433f4afb82ae014a041c083158b02040294a0993c20c8c50485d115892b565918b47050626ea4d6c9ad135e46d44dd469785fe0c6c34b829a93ff112c92749f984ee4a6c13c49eb896a2f0a4cac99513d627e238dc2c10e3527ae4d289ff21c227aa4f0ca190ba22b524cacb9913c217444ca93c313cd2b6e201827695132bec7c882b31e0d23be4778b0306462b6a4fdca8906422ed2011c1dd004527a65a48b4109822a8a469c2f311a51e063c084ec93c327ec4f091b513d12e664bd898b12fa46d44c64b7585663c2259ecee51b2203ac67a4b3b85e64eaa596c6ed0cb9251e3998b20905f20bc3ff4273837609cc0ee821b128d2b8e168926895370aac0aa8db284772b8c54d823a963f07c48494afb85560b147994af5887a3de2573c1db040d2b868ef83fe95af4a4c3a341e9880609ea0f3c32d15ad015668b81e703d201541f44ad786462a5a569c5c10fb90f761ee839a82d343dc862816927a52b267dc90b51c152276453889c8c832eb45d886411781277699089dc86e31b6c1b84ac7802e4aaa18ac4c509862a9211dcae3047506be965865f062e0c5430381ae953712bc2628af29523197c965881895132bf41918ad6950300c46894a7d8db21b7420c46618cc20b041628e1092df25bc17582f116c91d963b28ce9078a3202539c015264d258e026855112c529c64e580af156129be1f690728ee706943b94a659d52330c0758d4c94c30afc1528f0e94bb148435b4a5988ca194252ac4371ff928861c988e693bb0f6c0cb49d39d863b0434f8ebc84ff09fc83b49b79ede3dfc1da8f8e93670f0c6724971941629748708a6e92df28b41768a3a925b0294496496d8a5625ae134875692bf257c93e48df92ee273c4e58065137d214646f8c7c8d1b03ac346483990a220e24b4c19d130d259e0d2819f12e525968368a9692c7432c2b749618c4618ac28c495fa28e1f9a4aec03f21f516de2db81c092b70ecc76f495982260a6a445c07f1115255e85a8f3e92ab186c2cb4373962e0bb4583405f86e6017a1eac3d51d59254e40a851892a302cc058898e8ca31b842af8650929f01fc7678eb304b234da4a6c3cf25dd232e46585e29203016489e43518656240436583508bd317042f4494b822e0c6a444c8891bad250e2d9936a922f48d483192e891df0c841968bb6910f114426c442f89aa10bc22b4881855e3c1238dc2af1e0d19864438de489472bd4570423b84762b92158cfbf05623c4a1a5d1690695122e2c48de8864b17549ee408782c2122a029c39900a501d60b584a280a7021c03a805301fa4faa0bac661093d01d61c780750602253203ec50b221501d6029803900c201f40ba8385010e466c07f807501fa03e405b80110a4e04f408a91c1032e23bc19288bb232e488c85682e90e3612042188239248a245c68189231e4905d603e80530072021c07f807501fa) (ReplayFast.packedGroup 6 0x8da182c07123fa237409488d8855310749de42278d461a9477e41c99dea1a8477b409da226089c2ce809d044e115c35e81b7086204246f7938503e201c4072807f0356487417990ad067a040c27490630da203541be8319060a147c25081c30be6278415481c9097a27ea154c2a910bd10961e18cdc844f0274218810903e2039411388ad11864e5c1be8885127a2b2c0288c9e844f042427b809d086207c403880e500fe10940248a690356487417991970d3627841be82270986167e69288ef065a2822261c85f0f6a20bc1e1889519b9109608484f7036e37bc9c281c304c606ac8cb833d20be13a4368815d0be6372a189c1731ae9075e134805103ad0c161d583ba84ef4e5c13b41c983924e5c13b8c87078633fa13bd097009e0134727426b89ee19f204ec10907f20df4135922b00e212046f7938503560bcc8309197067a040c26c86d30da2119c8318319013a201c5ad89e109862dd4191934e84d704241f790db04c617cc1fc826a847719c43fa924a842b0d5c1628716834f1b2432d409da78e085404e4187a7b63ae202dc05b0d6219920b8c0110a9629720accb711be101c6038923682a723446854081a00640040c38e5680e315ec239847d0102056423c8153070e00448cb817120de42840e784d91a12217403886d1034e108411d9328834f035465c86d70a1a147492d41538af611fc23e808102b211e40d3919b02a6004413b8305271e042483790a10172208465c86d105020ab2182c47d08e6054c13b808108f20e6c837907d2142145428b86d119724a0c156c23b27e109de23e8479260d054e0ac827704be054c132862d01f6069c17a817106260d2a13bc17107de05642bd847308fe11f423c81a704ee03ec1c8825b0a1a143c83a830505ea465c850895909b21b4418b84330936233a13bc3ef02b211f423c82630be609ae8cb824d89b20eea11fc1f104b609da0f6cecb1f8a17747e341c999ca3e9c6b88fc50f563f1a0b8c479232e01e2092c425024905be77d82ad1d450566040815882b73aec21b8eb282b311fc9118159034e054c0ad803f0185056e2bd82f502b60ba423c919b162e2c345498b15160e1bac30d863d0cba1fec3e888fd26e9056e0d3815b02a60564061804102de01fc0d3810701b6035c23c92131b7a1efc2cf416f82b22ba40d3810701b6035442e90870af611e48cd87f5271e11f423990cd278e0eb411f415b8af60564832847d02b60bd42bd847908e622da0adc47d00fe05640a9862d034e0bd48cd857b01f611e48fb8ae9018601042398d0902b607b45d287bf0a21056e03f815b014e05bc0e484d309b212540b886f715e22d3412641c9839209aa0b7cb33166e2a6444f86ed065205ba135c55d04d63a420e4c4b71145056623f847d02b237bc87c4159834e040c06c81c902b2469c23982550ed107260ac81a702064e1423c8941008607240e5800f0a1a143c23990cd1972049426983ba92830564239823d0ed311e417a88b68987130c25d84b9156d05660d38def05f6056229dc7690a75233e5978b25166e2ccc54c87b7166108fe09284d3047608fa18fc31f19062a4a1b1d3d106c519ae33586e0916f2c4c5868a93162e2c3c1b9819f12a9028e05183ac914b2dec45b47bf8a161efa126c7db128218cc358850b1a3209321b1c363114922ee36986d925b6464a448d3970a5a3f342998fca8a5b14ac29647b59122217c3da909727aa14d47ce47b59942336c6518cdd0aa21ed242fc85f1eed14b62968fce915b32b4712804d112122064409386910b230c162888491233acc65693d51d7d0c4e1898bb482d305a4859862e910b32dc9ea8efa91030b147268fcd19d6061c746485f9eea334471a81871cf5214e4408de0908f217c722448b8b1236b42454499893222ea34dcf110d36135238dc7d90ffd1c5e44893468d6f1adc6b98da3077e367235bc6b71f960f0480946b7878a0f0c7e241139f3a0b1480c40a1832e044c050460d92b24f1c4a545e18e3637341558de48b733bf41598ea48b0318f44ef444d9da20ab474f441f9c460ab4717419b833625a2114cef5089a3b2a00ec01d0452173c3e34229845200742f6858b0dfe412442984750862211c14f84d51b0625740608231159108a6008801d0bda160423b84790dfe37ec42986e10a4611d420f84571a4e17b42c5830110a600442c086ff1bf61b84291860d052a1714253822912ba3852114c5ed0b161bfc8248dfb10a61b8411485f3264e098400690fa845317b42c0857919e1007637f801d072638a435b401d803a030437f8393221248ec00e890508ee0fb41fb85b905e608a434d829f09aa211c80d422987ee0fb400e847908ee0e4c2dc82f30dfe24142f086ff22121dd42e28229120a38a422b9189100e06244f088cd264e006c14b89951a0a144c0578323155516e637f89050b721786221859c8b73115c2dc85e109aa17cc96545b98dfe44243ba85c5045216e47149189100e062468e88cc872300fc81c401d87260e5423b83f700221bfc71487752212173c2e3801d150a1c5c6c39255167607140e1839105020a7c0c047178eea2a142e78e290b3a462413181890e2e233200ec3930eea171437f9109247611dc23c8011060222142a5863704ca49545c18e15052a0072442c47908ee0c041c986ff22121dd491d8e29110a)) (q (ReplayFast.packedGroup 6 0x466c9014227844e364a0b6c01102d9182636e86088a5b14bc296419b833e066a1f1c12907c51e36469820c8ec70f0c52a4117822e1d8a201c01108051e0e85688348ed3286c03889a88e5f060c2aa471b92a2018c05789a8813f0ebc04f83a88b0b16145814401a4a6124428e8401085a4cd408a4717805617746c4894d0e2d1c6601b853100fe33ba38bc52f1eca4ab205fc039017d089e1de8fe68393274c11381c88e170efc4ad46e3a4c608ba083c0d9020d1a9674f82b31da105b60b690c48d47048c9df46098da60b4c304466f888220c2306c1f700a514f603f88108717154447c874d0e121d2c818853d00fe4b9c9a992ea85c73a9c3518f3b0cde3ccc35282e31baa1a8c79d8ea700fe1b8c791860d07151b8e35283771e651a961718dd51d4e1a8c79d853100fe3c6c26b874d0e1249f4791837d1e651a8e1c98f328c1b14c44af435d8a6220049bc42778a62013c13b42e386ba18347818ea700fe0cdc0c78339246e062c36982e312dd0d763068f0306ba352c12d8ea71cee1a8c79d895d03ea38cc134818f246e330c170872e8d4718347818ea71e7a17742448337031e0ce491b818b0da60b8c732467da46e014a337c5dd1e790e2e1c58cc08c1b18346608f3d0cde00fc34d8f3b0a5619f478d930100863a9c719825b0bba25ac73b469b83fa43ea33ec60d1e7a19f48cd807101023a9c2ee8b728cfb3cf4337803f076a475c794466f9a960d761ae8f3c8cb7124481a415182a223d2306c1fb15f5181e0fd80808b47168c160887a8ab301642ac45b7a33603022cfc669003620922bfcef9196a1c6c76a457d9de632cc38d8ed28ac317ec8b6455b858a4e922a5d1312151149e2e7867886ff0dfc3af451f8afa148431f45119a1e473a267c46b2355130e369878288af1acc35885fb12a505be160816e889b013413b442f8a6e16da210c6bd0d761efc2a38520883f143c2858ac725490f4e831923523a90d261a487c0803b466c00e4273834618ec0a740f58ac215fc33740e78292014a031c0e700c611fc55a406381ce11f403140e7940642b403180e71569018e0318ab081cf03d420f406381ce280c0318a9283b31f3c8fc40f588621d62073c42100e209cc8b78ab680c7018c07380651552071c07a89312446264207ac0e70911018e073806309122aca031c063140601c41398133156d018e07380650346039c55481c7154e018c2f489910b5e2e7455b40e785f60bcc50185d11551018e8e787cf0282068c06680f500c61cf455487eb0f921e9c84687cd0f761bb486385c125a60ef41e9826f0ad2074c0ec80e70eba2abc3cc88f08843209c5594273932212f437481a5220a1f3c3f58741154e16bc2ec84eb04e615d436588c70d3a3bd426c861708ee2ad2139c4eb0092385c0e3857b1552280c13986fb0ba22ad2139c57b038e0ce465d82fd03a609ca20fc4771559041e0388053020d0cae19586ef24150cae59f86eb16810c5e038805302110c1691586310101075e2a981d685ff3ef47d683b91f710b661df93ee855300bc0e042778052415a139ca0315622aa490d8ab4849f250c4754247a08e120211ccb551d9d077626786bc839b35141e18ed0835b1b8416b886a810302040d681fd0cc106e69758e46835b0e4c040416f97323782040c02301021982095c50b0a1e193208ec55b03990286038919b2401008e1be82f30356020410380e5004602849c28c7920c2040c30f823d023a3c74571411d823a1442050c02305e606ac0408207014203ec1a589590a2e21fa050c1ab067a1b548cb90ad00460bcc90e8081040e077489b838701f6074c038834b0c162ed441c846b060a1364095832b0e31008e040826505e606ac040820701f602e412f833d0da61b441c3854b00460d2c5da82d90141008e0dc82730046091c2da412b88ae2f0a08ec70b1c3a37240bc8d8927ad027627b855c8103027401f81f1036e093c0d5921d05e642b48cb833d0da21b545348081008640b4285850d0a1e29e430682ff0256217418e810702ba0aa408e412b88620394261812b00fe05ba095c0710b3e2782040c1ab232e42b490e803f036e08c412d812b020e05740d682390102113c28f829f1dc90206072844f0a3e0a7c67a80811d1d08e60d5810708d60e6c11c842f235908e68cb81ab067a1b4442e8107215a10c4235839b20fa10bc28b88cd0842252c14f8cbc835b10c407282391d724f6c072844f06f2147c14f81ac847322b49ed885f051a00d49cb878c825706ac19e86d514d21b443719197215a10c407280fb025608e41c3843101ca0c5c5da816f889a05bc20f93e1195108e61c388ac8257149c1c380fb016e0c5c13b8191025608e213bc0fb014e01c448a8bb50862466c07283ef06fa181c33e88810cb63cdc13b8a8f0d42340233ec1ed04ee33fc332c5dd19f9181e038919b094a23341ce866510e2181c4b88a8f142a2114525466580e2196e47789fb02462822303c87112e213b43e487cb0f4e1e8c8c683cb0b5e293a293c387098710c4072837d0f6a2254650805119a510be06b80db113632e218bd2cb016e135422b81150a4e232421790850c0e0c5a127c1f10356487417990db232e42b407284d9060a093c2ae8ef31d9632cc716886d2511093e856919709b20c14038824f083b0f8c048424f80e2466c488824f0bba) (ReplayFast.packedGroup 6 0xed4623425784ae2fb412b803500ae110407e837d17de033c2d5c39317f1169626e84db088612445de40fd8b4a015a039c3b518aa026c33f80f901fa2b1408a80728b4b0b1461842578b4a318c1e18c3b078a31741c6838f0e6a317c5eb8c0306f2095c8e18c48877b0ef41e18c388b4b16941c3839306fa0e546218c37187e2f4c3d58c1884af095c9a545a58b560df42d28057076e00c41e18c5718a2033c218843b0e2231ba2d5c393078631ca2d2c05700621e3c1e18c6887130e545e94375872a2f6a067c0cf06cf413c1b24101a2d6043c386405798ee0404632805707022f8202bcc6502020ddc622805707862ff202bcc6502020d9c62c8377188a0dd460481b700ad0d9e0808c65076a0ddc622410198a604045f0839518c904061ba8c09036e16945fe8367076a040462c436789c2137c02783670e0a1f846328c45071231d42a7925f1839169663283c3188a0e2463a87ab1839163e27084df22ad126603f81c086eb0b0461a413f8bba1c62080c09b18ca00fc02b905317c1015e63283bf18e200fc04d80bd01ca04042c78c5307ae1aec24c85150c5a015c09f83748b1f00ac27084df009e323c1b344e389c639122c1c53f0ce2163a2b6c067200d159658d817d163615942bd8a448acb2c6c5d090ad173e15948908ba327862aea2b2c2f30ba22e5a29cca7502462b92299ccff0cca32ca272c07f0b62206a0a8d1930aca0542271cd1f0786396a1f8c4c1033e477484584e487a7205c30143c989ee3bd21d9cec11a6a0ebe1e18eb286b74abc2b64317801a0c5a022c35b00890c5e00d8ada8627138c34442d9a4760b62183c58b24750b6637985830bd50b5688b86a882cb09540b28062859f0e1c76642ada36a2bfa0f0c5ff07e106f60f8841f207105760de81e102b9092e16c8fe90766400a003c7612062001a110c1f521dd087e0fe9040832b29dc143415d8442087c16a4125866a2b4a06dca7b159e099206bc18d01ae00fc0db815d032a064c45f8675214a42ba06bc03f0d3606dc0ae80d701f2036c07d8193010240e40e7850b0a1a32e41cd91d106ea11ac092824b05590a2e75682bf1dd5084e2e58d5e82cf140c3f3875509ae4d2c1d1414b812204b450041178a92407a076c63d165903a6230927a81772a143ba40b58cea2262047c03b017501a6034808f1eee0aac9c38f1923b2003c96e40699eee0b140348fcf1e8a42cc33a92950c5e114497e408d8722098a034c0691f6a1694052808f0faa3ddc16282ab270e3d1478c91a90cea180497180ed261e111c08b9043075d01a604787d51aea2bec67480251eee059c767894f01d60234393871f0ede01a4026804f1c963eac68b826705160df4792408d9aea03ac012808d062602d2047c1671f9607c40fd8e4b19d201342a88027011e03a4133927681d303a4745808f03f633a401381671f9607c47258551009a3b3c03f8f770fbe35d418980690e3a1c84818872923c202d4164808d1f6a22244969035038a0f4c1628fcf01db114497140e9811e07ec674802702ce3f2c0f88e4b009a0c5c767408f9eee4e1c0fd8ce91d9e03ac6ba80e901da07c4725804d00fe3ddc6218c4102ce3f2c41e8e8b04d20b3c3ae875b0e4640bc3e9814b060e023c109414b804e01ac0a587430f4a0f2218bd2fb059d059e0fe81cf062e1a6c00785431eee14e40b385328a734e1c7bb453385563c6218bd127062e33749c181fd12ba0c5c893854319ba322c2998451078233fa299c67323de0aac65f43178d36003c0fe8543062e14cc0b3c16725ba4bf43bc453387061a6c005800f03fa0c5c5d28acd12ba073c29c8fa11ace14cc760844101d6425a29cc1fd12ba073c16287b4862f14e40fe895d062e2024408431783fa25740e7854307260c5c11d845110090c5e18b81cf036e1bfc2f7882710c216ac402453983fa25742dc867b0d36002c2a18539104244f22dccd490566369a29cc383159a07f44ae9041039e098c2dc80eb0a7224b41ab45398a72110484b4821a1de204e1c984a690130e4c404481187263ba2404c0eb1b29059e30486010ef24f4c96e86b30d621b840b3882c90030e4c6c1442788c2109a3e0c92921851ed61c993c08f33475c03346bb87ae41d2214c03f0d75109e22184290036109a016c02d004e00d4640443988723e52299c5330a723dda2cfc491061e167a388c4f70922134a35dc25b242d0ee60fd8052868b0d14404426f8caa05340a942278b8209ba0d3c6c1034d054629086ba80cf1e641da83bd004635cc1c3822680471e641da806700460b047ba406780ce008c3f48387058e402208fc0bd14f60302033c799076a0ee403340238f320ed41dc802300cf40041c38fc480471e641da87b51bee1e641da83bd1ae63eec7ba802300ce0adc7aa40ff82a22b3a033cf7511fe3a2412180930b263b3447f8e89007e02f492a809506fa3ea40eb8e4903e24c2440982d119c1008e1da83bd1ae63eec7ba803f068e039407f8ce71d9a009c011825b1d1206d404987c124464c24724804d25f21d9c3918711023e019a3e0cfcd058a3dd2011c7c125ae008a3e0d1970141008e07f8ce7029a3d5401190648f6b0e1c39a8e0c89fb13f499647998f323ecc1df8fef1f0a1ed41608e048f6b3e1415b8f5d058a0aac7fb8f2708a2151c9714799870e3f9a050c0a100e2))) (q (q (ReplayFast.packedGroup 6 0x10ee03f8417135242b458981a5081e176464c86190a4a2c1a215c6f722de4d343708cbb22420b6c180431f881e105c03f89a9215a2c4c2ec8c990dd60c7c031815f0aa90c7e181831e882f039403f841180c6048c3b4440f80fe018c03f8b15104e4dc21f5c5a3249a05521e8c6fb0d690b5623786e905a90ef680186a120090b2e35886b30dc109ae228801c84070fb468641678f3a3b3a0a5c47900a503fe0408202803f0b2c00f848880471a8c0a5401f8cea161c00f919b24aa1be42f585c90cc638a400883f708ee11fc01188ff007e173c05e826b012e0a0418d83bc8047466c37c85870bd611dc1c383f70cea16dc07f85c90cc608c432985d90b9e13645e08d0302ce008c80943c183e2345a1dec93b02521dea17fc8890231092e12582fe876f16d4371436b8cbe1a52068c5bf073e0f4489980d106d50e5e118890303a2201a1c4c6af03d50c460088522824b099c188859a8007000c0924381800646521bbc0030e290dd600187dc86cf000c3eb4365887a3bd212bc033006a36e20aaca9b02a905de774883f1d8d05ce1c9866082230ffc65240fd818a149a07cc0f9040e035c10540f7887e2bd2054c12300c501ce32984eb11bd015e6c985dd1b2900c629f8590800700c41c1803100060e4c6244031800601cc6248031070e30da018c00300e6313c62480a90062015c07e8c4d08a203da07ec00300e60efc62840e9888e03a2039c07306f20df461d4073815201cc02b837d1806317c07e8c5b088e118421582af184103de07e8c4b0802311c1da8c5080e701cc07b8c27056e30c207bc07300060df461682b7184902a600180a917aa0df45eb40a980060e141ca8c4880e7015c018803f1a5a4c2441e80a917ba2f440398bcd179e2f7c3b685dd121502a6054803100ae20f401f930903c203dc60980fd182103de00180f7189e0df462f40f781fa306c07b8c1681fb10dc8b987fe81ef14bc1a9864b12d6177496440a98062015c41e803f261203dc07e80a91832305462185dd12d90406295875681fb000c6068c0b06ee303a07bcc3f070e317a039c03100ae00fc984883d179a2f445e7800717bd000e00180f7183601cc634839517b2163c38287e1279a0e4c63340f7815203dc039810117a6163c62187050fc230649e685b881ef01cc1ca80fd01ee015c22385ff0c6619d43388c2902222f743cd872524d503f607b8057088e17fc297854f06ca1c143f080fc82030e5403940fd8ae218ca07bc057088e01cc07b80570a7e00c46398023077e100463540f780ae151c07b8c07058230ca07bc0570a8e0ed41df80f718020b0461740f786ca1c143c4879b0e4a015c2a3844700e600c42008c05006e23ec1ca85cb025249ba039c0a9000600c461d8c5b00e6143463183b518aa0efc9298c5c80e7000c62d80a9187603dc008803100e6318a07bc0570006316c22385ff015230ec1af8031073619c49278c63076a31541df809b18ba12441ba9270819f114c07b4003800602a602b838702ed000e067916b0f621e5c00180a8819f000c02b84311856033c60f860100ae0b0415b8bff252a308a067c00301fa1ec43cb80a99876163c1c44003886e000c3c487050151000e26e84df019e104420780030a0a0d62067c7b10f2e02a61b280a90b1e04441c98bd681530e541cc8c5e80630ef401884f7078100c626e84db00622bcc2708bbb077a033c1f783808063033c0188257078605cc6194031877a138426d8adf00620fbc4d04031819e095c26d83c309c22b7c45084df15da0f041de803106a60d0c05483b706da12446348c51259204041b3804f18e60e5c5ef43b784ae033c1db83c318ad0f0612b80cf07860f0463743bd819e095c1e18c62870302bc4fa4257819e095c1c083eb08da138426d83bd082e2b7a1dec01107da015c26e84db082e2bcc57c8c43078a0ef42d78c3d07b20e9c24b8afd0d66106461585472561105e0b98c2a87d7095c06784df09b60fac5768bb907de02bc4f943eb89c2137c1fc83eb15ba02bc4f74381870e095e61d805702ef114c2a290db18060aec613867523de1782088c3650b1e2f7207ec5f90222105a067c0fd0862015c067870f22d6111c5fa40cf8ea205dc5f280cf11f22fb20bbc0fd0862015c2238bf522d61ecc3e2825717ee137426d8be317d605dc264869d05560adc5f38be90cea4c7a12bc0fd08a2015a07ecbf30b5603f45fb825717de033c5f6843d06cd03f65f980fd070e2fb207ec0fd086e2fd45f984f700ae17fc5fd83b517e21ddc2489271003613441bac4630d6619a207ecbf3019e2fb407e8bcb04ae2fbc1cb8bf906cf0d9c8c740fd81fa2fbc12bc37d17e503f60678bed17e6163c3828789231e16aa067c38717e5015e07e838704ae16942f780570c5a2f4a02bc25701fa015c067843b06e9033e12b860317b6095c07e8057006a0e0462680cf072e31aa316c39501f9180e07e83bf072a2f7a2f7c0fd00ae18b430183bf0bdd180e30180fc8c5b163c827866e8c070df462845ef86fa31322e5cbdb077e2f7a2dcc393187d095e12b85a5a35e015a12bc25701fa0e5407e8057006a1e3c2d2837d0b71169602b80350f1e03f427b85cb088219bc2d285ef0f11172e02b80350882172a2f7c7050b1e2f622e5c0fd00ae033c1c9802318e516e607e84f700ae312c62884410b4a) (ReplayFast.packedGroup 6 0x465c4d4405589a6039426a806316222c4c0cf84a50e36043c36086c70dda1bbc1938b150c4e015498b87ac80ab05840bd839d073e2c2c2e480f5160e0154063838102624b1450d40c7818e03348228b04821f2c4c0728b11033e22c445a817b094a44143e7814101e603c48d080c701960334064802716162c142ea806b021e0e741f68bb6821f067c88287cb0f461f243de8431010e0f1c1e5810f0a6a23a224fcd45088234da0d1c29511ca068a24ec03b0735126e3b2849a83af075c7c8449b990e26cc67f443f8556144a1b5d26b219249f20ddc011093d004e0dd8012868b181421f414388960daa02fc14300bd023e0fd808e836706cc1a24499856e156a210c029093108862a18220820f06ac08341b7836e108222bcb3b04190fce29f845681eb0fcc07a405b80b6492a197cafb0cf902ce05889cf01662692193c327215a2d02193c327162e13ac25589e916922a8c1978b45233626e43b991dd03061c1c3e5432f89562d245518327162e0cbc0bd8d2e864f2a8c2558b4909362ca42688b450d060c9c0cf849c89a32a8c24d8b2902be12ac5a483270dd2466c2aa89b88937203424d8b21154601c44dc8733104e2d12255d1971372134426d8b1709562d14551880d128d136e55184bf09562d14551919714a626e2268cb2909d612ac8cb89b91546057c195886e8957209c24d449f8b9e188c46a449d897a4f6224dca2702462a8a24bc32f033e13042d884e50d96446a216c38700d501061c3804087a7020c33f435b9c8a1ff47d242d593422be43a08abc839b073477e422584c217cc1dd41b18aa20d6a0b8c1e300fe05c40d889d683c701fc5a941b180fe4ec41418a2b0ba22d2a0d1c579117100be0d18037005e35ba0d1ca811be104561e9842c81c7038c08a41658a6a40c43f085b31be9042e054883302f502a60bd82fb05e60bf4174807f02ca02a4704807f02e227840858a2d16c2068c288814f0bba1b2416a88c7064612942558b57122e2d7a085c0d1036201fc08541b18c7a01fc9d891f921e62cb20b8cb8b0f422e42054c07f13c2185c0548a3a82cb05ec37b816503c6077c0fc81f102e205ec17981e3009207e43ba86f702ca3c44495817b03e2012441480d10c3e430c0d8932e83c71bdc0248cba82cb01240bd82fb05fa078c37b82f3197618340f880490dee0cf40c6827b02f632ec0ef80d1002201fc0608165044a11820b2c17b00921bdc65d81df067a062c0c4801100fe0594230c9610d850596286868f2356059431f844b008a13ca128cc9b216a33a2068d19701a1004e128801281a30344054c07f0151034604180d100e201fc2308a3b0c7a466c51c8a3d0dce05ec0248a6903a61ab483080a712de018c19686770b1a28da230d22b02f503460bd80490d5a01fc068922b16c9034603f804902f61ab48cd8b6300e228b407282670ca61bac143876d12de1c1404192230102183c33b85df16c22d640d184f50a22165c3e687c90ad22d743fb87a701a211ac32e8b5f0c6218e445744498daa4f9a20ac8ef13f628240918321065a299a209d06525ae181a145d3890a8108f60bd806a834301fc03541778462247c11e41638a9e24ba08dc547072101ae035849b1dd6114c0bb40e9883e43ba035c49d00d619c49258601093d01ae0748ee7023601ac4f5411b8a8a436c6de8857055e3ab49718ea081d303a40ab805303f627aa074cead08c203a424b8eeb05164912074c8571d5901ae7638cb10ace0e6c07484490236183c48787ff0f261c943c487af20620ba40158343051e2c7c2688e2b1dc606cc264804d25ce043c20a841327aa1c0c03580cd0342058a268d063163e0b243a38e2a82373bac08d817788a205da08dceeb0a8e4b8c24f40e98ace0e6c7638441086e3bac77181e101d23ab408d84608893112475644c995ae1ffa24fcea105563ae224eceeb09370b1475c4497857e3ab2230c2a51d410a2e0fd817d0515112615b8eb885170a2c890931e863b020c86e40b1815e02c403142818ba22eca09ac13500dd088e911818f046a31f20b2d30f249a148411140cf806a00cc64a40c39d6e3acc1da8ec0811309940bd8164808300ec1c7810880770e3c01d872b0112125c044922d01120044020831d08c2030c2228ccf0a1e033c92a8280819f0104945842c81870e1c044803b0082033c061844888c30c7401d838d041a192424d803b0082033c1c384490d7a0a7a18ec6d100760ce2061c0110082495445486bd11c1022601d8041070e0c7404480b70681022602081ab018500ee8568089089e13648cb803a811300ec8cb838701120104067803b0102073c1bc885d08c211145e0932888c3127c24e86db013649d436b4089a15a0e1c01d919700760104067808111c2073c26a9328807701040678379002211848568497087615241c381f10c9223fc81682310d7a48b405e92551152022414f8fd51fca3a3c77290030076395a24bc0410e6a047a236c067202511860e7843a88933d8415f9004887f0b6c4ac443b8082047a0ebcf8f0d3e3e2a01dc59303ad00e601c803b04c90d6e298835a88571774033441789aa38a4224440f862e3cba18fc07f259e09a4283417b80fe05ec962936882f7103c2ec841721ce012403f831f161205ec58c8693085505ee03f840f082e42b458985d9193210ec0bd8ff100c5)) (q (ReplayFast.packedGroup 6 0x5c41f882b104b637c401481f71c8a154492f87e10fce40c43aa8005257100a607f82b104b637c40838fbb00d63c947de852b04ce338c014859885633eec03580ff020e3c941f881711f7a14ac133825f050f07ec0f88ce30eae39120b8c0ff020e0c440b841078202041c143878d070a0402083c06b1e4a3ef41438fbb020e03fc15882fb03f607c417e82f319c639140038e8704b635bc075898913fa278c2e890ad13ed001e48580070ed90ac67a982b71edd0a1e18a806a820301ac080831a84471224100c67b034507d600e8022820345140fa8fa500d601fc0808f5303f608047928df106ba3eea080c22305d207d4080810700d63dbc0be8339066e31f4369818b27c60ad46f84223810a07d67d28ce307360a1c0fe8f5303ea1d74391926a83eb0e6c2c5828703fa3d4c0fa806b06b60b242bd8222850f37c41cd8f6f00620b0c7df410180d6099c15882871f7a0dbc0fe81fb03e23eec7928ce3020239121b7c06b06370c6c2f68314863700c47df82c51edd0a1e143839b1ea60afc0188fbe850f0a1c197431184b6330a143c2b123ea099c7d280ff00d601fc18881f503fe39142028ce3257a1d6c8178771050e096c83a837a850f01ac6b780eb050d0c467d2826705623eec2a7806b073607cc72292bd20621f8492f8fbc85633e94035807f1be20ac41b7814906223eec13b808519c50c461588df104ce3e94035807f06360c447a981f904023914671804d10b50dbe1588df104ce3e940358fbd0a6e0c447a9836f0c1a08047228fbb1e4a184a1b7cfa519c60e6c21081f90e960dbc72243119be20ad47b742b185623d4c1bf805306220e6a1bfc37f175e0dfc03583f107323c92158c0ff04ce3e940358df115f6338c7de853708421d2c81892bd0e9a1c249e68fbb101a129c33d8fbb00623914877934905610dfe6718fbd1f4a01ac6f8853708421d4c391804f00524142083c37f1be201c48cd80e500d601fc0d584c700a6041c671885d07e23ef47928901108d131e1bf922307e7465c0418081060a158c01891bf19b10dfe04181092446035c83743159e4a0fc207fc0ff06290c6e29b8fbc81ff03fc035817b03f23d4c0fa83119be200c415e8fbe81ff01ac0bd807f1c8a0c541888df101fe099c0b880310402426c671804d005239f42a983831f4905c66f882bb1ea503fe035817b062a0c444ea806b02f60c542c5831101fe0bf417982fb215a05c207fc083006203fa18ac3151f790c460fe81ff06360c447de431b9c8a01ac0248e8704f209a47a9806b00fe137491b8a2a86230c540fa83110a86074218ac06b1f7617b40ce43119112360a172c2fd05e60bec4f0422b857e16820a3c17b05fa0602039c3d10a86088410f902d06720cdc11a800d001e1b4c368818903160b940398e01028e08aa039c31b052e0b62032c01913ae078c0398283145601945a5408d811a097a13fc26d0239092e09489a2847703841bf405b8d661f6a018c67107260e0c00890ad0496114402d91f504fe221c26986b10d66124434c881500621724270823a80b7016c13fc24b0a7e19c4188405b849609fc83a86630a3a016a13fc393049609fc2f9801104c60c541f983e7809201aa18ac24b08a219c48d5427fa15a221c125c38d072609fc40286710706092c03583152042136a18ad1f5062a034c1f38193222a18c48108500849709fc125867122190b5625e84c705a9092e1c68393100a1f1c1018663049509fe008827f0be2230213fc38d072619c429f86f709ca160c5a788050aae092c457827e89cb004429f851e89c3034c03544df9bb233e226ec14d19c5136e83a824a8897112c20044d18be613161ff824a897744740f744b582fa4b143518090895f12bc1f844b3897e1e02257c57b046d0dee7d6837b1c8912ae16392108933066c4b388668927059c83a859c88fb1bfc537418182f602a4179817082cf06043858166883711dc01143f195420fc40968b3487e33d8c23c8a24871717741c58e5a873f33dc075805686ab067403340e389f213ec370849301c50cee2908354862311441884315a3ea208a188c631083618c414ac6330bfe17f485682490c7d016e228805a8347209c1c98295062a097c53d8265102600442c583010dfe0cf43e38189275a068c27842959026162c34d854312ba00341c983150b0e162c4138dfb04c60c0437f833d0f8e06242e293ad06220a549994315871a162c0bd919b01822882146c42b051906762ee807f0701002e0de800b175900660318019024628e200cc06308f22de403889cd073e2e04058847d171600645c9831509620fc45c386cf16d9006603889cd033a11e45bc839f171612ec27787cd0fee06a400c833b258a19041748b910c362cb21cfcd4f08d61d621c0c063024628e423c8b7902f60e0417d812914710e0691b86c2862b10c427584d885b312645304115a3fa238a071c0e3022904c640f8564821f162c54282d8818f0bc41934021818e008418a8a99098e2ce2063c02108ea12ca010c4a50042031c44e4021804212d426284a5018e11d4598402182622a642578a9d021e008454f4131821e11d454f410f894a229c063c6910c7d015602a8063018e13340968b0c818f031c4d48063162605ec58c80f5865a1ba439791ea818f465c58c8b1323362c54031817b065a34ba02ac4d500aa) (ReplayFast.packedGroup 6 0x365c22080bf1a8e002c68f84c91b260e0c6bd866f0f1240c43fe40bf8566365a05bc0a9005e194c228854723de35841558d46811f01ac2f6805707e100be04780b7006200bc6968675017e0c9a017c0b70062364c047814900e23554017831d1a3e154485e87e120620e146bd82eb0ff900be0d080b7011e344c03880311b2614bc1a9802f03821d343849247017102de0478399011e052405b83b900a602fe0388353005e344c6c981f700d6094c68f8057036102de6c980711b2e023c0a48d55016e344c18e8d1f0cae1f943c8866e81730e146bd40b7857a365a054cd13006e00c45be4037806e364a005c1f10015023e047808a81430ae46b0408f80e200c46c9852f190a00ac09483590f161c240358d9300ae140a038c08b0062364c04780711a25023e6b786e50117365c03bc2c51ac101c62b381bf006f0a1c6ca400588fe0e6c002808300a601dc047818e800b11fc1cd8053228a11dc03f80050ca601c40458fd9200e00dc707408b80fe0efc04585dd095d022e70690010ada42d412f84370cb63fea038c47f0736014c8a2808300fe00143298381207a135c3a6870900e20f0c0ce8355017e364a038cfd9248e401a01bc03702c501b689090a504c6063412f827b007e4c242e74047a39e1f2c3f987cd0fee0bc4191861707c2177428840418c7a0dd2000c02d0106011c00080410116325a020c041008e00b400080b900e20284036802881430004041802d008206fc67684df0cb6097a038c083005a0b1c67d4041810600040168cf3008e00b4035803b005210dc491400180e202a40508047008208c405b80010062466c1c1867b271e00b484d80e5004203549298159278a251206ac02d01ca382c9e28fd48003000405440b780e202a4050802d01062174020802923360394118908920de06ac48080b70062426c33d938f197205640dc90b4816f011c05b80b9068101c604180a9062a0006050802d008200a411880d521360e0c038814d005a03940008c890e4a38443c9866e81ab00c4054c0a10082020c01680a907e60832054c02d008200a4040806b014240f4312823101ca4bac054808309ae1d3c3b88195073502a61c58e588143011c041808b816e02e4016906f01ae0d02040d19b07e201040238083005a488c18a839b211241bc1f983c101f101c6016802901ca3d644768e82808f020c01681088067092c29c402d870e0fe4041919b03560e4c39d8033005a011c8cb807100fe022c9118081060a408421882510826040c65c8152811700cc038807f23360e048cb808307f20e4c01680470e7648142ee80a10b5e0bc41728cca80e3465c8cd808307f20e4c019802d008e1cec1c38caf196a0efc90280a119660bc43ed80811955011e1f8817b004214cc65a85b300a900b6019839303560e1c8cd80e5005a03ec91189b1008e05ec8cb80d9049e3b3c77c808b1da9011e8cb8083005a00cc91184130726081c1798081070e18941f7873b07f2466c072807d20421f6c83a84931a0602a40f7853c805b020c0198387022600b41ab8119057e05ec0408654805b011c04181ab02d2040c06a8def270a13a401983ab092204f45ce80a1070e0e4c04183f906fa044c44880e5008e000439287931bde1cec0388da50da6091c21880a3005a0afc7e7416980661cec1c9838707f201c48cd859d0d6e01fc0ce813d00c628dc51d8b9d193a28f2023c37d008e04f60d58083020603546f7938509d200cc1c383f9022602040bd81190b3a0eb402a850d03960da2089c1ab0106040c39d838707f2465c810888719720eea06cc43100661cec1c3808323360c14318817b049e08e2023c083070e0e4c0d5810301aa37bc9c284e900661cec03880e5173a09bc1d683ab204222440238431127e01fc36140338066488a023c0d9029a00b66ab80471e9e00b46e240d9a12e013c0a68d5107863d6a051c02b06b1011e6ab8d1510a217741194033a32e020c023830508621cec040902107de08c41c9838701ca0df422884930146189453d822501b20eb405c8033038242d43a783a30ee2416c146804f02f23f82051c3870e76465c041804701020fbc1828451088e0fec17983f900e2151c05183bb107a17940b48414808f0fbc8cb82310e760e4c1c3808323360fc401080470c624084218844708a207b485a80d923b2003405c93850ccd03661c38a7b075a340a023c0710e760c041f781ab0106004419e86d301b2040c05c80b7027a011c1be836305a20d2a023c0110e7606ac04183ef01b2040c05c8071067a1b4c05b8301027a1b540118431070e0e4c448919b07e2039412d8391226e142c286907506fa0d8c0de81eb008e044c1ad8ca9212e1a921adc5dd06b601a49ea8d068227019c089435b8bba01a415993d5197d03668cb838707f2064c06c80d501f6098c2f988db07750c6e26988af09b10c56018808082eb01fc2d988ca8147408403e83a9014605d20f7c04703dd05e60348df902f23eaa188c0671fe90b0e0e782b580760992158c52b207610ba144d0a71e610a1e03585ed04ca06720b8c05700d5041e42583bc820340f403540ffa2fe1b82014c101070600162f6806b1e4a041c7dd80051ade00a47dd852b1f7900a61f8826700d600a46f882871ea6071c0c7857b1cc900a61338288800b041c1338fbb01fe01ac03f8fbd1e4a)))) (q (q (q (ReplayFast.packedGroup 6 0x47c1b782510466030401c880f04be01b410382a7063224740c980ff035a1acc37a837b06e103fe34983190322081c12f86dd26f60f7c34a899e80db020c01980c1101e01b49bd88e504661e0c8b793d30efe3e0c011406d846600cc97e878305960b4c9e940338066030411992dd04a200c404186f7214a45bc0c5806d05fa0bcc07f803f0fbe07c40e280bd0136076c36e84cf0efe078423341db83b61b642d382be83b70b8437040ff81b629ec12f86e3040d01b608d864314f6097c22480fe806711cc03680c1046600c4852818d106e08fc06d825f1e5a081c13a81df057200cc23188af171100ce06090ad00da42940c58837031a08fc01880db040e0dbc12f8275010600cc165899f06e100ce85690a5031a08fc796803101b6081c0ef82b905fa08cc96e863902aa0ba420e83e300664e8c166406d818208cc96e80830c9e29b40a281db03ca046c23990ad0dee4204852806d14f60dbc0c6821d04ea0ae416588af06e21b1441282470ebd0dee1b683e8854f0a9c571435d9a060d747d38fd3076a3f72156cad116020ab456c426f89ee02fa04cc49d07da0fdc04c826b09b102661bd809704de105c05f401180220262047c011011d000600093b0823f000408f4065800201920a3c001028d0dee00091cc85ab000416a4181800206021bac00109310dc600084d081c70004071433b80220cea088c0010221078e00081e281670004059436f800210ea0a8c01102a10da60008a7081b7000406d415d80220572109c00104250d8e0088584813f004404f435b80022f121aac00115c1066e000819a867b00042c043258002329a03ac01100e90c8e0008c7c863b00049d94315800226b2182c00113290c06000893285df000456a42eb80024392170c01106e10afe0088a7c857b00044b342b980222582159c00112310a360088418850f0004430427b80221882137c001245905ae008816a84a3000492a424f8022116a125c00126b908f600089e48467000494642258022174a05ec0010179030600080c0844700044c041ff800226220f7c001135507b6000898e83d700044e241d7800227420e5c001139506f60008976837700044e741b9800226fa0d8c001138106ae00089ec834300044d74195800225f20bcc001132505c600089bc82d300044e14163800225fa0acc001131904fe000899a827b00044f8411d800226d2089c00112e9043e00089c8821300044bc41078002276a081c001138d0406000898681fb00044c140fb800225ea07cc001131503be00089ba81cf00044f340e58002265a06cc00112e5035e00089a081ab00044ec40d180022672062c001134d02fe00083fe817300044c240b780021312054c12315d5028690784a081331be431b408f8aee043a016c02d19a20e1c66b402d805a109463f402d811e022c66b802d19263374656803b19a204fc04c402d99ba00b466a8cd7076a0e1c668402d807e335c01691d681330df4669408f8726335a009d12101fa020c0088031045a023c8c490ad031238a433c826504c618fc2e485c70b8a06ec2a380130a3247bc2ff83b10491023e04780fd006208b4041867904aa151c816800d257e201a047c0fd0062209c00886790b8e17142304083811e00c4041408f818a020e29385b7011e451433c8d870b8e0c1c3fc919b24aa4a3471484230de64424041801112c2134c04c81c5038618dc2ff80748133466c06d8a7b04be0ff45a8822f26224ba2047c03b0106122413588270045020e35e937b006219e2040c0ef22e1000604c92230102020c016808f062a04049118001010600b420981088133028429b8099037e02040008083005a466c072808f00d6034467b819d0a7a013c3c68fd6814300b41608f8e813300b4000922301060c5411e408f800200b411e408b9f3a023c7ba8f8d0786022c6b2408f870e3e32045c02d1d7e3e741df8f9700ce026c01a8535014e022c0478f9e8117022c1638de8811f112c7c9843706b21e4c3aa8acf017a336c01f84211bd1022e6b28f9d005a00fc3cc407788823ffa038c03f0d35017608381d680af088c2f6402f80ee365c6ca802f0732364c05c807100ae344c09f806a806f068400c802f073205c2017c1a10062364c64280571a2600bc13b8d7b00ae0e0c01b4057805e01c41a9808b1b2614bc035808f01323214015839b0bda015c4b18d1f03e201746aa80a903b602dc0508e6508e60c9205bc08f013232140458d93005e01c4015852f00d6015c4b18d1f03e2063a054c099190a022c6c9802f00e20d4c015852f00d617b402b89631a3e20146c1839b023a495c050847708f6191418d40a1811e0264642808b1b2600bc0388353005614bc035805712c6347c0f88d55100a016c0508d9680b7114402d856081330e14035807101160d4c002808f010a07ec6aa81f300d6022c017914500ae3994546912105c24c7c04c408f811e022e018808a805f00bc0388353100900be0548071016e035401780bf03c210dc6c7402f816e03540188d930152151c228802f0ca605240388d5505de0534642831d1a3e0e146bd87a90ae610dc22c8d8f0bee12044ff8495092237ca06ac0a9005e01c46cb8441017e355404c814d03fe321205fc07103f607f40f88c851b2601ac3258d1e816f02a40178653029201c40738c85029a355418082c9016e) (ReplayFast.packedGroup 6 0x61c0668b390126159204ec0831736026601f86bd0b9e130c08b82d3235a13dc18d408f8106096c01f808f0d7a173c2618117046602f40f4831b001a2bc404e917d01c5023e86d808317361572041c08f02fa028412d8083011e026485690db09b210cc07b81af1522004447740a18d7a173c26190ad063501de01480dd00ed02660068091095e024c2b28283024604fa049c9f903e2330a047c023010715ec0c8825b0722142c28789f90326441c09d86d501bd01960be86310dee06da030c00d034201fc395892100c9007e1c68a20803b1f8c00f801d1969015e1208746803f0e3c02b8395003d007600e80579b820b04760401d803a015c77c80310471015e006801d003e3b3c02b859d06fa13dc76a80bf009e0f3c3cf879b0e4a2d5421b926b1dde07847574057801a10c4015834308520d94738843709ee0df40da8eef017e3b542008a91079e013c76f8ea5255a024c0869258803b3b3c030801d001a3b3c1be83930afe0f3c05f83c909ee1c2c2ce809b007e02f200fcecf003b239c01f82d32105004e2fd8561047e28ba006c01d0026003402b8800801b17b41c3801d002600340d68118803b080c41385f3003e004c130801d00c600349b8401f801a17cc00f888e80af0e3495b401f8026098a00ec01d0026201a00ec2030be5004e00983950bda0e64009c489040200341168191091217b41be82030076020c3ba80990b8a124a008c61b05560b8a006c48900224514006801f0106162c7148013007e436c12882d307ee028405d81668027243400680110106451402b858b0bb2080c1fb837d022a03041b780990462097c2f9835c8023003401d8489043a00442449145001a007c0418203003a40842494011a28a003400f8832801b162c1169145070e080c00880ad0be6162c3ba932704c600340098489205a151c00e808e815b24342c5877514e6115a008c0110231023e008842321b6136408a8228802320cc37e85c90df209740088927106602b4047851b0dfa171413d82cd08460932008c8330df2097432982cd121a451402b858b0bb205a433a852d272600442fa82c306fa140c3f0815306ae1c14075816b255a05c46918d8b074206ca0b8c2cd121a054c41986530bb2015c28187e10e0a4ab43f287910b1600442fa81710cde35b20b8c3a1076a06cc49a416b9af235ac1da8d8081d7015c2ec80eb004a21246e285091ca105a641986fd0b921be4493825c8143136426a801d02d6028202bc58b0bb212241018057228a0c1c0b886f91082007c23b82cd05860b3c0fd81690d6e0c442f9859f05d60b847e58e971cc6404413482e685d735cc6908d9b05cf10dc2b242e187863924673868d1d110b3e02b8171059a451400f82030b1609842f983108587451400f902282e3162c05d91450406162c77c81690eea198c03341699a823be41e182ce80af16dc0b480570b160e1c18841698b1608b410185f30586018c1ce805707ee122417080af06d205c40b48013108a0b92170c58b1a8201243ba42d3813602f2166c38722890b0e2c58908857f220c04542b199920ac41c38cc4856744740c842b1999a0d4c42882b1007e0ed4663809b06810ac6648828f858200b213ac5cd0b4d065e99089dd2672065a022c31303860112135c63b08ba06140c3425d82f6162c4824247858a32da11fc23b0de211dc23d88d6847719d40c7421d889e09aa0fac5d5047507960a4837481a7034c0c841358b8604d20efca590dc106862bd817a80830ccc0204187a5661cf207bc0f70c8d02361ec83dc80a706440bd808d0432014c0d0817b0322023410c81e7030e0fc4029825b22ee17740b9808a830f06440c3822c834308cc96e418790260642029c19100a6129c029817b0322023410c81510342061c88687f5053a003c87d839909562bda0c3c3f1011a014c0bd81910432079c0c34053872605ec0c8808d0432083c0f3828f035a0fc40d081f503be0fc40bd8191011a08640f38151064e014c59381e5152d014e0a88327011a083c0bd81910432185c029832b03ce0a3c341830d0efa200c3558479178106860bd81910432083c08e81ed01de1e140d041f5811a06b40bd819104320fc40f381da83bf2a941858b4283b7022c01685dd01d6359a0d6c22d0321068e05e803f04bd02360c8817b011a143c0c9c80d13f24bcc661419182f606444138193035a068c3ba85c508fa004c2ec81db02a200840fa931f04ba449403f893906ba11b20c9c1a3032206b43ba85c502f646240c581890dfe05445b4923b1c520b9c0c983888323077c85681510566068c0c8916f05de0fc4175828303da0cb40f2c08b0bba32720d1c15103460acc0f2916f05de42b40d682e903220fc417582831fe207b20f2c1a303bf06441f883010506048c0f641a3835a05440d141db858605ea0d6c191035a0a0c24483f0835b054419390ad091248dc0d682eb03da4f0c18041ada24203ba0c9c01504a24cca0c8c151064e42b458e819307e206b491b916f05d22a5417791dd065a327426087d10bba06420d6d0ad163a0544193819327420c020c9c8270026287459193c31529064630b87fb1016069c860415188fe106a08fd34b23060ac207fc0ff1bb60adc6f340ff85820aec7a4406da6f6054201cc0db018100ce0198039007e20f4128816c807300cc34980310106)) (q (ReplayFast.packedGroup 6 0x22a0c0c07f003a220c0bfc52b02ef16cc1b5401f80fe007a0a9c07f1a72096475a40b3847602cc03f801d08ee027c25a40bd80fe00f204fc07f013d010e1188042816701fc21640a58b6605b204fc49f04b2246a04dc42d11cd025e1188097012a054c03f85b30039025e118808d25ae46a4021807f100e44840f882fe811b08c4060825480ab001c832403d885a167200dc5af0039004e01e803100261fa41e9839b0d66027c00984cd04760f4c04d90ad0d6205fc16585fb03be11942478480802700c404f84cd047646ac35990ad007a1ac4307801b075a029400983e7059617ec0468639094a094c01780190166025c37587cd06da1fdc328865d00aa0ba415082db070a0822046c17700c600bc096835a8027436c00992e50119029611d86b30d6200f404f84cd003609940c080128037006c05292a325ba0914131802f00c6346c05e85e0830309b4069806a817b436c1e18028813f40d404f80bd04c5027e11d809f235611542869035007a03041cb8063005e00a41e18d1a813f42b404f862b09a5027e856803d0d621acc26986230572157c04f40bd813602f2006c00d055900de006803680e70034039417f801a09fa0b8c00d05a905b600684ae82d700341f84169801a067200cc00d00310446006811082cf00340f14153801a08da0a5c00d0441051e0068322827f00343fa413d801a399209dc00d2139049e00681fe823700345314119801a292a08bc00d14d504560068a8c821b003457c40f7801a2a1a075c00d14fd03a60068a5681cf003450a40e3801a2ea206ac00d01a9037e0068abe81bb003454140db801a21e2061c00d10f902fe0068aee817700345804099801a2bfa02cc00d151d00f627b80c300b202ec060803104aa01541028207013200f449240bb801a13dc05f8059238a030c05d82cb04ca097c119891d0c124482061c00d04de030c11d84510f7d030e2a386b3017617ec33683a709ee4c3202cc0bb059622ec02c40bd8346098a02cc0bb0596016416b912080b302ec35986b10d5e08ec06e88b30ac219ac02c87c101b60994128803325fd01660068059017e02ec358823b0d6619ac23982cb0bf61abc8d583db01ba030c2b09321068a49349e993352332095405e40c38186247206ec23b0d661584481825f22de1b0a061c2db0c99016611d91ab01760b2c35993210d621abc26584ff206a0ea40cb805905ba12ea05dc00d07b202ec18740bd88a21b0a036c6f700d902ee26580be80af18940e0874b206242d41038b47195e389c226805702fd02b61628092814342b404c409d885a026600681a1028d025611f81dd2242025400681a10301025635e80c1012a3c4404c8063013a0c8405881b0813b113c1d94099803a095412c8043075d025e006806300321c041b440959a8a0b1469a40718436024c16280710765024e2d1842d1da2007404e81cc80d300340744065800e097a005c691099a18fa003c007007e01948ec825b04a205b400582330722143c14e807480cb42b4032800700160714035800d007e0b4c05e8095017e0d544cc824e801742b4006800b000e08fc119809301a600fc05e809505a60d52005c0070466024c0c8803f04b60b4c03280690015024e003806504b600fc0f482250b9d002e11f81c50016100c4cc83128017034c0058623067501a6003803f04b609440b6823305a60194118850b0a2a145c2a6840303220a7401d89b706c610c4014856d006a14bc1ac87890f161d84384856f08563a4c1448fe8801722f42d3866c800f001c23b8064800f002c00382f30125001e04b80990076002c032843104b600fc05680930d3607c40fd808b005a01a42d78007001a4b2c2bd82ad02462072003c00d015a026403284310076025c005809303e207ec016803f0d36022c03485af04b642b405080071c7638d41da87171c720f5c71b40078c96001c73d40ad8126025c04c803b00160194218803f0d3607c40fd808b005a01a42ee857b001a42b40568bc680d301a43258e3e816f0a0c07340ad801a2a3c1408bc8814f00341aa40a1801a02fc847802919da15b43258896812f002c12d817d0142024e01f80bd0132096c005809302fa034c19c86d1215a0b4c01d800d012e0254053875f119a02da053c00d012a0d52050c03f017a025c11982f30d2e42b42bd8414813300ec01f809905a6030a04cc06b0076019401f82d302ce026427b806a8133026415582c51d3e3b4423b931e813300fc006801d077e02fc1e7843107260e541be857d058a114404c408f801a2a2c2d78a86801700ec005806504b60e444ae850b0322447404784750105023e235814b024d020e00680be8017046c032825b0106086c0e7839112ba002c29480a1058a00742188e691d66022c712803506b2023c2a887890692110c75d40a180ca086c0508479077102860e78ed10436002c717895d1df63b0c1c8850f00ca10c412384c9059208cc14d409d807e02661da82d31dc1023e00e83bf1d79020e08d80758a2610fc16282e280cb01d4041854704b600fc05e82d3012e019411f829480cb003486d90ad09b2019415980b680eb00fc169808f022e42b4041854704b600fc0b3800d09b2134c27e86b1017e08cc128807504ea49ec2ff824f0519023e08b91ac8107003412d8083011e026425780a7013a072409e90ad177e) (ReplayFast.packedGroup 6 0x16bc463409b80de037a00dc01b01bd021e2bd807680ff069403b846f0f961fcc03f80870af6025e0918a4c810f16bc26084e680ff01dc07193c30af6046203dc34b20c600aa03bc077215a2c7203bc1ef03222a5403b80f5164501de9d0916f1439019e133926080a32e340d281ba809f10b468a404b8a9601ba01bd2cb0d724b5201ac4690096013c22e402b89460b0421c40098052007c9d784eb000602c4060802f005600242d785ad0b6628f40318a350e6612fc3808a2b0f961e8c11f8a3b00ce0e741e3803508d60044518403586a6020c1eb83cf090210c42668d7d000a0e4c24d8d9d0fb2028a004c02b09d6000c06080b1005e020c03d800900c628ac25f8701042603843e587a307960e7405340098006297c275802f0106284400484a5118a12dc3488a0d0f0e285c01a83871ae900d62758003005e020c00484b706a62d9c1eb8d8103b201fc37781410fd603c42f180270ad60a12004c00300f62814426807f079e069437790b102ea241c39f87810f9a1f2c36685bd0b76061406480cb004e1eec3d183cd079614bc1ce80090d7e0d7c1b6845f141d00ae00180b1034a1bbc254931b0f921f2c3e787bd0f4605043f5803500c62134427807f0b6605d4483848701e60f34297802b0d9616f42dd81830192032c028848c806b000c98d87cb0f461ce43e487bd016212a48f39319006e16bc2d98859147a2154515823f1476019c1ce8087078e10dc01a40678b6613ac00180c1016200bc04181a50d7e07d41af836d085609ac51940358b5216b40b0931b0f9a1fdc37783b5006a0d641b087890d0a1d2424282c50ad2069a01bc00301624c6c3e5873926321bbc0b084a90f46479c24180c109d60f341e58d9f06a60e7426a823f090a0ca432a8a2b02160072001c12701b201dc05c8161012e42b4080819b21461f2c39c800327f206f2001c003006e056406c90ad0336025c093810121461f243d38077017208fc852818d00d6012481a80670212034c8ad875f02c5019e03b90ad009240d400180d90336025c093810121461f243de80b9101a0f940ca912302c5000e01b8159047e029407c809b0006065407d92fc800742b404180d90336025c093810121461f243de87d10dde01dc05c83310d1647c41ce809f06ce000c2ed810903ea019a04dc03702b208fc07c90ad0202029406c8077017202cc07d81950f6e026a07dc03702b2029405ec4511e2102ce01b8159012e036497e8f990642065201bc127215a040406c809700ee1a742d7849709aa0d340de8c6d032a02944068037016502960528222812f01dc05c80d9095a025a059c07701721a0409386ef01b221cc3e48367013e11dc07c409f8c76026e23580fc80ef01dc04bd0ad020101de08980d900ee0564196812702fa03e430b829080ef42b4080800b044608fc00880f8806f170408440118ca613ac2188481025a186c00880d901ce01bc3e687c90fee1e9c04b8a070c9e0514950835f2646267c5054011802204b430d843101b2039c426884f00de1f343fb8097140e193c01b8819209a0bcc01140378dee13ac34992fd1e221b8409a814302624cf42ea8083018202c401b4011825a186c03b80a5013e1f2c3e787f30fd6004440c8a1901ce2134427835100c6203409a8a048023186c052809f0f9a1fdc04b809b0862194c31882e300224134152847105e628a2052c12d01b101de21886530c621bb4275861b00ee026c17680ed0ff61f4404f8159097213b204fc1a500de4a9c02c409b81f603a4431886514b612e41499119013501de21892a1148600141bc838300ed026e5288a2d026a203451f409785da03b2046c2830b821dac3f787ed0bce074c2b38073800a082a032c0af096501860be815080130d1c02883a500121e5438987890e8a102c1ac4051881a1e241ac8409080e1fc2024c06504c5010e0a89067032100e611580928053007c00c4005865e010c1c7839500720e141cc802f005201ac6c188050092001448f83c300a225240f98e0704f23444030816708a210d2028c06b1ba200a401783c31fb214bc6c1891f1d260014402801f055242d43a5843100a2396c0fb8cc300c10146818876100a20c7a021c08500720e54017838f00520e141cc806b000a0f0c7ec826500d637444028d83005e00a40f981fb081e138c688872b2242051c6e782c90ec61ea201cc0c1000e00e201fc2f12065007e0468043007e253c01f823100e6007c10f82be803f00fc00f888a80e701cc021803f012e01fc04f801c812f14bc03f8043007e244c1ac878b0e12007404d83c30b660df493e8d38807f01fc0398043007e3b441628eb2807f015401f81f10462381c0e885430a1a01fc00e8073012e01fc1188cb71df638bc761804d02ca4cc4121826725ee39ca04bc66f0f161c243c4834300aa00fc0f8823103a2150c03f801d08520b140458e251cd2154441d861124b900fe118803f003e485c446407380e6025c11892d701661f6c05e407380fe11e4052801c803f08c400f803100e5007e03f801d02a6090c00f803f046200ec896842900fe39ac1da8e6c82a7054c03f801d1d6a05dc1ca806a82ef022c29581770059054e03f837d00d5007e03f801d003e054c1be809a803f01fc00e801f02fe060412c8c7b072a026a0c0c17f00fe00b41c783b282ff01fc00e818102fe))) (q (q (ReplayFast.packedGroup 6 0xcf402285d1029e02da022c12301ad00f6016800708ee01143ed803c808b00b40068007015a0eca020c475001a00b4003808703e201c40888048805f048c01d400d801a114c22786bc801b00b40e782fd05e60bec0038005085a02d42228387089e11d400692350272017414f8b3d018900360178305073e02bc006403b817602fc04c8273021900b60028475010e081c17e82f308f209941288233009229ec01d834b005a42949a6862b0c4606341db403b852e011401d402d8696122c0aa807d18c200d402c85dd005a0aac020408788f2000a02cc05902460032039c92d04290146039800280974cac30b93950c3602a200bc01700a2012c937871d0e0a1f0c041402584ce0092013c267004d02161338190808b099c153401b808a006a040c125003501fe18b801a80f708d400d4071a38a006a034c26701a501960e3801a80af09f400d4017802e36fa028c0171919013600b8db48097005c6dd4041802e374a01dc219003500de133822e805b005c6f54029829a00b2010c633047e18d200bc017037e00840148031069500a600b8588804300840df82b50075008600f8017000a06fc0aa8737004200a406782af09ae00dc3a690b50bba1c24218811f0a061a74981403b802e06fc0aa82af02d200de00b82c11e1900a6002828e802f00a40158017007600a400b81bf006e15149718455011100de01b80298052005c1c681bf000a08341039023215a027201bc017071a012a014c03b002f01040df80290062189430080370006052400b817b00ae107c1a74017806e000c0148601002e0014406848f053100de00b8041005206fc018800515ce49344069063014206fc160801f02b60412014c0510052010400b8267006e0132028c0290082005c13381f9009b06fc29d801f000a033c16081c1005a1d2c16390311c8201340ea82c900f60142014c029009706fc16085a3011645dc2ee816a8053007c00b8005037e2b9c014402ba46e000a014c1bf00f600a200bc04b0322010400e8537037e005c01580030292015e160801f000a00b42268e24802f012c0c88017006206fc2d14017803e012c0c88041000a06fc06785a300ae4bb400b9310809701040df804b005606fc002820700620bcc03d402b8862182c168812b25c600aa025c04b00a3007c0188029a16a00a2025c1bf000a033c00f8041040e189443481c10e9a42d438482c1003e06fc04581051eee4f347b54041803e06fc020803110ed010600282bb05620b0479f808b037e255c0948437087a09dc7a380ff0bae109c7a0403f87a204fa01bc15100d100860df8020805306fc0b740218582214a005c031071a01c2001c0290006002c0a8832702d61b9c19287cd0f961fdc3f9816b004216bc01f4029805242b454f400b801600a45524035901a006a014c1230005002e001823f018e0c9c011800b02462a7449b90ad02462a7c8e787c90efa092c2cb83f50c1e0b147888964801321d400d400382d642b451186ef0012280400f8a1b101a287c0af886f0005002600d90ad004e002400f8b13003e10440b5873300c500260128133004e0022012c02700124b140138029004e42b40128065003e018c0e587b90035009601380350036010400f83030036009c0d08037019a0694037818700964d0c2f487c90b2a085c012908d0ece4a14113403788e611e40f58103006e018c258810e8083007c47988f7026a075a01ac01b0b8211cc01381a1215a0cd403f86ef0082014400f8b8511e62e5447b81d70c7603340d2806f030e012c9a187c9042200941b38035061204dc1bb405196de170c0d54041803642b4013807f0b820684020801f010206c2020c01b003e021423c88ab0d061bbc2e08087034a01440dc80410fa24fda043c5c1034215d2042c08503520be203fc5c108e611e400f8063114a2ddc5c78b8d16d62dfc30a86e70d0d019600f8b8e804f009c2bd806480ef1cc40464065a15a006c0c8816b0b82019403b807f03da2a94040c1a50ae901fe856806500ee006c0c8819f02d6170403f873302d501fe2ba80ee80ef006c08e816b16861ee454f4065a2de009e856801b004e288c0b580030e66280202cc0f7022a016430b811b1056039a013c01b000603348568027165642940248199031a083c0328283215200743b587d10e5a03cc1e280af2162284a032c23f0036000c06680f7022a03a407386ed0022019425f809101a6441400587c9206a03743d3915b0c3a045c1bd80ea804f01dc07b8049041e05f408a805900060af423787cb0e721f2484686e9097a030c06d80cd01ce04bc1968027010202ac09086cb08d20134138407780060a0c00e808f0b5e1ccc50c401ba15a01dc0be808700fe006a043c0770af64b64524401b974e021c03f801b1755021e043813300ed021e03f8097158101fe00d807f0136021c527409b803601fc0918ac280ff026c03f8123003e018a03fc6f700ee454c03f809b8dda01dc0248133041e026c502812d0aca002c52388730f921df404f8a41017a4bf204fc3212285026e03b8b2b0246174455c401b8036041c06a85af193a05e203fc01f1455006e03f8ac10036037c03b809b0f9a1f2c3fb87f3013e1774051857b140a00fe30b86a7007d028e04d87cf0fd613ac0b8409f834a026c3e787eb09d6185c0b887cd0fee037c37486590d92) (ReplayFast.packedGroup 5 0x6c17e82e9004e001a00dc01f00360194003818f0042009e013801f1fe2048c0044007803e00c4003401b80321b9c03b869d0506006c00e4019803e0062018c123004d005e12b8016800b001404a402f800a0682000c005000100b600282e48033001400c402b800a0a2a014c0052351009e0028062804b00144f04023800a0dca010c00512dd006e002813a802b00142084013800a2c62007c00503ad00360028a2c801700145184009800a28ea003ca37000b00141cc80050062001400583d10012448400382b7001a052c03d80290049001e00580050012448439583d1071a159c0068007029648dc03d802502460e4c1ea8805063a0a1c06b84a508d64b8431d80d0801b002c43b40098006002c002803f0352123c86f884312b2156415180090071002e002867b000a00c400681fd21f6002c09f8085001e00d414e839315110036002803102e500262a18042800b0014004800d00a205240d48843004e0cfc36a8056801b0024890800d041a001c0e281c3002601240c78337067218c403e9021263e42bc0c4818b0da21b5416f8319117e006c5d88015006d004e004800d246e086c01180270042004c15b8028804300840b640138046009c004812305b2086c0c78049041a070c0e2923722421cac235802f02ba004a011c0090436063c1068007246e019401182b7047a076c09e402380ca00d4004821b031e0834003923722421cac1828a65058a1b7a010c283050d004e01d8283063a035c07280470189003601580098012003400982f305fa009c85683e28027000c0048149004d00260068023215a018401681f1038a008437b90a5036e00240c485cf0102004c2ff82488043008c0068021005a07c403882f305f601848568007000a00d40b6830501060e7a016c03500060184003800505ea45bc03c83271dda079c66f83148047008c016800d05f60bf41328631215a00cc240402d804609941798035069608cc14b40238042003400190ad22de01e4029834a804300d4006802305f60bcc17e83eb000a07c40e281c300fe00b485690a500b206240c5818d004222fc449805f090100b6011800d05f60bf4318804b0125008e01a800d0046073c016847b047e12d433a8628805b0114006802c8047008c17b83ea804700b48b78022805b18c47768092801b00b4003800d007a08fc024804100ba021403481f105e601b4033805b0c7d019e34986b100ce0eea036c6f71e2220a4039405d807a45bc016800303e20bcc0e2805900d60df4228806c80b31bdc78885cf105201d2022d16f000500f6174847908ee11d4235804100060bcc012803d005f07940178283063a)) (q (ReplayFast.packedGroup 2 0x1e0018005000e00bc035839302ae05241be8387002d001e00f92c5005e19f42478023009a015402740058af6000e0018019003e05f400d802105d20bcc003806f005a1f343fb802500120044006800b000a03b2012c01f0061001630780048043006400f817d0036001c377807700ca4484012401b803e) (q (ReplayFast.packedGroup 1 0x6400f8003000200bc00e91530dee16bc0074001803e0004001c01f000a000c003916f0025001e00f8003000a4b14017869d000e00a404984790055) (ReplayFast.packedGroup 0 0x42b4001801f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28236 : (runProg 6 (evenMask 217) (s28236,get4 s28236 0) p28236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h38 h40 h78 h88 h94 h96 h100 h102 h108 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R Z7827 u40 40),(R u1 Z3 1)⟩,⟨Z1016,(R (R Z4904 u20 20) u78 78),Z1016,Z1016⟩,⟨Z2083,Z6203,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z7265 u40 40),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4114,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1186,Z5047,Z1186,Z1186⟩,⟨(R u108 Z2291 108),Z6721,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3127 63),(R Z7440 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z394,Z4340,Z394,Z394⟩,⟨(R Z1444 u90 90),(R Z5191 u78 78),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2504,Z6880,Z2504,Z2504⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7571 u40 40),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4744,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1851 100),Z5405,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2685 100),(R Z7007 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3595,(R Z7706 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,(R Z4930 u20 20),Z1058,Z1058⟩,⟨Z2116,(R Z6423 u40 40),Z2116,Z2116⟩,⟨Z2994,(R Z7305 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z237 65),(R Z4173 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1289 26),(R (R Z5070 u20 20) u78 78),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2345,(R Z6768 u94 94),Z2345,Z2345⟩,⟨Z3195,(R (R Z7494 u40 40) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u26 (R u10 Z465 10) 26),Z4468,(R u26 (R u10 Z465 10) 26),(R u26 (R u10 Z465 10) 26)⟩,⟨(R u26 Z1506 26),(R Z5220 u20 20),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2537 113),Z6929,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,Z7601,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z763 15),(R Z4764 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1874 38),Z5492,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2743 113),Z7033,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,(R (R Z7732 u94 94) u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1084,Z4954,Z1084,Z1084⟩,⟨(R u10 Z2156 10),(R Z6561 u118 118),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R u63 Z3037 63),(R Z7352 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4228 u20 20),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u26 (R u10 Z1305 10) 26),(R Z5100 u78 78),(R u26 (R u10 Z1305 10) 26),(R u26 (R u10 Z1305 10) 26)⟩,⟨Z2364,Z6817,Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R (R (R Z7520 u88 88) u94 94) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4648,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,(R Z5308 u20 20),Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R Z6956 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R Z7634 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z887 u20 20),Z4787,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1942 38),Z5860,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2815 63),(R (R Z7213 u88 88) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3737,Z7755,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,⟨(R (R Z1125 u88 88) u118 118),Z4998,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2217 108),(R (R Z6645 u40 40) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3096 u44 44),Z7394,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4296,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1389 u95 95),(R Z5170 u78 78),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6840,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7545 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4710,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,Z5348,Z1782,Z1782⟩,⟨(R u113 Z2635 113),(R (R Z6985 u40 40) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z7669 u40 40),Z3517,Z3517⟩⟩,⟨⟨Z951,Z4834,Z951,Z951⟩,⟨Z2024,Z6027,Z2024,Z2024⟩,⟨Z2877,(R Z7238 u94 94),Z2877,Z2877⟩,⟨Z3793,(R Z7794 u118 118),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R Z7831 u40 40),(R u1 Z18 1)⟩,⟨Z1020,(R Z4909 u78 78),Z1020,Z1020⟩,⟨Z2090,Z6231,Z2090,Z2090⟩,⟨(R u113 Z2956 113),Z7271,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z194,Z4120,Z194,Z194⟩,⟨(R (R Z1204 u20 20) u32 32),Z5052,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2315,Z6728,Z2315,Z2315⟩,⟨(R u63 Z3138 63),Z7450,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4356,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1467,(R Z5196 u20 20),Z1467,Z1467⟩,⟨(R u49 Z2524 49),Z6902,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7584 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),Z4748,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1856 100),Z5410,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2691,Z7013,Z2691,Z2691⟩,⟨Z3632,(R Z7711 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3982 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1071,(R Z4936 u20 20),Z1071,Z1071⟩,⟨Z2131,Z6483,Z2131,Z2131⟩,⟨Z3005,(R Z7311 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u38 Z251 38),(R Z4180 u78 78),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u26 Z1293 26),(R Z5075 u78 78),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u38 Z2350 38),(R Z6793 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3199,(R (R Z7501 u88 88) u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u26 (R u10 Z475 10) 26),Z4496,(R u26 (R u10 Z475 10) 26),(R u26 (R u10 Z475 10) 26)⟩,⟨(R u26 Z1517 26),(R Z5256 u20 20),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2541,(R Z6935 u94 94),Z2541,Z2541⟩,⟨Z3375,Z7611,Z3375,Z3375⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4768 u20 20),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1918 u102 102),Z5506,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2756 38),(R Z7177 u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3682,Z7738,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4044,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1088,Z4962,Z1088,Z1088⟩,⟨Z2167,(R Z6575 u40 40),Z2167,Z2167⟩,⟨(R u127 Z3057 127),Z7359,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4242 u20 20),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,(R Z5120 u78 78),Z1341,Z1341⟩,⟨Z2371,(R Z6822 u40 40),Z2371,Z2371⟩,⟨(R u63 Z3237 63),(R Z7525 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z565,Z4664,Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5312 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2577 113),(R Z6969 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3467,(R Z7639 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R Z911 u90 90),Z4794,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5872,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u127 Z2840 127),Z7218,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3758,Z7765,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4076,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1130,Z5032,Z1130,Z1130⟩,⟨(R u108 Z2269 108),(R Z6667 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3106,(R (R Z7400 u88 88) u94 94),Z3106,Z3106⟩⟩,⟨⟨Z359,Z4302,Z359,Z359⟩,⟨Z1394,(R Z5176 u78 78),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6846 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R (R (R Z7550 u40 40) u88 88) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4722,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),Z5356,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,(R Z6991 u94 94),Z2652,Z2652⟩,⟨Z3536,(R Z7685 u118 118),Z3536,Z3536⟩⟩,⟨⟨Z965,Z4845,Z965,Z965⟩,⟨Z2029,Z6055,Z2029,Z2029⟩,⟨(R Z2885 u40 40),(R Z7245 u94 94),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3813,(R (R Z7801 u40 40) u118 118),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7840 u118 118),(R u65 Z22 65)⟩,⟨Z1037,(R Z4916 u78 78),Z1037,Z1037⟩,⟨Z2105,Z6271,Z2105,Z2105⟩,⟨(R u26 Z2969 26),(R Z7277 u40 40),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4132 u78 78),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1236 26),Z5056,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2326,Z6752,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z7471 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4440,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,(R Z5203 u20 20),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z6909,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7588,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z4752 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1860 100),Z5415,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2700,(R Z7018 u40 40),Z2700,Z2700⟩,⟨Z3639,(R (R Z7717 u40 40) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z4945,Z1076,Z1076⟩,⟨Z2136,(R (R Z6507 u40 40) u94 94),Z2136,Z2136⟩,⟨(R Z3014 u90 90),(R Z7321 u94 94),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4189 u20 20),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u26 Z1297 26),(R Z5084 u78 78),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2355,(R (R Z6799 u40 40) u88 88),Z2355,Z2355⟩,⟨Z3209,(R Z7511 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z518 15),Z4510,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5293 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6946 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R (R Z7616 u40 40) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4776 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z5650,Z1923,Z1923⟩,⟨Z2768,(R Z7200 u118 118),Z2768,Z2768⟩,⟨Z3699,Z7744,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4052 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1092,Z4979,Z1092,Z1092⟩,⟨(R u108 Z2174 108),(R Z6595 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3068,(R Z7368 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z318 15),Z4254,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1369,(R Z5124 u78 78),Z1369,Z1369⟩,⟨(R Z2395 u102 102),(R Z6829 u94 94),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3248 127),(R Z7530 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z599,Z4680,Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5323,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6973,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,Z7644,Z3493,Z3493⟩⟩,⟨⟨(R Z915 u90 90),Z4798,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1998 u40 40),(R Z5975 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2849 127),Z7224,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,(R Z7769 u40 40),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z172,Z4098,Z172,Z172⟩,⟨Z1155,Z5036,Z1155,Z1155⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6699,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3111 108),(R (R Z7409 u88 88) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z376 u40 40),Z4308,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u26 Z1410 26),(R Z5181 u78 78),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2477 u44 44),(R Z6861 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3291 127),(R Z7556 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4732,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1799 100),Z5393,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6997,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3547,(R Z7691 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z998,Z4888,Z998,Z998⟩,⟨Z2064,Z6071,Z2064,Z2064⟩,⟨(R Z2910 u88 88),(R Z7250 u40 40),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3832,(R Z7813 u118 118),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R Z7852 u118 118),(R u65 Z27 65)⟩,⟨Z1051,(R Z4920 u78 78),Z1051,Z1051⟩,⟨Z2110,(R Z6363 u88 88),Z2110,Z2110⟩,⟨(R u26 Z2980 26),(R Z7288 u118 118),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4160 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1283 u90 90),(R (R Z5066 u20 20) u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,Z6761,Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R Z7488 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4456,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5207 u20 20),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2532 113),Z6916,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3335,(R Z7595 u118 118),Z3335,Z3335⟩⟩,⟨⟨Z758,(R Z4760 u78 78),Z758,Z758⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5441,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2718 49),Z7023,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3649,(R (R Z7728 u94 94) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1080,Z4949,Z1080,Z1080⟩,⟨(R u10 Z2146 10),Z6539,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3018,(R Z7345 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z285,(R Z4194 u20 20),Z285,Z285⟩,⟨(R u26 Z1301 26),(R Z5089 u78 78),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2360,Z6808,Z2360,Z2360⟩,⟨(R Z3226 u94 94),(R (R (R Z7515 u40 40) u88 88) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4632,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z5297 u20 20),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2549 49),(R Z6950 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7629,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4782 u20 20),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1932 38),Z5824,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2806,(R Z7205 u88 88),Z2806,Z2806⟩,⟨Z3718,(R Z7750 u40 40),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,Z4989,Z1096,Z1096⟩,⟨Z2189,Z6627,Z2189,Z2189⟩,⟨(R Z3092 u44 44),(R Z7380 u40 40),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),Z4268,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,(R Z5135 u78 78),Z1381,Z1381⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6835 u94 94),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3253 127),(R (R Z7539 u40 40) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4696,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1736 u36 36),Z5344,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6980 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,(R Z7653 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R Z941 u20 20),Z4810,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2006,Z6007,Z2006,Z2006⟩,⟨Z2859,(R Z7231 u40 40),Z2859,Z2859⟩,⟨Z3767,(R (R Z7780 u40 40) u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z178,Z4109,Z178,Z178⟩,⟨(R (R Z1177 u88 88) u95 95),Z5040,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6714,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u108 Z3116 108),(R Z7423 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z380,Z4312,Z380,Z380⟩,⟨Z1428,(R Z5187 u78 78),Z1428,Z1428⟩,⟨(R u108 Z2492 108),(R (R Z6867 u40 40) u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3295 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z691,Z4736,Z691,Z691⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5400,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 Z2679 100),Z7001,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3578,(R Z7696 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z1005,Z4899,Z1005,Z1005⟩,⟨(R u100 Z2074 100),Z6091,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u49 Z2932 49),(R Z7255 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3861,(R Z7817 u118 118),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R (R Z7828 u40 40) u118 118),(R u1 Z5 1)⟩,⟨(R Z1017 u88 88),(R Z4905 u78 78),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2084,(R Z6207 u40 40),Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z7268,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 Z186 100),Z4116,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1192,Z5048,Z1192,Z1192⟩,⟨Z2295,Z6723,Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z7441 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4344,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1447,(R Z5192 u78 78),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z6881 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,Z7577,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),Z4745,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5406,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2686,(R Z7009 u40 40),Z2686,Z2686⟩,⟨Z3596,(R Z7708 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,(R Z4933 u20 20),Z1064,Z1064⟩,⟨Z2121,Z6455,Z2121,Z2121⟩,⟨Z2997,(R Z7307 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z238 65),(R Z4175 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1290 26),(R (R Z5071 u20 20) u78 78),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2347,(R Z6782 u94 94),Z2347,Z2347⟩,⟨Z3196,(R Z7498 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u26 (R u10 Z471 10) 26),Z4484,(R u26 (R u10 Z471 10) 26),(R u26 (R u10 Z471 10) 26)⟩,⟨(R u26 Z1507 26),(R Z5221 u20 20),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2538 113),(R Z6930 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,Z7604,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z765 15),(R Z4765 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1875 38),Z5493,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2744 113),(R Z7034 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,Z7733,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1085,Z4958,Z1085,Z1085⟩,⟨(R u108 Z2163 108),(R Z6563 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3050 127),Z7354,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4232 u20 20),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u26 Z1306 26),(R Z5101 u78 78),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u38 Z2365 38),(R Z6818 u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3233 63),(R (R Z7521 u88 88) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4652,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5309 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2571 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3463,(R Z7635 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z902,Z4791,Z902,Z902⟩,⟨(R u38 Z1943 38),Z5865,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2826 63),(R Z7214 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3738,Z7758,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z146,Z4069,Z146,Z146⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z4999,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2218 108),(R (R Z6647 u40 40) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3097 u44 44),(R Z7395 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z349,Z4298,Z349,Z349⟩,⟨(R Z1390 u95 95),(R Z5173 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6841 u40 40),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R (R Z7546 u40 40) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z633 15),Z4712,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1783,Z5349,Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R Z6988 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3519,(R Z7670 u40 40),Z3519,Z3519⟩⟩,⟨⟨Z960,Z4835,Z960,Z960⟩,⟨Z2025,Z6035,Z2025,Z2025⟩,⟨(R Z2882 u40 40),(R Z7240 u94 94),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3794,(R Z7797 u40 40),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R (R Z7832 u40 40) u118 118),(R u65 Z19 65)⟩,⟨(R Z1021 u88 88),(R Z4913 u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2093,Z6255,Z2093,Z2093⟩,⟨(R u113 Z2958 113),(R Z7274 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4124 u20 20) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1205 u20 20),Z5053,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2317,(R Z6729 u118 118),Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R Z7451 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4360,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1468,(R Z5200 u20 20),Z1468,Z1468⟩,⟨(R u113 Z2525 113),(R Z6903 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,(R Z7585 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z743 79),Z4749,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1857 100),Z5412,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2692 100),(R Z7014 u118 118),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3633,(R (R Z7714 u40 40) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3984 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,Z4937,Z1072,Z1072⟩,⟨Z2133,(R Z6495 u94 94),Z2133,Z2133⟩,⟨Z3008,(R (R Z7313 u40 40) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u38 Z256 38),(R Z4184 u78 78),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u26 (R u10 Z1294 10) 26),(R Z5076 u78 78),(R u26 (R u10 Z1294 10) 26),(R u26 (R u10 Z1294 10) 26)⟩,⟨Z2351,(R Z6794 u88 88),Z2351,Z2351⟩,⟨Z3200,(R Z7502 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u26 (R u10 Z476 10) 26),Z4500,(R u26 (R u10 Z476 10) 26),(R u26 (R u10 Z476 10) 26)⟩,⟨(R u26 Z1518 26),(R Z5257 u20 20),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2542 49),(R Z6939 u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z7612 u40 40),Z3395,Z3395⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4769 u20 20),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1919 u102 102),Z5508,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2761 38),(R Z7186 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3684,(R Z7739 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1089,Z4963,Z1089,Z1089⟩,⟨Z2168,Z6579,Z2168,Z2168⟩,⟨(R u127 Z3061 127),(R Z7360 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4244 u20 20),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,(R Z5121 u78 78),Z1364,Z1364⟩,⟨Z2377,Z6826,Z2377,Z2377⟩,⟨(R u63 Z3238 63),(R Z7527 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u10 Z567 10),Z4668,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5314,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u118 118),Z6970,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3488,(R (R Z7641 u94 94) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R Z912 u90 90),Z4795,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5955,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2841 127),Z7219,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3759,(R Z7766 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4092,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1132,Z5033,Z1132,Z1132⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6691,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u108 Z3107 108),(R Z7401 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z365,Z4303,Z365,Z365⟩,⟨(R u26 Z1397 26),(R Z5177 u78 78),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2454,Z6847,Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R (R Z7551 u40 40) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4724,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),Z5359,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2658,Z6992,Z2658,Z2658⟩,⟨Z3542,(R Z7688 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z966,Z4847,Z966,Z966⟩,⟨(R u100 Z2061 100),(R Z6059 u94 94),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7246 u94 94) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3829,(R Z7802 u40 40),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R Z7849 u118 118),(R u65 Z23 65)⟩,⟨Z1044,(R Z4917 u78 78),Z1044,Z1044⟩,⟨Z2107,Z6283,Z2107,Z2107⟩,⟨(R u26 Z2972 26),(R Z7281 u118 118),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4140 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R (R Z5057 u20 20) u78 78),Z1273,Z1273⟩,⟨Z2327,(R Z6753 u94 94),Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R (R Z7472 u40 40) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4444,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R Z5204 u20 20),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R Z6910 u40 40),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R Z7590 u40 40),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R Z4753 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5416,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u49 Z2706 49),(R Z7019 u40 40),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,(R Z7720 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3998,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1077,Z4946,Z1077,Z1077⟩,⟨(R u10 Z2143 10),(R (R Z6527 u94 94) u118 118),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R Z3015 u90 90),Z7331,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4190 u20 20),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u26 (R u10 Z1298 10) 26),(R Z5085 u78 78),(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨(R u38 Z2356 38),(R Z6802 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3215,(R (R Z7512 u88 88) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z519 15),Z4512,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5294 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6947 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R Z7617 u40 40),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4777 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1929 38),Z5651,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2769 38),(R Z7202 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3701,Z7745,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4056 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1093,Z4984,Z1093,Z1093⟩,⟨(R u108 Z2176 108),Z6599,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3071,(R Z7370 u40 40),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),Z4262,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R Z5125 u78 78),Z1371,Z1371⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6830 u94 94),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3249 127),(R Z7535 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4684,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1712,Z5325,Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6974,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,(R Z7645 u40 40),Z3495,Z3495⟩⟩,⟨⟨Z917,Z4800,Z917,Z917⟩,⟨(R Z2001 u40 40),Z5991,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),(R Z7225 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3763,Z7772,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,⟨Z1167,Z5037,Z1167,Z1167⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6703 u118 118),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3112,(R Z7410 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R Z377 u40 40),Z4309,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u96 Z1425 96),(R Z5183 u78 78),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2478 u40 40),(R Z6863 u40 40),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3292 127),(R Z7561 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4733 u78 78),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u100 Z1800 100),Z5394,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6998,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3550,(R Z7693 u94 94),Z3550,Z3550⟩⟩,⟨⟨Z999,Z4890,Z999,Z999⟩,⟨Z2065,(R Z6075 u40 40),Z2065,Z2065⟩,⟨(R (R Z2911 u88 88) u118 118),Z7251,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3854,Z7814,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1052,(R Z4921 u20 20),Z1052,Z1052⟩,⟨Z2112,(R Z6379 u88 88),Z2112,Z2112⟩,⟨(R u26 Z2981 26),(R Z7290 u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4164 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1285 u90 90),(R (R Z5067 u20 20) u78 78),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2342,(R Z6762 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R Z7489 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4458,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5215 u20 20),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2533 113),(R Z6921 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3341,Z7596,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z759 15),(R Z4761 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1867 100),Z5484,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2719 49),Z7024,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R Z7729 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1081,Z4950,Z1081,Z1081⟩,⟨Z2153,(R Z6543 u40 40),Z2153,Z2153⟩,⟨(R u63 Z3024 63),(R (R Z7346 u40 40) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4196 u20 20),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 (R u10 Z1302 10) 26),(R Z5095 u78 78),(R u26 (R u10 Z1302 10) 26),(R u26 (R u10 Z1302 10) 26)⟩,⟨Z2361,(R Z6811 u40 40),Z2361,Z2361⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7516 u88 88) u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z544 79),Z4636,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5300 u20 20),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2550 49),(R Z6951 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,Z7631,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4783 u20 20),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1933 38),Z5828,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2808 63),(R Z7206 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3719,(R Z7751 u40 40),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,Z4990,Z1108,Z1108⟩,⟨(R Z2212 u44 44),(R Z6631 u40 40),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3093,(R (R Z7381 u40 40) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z335 79),Z4284,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,(R Z5136 u78 78),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6836 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7540 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,Z4700,Z618,Z618⟩,⟨(R u100 Z1753 100),Z5345,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2632 113),Z6981,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,(R Z7658 u118 118),Z3501,Z3501⟩⟩,⟨⟨Z948,Z4811,Z948,Z948⟩,⟨Z2007,Z6015,Z2007,Z2007⟩,⟨Z2860,Z7234,Z2860,Z2860⟩,⟨Z3769,(R Z7781 u40 40),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z179,Z4110,Z179,Z179⟩,⟨(R (R Z1179 u88 88) u95 95),Z5041,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6717 u88 88),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3117 108),(R Z7434 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z383,Z4318,Z383,Z383⟩,⟨(R u96 Z1437 96),(R Z5188 u78 78),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u108 Z2493 108),(R Z6868 u40 40),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7565 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z695,Z4738,Z695,Z695⟩,⟨(R u100 Z1848 100),Z5401,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2680,(R Z7002 u40 40),Z2680,Z2680⟩,⟨Z3579,(R Z7701 u94 94),Z3579,Z3579⟩⟩,⟨⟨Z1010,Z4900,Z1010,Z1010⟩,⟨(R u100 Z2075 100),(R Z6095 u118 118),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2940 113),Z7256,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3863,(R Z7820 u40 40),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R Z7829 u40 40),(R u1 Z6 1)⟩,⟨(R Z1018 u88 88),(R Z4906 u78 78),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2087,Z6219,Z2087,Z2087⟩,⟨(R u113 Z2953 113),Z7269,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z187 100),Z4117,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1198,Z5049,Z1198,Z1198⟩,⟨Z2302,(R Z6724 u40 40),Z2302,Z2302⟩,⟨(R u63 Z3136 63),(R (R Z7442 u94 94) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4348,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1452,(R Z5193 u20 20),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z6882,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z7578 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),Z4746,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5407,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2689 100),Z7010,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3613,(R Z7709 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3978 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,(R Z4934 u20 20),Z1065,Z1065⟩,⟨Z2122,Z6459,Z2122,Z2122⟩,⟨Z3002,(R (R Z7309 u88 88) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),(R Z4176 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 (R u10 Z1291 10) 26),(R (R Z5072 u20 20) u78 78),(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨Z2348,Z6790,Z2348,Z2348⟩,⟨Z3197,(R (R Z7499 u88 88) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u10 Z472 10),Z4488,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1508,(R Z5251 u20 20),Z1508,Z1508⟩,⟨(R u113 Z2539 113),(R Z6932 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3359,(R Z7605 u40 40),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),(R Z4766 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,Z5503,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z7035,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3675,(R Z7734 u40 40),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4040,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1086,Z4959,Z1086,Z1086⟩,⟨(R u108 Z2164 108),Z6567,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3051 127),(R Z7355 u40 40),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4236 u20 20),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u26 (R u10 Z1307 10) 26),(R Z5115 u78 78),(R u26 (R u10 Z1307 10) 26),(R u26 (R u10 Z1307 10) 26)⟩,⟨(R u38 Z2366 38),Z6819,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3234 63),(R Z7523 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4656,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5310 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6958 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,(R (R Z7636 u40 40) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z903,Z4792,Z903,Z903⟩,⟨(R u38 Z1944 38),Z5869,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2834 127),Z7215,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3745,Z7763,Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z152,Z4071,Z152,Z152⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5000,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2223 108),(R Z6651 u40 40),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3099,(R Z7397 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z353,Z4300,Z353,Z353⟩,⟨(R Z1392 u95 95),(R Z5174 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6844,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7548 u40 40) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4716,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),Z5350,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,(R Z6989 u94 94),Z2645,Z2645⟩,⟨Z3521,(R (R Z7671 u40 40) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z961,Z4836,Z961,Z961⟩,⟨Z2027,(R Z6047 u88 88),Z2027,Z2027⟩,⟨(R Z2883 u40 40),(R (R Z7241 u40 40) u94 94),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3799,(R Z7799 u40 40),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7838 u118 118),(R u65 Z20 65)⟩,⟨(R Z1022 u88 88),(R Z4914 u78 78),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2102,Z6259,Z2102,Z2102⟩,⟨Z2961,(R Z7275 u40 40),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),(R Z4126 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5054,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2318,(R Z6750 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z7452,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4364,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1469,(R Z5201 u20 20),Z1469,Z1469⟩,⟨(R u113 Z2526 113),(R Z6906 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3323,(R (R Z7586 u94 94) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z744 79),Z4750,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5413,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 Z2693 100),Z7015,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3635,(R (R Z7715 u40 40) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3986,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1074,Z4939,Z1074,Z1074⟩,⟨Z2134,(R Z6499 u94 94),Z2134,Z2134⟩,⟨Z3012,(R Z7316 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z261,(R Z4186 u78 78),Z261,Z261⟩,⟨(R u26 Z1295 26),(R Z5081 u78 78),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2352,(R (R Z6795 u88 88) u94 94),Z2352,Z2352⟩,⟨Z3201,(R (R Z7505 u40 40) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u26 (R u10 Z478 10) 26),Z4504,(R u26 (R u10 Z478 10) 26),(R u26 (R u10 Z478 10) 26)⟩,⟨(R u26 Z1519 26),(R Z5285 u20 20),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2543 49),Z6943,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z7614 u40 40),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z793 79),(R Z4771 u20 20),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1920 u102 102),Z5640,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2765 38),(R Z7188 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3686,(R Z7741 u40 40),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4049 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1090,Z4964,Z1090,Z1090⟩,⟨Z2170,Z6587,Z2170,Z2170⟩,⟨(R u127 Z3062 127),Z7361,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4248 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,(R Z5122 u78 78),Z1366,Z1366⟩,⟨Z2380,(R Z6827 u118 118),Z2380,Z2380⟩,⟨(R u63 Z3241 63),(R Z7528 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u10 Z579 10),Z4672,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5315,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6971 u94 94),Z2594,Z2594⟩,⟨Z3489,(R Z7642 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z913,Z4796,Z913,Z913⟩,⟨(R (R u38 Z1950 38) u40 40),Z5967,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z2846 127),(R Z7220 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,Z7767,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4094,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1153,Z5034,Z1153,Z1153⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6693 u118 118),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3108,(R Z7403 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z370,Z4304,Z370,Z370⟩,⟨(R u26 Z1398 26),(R Z5179 u78 78),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6856 u40 40),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),(R Z7553 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4726,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1796 100),Z5360,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2669 u20 20),Z6993,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3545,(R Z7689 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z967,Z4848,Z967,Z967⟩,⟨(R u100 Z2062 100),Z6063,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7247 u94 94),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3830,Z7804,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,Z7850,(R u65 Z24 65)⟩,⟨Z1046,(R Z4918 u78 78),Z1046,Z1046⟩,⟨Z2108,Z6311,Z2108,Z2108⟩,⟨Z2977,Z7282,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z221 65),(R Z4142 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,(R (R Z5058 u20 20) u78 78),Z1274,Z1274⟩,⟨Z2328,Z6754,Z2328,Z2328⟩,⟨(R u127 Z3162 127),Z7485,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4448,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5205 u20 20),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2530 113),Z6914,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,Z7593,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R Z4755 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5417,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u49 Z2707 49),(R (R Z7020 u40 40) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,(R Z7722 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4000,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1078,Z4947,Z1078,Z1078⟩,⟨Z2144,(R Z6531 u94 94),Z2144,Z2144⟩,⟨(R Z3016 u90 90),(R Z7343 u94 94),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z268,(R Z4191 u20 20),Z268,Z268⟩,⟨(R u26 Z1299 26),(R Z5086 u78 78),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u38 Z2357 38),(R (R Z6804 u88 88) u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3224 u118 118),(R (R Z7513 u88 88) u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4624,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5295 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6948 u88 88) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3445,Z7627,Z3445,Z3445⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4780 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1930 38),Z5704,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2773 38),(R Z7203 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3703,(R Z7746 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1094,Z4987,Z1094,Z1094⟩,⟨Z2179,(R Z6603 u40 40),Z2179,Z2179⟩,⟨Z3080,Z7373,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z328 79),Z4264,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R Z5126 u78 78),Z1375,Z1375⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6831 u94 94),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3250 127),(R (R Z7537 u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z608,Z4688,Z608,Z608⟩,⟨(R u38 Z1729 38),Z5326,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2621 113),(R Z6975 u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,Z7649,Z3496,Z3496⟩⟩,⟨⟨(R Z938 u20 20),Z4801,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2002 u40 40),Z5995,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z7226,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3764,(R Z7778 u40 40),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4104,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1168,Z5038,Z1168,Z1168⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6707,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u108 Z3113 108),(R Z7412 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z378 u40 40),Z4310,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u96 Z1426 96),(R Z5185 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6865 u40 40),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3293 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4734 u20 20),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1817,Z5395,Z1817,Z1817⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6999 u118 118),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3572,(R Z7694 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z1000,Z4894,Z1000,Z1000⟩,⟨Z2066,Z6079,Z2066,Z2066⟩,⟨Z2912,Z7253,Z2912,Z2912⟩,⟨Z3858,(R Z7815 u118 118),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3946,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1053,(R Z4922 u20 20),Z1053,Z1053⟩,⟨Z2113,(R Z6399 u88 88),Z2113,Z2113⟩,⟨(R u26 Z2984 26),Z7291,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4168 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1286 u90 90),(R (R Z5068 u20 20) u78 78),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2343,Z6763,Z2343,Z2343⟩,⟨Z3177,(R (R Z7490 u88 88) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z455 u74 74),Z4460,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1499 u95 95),(R Z5218 u20 20),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2534 113),Z6922,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z7597,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z760 15),(R Z4762 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5486,Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z7031,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,(R (R Z7730 u94 94) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z4951,Z1082,Z1082⟩,⟨(R u10 Z2154 10),Z6555,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u63 Z3025 63),(R Z7349 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4204 u20 20),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1303 26),(R Z5098 u78 78),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u38 Z2362 38),Z6814,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7518 u88 88) u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4640,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z5303 u20 20),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2551 49),(R (R Z6952 u40 40) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R Z7632 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4784,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1934 38),Z5843,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2811 63),(R (R Z7208 u40 40) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3733,(R (R Z7752 u40 40) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4061,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4994,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2214 u44 44),(R Z6639 u40 40),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),Z7387,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4288,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1387,(R Z5166 u78 78),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6837 u94 94) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7542 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4704,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1763 u102 102),Z5346,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6982 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7664,Z3505,Z3505⟩⟩,⟨⟨Z949,Z4812,Z949,Z949⟩,⟨Z2015,Z6019,Z2015,Z2015⟩,⟨Z2872,(R Z7236 u118 118),Z2872,Z2872⟩,⟨Z3773,(R Z7792 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4111,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5043,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6719,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3119,(R Z7436 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z390,Z4320,Z390,Z390⟩,⟨(R u96 Z1438 96),(R Z5189 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2494,Z6878,Z2494,Z2494⟩,⟨(R u127 Z3298 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4739,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5402,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u100 Z2683 100),Z7005,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3589,(R (R Z7703 u94 94) u118 118),Z3589,Z3589⟩⟩,⟨⟨Z1011,Z4901,Z1011,Z1011⟩,⟨Z2076,Z6099,Z2076,Z2076⟩,⟨(R u113 Z2943 113),(R Z7263 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3864,(R (R Z7821 u40 40) u118 118),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R (R Z7830 u40 40) u118 118),(R u1 Z8 1)⟩,⟨(R Z1019 u88 88),(R Z4908 u78 78),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2089,(R Z6227 u118 118),Z2089,Z2089⟩,⟨(R u113 Z2955 113),(R Z7270 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z188,Z4119,Z188,Z188⟩,⟨(R (R Z1203 u20 20) u32 32),Z5051,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2313,Z6727,Z2313,Z2313⟩,⟨(R u63 Z3137 63),(R Z7446 u40 40),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4352,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1455,(R Z5195 u20 20),Z1455,Z1455⟩,⟨(R u49 Z2514 49),(R Z6883 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3319,(R (R Z7581 u40 40) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z741 15),Z4747,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5409,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u100 Z2690 100),Z7012,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3620,(R (R Z7710 u94 94) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z3980 u78 78),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1070,(R Z4935 u20 20),Z1070,Z1070⟩,⟨Z2130,(R Z6467 u40 40),Z2130,Z2130⟩,⟨Z3003,(R Z7310 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z247,(R Z4178 u78 78),Z247,Z247⟩,⟨(R u26 Z1292 26),(R Z5073 u78 78),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2349,(R Z6791 u118 118),Z2349,Z2349⟩,⟨Z3198,(R Z7500 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u26 (R u10 Z473 10) 26),Z4492,(R u26 (R u10 Z473 10) 26),(R u26 (R u10 Z473 10) 26)⟩,⟨Z1510,(R Z5254 u20 20),Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z6934,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3373,Z7609,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z789 79),(R Z4767 u78 78),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1911,Z5504,Z1911,Z1911⟩,⟨(R Z2750 u118 118),(R Z7036 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3680,Z7737,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,⟨Z1087,Z4961,Z1087,Z1087⟩,⟨(R u108 Z2165 108),Z6571,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3056 127),Z7356,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,(R Z4240 u20 20),Z300,Z300⟩,⟨(R u26 (R u10 Z1308 10) 26),(R Z5119 u78 78),(R u26 (R u10 Z1308 10) 26),(R u26 (R u10 Z1308 10) 26)⟩,⟨(R u38 Z2368 38),Z6821,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3236 63),(R (R Z7524 u40 40) u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z562,Z4660,Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5311 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2576 113),(R Z6964 u40 40),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3465,(R Z7637 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z906,Z4793,Z906,Z906⟩,⟨(R (R u38 Z1946 38) u40 40),Z5870,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z2837 127),(R Z7216 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,(R Z7764 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4072,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,Z5001,Z1129,Z1129⟩,⟨Z2241,Z6663,Z2241,Z2241⟩,⟨Z3101,(R Z7399 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z356,Z4301,Z356,Z356⟩,⟨(R Z1393 u95 95),(R Z5175 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6845,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7549 u40 40) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z643,Z4720,Z643,Z643⟩,⟨(R Z1787 u36 36),Z5351,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,(R (R Z6990 u94 94) u118 118),Z2647,Z2647⟩,⟨Z3524,(R Z7672 u40 40),Z3524,Z3524⟩⟩,⟨⟨Z964,Z4837,Z964,Z964⟩,⟨Z2028,Z6051,Z2028,Z2028⟩,⟨(R Z2884 u40 40),(R Z7244 u94 94),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3800,(R Z7800 u40 40),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7839,(R u65 Z21 65)⟩,⟨Z1023,(R Z4915 u78 78),Z1023,Z1023⟩,⟨Z2104,(R Z6267 u40 40),Z2104,Z2104⟩,⟨Z2965,(R (R Z7276 u40 40) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z211 1),(R Z4130 u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,Z5055,Z1235,Z1235⟩,⟨Z2319,Z6751,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z7470 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4424,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1470,(R Z5202 u20 20),Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6907,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R Z7587 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4751 u20 20) u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5414,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2695,(R Z7016 u40 40),Z2695,Z2695⟩,⟨Z3637,(R (R (R Z7716 u40 40) u94 94) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3988,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z4944,Z1075,Z1075⟩,⟨Z2135,(R Z6503 u94 94),Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R Z7319 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4188 u78 78),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 (R u10 Z1296 10) 26),(R Z5082 u78 78),(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨(R u38 Z2353 38),(R Z6796 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3203,(R (R Z7510 u88 88) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z512,Z4508,Z512,Z512⟩,⟨Z1520,(R Z5292 u20 20),Z1520,Z1520⟩,⟨(R u49 Z2544 49),(R Z6944 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R Z7615 u40 40),Z3399,Z3399⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4772 u20 20),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1922 u102 102),Z5642,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2767 38),(R Z7191 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3697,Z7742,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4051 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,Z4965,Z1091,Z1091⟩,⟨(R u108 Z2173 108),Z6591,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3063 127),Z7366,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4252 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1367,(R Z5123 u78 78),Z1367,Z1367⟩,⟨Z2386,Z6828,Z2386,Z2386⟩,⟨(R u63 Z3247 63),(R (R Z7529 u88 88) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4676,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5320,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6972,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,Z7643,Z3491,Z3491⟩⟩,⟨⟨(R Z914 u90 90),Z4797,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1977,Z5971,Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z7223,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3761,(R Z7768 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4096,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1154,Z5035,Z1154,Z1154⟩,⟨(R u108 Z2275 108),(R Z6695 u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3110,(R Z7408 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z375 u40 40),Z4306,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1404,(R Z5180 u78 78),Z1404,Z1404⟩,⟨(R (R Z2476 u40 40) u44 44),Z6859,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3272 63),(R (R Z7555 u88 88) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4728,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1798 100),Z5362,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6994 u40 40),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3546,(R (R Z7690 u40 40) u94 94),Z3546,Z3546⟩⟩,⟨⟨Z969,Z4877,Z969,Z969⟩,⟨(R u100 Z2063 100),Z6067,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7249,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3831,Z7812,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R Z7851 u118 118),(R u65 Z25 65)⟩,⟨Z1048,(R Z4919 u78 78),Z1048,Z1048⟩,⟨Z2109,Z6327,Z2109,Z2109⟩,⟨(R u26 Z2978 26),Z7287,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4144 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1282 u90 90),(R (R Z5061 u20 20) u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2329,(R Z6757 u40 40),Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z7486 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4452,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5206 u20 20),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2531 113),(R Z6915 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,Z7594,Z3328,Z3328⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4756 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u100 Z1863 100),Z5436,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2717 49),(R Z7021 u40 40),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3644,(R Z7727 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z4948,Z1079,Z1079⟩,⟨(R u10 Z2145 10),Z6535,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R Z3017 u90 90),(R Z7344 u94 94),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z276,(R Z4192 u20 20),Z276,Z276⟩,⟨(R u26 (R u10 Z1300 10) 26),(R Z5087 u78 78),(R u26 (R u10 Z1300 10) 26),(R u26 (R u10 Z1300 10) 26)⟩,⟨(R u38 Z2359 38),(R Z6805 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7514 u88 88) u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z525 15),Z4628,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z5296 u20 20),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2548 49),(R Z6949 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R Z7628 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4781 u20 20),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1931 38),Z5707,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2775,(R (R Z7204 u88 88) u94 94),Z2775,Z2775⟩,⟨Z3716,Z7747,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z4988,Z1095,Z1095⟩,⟨(R Z2187 u74 74),(R Z6623 u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3086,(R Z7379 u40 40),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z331 79),Z4266,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R Z5134 u78 78),Z1376,Z1376⟩,⟨(R (R Z2399 u78 78) u102 102),(R (R Z6832 u40 40) u94 94),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3251 127),(R Z7538 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4692,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u38 Z1730 38),Z5340,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2622 113),Z6979,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,(R Z7650 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R Z940 u20 20),Z4809,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2004,(R Z6003 u40 40),Z2004,Z2004⟩,⟨Z2855,(R Z7227 u94 94),Z2855,Z2855⟩,⟨Z3765,(R Z7779 u40 40),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4108,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5039,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6711 u118 118),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3115,Z7422,Z3115,Z3115⟩⟩,⟨⟨(R Z379 u40 40),Z4311,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u96 Z1427 96),(R Z5186 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 Z2491 108),(R Z6866 u40 40),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7563 u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u10 Z690 10),Z4735,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u100 Z1845 100),Z5399,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2678,Z7000,Z2678,Z2678⟩,⟨Z3575,(R (R Z7695 u94 94) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z1004,Z4898,Z1004,Z1004⟩,⟨(R u100 Z2073 100),Z6087,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u49 Z2920 49),Z7254,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3860,Z7816,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3950,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1057,(R Z4925 u20 20),Z1057,Z1057⟩,⟨Z2115,Z6411,Z2115,Z2115⟩,⟨Z2992,(R Z7292 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),(R Z4172 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R (R Z5069 u20 20) u78 78),Z1287,Z1287⟩,⟨Z2344,(R Z6765 u88 88),Z2344,Z2344⟩,⟨Z3194,(R Z7491 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u26 (R u10 Z462 10) 26),Z4464,(R u26 (R u10 Z462 10) 26),(R u26 (R u10 Z462 10) 26)⟩,⟨(R u26 Z1505 26),(R Z5219 u20 20),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2535 113),(R Z6925 u40 40),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,(R Z7598 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),(R Z4763 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1873 38),Z5490,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2739 113),(R Z7032 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3668,(R Z7731 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1083,Z4953,Z1083,Z1083⟩,⟨(R u10 Z2155 10),Z6559,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R u63 Z3031 63),(R (R Z7351 u94 94) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4208 u20 20),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 (R u10 Z1304 10) 26),(R Z5099 u78 78),(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨(R u38 Z2363 38),(R Z6816 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7519 u88 88) u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4644,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5307 u20 20),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2569 113),(R Z6955 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R Z7633 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z864,Z4786,Z864,Z864⟩,⟨(R u38 Z1941 38),Z5849,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2814 63),(R Z7212 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,(R Z7753 u40 40),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z4995,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2215,(R Z6643 u40 40),Z2215,Z2215⟩,⟨(R Z3095 u44 44),(R Z7393 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),Z4292,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1388 u95 95),(R Z5168 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6838 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7544 u88 88) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4708,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z5347,Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6984 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3506,(R Z7665 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z950,Z4832,Z950,Z950⟩,⟨Z2019,(R Z6023 u118 118),Z2019,Z2019⟩,⟨Z2874,Z7237,Z2874,Z2874⟩,⟨Z3774,Z7793,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4112,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1185,Z5044,Z1185,Z1185⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6720 u94 94),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3124,(R (R Z7437 u40 40) u94 94),Z3124,Z3124⟩⟩,⟨⟨Z392,Z4322,Z392,Z392⟩,⟨(R u96 Z1439 96),(R Z5190 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2495,(R Z6879 u118 118),Z2495,Z2495⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7567 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4743,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1850 100),Z5404,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2684,Z7006,Z2684,Z2684⟩,⟨Z3591,(R (R Z7705 u40 40) u94 94),Z3591,Z3591⟩⟩,⟨⟨Z1012,Z4903,Z1012,Z1012⟩,⟨(R Z2080 u102 102),Z6195,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2946 113),Z7264,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3866,(R Z7822 u40 40),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28236 ok28236)
