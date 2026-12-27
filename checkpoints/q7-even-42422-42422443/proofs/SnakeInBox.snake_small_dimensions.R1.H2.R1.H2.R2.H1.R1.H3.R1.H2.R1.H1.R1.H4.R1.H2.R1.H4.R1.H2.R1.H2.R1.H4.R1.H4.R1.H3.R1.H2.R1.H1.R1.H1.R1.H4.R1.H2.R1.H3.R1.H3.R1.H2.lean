import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s33899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 891789697939456012) (lf 57349)) (node (lf 30239724216359) (lf 1117012567442522202) (lf 8117477227315245695044) (lf 30239724216359)) (node (lf 118211393167559) (lf 8043744278822639026216) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445746397716005126304) (lf 1004396184787566604) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 2885787659) (lf 3473755) (lf 8560280123490093989908) (lf 2885787659)) (node (lf 33538124898317) (lf 136347495333904) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028331806791) (lf 927837185984856110) (lf 61028331806791) (lf 61028331806791)) (node (lf 2056427) (lf 122606553071652) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 136350381572112) (lf 6936804525309719674918) (lf 14161240211)) (node (lf 33538930286643) (lf 7379472334386467536924) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605361377491) (lf 117653516156980) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 882810542673657912) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682645) (lf 109964249595956) (lf 945853784188928050) (lf 121506840682645)) (node (lf 4094124085) (lf 7895981175048344272936) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 8855392028460266979400) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 1004423677142073424) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597575) (lf 3522875) (lf 6789140490831622602772) (lf 1597575)) (node (lf 8486285992611741450374) (lf 774711497837576208) (lf 8560226107782356140102) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 6862972516317008347180) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990851) (lf 105012756414476) (lf 1990851) (lf 1990851))) (node (node (lf 42333143965709) (lf 3178857) (lf 7305676355290286866468) (lf 42333143965709)) (node (lf 1433647) (lf 981894675969933328) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 7822320302841473335342) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 1004411579695415334) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525670533) (lf 1116999920441557020) (lf 945847187119161382) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 8855220867485170778140) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133264076821) (lf 1080981565829988404) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130793) (lf 909832140706365500) (lf 16712130793) (lf 16712130793))) (node (node (lf 221207) (lf 1008913531129298998) (lf 7674737348549831868472) (lf 221207)) (node (lf 103916399599773) (lf 783718702461075496) (lf 103916399599773) (lf 103916399599773)) (node (lf 51133398294605) (lf 1117002667073142856) (lf 51133398294605) (lf 51133398294605)) (node (lf 3227907) (lf 8559955859918876213260) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1351813) (lf 3293511) (lf 7748434233061047418900) (lf 1351813)) (node (lf 128105521160359) (lf 94561490010128) (lf 1044956066809086040) (lf 128105521160359)) (node (lf 15638077641) (lf 819749695282135084) (lf 15638077641) (lf 15638077641)) (node (lf 16577781959) (lf 1004406080929234964) (lf 16577781959) (lf 16577781959))) (node (node (lf 94568470126724) (lf 3219847) (lf 7305757420083579682852) (lf 94568470126724)) (node (lf 385065) (lf 1117005965339246608) (lf 385065) (lf 385065)) (node (lf 62128917192777) (lf 954858786836348974) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194345) (lf 1004410480452206634) (lf 16175194345) (lf 16175194345))) (node (node (lf 12416458901) (lf 1116999921246863400) (lf 8560136020396645777450) (lf 12416458901)) (node (lf 8120639543) (lf 8264979100320919928860) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587207) (lf 954863182198439990) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 1004417079266902084) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826959) (lf 1008916280780783688) (lf 1044936275599753272) (lf 1826959)) (node (lf 581699) (lf 7379535391378320605224) (lf 581699) (lf 581699)) (node (lf 105181121517887267174711324) (lf 1117012562409111628) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3522833) (lf 7231889365801174908940) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1237127) (lf 3539279) (lf 7305793440084505690132) (lf 1237127)) (node (lf 96218878664843) (lf 900815587817930768) (lf 96218878664843) (lf 96218878664843)) (node (lf 1053955576127045770) (lf 1080958476085723180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835915945) (lf 860280998322323492) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957261) (lf 94568939094032) (lf 8560181053094384680996) (lf 5435957261)) (node (lf 11216124825265393434640) (lf 136347764326416) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1728595) (lf 1008906378532012084) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1004410480989077554) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698111115) (lf 837765199141748782) (lf 8117396152626348228658) (lf 14698111115)) (node (lf 11585104750433446215706) (lf 8265096193911231774748) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332287348809) (lf 1008908579434659898) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105591) (lf 990900782491205702) (lf 2105591) (lf 2105591))) (node (node (lf 1368227) (lf 1117005970372755534) (lf 909830484728037436) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 963862685006004264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 8265123246295321624660) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 7305757406889440149516) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 7748542315054057996300) (lf 155655)) (node (lf 88859811084653856798556166) (lf 123158389555296) (lf 8560226106682844512324) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 963862687556223016) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 1004403881369075724) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3318163) (lf 6936723459416915230756) (lf 9597722763)) (node (lf 33538124849165) (lf 1008906378532012048) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929432590) (lf 1080959575597154350) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 1044957720103157796) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 774708756574732316) (lf 8560118003799113007142) (lf 46732801187861)) (node (lf 33538661834773) (lf 7895981168451274506268) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056162730178) (lf 136347495530548) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781943) (lf 909832140437930040) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 117660831105076) (lf 7305757431078695960632) (lf 103914386137229)) (node (lf 33539064504365) (lf 9150359772062875484200) (lf 33539064504365) (lf 33539064504365)) (node (lf 138003542139035) (lf 8265105225299742343240) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034801) (lf 122609640079442) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335443) (lf 3440961) (lf 7748371182666264117268) (lf 1335443)) (node (lf 2751782949) (lf 837761893560287248) (lf 936859779073704010) (lf 2751782949)) (node (lf 57730333810761) (lf 7822203208151649861676) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258149) (lf 1044940126306500620) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 8560054952304818077732) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 109959484866576) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 8855337970971087274030) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 945860936248999974) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237139) (lf 900827139132686376) (lf 8560280133385698639910) (lf 1237139)) (node (lf 135802102669479) (lf 837755296490618908) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785989) (lf 1080987063388209204) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018041) (lf 1004418178241675324) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319063) (lf 954870335869190202) (lf 7674755362948341383224) (lf 1319063)) (node (lf 12684984476) (lf 92364077432872) (lf 12684984476) (lf 12684984476)) (node (lf 51133398229021) (lf 1008919572671742028) (lf 51133398229021) (lf 51133398229021)) (node (lf 3318163) (lf 6936714439023520940044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3539273) (lf 7231952420594004721684) (lf 13221601413)) (node (lf 15637881001) (lf 94563100622864) (lf 15637881001) (lf 15637881001)) (node (lf 58829174317131) (lf 7600959372857044434988) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908841) (lf 1004413777510744084) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3441021) (lf 8117414159328276348964) (lf 5301739535)) (node (lf 925743) (lf 1117009263874179088) (lf 925743) (lf 925743)) (node (lf 101553901283135817486237712) (lf 8265123225404600696878) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248952529) (lf 1004418177033715754) (lf 17248952529) (lf 17248952529))) (node (node (lf 1269787) (lf 878297596391964716) (lf 8560172049193664806954) (lf 1269787)) (node (lf 11511308765289750364200) (lf 8265042150715703230492) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 103367511432038939215052822) (lf 1116992771199696950) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227422780) (lf 122608700555332) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6509830173) (lf 113262784528460) (lf 7674728343549600366652) (lf 6509830173)) (node (lf 1630403) (lf 8855274917277769089064) (lf 1630403) (lf 1630403)) (node (lf 123709890928797) (lf 123153624596556) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326229) (lf 7305712370893166362636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 8117450179329202356244) (lf 13355835527)) (node (lf 102816082649227) (lf 1008901980485435408) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132727140427) (lf 8265105209906579554348) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835670185) (lf 860288694903832612) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5570207763) (lf 13086654480) (lf 8117477209723059650596) (lf 5570207763)) (node (lf 63225878470707) (lf 7379454319987958022172) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618214931) (lf 954865381221548084) (lf 50033618214931) (lf 50033618214931)) (node (lf 2031858) (lf 936853737799548978) (lf 2031858) (lf 2031858))) (node (node (lf 18143888187405) (lf 107214061273134) (lf 7453367409167124955186) (lf 18143888187405)) (node (lf 103916399583387) (lf 8265123215508996046876) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769429) (lf 981894675969966152) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056439) (lf 1004417079669555274) (lf 2056439) (lf 2056439))) (node (node (lf 29140078370853) (lf 981901280086278228) (lf 8560226102284798001212) (lf 29140078370853)) (node (lf 954873085387358340) (lf 1116985074618302504) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1843297) (lf 981902374833176662) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 846753701665669132) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 7748569336651822268428) (lf 1106053)) (node (lf 127005338443943) (lf 774704900767711248) (lf 990899676335767620) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 8855446054063609479208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 1004410478438940684) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3473761) (lf 7674593222366639472676) (lf 11476787339)) (node (lf 103915460059277) (lf 900822184887795728) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 8264961095818015064110) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175161517) (lf 1004400584578973734) (lf 16175161517) (lf 16175161517))) (node (node (lf 83418980840616371454885892) (lf 878304192388087836) (lf 882796792335859750) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 9150359765465805717532) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 1080977167783411764) (lf 1744981) (lf 1744981)) (node (lf 70926621024345) (lf 1004418177973239864) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6936696433977169445004) (lf 136350381572148) (lf 8560136028093227171896) (lf 6936696433977169445004)) (node (lf 4094074925) (lf 7379481348182792060968) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 8265123239698251857992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 122610311200856) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 8560036929110215540756) (lf 1409392645)) (node (lf 7046766631) (lf 954855485616750608) (lf 8560235117180634153034) (lf 7046766631)) (node (lf 114912455614661) (lf 9150368781461153497132) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 860278798225293332) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 801730899531415588) (lf 81000834017453136398098436)) (node (lf 855780147877691534) (lf 119852807847952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412305) (lf 981880382318805038) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 990896932522786854) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 954870334661230632) (lf 7748461266753439596586) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 981870486713958428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 131949717749812) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 1004423675799896124) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269911) (lf 1116999922454822970) (lf 7748569360841078079544) (lf 1269911)) (node (lf 499769) (lf 1008898681950601256) (lf 499769) (lf 499769)) (node (lf 53332555767837) (lf 981901273039798348) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490055) (lf 7674584201973245181964) (lf 3490055) (lf 3490055)))) (node (node (node (lf 1105927) (lf 3293515) (lf 7748461254658811691028) (lf 1105927)) (node (lf 32438747488267) (lf 981879282806915088) (lf 32438747488267) (lf 32438747488267)) (node (lf 99739700883462732043010058) (lf 8265042159511796252716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205487820872) (lf 105013293285396) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5301985295) (lf 3383707) (lf 7674728330355460833316) (lf 5301985295)) (node (lf 7583670313) (lf 1117010363385823248) (lf 7583670313) (lf 7583670313)) (node (lf 132506252353743) (lf 9150593962542034059310) (lf 132506252353743) (lf 132506252353743)) (node (lf 7718199347) (lf 1004423674591936554) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107389979) (lf 94563100811308) (lf 936842186887659562) (lf 6107389979)) (node (lf 16711622825) (lf 963856087936237596) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951430) (lf 900822185156345914) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056891) (lf 1044957722250641476) (lf 1056891) (lf 1056891))) (node (node (lf 1319069) (lf 119859854393420) (lf 8560172059089269456956) (lf 1319069)) (node (lf 46734412161093) (lf 7822320299542938452008) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160135155868) (lf 8043744299713359953998) (lf 123160135155868) (lf 123160135155868)) (node (lf 3522845) (lf 7231952416195958210572) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384583) (lf 3424599) (lf 7748542319452104507412) (lf 1384583)) (node (lf 8633913990596238000266) (lf 100059182432272) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132458688525) (lf 8855446056262632734764) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117020816129196200) (lf 882810541331480612) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5570453523) (lf 113262784528400) (lf 8560226089090658467876) (lf 5570453523)) (node (lf 133603213631667) (lf 8264898035527627112476) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020455122562727954) (lf 109956263641140) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 105015306551346) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 1008901984982138926) (lf 8560172053591711318066) (lf 51131384569869)) (node (lf 138001260109979) (lf 1116978477817331740) (lf 138001260109979) (lf 138001260109979)) (node (lf 12691900403601495457864) (lf 109959484899400) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2023663) (lf 990902981514461258) (lf 2023663) (lf 2023663))) (node (node (lf 88255274414891845003001860) (lf 116561319788628) (lf 8560280145480326545468) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 8265069178910537269288) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194929471084095537184) (lf 12818571352) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162411) (lf 7674728317161321299980) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 8117513225325939146764) (lf 1597573)) (node (lf 127005875364007) (lf 85767007469584) (lf 8560199086184591867974) (lf 127005875364007)) (node (lf 48933166964805) (lf 1080956277868068904) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 936853735249412108) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3162467) (lf 8560036937906308562980) (lf 13624500363)) (node (lf 12684992677) (lf 109956263641104) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125297806) (lf 8264979110216524578862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1917100) (lf 1004406082137194534) (lf 1917100) (lf 1917100))) (node (node (lf 117108525670547) (lf 954870333855924252) (lf 8560199068592405823526) (lf 117108525670547)) (node (lf 31339772796951) (lf 7379481341585722294300) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995625029) (lf 981901273039798324) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259286072) (lf 882810542942093372) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8117414155484147122316) (lf 107214598144054) (lf 7748515317645549535288) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 7895990182247599030312) (lf 8389107757) (lf 8389107757)) (node (lf 53332555817045) (lf 9150593976835685220424) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248952545) (lf 6789068428839538032652) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 765693306419363860) (lf 4630683653)) (node (lf 57728185999397) (lf 1080956277062172688) (lf 990906273405534288) (lf 57728185999397)) (node (lf 15638012103) (lf 900814488306352172) (lf 15638012103) (lf 15638012103)) (node (lf 15638257863) (lf 860285395295158292) (lf 15638257863) (lf 15638257863))) (node (node (lf 85771370446980) (lf 3473785) (lf 7748461263454904713252) (lf 85771370446980)) (node (lf 3154485289) (lf 8322121744) (lf 3154485289) (lf 3154485289)) (node (lf 44535388905489) (lf 95665833738286) (lf 44535388905489) (lf 44535388905489)) (node (lf 8855513644349823500462) (lf 1004400584847409194) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429905047) (lf 1008913530189774888) (lf 7453331375972059414570) (lf 14429905047)) (node (lf 3825655861) (lf 85770228891676) (lf 3825655861) (lf 3825655861)) (node (lf 14832803989) (lf 7822320307239519846454) (lf 14832803989) (lf 14832803989)) (node (lf 16846315739) (lf 1004411581708681284) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237135) (lf 954873085252239432) (lf 945857082723811384) (lf 1237135)) (node (lf 1056801) (lf 7379517376979811090472) (lf 1056801) (lf 1056801)) (node (lf 68725718556749) (lf 116556554731596) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293453) (lf 8560027917512914272268) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 7305757411287486660628) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 94566321848336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439435) (lf 927836086473424940) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803303) (lf 1044940126843371540) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706439) (lf 3539327) (lf 8560172045895129923620) (lf 13892706439)) (node (lf 335889) (lf 1117015860944044048) (lf 335889) (lf 335889)) (node (lf 131955422773448) (lf 1116988373421981742) (lf 131955422773448) (lf 131955422773448)) (node (lf 1990835) (lf 1004403883919212594) (lf 1990835) (lf 1990835))) (node (node (lf 14698127515) (lf 1116999921515298860) (lf 7305739413381651562546) (lf 14698127515)) (node (lf 32439015923739) (lf 1116978477548535836) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798001593970114710) (lf 900822188377571386) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 1004417079401119814) (lf 1007727) (lf 1007727))) (node (node (lf 319523) (lf 13087244364) (lf 891816086218522684) (lf 319523)) (node (lf 46734143692805) (lf 9150485872852442087464) (lf 46734143692805) (lf 46734143692805)) (node (lf 794719) (lf 9150593980134220103758) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 7748461250260765179916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646725) (lf 3178841) (lf 945837291514511380) (lf 1646725)) (node (lf 4094009387) (lf 113254932578320) (lf 4094009387) (lf 4094009387)) (node (lf 51132458639373) (lf 819750793317351470) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960491) (lf 1004413778584485924) (lf 7449960491) (lf 7449960491))) (node (node (lf 14161191059) (lf 123156241842192) (lf 1044925280483475492) (lf 14161191059)) (node (lf 1089973376620322978) (lf 6420241642551826022428) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211795902611) (lf 1080973869248479284) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 1044940128856637490) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230805) (lf 1116999921649516590) (lf 7748542335944778924082) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 7379472340983537303592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 50033349713947) (lf 8855365006862502707272) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958079) (lf 1004418179583852624) (lf 1958079) (lf 1958079))) (node (node (lf 774711505958748292) (lf 1117010368419266646) (lf 8560181070686570725444) (lf 774711505958748292)) (node (lf 47834057990151) (lf 8265096200508301541416) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709890896033) (lf 1004392886252634124) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 8560172032700990390284) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3227955) (lf 8117459182130410602508) (lf 90117)) (node (lf 30239724199943) (lf 119859854671962) (lf 8560199085085080240196) (lf 30239724199943)) (node (lf 127007486189767) (lf 8265105207707556298792) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564843680) (lf 860285394758287372) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 5033271307) (lf 3490139) (lf 6272640672762163413028) (lf 5033271307)) (node (lf 4094009381) (lf 8321925136) (lf 4094009381) (lf 4094009381)) (node (lf 61028197556295) (lf 954858784151732270) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925323) (lf 990896932388569124) (lf 1925323) (lf 1925323))) (node (node (lf 14161436819) (lf 136352529055760) (lf 7305739406784581795878) (lf 14161436819)) (node (lf 31339638579237) (lf 774704902915325980) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953375891) (lf 119852807847988) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 1004410481391730744) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914654638221) (lf 13086851124) (lf 990889780731117618) (lf 103914654638221)) (node (lf 4094124077) (lf 8043555127638289121320) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 9150539933640156676168) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 1044949475577888848) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204363) (lf 3350935) (lf 7231862348601457147924) (lf 1204363)) (node (lf 8486322021408760414342) (lf 783718697226534928) (lf 945864779305205830) (lf 8486322021408760414342)) (node (lf 48933703852101) (lf 7379481350381815316524) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990819) (lf 122604942458892) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 3211625) (lf 7674611236765148987428) (lf 42334217707533)) (node (lf 3154468903) (lf 1008916274136809488) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 7896107279136445759534) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 909832139229970470) (lf 7449927759) (lf 7449927759))) (node (node (lf 954848892909928580) (lf 107212853706780) (lf 8560235097389424853030) (lf 954848892909928580)) (node (lf 101717107957927) (lf 9150368772665060474908) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 1008926169741606964) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130745) (lf 1004413780195098684) (lf 16712130745) (lf 16712130745))) (node (node (lf 221199) (lf 107214598537270) (lf 891813887195267128) (lf 221199)) (node (lf 12685099180) (lf 819747494782468136) (lf 12685099180) (lf 12685099180)) (node (lf 68725718605909) (lf 954876376337989708) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260675) (lf 6125057699778824273932) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3375433) (lf 801722103438393364) (lf 1613957)) (node (lf 15637749927) (lf 819749693805658128) (lf 15637749927) (lf 15637749927)) (node (lf 1044949476249747652) (lf 9150404810258172526636) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 882810540257738772) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3375485) (lf 7453331372673524531236) (lf 1171471)) (node (lf 3154452497) (lf 113258019799056) (lf 3154452497) (lf 3154452497)) (node (lf 53331750363153) (lf 8855401021365870575662) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194321) (lf 1004411579963850794) (lf 16175194321) (lf 16175194321))) (node (node (lf 1515669) (lf 92369916493864) (lf 7305793452179133595690) (lf 1515669)) (node (lf 3825639465) (lf 9150422815860589019164) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254355) (lf 981884780365316150) (lf 65426915254355) (lf 65426915254355)) (node (lf 1130536563082215610) (lf 945863686705791044) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 8191210140627507527822) (lf 1080973874818842696) (lf 8560280143281303289912) (lf 8191210140627507527822)) (node (lf 614467) (lf 837761894768394280) (lf 614467) (lf 614467)) (node (lf 123709890978005) (lf 119855089664076) (lf 123709890978005) (lf 123709890978005)) (node (lf 3178773) (lf 7674611223571009454092) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3211601) (lf 7453367392674450538516) (lf 1368199)) (node (lf 129204361732267) (lf 95662612267024) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173196812426) (lf 1116987273641558060) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905372803273) (lf 1004396186398179364) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10035389081661512728588) (lf 107213926793232) (lf 7674755351953225105444) (lf 10035389081661512728588)) (node (lf 1466419) (lf 6346436651858344083484) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 1116992771199516724) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 1004411580500721714) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698373275) (lf 878304193596047406) (lf 846774592386596914) (lf 14698373275)) (node (lf 103916399648939) (lf 954848891231698972) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769431) (lf 1116994970491748410) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105583) (lf 1004423676470984774) (lf 2105583) (lf 2105583))) (node (node (lf 1400995) (lf 113262784905294) (lf 8117477222917199183932) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 981877083783921704) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827035) (lf 9150593983432754987092) (lf 1827035) (lf 1827035)) (node (lf 3260709) (lf 7453331359479384997900) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286727) (lf 3424565) (lf 909804096448970764) (lf 286727)) (node (lf 88859811120682653817520134) (lf 131954482577520) (lf 945863679793578052) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 8265123222106065813544) (lf 127008023109831) (lf 127008023109831)) (node (lf 876647) (lf 860290892316508172) (lf 876647) (lf 876647))) (node (node (lf 10403029131) (lf 3375457) (lf 7231871364596804927524) (lf 10403029131)) (node (lf 103915460059301) (lf 1080963973643681808) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644899552838074382) (lf 1116988373152989230) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250187) (lf 860280998456541222) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981046450943836164) (lf 783715955829489692) (lf 846767995316830246) (lf 10182981046450943836164)) (node (lf 29140480991253) (lf 8043555121041219354652) (lf 29140480991253) (lf 29140480991253)) (node (lf 8043744303020015894674) (lf 8322121780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 1004413779926663224) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 119859854393396) (lf 7674692312553558081592) (lf 121506572181645)) (node (lf 33539064504349) (lf 774711503206318120) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003407790235) (lf 8855401035659521736776) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034785) (lf 1004423677276291154) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597587) (lf 3506497) (lf 738671708655091732) (lf 1597587)) (node (lf 31338833174565) (lf 900812289282998288) (lf 8117504252211544850506) (lf 31338833174565)) (node (lf 12101460473106039095364) (lf 7895990184446622285868) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 6778560549) (lf 1044957718492545036) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 7305712384087305895972) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 113254932774928) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434569) (lf 9150485876150976970798) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 1004418176765280294) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237127) (lf 92369916100648) (lf 7231925411090868355114) (lf 1237127)) (node (lf 135801968418983) (lf 900805692213329948) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832804051) (lf 1117015860944044084) (lf 14832804051) (lf 14832804051)) (node (lf 16712016057) (lf 105015977639996) (lf 16712016057) (lf 16712016057))) (node (node (lf 1319055) (lf 963877535123947578) (lf 7748542339243313807416) (lf 1319055)) (node (lf 1564859) (lf 927833887449972776) (lf 1564859) (lf 1564859)) (node (lf 68725718605853) (lf 1080977167783411788) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326211) (lf 7231862344203410636812) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 7305739396888977145876) (lf 11074183301)) (node (lf 1044936279962468516) (lf 927836086473162768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 58829979623499) (lf 7822320301741961707564) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738601) (lf 1004417076045676564) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5301723147) (lf 3506557) (lf 8560136017098110894116) (lf 5301723147)) (node (lf 7583686673) (lf 981902372551442448) (lf 7583686673) (lf 7583686673)) (node (lf 101553901350691461164236816) (lf 8855419035764380090414) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153054011731804368) (lf 105014769680426) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3959660571) (lf 107213926858796) (lf 891806190613872682) (lf 3959660571)) (node (lf 12416639145) (lf 8855337961075482624028) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 100063880249398) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227422780) (lf 990899682979577924) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270353) (lf 116553870311459) (lf 7748515319844572790844) (lf 270353)) (node (lf 1663171) (lf 9150422822457658785832) (lf 1663171) (lf 1663171)) (node (lf 123160135155924) (lf 1117024657037197388) (lf 123160135155924) (lf 123160135155924)) (node (lf 3375389) (lf 7748434228663000907788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 8560172037099036901396) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 1080959575597105168) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 9150548925446248644652) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621465800) (lf 1004403882979688484) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5570224147) (lf 107214597963792) (lf 8560199067492894195748) (lf 5570224147)) (node (lf 92487031301390908245950482) (lf 756690504405811228) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222141603906) (lf 1008908577555300404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16644980948) (lf 1004417078058942514) (lf 16644980948) (lf 16644980948))) (node (node (lf 33537050976269) (lf 927848737299611694) (lf 7674728338052042227762) (lf 33537050976269)) (node (lf 138001394393259) (lf 981870488995971100) (lf 138001394393259) (lf 138001394393259)) (node (lf 66526426865737) (lf 1008916274136842312) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056431) (lf 1004418179181199434) (lf 2056431) (lf 2056431))) (node (node (lf 88253503491431971867082756) (lf 1008922877850550356) (lf 945859281747066940) (lf 88253503491431971867082756)) (node (lf 109964384813188) (lf 92367298854952) (lf 109964384813188) (lf 109964384813188)) (node (lf 53332555800657) (lf 8855446079352376918102) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211559) (lf 8560136003903971360780) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 936825694213242892) (lf 1138821)) (node (lf 100616656707719) (lf 783712100156669968) (lf 1044942872669519940) (lf 100616656707719)) (node (lf 8486466157489704943750) (lf 9150593959243499175976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 1004411577950584844) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3490145) (lf 7748380198661611896868) (lf 13624270987)) (node (lf 12684992683) (lf 102259682131984) (lf 12684992683) (lf 12684992683)) (node (lf 113813078204559) (lf 8855256906177794457646) (lf 113813078204559) (lf 113813078204559)) (node (lf 1966314) (lf 860288695038050342) (lf 1966314) (lf 1966314))) (node (node (lf 10182981059645553156100) (lf 900827138327379996) (lf 8560172046994641551398) (lf 10182981059645553156100)) (node (lf 11363464596172608782356) (lf 774704906136551452) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51133264076883) (lf 1117005965339246644) (lf 51133264076883) (lf 51133264076883)) (node (lf 66527500640313) (lf 122607895248952) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8117288054694580748428) (lf 136352529055796) (lf 7305793459875714990136) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 783718699239850024) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029609626) (lf 8855419050058031251528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056865) (lf 127558314950744) (lf 1056865) (lf 1056865)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 7231889370199221420052) (lf 2483134469)) (node (lf 57728185999399) (lf 963862685005709328) (lf 990902974870650954) (lf 57728185999399)) (node (lf 128106595147973) (lf 783720901484331052) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1004393986301149204) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 3408249) (lf 8560090981101837107236) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 123151745384464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434513) (lf 1008901980485681198) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 1004423674323501094) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 963877533915988008) (lf 828755795830571050) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 1008892084880834588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916693) (lf 136347764326452) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 1044940129527726140) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269903) (lf 107214866972730) (lf 936849883469054008) (lf 1269903)) (node (lf 499745) (lf 1080956277062271016) (lf 499745) (lf 499745)) (node (lf 68725987057741) (lf 1008922871206674508) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178765) (lf 7748371178268217606156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 828743701202665492) (lf 2617368583)) (node (lf 58827831894059) (lf 1008900880973791248) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 8855337969871575646252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487820840) (lf 122605479329812) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11745222795) (lf 3408255) (lf 7748515306650433257508) (lf 11745222795)) (node (lf 368657) (lf 117656066375696) (lf 368657) (lf 368657)) (node (lf 132506252353737) (lf 1008901982364893230) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023667) (lf 1044940128319766570) (lf 2023667) (lf 2023667))) (node (node (lf 10537361555) (lf 107213927055404) (lf 945849386142416938) (lf 10537361555)) (node (lf 136351858475176) (lf 981870486714155036) (lf 136351858475176) (lf 136351858475176)) (node (lf 999917328870719638) (lf 7822320309438543102010) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056887) (lf 909835989198389318) (lf 1056887) (lf 1056887))) (node (node (lf 15100813469) (lf 123158389325900) (lf 7453376421863937851452) (lf 15100813469)) (node (lf 55530505183301) (lf 7896107275837910876200) (lf 55530505183301) (lf 55530505183301)) (node (lf 121510666338460) (lf 8265105228598277226574) (lf 121510666338460) (lf 121510666338460)) (node (lf 3359007) (lf 7305739392490930634764) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1646727) (lf 3473751) (lf 909808494495481876) (lf 1646727)) (node (lf 8633913991695749628042) (lf 102258474123280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132727140421) (lf 9150593961442522431532) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117024664621220008) (lf 1004410480049553444) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 10134659219) (lf 116561319460880) (lf 945846087607533604) (lf 10134659219)) (node (lf 133602945163411) (lf 8855193845887406506012) (lf 133602945163411) (lf 133602945163411)) (node (lf 102158438020456222074355730) (lf 954873077803057204) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147507) (lf 122607492595762) (lf 8121147507) (lf 8121147507))) (node (node (lf 85837127663781805736280084) (lf 1008913530592428078) (lf 7453376416366379712562) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 6420241649148895789096) (lf 138001260044443) (lf 138001260044443)) (node (lf 1794139) (lf 7896134315027861192776) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 1004423676739420234) (lf 2023647) (lf 2023647))) (node (node (lf 88255274414894044026257412) (lf 981902379597906006) (lf 7453376426261984362564) (lf 88255274414894044026257412)) (node (lf 56630151028807) (lf 8855364989270316662824) (lf 56630151028807) (lf 56630151028807)) (node (lf 106390194929471084095471648) (lf 860268902083624972) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195179) (lf 7748515293456293724172) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 990868890010189836) (lf 1138823)) (node (lf 127005338427527) (lf 1080949679992307728) (lf 7748569368537659473990) (lf 127005338427527)) (node (lf 57729259987013) (lf 1116985074887098408) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 1004417075508805644) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 6789167521225479897124) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 927851479636181008) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125265038) (lf 8855274920576303972398) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1966252) (lf 882810541465698342) (lf 1966252) (lf 1966252))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 936839987864404006) (lf 10537312389)) (node (lf 11437512781245968695334) (lf 783712102170083356) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 51132995624981) (lf 1117009263874179124) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872496543862660726840) (lf 1004410481660166204) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8117414157133615890572) (lf 927848737836482614) (lf 882806687940509752) (lf 8117414157133615890572)) (node (lf 8389107741) (lf 8264925063722461151272) (lf 8389107741) (lf 8389107741)) (node (lf 53332555817037) (lf 1008916276016054344) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 7231925398996240449556) (lf 4630814725)) (node (lf 7046897705) (lf 1116985074618007568) (lf 1044949469739286608) (lf 7046897705)) (node (lf 128107132035269) (lf 954857684640104492) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1004400583371014164) (lf 15638257831) (lf 15638257831))) (node (node (lf 94567463469188) (lf 3506553) (lf 828752497295687716) (lf 94567463469188)) (node (lf 385069) (lf 963883575726948368) (lf 385069) (lf 385069)) (node (lf 62128917192781) (lf 8265069182209072152622) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 860288695306485802) (lf 1974385) (lf 1974385))) (node (node (lf 1237141) (lf 1080956280485314600) (lf 7674692304856976687146) (lf 1237141)) (node (lf 31339772813353) (lf 819740899189112860) (lf 31339772813353) (lf 31339772813353)) (node (lf 14295802005) (lf 8265042165009354391606) (lf 14295802005) (lf 14295802005)) (node (lf 16846315707) (lf 909834889686761540) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564823) (lf 963880277192015907) (lf 8117513249515194957880) (lf 1564823)) (node (lf 1441222253529727008) (lf 819747496258879528) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 51132995575837) (lf 981902372551442508) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326221) (lf 747674509863337996) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3440975) (lf 7748479269057321205780) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 95661001654288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206509461643) (lf 954857684640301100) (lf 129206509461643) (lf 129206509461643)) (node (lf 132506789404873) (lf 1044957719029415956) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892968591) (lf 13086654499) (lf 7453376408669798318116) (lf 13892968591)) (node (lf 925737) (lf 123153624596496) (lf 925737) (lf 925737)) (node (lf 131956429430990) (lf 837769590141796404) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880275) (lf 860290894866645042) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550627475) (lf 95668450787374) (lf 7674674294856513683506) (lf 12550627475)) (node (lf 67623924949035) (lf 85770229088284) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332287348821) (lf 1008908577555447866) (lf 53332287348821) (lf 53332287348821)) (node (lf 974959) (lf 1004418178912763974) (lf 974959) (lf 974959))) (node (node (lf 352291) (lf 954876383787122766) (lf 8560181066288524214332) (lf 352291)) (node (lf 97926681115943860034904130) (lf 900812292772921384) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778331) (lf 8043744303011894837332) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 828739303156154380) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646761) (lf 3277145) (lf 8117513229723985657876) (lf 1646761)) (node (lf 3020251149) (lf 117653515960336) (lf 3020251149) (lf 3020251149)) (node (lf 12249052440094493458500) (lf 837765192095268910) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8255266891) (lf 1004417077119418404) (lf 8255266891) (lf 8255266891))) (node (node (lf 12013723795) (lf 123158389325840) (lf 8560280132286187012132) (lf 12013723795)) (node (lf 1089971177395601554) (lf 774704901304713244) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605361361107) (lf 1117002666804314164) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 1044957721042681906) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386186381) (lf 95668451377198) (lf 8560199075189475590194) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 774711499985092648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961290) (lf 7896161336625625464904) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1827007) (lf 114362027802704) (lf 1827007) (lf 1827007))) (node (node (lf 92370051022980) (lf 117660831416406) (lf 7674755369545411149892) (lf 92370051022980)) (node (lf 98531217821735768226848834) (lf 8855392010868080934952) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1153045214564942032) (lf 860278797688422412) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326251) (lf 7453376395475658784780) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 8560181039900245147660) (lf 155653)) (node (lf 56628540203047) (lf 1080987068958376032) (lf 936856480538820676) (lf 56628540203047)) (node (lf 113812943986823) (lf 8855401018067335692328) (lf 113812943986823) (lf 113812943986823)) (node (lf 843877) (lf 1004400582834143244) (lf 843877) (lf 843877))) (node (node (lf 5033385995) (lf 3539291) (lf 6567788577942053109796) (lf 5033385995)) (node (lf 3020201997) (lf 900819985864507408) (lf 3020201997) (lf 3020201997)) (node (lf 100948774286038799349235726) (lf 963865983540690990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925291) (lf 1004423674189283364) (lf 1925291) (lf 1925291))) (node (node (lf 7748434236364146507923) (lf 13087244304) (lf 828753596807315494) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 7600833263271384809500) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605092909203) (lf 123151745384500) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 891817741928415288) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506840682637) (lf 113262784528436) (lf 8560280139982768406578) (lf 121506840682637)) (node (lf 4094124061) (lf 8264916056523206393896) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139083) (lf 954873080487510088) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 1044957723055947856) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335435) (lf 3375425) (lf 7305649324896429572116) (lf 1335435)) (node (lf 8486322024707295297670) (lf 92362466721808) (lf 990900775847395398) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 783720898263105580) (lf 57729796874309) (lf 57729796874309)) (node (lf 1089999768120737954) (lf 990896930777956364) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 42334217805837) (lf 3260777) (lf 7748398213060121411620) (lf 42334217805837)) (node (lf 3154436111) (lf 1080973869248479248) (lf 3154436111) (lf 3154436111)) (node (lf 62127843434573) (lf 8043681231726390607918) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 1004413778718703654) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 774711505823563816) (lf 990883183661350950) (lf 1237015)) (node (lf 135802102669491) (lf 783712105391308828) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995510293) (lf 1080983764853276724) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456441) (lf 936853738470637628) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960966120767406094) (lf 900827140340645946) (lf 8117459206319666413624) (lf 10551960966120767406094)) (node (lf 12685099164) (lf 837761893560385576) (lf 12685099164) (lf 12685099164)) (node (lf 51133398294557) (lf 963883575726948428) (lf 51133398294557) (lf 51133398294557)) (node (lf 3285391) (lf 6272631652368769122316) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3408201) (lf 8560090972305744085012) (lf 10000375941)) (node (lf 12416524453) (lf 837764092583575568) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 837764097012875308) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1004410478975811604) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973575) (lf 3391869) (lf 7674692301558441803812) (lf 1140973575)) (node (lf 7583686697) (lf 1008922871206674448) (lf 7583686697) (lf 7583686697)) (node (lf 62127843385361) (lf 9150548926545760272430) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952553) (lf 1004413778987139114) (lf 17248952553) (lf 17248952553))) (node (node (lf 1515681) (lf 107213659013160) (lf 7748515309948968140842) (lf 1515681)) (node (lf 8120639541) (lf 837755300919853084) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587159) (lf 1008906378532192310) (lf 48934106587159) (lf 48934106587159)) (node (lf 1711438235534573660) (lf 1004418178778546244) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 2214830097) (lf 1117002671837872200) (lf 7305793462074738245692) (lf 2214830097)) (node (lf 680003) (lf 7896044225443127574568) (lf 680003) (lf 680003)) (node (lf 123709890977949) (lf 1080987063388209228) (lf 123709890977949) (lf 123709890977949)) (node (lf 3277077) (lf 765688908372852748) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3162451) (lf 7748515297854340235284) (lf 1630343)) (node (lf 102815948431499) (lf 954858784151683088) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634058124478159274122) (lf 94566322110508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803241) (lf 860285396368900132) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1204243) (lf 95668450738192) (lf 7748542328248197529636) (lf 1204243)) (node (lf 32439284441139) (lf 6420223628153316507676) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033483997203) (lf 900822184887795764) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712098005) (lf 909832140035276850) (lf 16712098005) (lf 16712098005))) (node (node (lf 8043618171440365453450) (lf 900827139535339566) (lf 8560136024794692288562) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 8043744272225569259548) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882121) (lf 927851479636213832) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105567) (lf 1044943978019749958) (lf 2105567) (lf 2105567))) (node (node (lf 1466531) (lf 963886874261880867) (lf 936852082492309564) (lf 1466531)) (node (lf 117111478853765) (lf 1008898681950797864) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827031) (lf 1008922873085821012) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 7674692288364302270476) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 8117477196528920117260) (lf 155659)) (node (lf 100617059377319) (lf 136352529088632) (lf 8117513256112264724548) (lf 100617059377319)) (node (lf 7896134315035445444742) (lf 8855419032465845207080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942183) (lf 1004406080392364044) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3408225) (lf 7305658340891777351716) (lf 11476770955)) (node (lf 95119232770189) (lf 1116992771199516688) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 95665833541678) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250155) (lf 1004396186532397094) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981059645553156114) (lf 107212853116956) (lf 8560136018197622521894) (lf 10182981059645553156114)) (node (lf 33538930286629) (lf 8264916049926136627228) (lf 33538930286629) (lf 33538930286629)) (node (lf 8929206032956583854226) (lf 963883575726948404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2039929) (lf 936853738202202168) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730837) (lf 123158389325876) (lf 7748479288848530505784) (lf 121508719730837)) (node (lf 68723570860085) (lf 783718697629237288) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675210) (lf 9150548940839411433544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 1044957723190165586) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 8560027921910960783380) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 92364077334544) (lf 8560226109981379395658) (lf 57727112241189)) (node (lf 12101532535098593321030) (lf 8264925065921484406828) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1892455) (lf 860277698713649172) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098442) (lf 3441009) (lf 7674647265562168016932) (lf 81000834017453136398098442)) (node (lf 131403384971407) (lf 116553870311440) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523123217) (lf 900815591307804718) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194287) (lf 105014501244966) (lf 16175194287) (lf 16175194287))) (node (node (lf 1499287) (lf 107213658619944) (lf 6936804527508742930474) (lf 1499287)) (node (lf 7010591510958326464662) (lf 85767007666204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330785941) (lf 123153624596532) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315186360) (lf 122608163684412) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1564833) (lf 981891933633462330) (lf 909828285704781880) (lf 1564833)) (node (lf 1564855) (lf 954855485616848936) (lf 1564855) (lf 1564855)) (node (lf 53332555767885) (lf 1117005965339246668) (lf 53332555767885) (lf 53332555767885)) (node (lf 3350935) (lf 7305649320498383061004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 7453313349478921994260) (lf 13221666949)) (node (lf 1400875) (lf 954857684640038928) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 7896107278036934131756) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 945860935041040404) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3154239495) (lf 3539325) (lf 7305793448880598712356) (lf 3154239495)) (node (lf 368681) (lf 1008923970718318608) (lf 368681) (lf 368681)) (node (lf 123709085573321) (lf 981880384600621102) (lf 123709085573321) (lf 123709085573321)) (node (lf 1990771) (lf 122606955724842) (lf 1990771) (lf 1990771))) (node (node (lf 6107144219) (lf 94563100622883) (lf 909820589123387434) (lf 6107144219)) (node (lf 136901614297257) (lf 900805695703154716) (lf 136901614297257) (lf 136901614297257)) (node (lf 118211661586583) (lf 8265105215404137693238) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065559612) (lf 1004423676336767044) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 6509830161) (lf 116561319460940) (lf 882808886963765308) (lf 6509830161)) (node (lf 1728707) (lf 900812289551695912) (lf 1728707) (lf 1728707)) (node (lf 1008927827197329564) (lf 131949717749836) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3391773) (lf 8560090967907697573900) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 7453376399873705295892) (lf 13355901063)) (node (lf 8633913991695816810658) (lf 1116988373152940048) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132458688581) (lf 8265123224305089069100) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621465768) (lf 860290893927120932) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 3422773267) (lf 109964249595920) (lf 936838888352776228) (lf 3422773267)) (node (lf 92487031319405306755432466) (lf 7822176177757792567324) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102157552558725185994768402) (lf 1116994970222805044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1982676) (lf 945860937054306354) (lf 1982676) (lf 1982676))) (node (node (lf 51129237020685) (lf 963877534318641198) (lf 7748515314347014651954) (lf 51129237020685)) (node (lf 138001394393243) (lf 1008892086760243228) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526963769417) (lf 1080973869248512072) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056415) (lf 111063492919370) (lf 2056415) (lf 2056415))) (node (node (lf 88255274414894044227608610) (lf 1080980471888609364) (lf 990895278289256508) (lf 88255274414894044227608610)) (node (lf 116561454579844) (lf 7822347321140702724136) (lf 116561454579844) (lf 116561454579844)) (node (lf 106390194929471084095537232) (lf 9150593984532266614870) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3260711) (lf 7305793435686459179020) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 8117504218126684389388) (lf 1204357)) (node (lf 127005875314855) (lf 85765396856848) (lf 7674755370644922777670) (lf 127005875314855)) (node (lf 1646665) (lf 1008898683830009896) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 909832137485139980) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3514795) (lf 747687704002871332) (lf 11476885643)) (node (lf 11611234445) (lf 1080966172666970128) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092566125297862) (lf 9150404811357684154414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16108044460) (lf 1004403883113906214) (lf 16108044460) (lf 16108044460))) (node (node (lf 10537312403) (lf 107212853313564) (lf 8560181054193896308774) (lf 10537312403)) (node (lf 1499191) (lf 783712100559470620) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 113258019799092) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872528070710259417176) (lf 1004423675531460664) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 8117414157133615939732) (lf 13087244340) (lf 7453367412465659838520) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 7600842277067709333544) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956382669815962) (lf 981894678251782216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018097) (lf 1044956072647655516) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 7305676346494193844244) (lf 4630618117)) (node (lf 3825541157) (lf 981877083783626768) (lf 1044946171204403274) (lf 3825541157)) (node (lf 13490512069) (lf 819749693805723692) (lf 13490512069) (lf 13490512069)) (node (lf 16040927463) (lf 860280997248581652) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 3424633) (lf 6936804524210208047140) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 131948912148496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 1080959575597350958) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 1044940128051331110) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159239) (lf 981877088682983464) (lf 7231970447087142141994) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 1080949679992504348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 837769591349788726) (lf 14832804037) (lf 14832804037)) (node (lf 8255332443) (lf 1044957721713770556) (lf 8255332443) (lf 8255332443))) (node (node (lf 1564827) (lf 109964249628744) (lf 8117504242315940200504) (lf 1564827)) (node (lf 466977) (lf 1116985074618105896) (lf 466977) (lf 466977)) (node (lf 53332555702301) (lf 1080980466318344268) (lf 53332555702301) (lf 53332555702301)) (node (lf 3195149) (lf 738667310608580620) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 8560117993903508357140) (lf 4764852231)) (node (lf 90067113590792198824411146) (lf 1080958476085461008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233316286277107722) (lf 9150485875051465343020) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807456308923179341512744) (lf 990896931314827284) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892706443) (lf 3441023) (lf 882795692824231972) (lf 13892706443)) (node (lf 925741) (lf 119855089664016) (lf 925741) (lf 925741)) (node (lf 1080987069898670280) (lf 9150666020136072118318) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056435) (lf 1044957720505810986) (lf 2056435) (lf 2056435))) (node (node (lf 10537361547) (lf 927848737165393964) (lf 990885382684606506) (lf 10537361547)) (node (lf 1531963) (lf 1008892084881031196) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951382) (lf 8265042167208377647162) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056879) (lf 1004413780866187334) (lf 1056879) (lf 1056879))) (node (node (lf 1843361) (lf 131954482479180) (lf 7674737350748855124028) (lf 1843361)) (node (lf 42336097181701) (lf 8265042157312772997160) (lf 42336097181701) (lf 42336097181701)) (node (lf 123160135106716) (lf 8855401038958056620110) (lf 123160135106716) (lf 123160135106716)) (node (lf 3408159) (lf 7453313345080875483148) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13490266247) (lf 3490135) (lf 8560199058696801173524) (lf 13490266247)) (node (lf 1417261) (lf 109955995041808) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1008900882853265452) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 891817740586237988) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 117660831105040) (lf 8560235096289913225252) (lf 10403094675)) (node (lf 133603213598867) (lf 9150341751067296202780) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953392339) (lf 963880277192015924) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 990896933328093234) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280076) (lf 1080959579020197934) (lf 7674737345251296985138) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 774711498374479912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398278219) (lf 8043708267617806041160) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 1044946177043005514) (lf 2023615) (lf 2023615))) (node (node (lf 95119098552453) (lf 1008923977362178134) (lf 7674737355146901635140) (lf 95119098552453)) (node (lf 56630687899719) (lf 7896161319033439420456) (lf 56630687899719) (lf 56630687899719)) (node (lf 106390194929471083827036192) (lf 1004384090159480844) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3244331) (lf 882782498684698636) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1044912086343942156) (lf 1204359)) (node (lf 6715398561535624495238) (lf 1116978477548142608) (lf 936857580050448454) (lf 6715398561535624495238)) (node (lf 48933703852103) (lf 783720896652492844) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 945860934504169484) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3309923) (lf 6936741473815424745508) (lf 1155085)) (node (lf 12684992653) (lf 954873077803057168) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092016033906830) (lf 837765196524503086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1004410480183771174) (lf 1957999) (lf 1957999))) (node (node (lf 14295474325) (lf 981891931620196380) (lf 8117504232420335550502) (lf 14295474325)) (node (lf 11437512781245968695318) (lf 7600842270470639566876) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 46734814781461) (lf 981902372551442484) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 891817742196850748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270363) (lf 963877534855512118) (lf 8560172056890246201400) (lf 270363)) (node (lf 68723570810925) (lf 8855220874082240544808) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057755) (lf 9150666034429723279432) (lf 68725987057755) (lf 68725987057755)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155205) (lf 3211591) (lf 7305712375291212873748) (lf 1155205)) (node (lf 11342766245) (lf 92367298560016) (lf 8560280156475442823248) (lf 11342766245)) (node (lf 14027399365) (lf 1116987273641361452) (lf 14027399365) (lf 14027399365)) (node (lf 16040911047) (lf 1004403881905946644) (lf 16040911047) (lf 16040911047))) (node (node (lf 94568470126730) (lf 3539321) (lf 8560118002699601379364) (lf 94568470126730)) (node (lf 3154485265) (lf 1008919572671741968) (lf 3154485265) (lf 3154485265)) (node (lf 53331750395921) (lf 9150512897748741242926) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584161873) (lf 860290894329774122) (lf 7584161873) (lf 7584161873))) (node (node (lf 1515671) (lf 1080971124227833896) (lf 846770194340085802) (lf 1515671)) (node (lf 66524279136309) (lf 837755297698627612) (lf 66524279136309) (lf 66524279136309)) (node (lf 990909030104334484) (lf 8855337975369133785142) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250203) (lf 1004413780731969604) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826967) (lf 963880284506996808) (lf 8560235107285029503032) (lf 1826967)) (node (lf 1597507) (lf 8264961092519480180776) (lf 1597507) (lf 1597507)) (node (lf 68725718556701) (lf 1008923970718318668) (lf 68725718556701) (lf 68725718556701)) (node (lf 3457297) (lf 8560036924712169029644) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9666409167489918418951) (lf 3457359) (lf 846758099712180244) (lf 9666409167489918418951)) (node (lf 90068884532267569981440010) (lf 819750793317302288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053962173398212802) (lf 963864884029259820) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132506789404841) (lf 860278799299035172) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927837190347636870) (lf 92369915805712) (lf 7674737337554715590692) (lf 927837190347636870)) (node (lf 7583637521) (lf 1117024657037197328) (lf 7583637521) (lf 7583637521)) (node (lf 1080987069898670280) (lf 900819985864507444) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577880243) (lf 1004406082942500914) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698111123) (lf 107214061076526) (lf 7748461271151486107698) (lf 14698111123)) (node (lf 11585104750433446281258) (lf 7896161312436369653788) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 48934106603593) (lf 1116994970222952506) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093889000144529899614) (lf 108864469663814) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 417827) (lf 963883583041880142) (lf 7674755365147364638780) (lf 417827)) (node (lf 97926090784102505085681668) (lf 927833887450169384) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778327) (lf 8265105231896812109908) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 8560117989505461846028) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109962438164612) (lf 3359067) (lf 990873288056700948) (lf 109962438164612)) (node (lf 33538124898341) (lf 123151745187856) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 900815587817979950) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 1004418176631062564) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161207443) (lf 131952334995472) (lf 8560054953404329705510) (lf 14161207443)) (node (lf 1089973376418857106) (lf 6715389547731715719196) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410819158163) (lf 109959484866612) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 860290895269298232) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230797) (lf 107214061666350) (lf 936846584934170674) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 7600833269868454576168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 8043735289215570313288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 122609505861712) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 94569074278532) (lf 1008926176385433690) (lf 7748542345840383574084) (lf 94569074278532)) (node (lf 98531217785703672605851654) (lf 9150539916047970631720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714698912) (lf 1004393985764278284) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244337) (lf 7674737324360576057356) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3309875) (lf 7674755338759085572108) (lf 90119)) (node (lf 88859811120685952419553314) (lf 1117015865977405536) (lf 8117504248913009967172) (lf 88859811120685952419553314)) (node (lf 127008023060679) (lf 9150548923247225389096) (lf 127008023060679) (lf 127008023060679)) (node (lf 876645) (lf 860288693293219852) (lf 876645) (lf 876645))) (node (node (lf 5033517067) (lf 3277149) (lf 6789149506826970382372) (lf 5033517067)) (node (lf 4094009357) (lf 100060658843664) (lf 4094009357) (lf 4094009357)) (node (lf 100949364644900102929465358) (lf 1008901980485484590) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1044940127917113380) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 878294296783290396) (lf 8117396146029278461990) (lf 1220629)) (node (lf 33538661834789) (lf 7822194192156302082076) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361344659) (lf 131948912148532) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 1004411580903374904) (lf 16577781975) (lf 16577781975))) (node (node (lf 121508719763613) (lf 116561319460916) (lf 7231970454783723536440) (lf 121508719763613)) (node (lf 8389107771) (lf 8855211866882985787432) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 8043744296414825070664) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 115461539430482) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1597579) (lf 3408193) (lf 7674584206371291693076) (lf 1597579)) (node (lf 1384489) (lf 819747494782369808) (lf 1044943972181147718) (lf 1384489)) (node (lf 57730333745221) (lf 7600842279266732589100) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 1004423672578670604) (lf 7047258181) (lf 7047258181))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 765702102512386084) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 1117002666804314128) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523155985) (lf 8265042160611307880494) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194347) (lf 1004417077253636134) (lf 16175194347) (lf 16175194347))) (node (node (lf 5838921751) (lf 783718705078321192) (lf 1044926379995103270) (lf 5838921751)) (node (lf 101717107859607) (lf 819740897712701468) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200349672429731908) (lf 1117012562409111604) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17249018089) (lf 945860937725395004) (lf 17249018089) (lf 17249018089))) (node (node (lf 1319067) (lf 107214866579514) (lf 8560181064089500958776) (lf 1319067)) (node (lf 103916332482716) (lf 900812289283096616) (lf 103916332482716) (lf 103916332482716)) (node (lf 68725718605901) (lf 981897974504865868) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293443) (lf 6789140486433576091660) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 6936804515414115024916) (lf 11074117765)) (node (lf 15637749925) (lf 900814488306286608) (lf 15637749925) (lf 15637749925)) (node (lf 50033081294923) (lf 900814488574951468) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266164902) (lf 1004411578487455764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154255887) (lf 3416479) (lf 846766895805202468) (lf 3154255887)) (node (lf 385041) (lf 1080980466318344208) (lf 385041) (lf 385041)) (node (lf 62128917192721) (lf 963865986091106350) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175145169) (lf 945860936517435434) (lf 16175145169) (lf 16175145169))) (node (node (lf 101165808402580) (lf 783720904101576748) (lf 882798991359115306) (lf 101165808402580)) (node (lf 8120639529) (lf 7896107269240841109532) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 1080963973643862070) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711438235534573628) (lf 107764958036036) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 270365) (lf 109964250021960) (lf 7453367414664683094076) (lf 270365)) (node (lf 1614019) (lf 8264979106917989695528) (lf 1614019) (lf 1614019)) (node (lf 121510733455517) (lf 1117015860944044108) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293461) (lf 7231925394598193938444) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 882786896731209748) (lf 11208351879)) (node (lf 129205167038635) (lf 963865983540641808) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 8265069181109560524844) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789159081) (lf 1004400584444756004) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3422724115) (lf 107214061027344) (lf 909817290588504100) (lf 3422724115)) (node (lf 63225878454323) (lf 756690502795198492) (lf 63225878454323) (lf 63225878454323)) (node (lf 63228026216531) (lf 102259682132020) (lf 63228026216531) (lf 63228026216531)) (node (lf 16644980948) (lf 1004413779524010034) (lf 16644980948) (lf 16644980948))) (node (node (lf 1286173) (lf 95668450983982) (lf 7305793456577180106802) (lf 1286173)) (node (lf 138001394393267) (lf 8265105201110486532124) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332287332425) (lf 963880277192048712) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105535) (lf 1044957722384859206) (lf 2105535) (lf 2105535))) (node (node (lf 1351717) (lf 963886881576763476) (lf 8117504244514963456060) (lf 1351717)) (node (lf 116561655931074) (lf 1080956277062467624) (lf 116561655931074) (lf 116561655931074)) (node (lf 1827023) (lf 8265123247394833252438) (lf 1827023) (lf 1827023)) (node (lf 3326245) (lf 7748479264659274694668) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 8560199054298754662412) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 756690501989793808) (lf 8560235113882099269700) (lf 96218610196615)) (node (lf 8486430125394151096454) (lf 981877086065737768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 882810539720867852) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3440993) (lf 7453232293481722200100) (lf 13624254603)) (node (lf 11611234469) (lf 100063880069136) (lf 11611234469) (lf 11611234469)) (node (lf 131405666967751) (lf 6863008546213539004462) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 860285396503117862) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981059645083369476) (lf 878301993364799516) (lf 7305793449980110340134) (lf 10182981059645083369476)) (node (lf 31339638464533) (lf 8855211860285916020764) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929206034056095482002) (lf 981897974504865844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295513) (lf 1004417078461595704) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 121508719730829) (lf 131954482479156) (lf 846777890921480248) (lf 121508719730829)) (node (lf 68723570860061) (lf 6862972514117985091624) (lf 68723570860061) (lf 68723570860061)) (node (lf 8191345281055680184474) (lf 963880279742267464) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 120959097602136) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3547567) (lf 747678907909849108) (lf 1089541)) (node (lf 3825541159) (lf 927833887449874448) (lf 945866978328461386) (lf 3825541159)) (node (lf 12101532535098593321028) (lf 8855220876281263800364) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7047274567) (lf 1004392886789505044) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017453136196747268) (lf 3482023) (lf 7748434241857140441124) (lf 81000834017453136196747268)) (node (lf 131403384938639) (lf 117653516156944) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 927837185985052718) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 122606687289382) (lf 16040943823) (lf 16040943823))) (node (node (lf 1761431) (lf 927833893154439208) (lf 7305739408983605051434) (lf 1761431)) (node (lf 9076653869361651925158) (lf 954848888547082268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916741) (lf 1117024657037197364) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 990896933999181884) (lf 2056315) (lf 2056315))) (node (node (lf 1826977) (lf 1008913531397734458) (lf 8560199078488010473528) (lf 1826977)) (node (lf 1564847) (lf 963862685005807656) (lf 1564847) (lf 1564847)) (node (lf 68725987057749) (lf 963886874261880908) (lf 68725987057749) (lf 68725987057749)) (node (lf 3457287) (lf 7453223273088327909388) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13221798021) (lf 3260747) (lf 7674674278363839266836) (lf 13221798021)) (node (lf 32438747504683) (lf 963864884028997648) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081278475) (lf 8043681230626878980140) (lf 50033081278475) (lf 50033081278475)) (node (lf 66527500509225) (lf 1004418175557320724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5301723143) (lf 3359103) (lf 7453367401470543560740) (lf 5301723143)) (node (lf 3020234769) (lf 1080981565829988368) (lf 3020234769) (lf 3020234769)) (node (lf 132505178595529) (lf 8855446057362144362542) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986896979) (lf 990896932791222314) (lf 7986896979) (lf 7986896979))) (node (node (lf 6107127827) (lf 94568939356204) (lf 8560199070791429079082) (lf 6107127827)) (node (lf 16711622839) (lf 954848888547278876) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 9150593966940080570422) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711438235534327868) (lf 1044942878508122180) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 794657) (lf 117660831105100) (lf 8117450201319434911804) (lf 794657)) (node (lf 1613893) (lf 7600959370658021179432) (lf 1613893) (lf 1613893)) (node (lf 1008927827197329564) (lf 136347764326476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3490077) (lf 6936804511016068513804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 891794095985967124) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 95665833492496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 981879285088993324) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110232232) (lf 1004406082002976804) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5570256915) (lf 13086851088) (lf 8117504231320823922724) (lf 5570256915)) (node (lf 102816619585683) (lf 8043537106642709839900) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438002440724053245970) (lf 102262903357492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2031828) (lf 1004418177570586674) (lf 2031828) (lf 2031828))) (node (node (lf 51131384569877) (lf 981880387217866798) (lf 882803389405626418) (lf 51131384569877)) (node (lf 138001260109995) (lf 1080949680798302236) (lf 138001260109995) (lf 138001260109995)) (node (lf 12691792317210438565960) (lf 1117002666804346952) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056383) (lf 122609103208522) (lf 2056383) (lf 2056383))) (node (node (lf 88255274378863047984037892) (lf 1117009268907638868) (lf 1044938474623008828) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 7896134297435675148328) (lf 1630279) (lf 1630279)) (node (lf 106389051217826615441096736) (lf 1008926171620704346) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326247) (lf 7453367388276404027404) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 8560226075896518934540) (lf 1335429)) (node (lf 100617059360903) (lf 900805692213133328) (lf 909835982286176326) (lf 100617059360903)) (node (lf 44535120453701) (lf 9150666016837537234984) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 1004413776973873164) (lf 1892547) (lf 1892547))) (node (node (lf 13624369291) (lf 3539297) (lf 8117315080136474017828) (lf 13624369291)) (node (lf 103915460010125) (lf 102262903357456) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 837765193303277614) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16108044460) (lf 860290894061338662) (lf 16108044460) (lf 16108044460))) (node (node (lf 14295408787) (lf 927848736091652124) (lf 909818390100131878) (lf 14295408787)) (node (lf 31339772796967) (lf 6862972507520915324956) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369429) (lf 963886874261880884) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710259417144) (lf 1044940129259290680) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8117414157133615939724) (lf 900827140072210486) (lf 7674728341350577111096) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 7822203205952626606120) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 8855446071655795523656) (lf 1810525) (lf 1810525)) (node (lf 17249018081) (lf 1044957723861254236) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 7748398204264028389396) (lf 2483200005)) (node (lf 7046766629) (lf 1008898681950502928) (lf 8117513262709334491216) (lf 7046766629)) (node (lf 14027399367) (lf 837764092583641132) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 1004396185324437524) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907278172292) (lf 3449251) (lf 7674674287159932289060) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 136347495530512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418185) (lf 1116988373153185838) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040714415) (lf 1044957720237375526) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642887) (lf 1008898686447255592) (lf 7305757423382114566186) (lf 14429642887)) (node (lf 1515577) (lf 1116978477548339228) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 900819986133090358) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 891820491177246788) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826971) (lf 927851487487967304) (lf 8560226100085774745656) (lf 1826971)) (node (lf 1056825) (lf 92367298658344) (lf 1056825) (lf 1056825)) (node (lf 68725987057693) (lf 1117009263874179148) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244301) (lf 8117306059743079727116) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 7231970434992514236436) (lf 2617434119)) (node (lf 90068884532267570048622626) (lf 1116987273641295888) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99740291233317385788735498) (lf 900814491796176940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751456828358694338600) (lf 1004423673115541524) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745222791) (lf 3506559) (lf 8117450188125295378468) (lf 11745222791)) (node (lf 7583670289) (lf 1080987063388209168) (lf 7583670289) (lf 7583670289)) (node (lf 123159329751240) (lf 1080959576402952238) (lf 123159329751240) (lf 123159329751240)) (node (lf 1990867) (lf 860288695843356722) (lf 1990867) (lf 1990867))) (node (node (lf 12550643867) (lf 1116987276527599660) (lf 6936804531906789441586) (lf 12550643867)) (node (lf 33539064487979) (lf 1080949679992700956) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568553853078) (lf 8855337977568157040698) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007735) (lf 936857586962661446) (lf 1007735) (lf 1007735))) (node (node (lf 303139) (lf 136352529055820) (lf 7748524327043827548220) (lf 303139)) (node (lf 55531042054213) (lf 8855337967672552390696) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 8855446074954330406990) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 7674674273965792755724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1384581) (lf 3539287) (lf 8117504222524730900500) (lf 1384581)) (node (lf 3020251173) (lf 5100699664) (lf 3020251173) (lf 3020251173)) (node (lf 51132727140365) (lf 1116987273910353964) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449960523) (lf 1004411579561197604) (lf 7449960523) (lf 7449960523))) (node (node (lf 12013707411) (lf 119859854393360) (lf 990882084149723172) (lf 12013707411)) (node (lf 837769598262853778) (lf 756690507627036700) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605092925651) (lf 1008916274136809524) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 1004423675128807474) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 1080971124630487086) (lf 891810588660383794) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 6715389554328785485864) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626072694859) (lf 8265069196502723313736) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958111) (lf 1044957722653294666) (lf 1958111) (lf 1958111))) (node (node (lf 94569275629730) (lf 1080981571400237142) (lf 891820484265033796) (lf 94569275629730)) (node (lf 47833655336967) (lf 8043735271623384268840) (lf 47833655336967) (lf 47833655336967)) (node (lf 141302345474257) (lf 860277698176778252) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260715) (lf 8117450174931155845132) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 6125057704176870785044) (lf 1335431)) (node (lf 8486322024707362447522) (lf 85770228695056) (lf 8117504250012521594950) (lf 8486322024707362447522)) (node (lf 57729796874311) (lf 6715398563727063498796) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 1004418175020449804) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3342691) (lf 7231889378995314442276) (lf 24740957921293)) (node (lf 846771849111306380) (lf 963880277192015888) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 900815588086579246) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 891817740720455718) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295408773) (lf 1008913529384468508) (lf 8560226090190170095654) (lf 14295408773)) (node (lf 11437512781245968597014) (lf 8264925057125391384604) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51133264076869) (lf 1008923970718318644) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872528070709319761976) (lf 1004411581171810364) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 270351) (lf 981891933365026870) (lf 7453376419664914595896) (lf 270351)) (node (lf 68723570810909) (lf 9150368779262130241576) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555816989) (lf 1080973870054113352) (lf 53332555816989) (lf 53332555816989)) (node (lf 3219847) (lf 7748299120674179547148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1220741) (lf 3260743) (lf 7674647256766074994708) (lf 1220741)) (node (lf 12416524455) (lf 783720896249823248) (lf 1044950569250914386) (lf 12416524455)) (node (lf 15638012101) (lf 94566321913900) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 860290892853379092) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3187075) (lf 7231970443788607258660) (lf 774704907278172292)) (node (lf 7583686701) (lf 1080977167783411728) (lf 7583686701) (lf 7583686701)) (node (lf 62127843418129) (lf 9150539919346505515054) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577380161132323209296) (lf 882810541734133802) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1319061) (lf 1116985077504344104) (lf 8117414162626811232298) (lf 1319061)) (node (lf 3825655849) (lf 8043618171436002656284) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 9150485880549023481910) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 936856487451033668) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564815) (lf 981894683016511560) (lf 990893079266000952) (lf 1564815)) (node (lf 565315) (lf 9150404808059149271080) (lf 565315) (lf 565315)) (node (lf 68725718491165) (lf 1008926169741606988) (lf 68725718491165) (lf 68725718491165)) (node (lf 3490065) (lf 6936741460621285212172) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1171591) (lf 3490127) (lf 8560136008302017871892) (lf 1171591)) (node (lf 102816082665643) (lf 837765192095219728) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982089117834) (lf 1008900880974053420) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835915977) (lf 1004393987374891044) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973581) (lf 107213658325008) (lf 891802892078989348) (lf 1140973581)) (node (lf 925713) (lf 131949717749776) (lf 925713) (lf 925713)) (node (lf 131956429430984) (lf 954863182198259764) (lf 131956429430984) (lf 131956429430984)) (node (lf 16846315731) (lf 882810542271004722) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550627467) (lf 819750800632234030) (lf 828760193877082162) (lf 12550627467)) (node (lf 11585104750433446281242) (lf 8043735265026314502172) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 66526426882133) (lf 102262903504954) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105595) (lf 122608834773062) (lf 2105595) (lf 2105595))) (node (node (lf 1351843) (lf 1008919579315667022) (lf 7748542341442337062972) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 954855485617045544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778319) (lf 9150548947436481200212) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 7231970430594467725324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3391835) (lf 1044916484390453268) (lf 1138699)) (node (lf 24741897609229) (lf 131948911951888) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139655) (lf 95662612316206) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958123) (lf 105014367027236) (lf 1958123) (lf 1958123))) (node (node (lf 12013756563) (lf 131954482479120) (lf 8560090982201348735014) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 6862963500321660567580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133604958691475) (lf 116553870311476) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130775) (lf 1004406083345154104) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223348365) (lf 107214866432052) (lf 8117504239017405317170) (lf 88521223348365)) (node (lf 1548349) (lf 7822194198753371848744) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 8265096218100487585864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 990906280049344592) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 1080983770423492698) (lf 909834882774548548) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 954855488301465640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564941984) (lf 860280996711710732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162419) (lf 7748524300655548481548) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p33899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9be0f1826e84db078c13643eb878e0faa2c6c5e30b190fa61e383e887db0f1c1f643e7878e0f9a232c3cb08c9117e1e5845e88bb0f2c22e526783ca499a24bc5e7092d12562f384948937179c24d432f875a0cba199c3ad06650cd61d6833486fb0eac1be437787560dda1bac3ab06e9088e0f08222843f078410f422583c20892138c1e304e10bde0f282f685f7079417d450f879a143a285c3cd0a1508760f0821c88230f2420845598bca15622abc5e50aad15562f28554865b0eb41964331875a0cc2932c0d324c90bfe0f282fe85f3079417c42fd83ca0bf2139c1e304e5104e1e48412881f0f24207440d87921032230c3cb08c1118e1e584628a1b0f3428645518bca15422a9c5e50aa517fe2f085fe8b2b178c2ca45918bc616422c7c5e30b1d164e2f18592a4bf0f2c92f45fd8bc217f22fdc5e10bf518062f08600a68f0f249a35341869e4d02284c3cd0a114c4e0f1931283f7077c0fd52978bca4a5a961c1e525854a9e1d692a6a50b07849424851809a21429acc6ad0d954d5e0338220856b0874111863f05691f563ea81a4a6ab00e41f05353a5ea0f82336c66d26a31854374532b825e4caa43ac89510e9204645b8810a69f097c1ba534da6922ed29a5c15703214d2616c8a80855f1df415781c2a68f01bc3228412a68b035c069802c87c30efc1f053438c2e00841105341875a1c040968330a67f17643c985f0a5af12ec96b525582be4952996c12f26594cf60e4889702e61f4641787d08beb17642fa533b8ad2157c60153398c7619c27ddd02f221605ac7dd53378d521a9c3125335875a04b41965333911e22d645b88b4a6630efc01c810f25ea0f82997c15501660642996c5e50e0e101c2ab532b8bca49ac98e87070aad4ca60ea814686f30eac1bc532783aa17fa3fdc8230ff54c960e881b103294c8e07c850ca6434c6c98e531fa63e146428990d4a63f43cc28f90d2a63b018c11145098bc61794284531b8c8618fc3be531984be0dda175c1dd05d54c5e0968332a62b078431d821e86f70eac1bd53138d1e026413853118f021d2215bc3af056d4c3e3138656a61b076c0408254a6170acc984c6b50d621892983c5410ae10f761df83dca60b076c040825a8c07134c3cc8602a40311dc23a846b24014c0e65582c7154d4c063b4875f0e594bfe3c18748a5fb04bc2aa52fb87561b5436c837ca4f30f0c33e927925f3076c043825aa5ef077c14b8046906f1bbc36b853c8f8f222441b41fb809e07ea0fec8890f8d011e02381fca5eb20e43e4c8230f914bce30986150e8549ae322926aa5e304240b952ef8ad217c2976c78707754bae2ec878f098e17ca974d27b0fb94b9e1e485e70bca104a972c08704b11ffe45f87fea5c7077c02581faa5c3040c28752df879201a406d8412a5bb00b493782f306614b6e146804701814b66047845ea5af131c2578aaa8f9b22340fcc8c70f9903060ef81f8817b02f400980c08443078411052d5811e1182935c1e124d54b4e0a6857ea507179c06d9282a5a3023c231449987920adc24c806f08254b3e4158893912a224a966c73702a20d7a965c3ab0e7e1a9c3be52c98bc217242ff52c78bc60eac3a0877ca58b01341f552c38dc6040c17d419b8da6189437e86ea833306640d3819aa58318a40f852bf8c66016c1ff52bd888201f295dc03d01714ae63ce8830a56f063c14e80c0a56b08dc13b9256a567144408752b1846e42ea3e2c1d1028d1e9641a87a50f8a042a957c189016d05ee0bd80b6a5470a8c89947f1a5461fc2956c23724ad4aae0c592a9808a02e2953c70b02720cc2952c42523814a8e45f8830a543089c03e529f81d2043a94ec02700260faa0f7c03503b609fc31581eea53704fc09d81c2a5331b14360877ca52f1c2c09c8554a52b0444949c7e3252322ac3e2528f8fc61e943e2810e8e431c84393877ca51b01241f5528b8d5a0ada944c08d016d4a1e2f0860281eb0f2c07a52858c760904193806b044503d6347809908c103ce07a80f303854a0e35b8498a5030ebc35b82b6a4ff0ebc15a524d8bce1adc24e417f82ee05fc05981c301e6078405c802d02ee05fc926526183ca4982425c5e709311fbe93681c28f5b1eb43f748419112210241dc8bf10951e763ce883aa4fb077c0fd4855915e2152428c3c710a149ee45f87f0914704bc0e1486b8f4a21aa3cfc79f114520163d28804907b1e7c41e47eb8fd62304400527988a61ea43fc527791821faa428c53b07d90ac61d782b08f531ea442852758fd623043f947e9917e1fa23fac8b10fe949ce0ef81fca4e322443dec8af0f7904de0998137005949be09a8131005949b60958129005949ae0378222a4d3206446888c2a4cf03dc17d52658ece1d8c13082b4977f0d1419c8343177d498e93185130a3e4662931d19b0a3246e2930c0f70db20bea92fc15502b2118a92ec1ab0366065a92dc42923a1495e0eb81eea4ab1d9c3af826506f525de3b3875f02ae0de2473c8e712ee0b1c47f4a5f85920b7c52f524fa4aa493c92b92599ad6131c54c5257898212ac6d45255a4aa371455a84c31ad9495692892539b2e12f45525251896a12e42508abca49f12dc25d84a51aed239e16482df11cd493603581c2a4970b2416f8a6ca49301241f65247808a048a83dc5150a3e41ea922c3bf0a460f72921c1cf0775) (ReplayFast.packedGroup 6 0x2d44c9899102fa06141d7807b09ae179c06d87eea7c734ac68493db08f6264c4c893dd27c633b29eed3ab03564f729f1c79327c31ccc1c3874aa7bf055c46093ab032a03dc9a253dd82ae230412f93ab032203dc14f804b26894f6e2d98d32a7b31c0c3be53d7888e1a9424353d58e760de49e9c6dd0ef94f460e88194a79f012c93953cd8cae4f2e3cf87dea793497c24e53c79056224c2fa53ab82ae4eaa9e2c035015d4f0639f837a99c713d42c887690aa90abe6848b371a6616fc5408b371a124f0416f8d2f09a2344c1638c8b0d5a0b4c61e82d9176a03242ef87990bc202840e289931322338c1578cec99c70e6c0a58733278a1f2c0fc88190f5e209c1af836125da0c641268ce3041a0aca9e2c14b070a05d29e1c1c5277e4e761c7939ca783342459b8d2b0b6a2a0405081c50f2617cc1638c8b05a634cc693cc3d111a07e40e2847b07364e740ba8ced0292053412f8d270e820dea9dfc5b70f0a17ca9dec25f0ebe1d8c1bd81b327294eae12f939527331dac1bd53858e660d829a6c7990c014b76342826ca583344c67d8d090b8a1724693845f1a360fa49d54fc3850a3f0a451c5e5114511ee9c9934d150211ec24f92dd1a561e6496052dda5ba11ee540939327324e143cc81d308f64a1a9ddc74b10ab22ac413447ba7324e4c0e987990bfe4e4c2688d1309a633ec68493990b2e17142e48d271a36111c1e882d3187a0e8467681512752220442a847aa70b2a049c28d2aa773211c4485385a7320b4c61e8d33074233b43998793039a0dfc9c28d08a76f046c08a802ca76b083419981b925154ece4388548a76301c401653af89ea4bf2960d2c11a114eb63f38838a7570f4422391faa7531cdc223857ea4df49bc19953a781a212229d2c7410b294e8e2ca859309ea17529cccb371a664e6469585b70f0a07241bf8a811a1212f405085f3111a22440fc87bd02ea068c07153a187e21be49cfc1270a914e7639985b70f0a4c5a9cdc12d06614e661d493930f3217849a6899313220e9454082c719161ab4157d39503561ab49ca81b90366097c15982110d22189439d82af0dba0df29cbc73b02b60bd41be539584be49fa9c9cd2f05be2a029c8c1f90fa94e3e3a5938d8fa22332960c4b9094e33ec689866725814e2e12486caa713030c0e1538780c608829c2c5b327074c5c2f953818c7608829bfc1d3250d4df60ac8592a6f7191420853799046232a9bbc1d1023a064a9bac7710aad1efe3df882aa6e74b3c2f95371825a051a9b7c08f017d4db60ba87cd0be54dae02d879b10614da60e985fea6cf018403e53658d5a49fa9b1c6b724fd4d86021935f80ca01f29a7c63b26394cae4358834a6431cc42be531988de434298bc74b261722ac44652ef8ff61f62972c117028d4b7695a8a8080c3017c03081c2a5a710042ab48af8e6222ba960c6ab0d954ad625e8d08a55f1ab415948219042225a93cc1030dc60bf2922c04124f92366455874e89330ebc24c42af875e0aba46bc3ad25b9235602292ae856b078415a48d383c24caa468c3ad262d233e1d7930a918f078499048c58f164bba460c3ab269d22fe0439278916f0ebc98c48b18cfa4b92457c5db25a522560eb92c0911300f495e48838c524ad20f5c1d703d5095e0ed825684b7076c12d425d83b6097212cc1db04b1115e1e184568be717642f943fb87820fea1ffc3c107fd082e0ec820a840f0764103420983b20822229c3c308a507c60eb81f083db075c0f6425583b609520f9c1d703e50bb60ee82ec87bf0efc1ef482f807249121edc3bf07b50f8e1df83e289df0f1427743fd87820ff2275c3c509d513ce1e284f289db0f14276457f8bb615fa243c5df090d15ee2ed857a8f6320bc3d8482d905e20b2410c82f1041205641788148f8320bc3e041a5912a069202ec89500b91f3e44a87ce90bf225442f4823912a220a3dfc8950f7d003e411800e8fcf208c3f347bb90461eea3d3c8890f4d1ee644487b890db222443647ab915e1eaa42ec8af10b9211e4578846901722dc4054871916e21c2455c8c7118921fe463887e90df231c437481b918e206a404c8c71011226646888988f5f23443d7487d91a221f242bc8d110ad20664688818901b234440648879156221a43dc8ab10f5205e4558816909b22c442647fd91621ff23dbc8b10f6d218e46088628fb722fc3ed479b917e1e6a432c8bf10c91d7646c875c913f234c3ae489d91ae1d7244dc8d50eb92266467875c8c23226c30847db913218423ecc89f0c211f5e44e8610834b1f640d247d38fae06923d8c7db03491ebe3e981a480bb1ec402e47ab8f5e0172007c7ab001d1e9e3d3800e8f471e8c00747a18f42003a3cdc79b001d4d760e485d90be622349adc8c7118a14de3998748809b013429b83ec8afb176c2be45498bba1522242c5df0909122e2ef848a8913177c24444518786114222ac3c308a913c61e284f08be317642f845ed8bb217b22f7c5d90bdd41ee291907aa67f073c99f46038bc2180a993c5e1264d4c760f0931ca4930f1c92452fd8bca4bf2991c3cd2645011e0ef8046a5d7073497552f98cfa4be296cc3cb25b14b8637192e0a5a30f2c96852c983a64b2296ac3cb25a94afe1e092bea58b0f1c962528d878e4a32945c3af25150ace1d782b283ef077c0fb449d8bce1272135c1e304d5)) (q (ReplayFast.packedGroup 6 0x2b9c1138eb50c52524474d803b112a1f943e38ea3084e3ab2751c3e107be3ab428885230a2a147c7188ea91d6203e436b93230b023a8c2378dfb248f062c923549195ce01eca45548f96520e1c59c548d811a09aaa45c04307d5521e087929311293a4e5738e931d36521c03d83e6a91300dca405487837606b429d8146a90b1d9c3ba872c9d2706ec0d68e93028d3a7e20d862f261d3a4e5738227007618ac0f887e50f8e1f7443294731d1e2b9c038807b1d5a3a4c0bf94850dd6185436b8e9f1d5214541f054858a2214cc1f08ea90aca51d636880f109dd3a4e573807100f63a4c1d587670eea0ebc39686650cc20ec474b948528ea3a7aa42cc7d059233e274fcead03761dd420c8e9f08221554a41c6d70dd9520694781f095cf0eac1d68ae728f751bc7474ae7a48a3974a3b83ad15ce2e8c1d782c118f151c60218bad887e0faa573d47b248a39745738ead028638c4a408bad0c5251c2a40c5110a463a6ca3cc04307d92eb657381431c622eb49228e5d006e51e408792910fc607c457392451cba51ec39582371d692eb61d583ad01ca039c17b8e8e95cf3a4c9228e5d046a51f4a3c947b0ece06b43ba872d15ce2ec494385ff088214e45d383e7175a3a6c1e88ba8a8ff1b5c9914ae79d5a51e40dd877515ce2eb42b3855b174e2ebc21c855695cf51e408e853915ce2edc2db8eb0a8fb06ec0d68146a8f751e41d6817f06a60d047495479a8f2491472e5479a8e63a3ca3bc30306163a4c0a18e30a8eb04741d2547387560eb4a3754718e563ad2a37c6d905f151b61d683af28d7018c10e53e589a24f92a34c39525d9519e399889899cb0e541c38ce4a8cb0e1c09386f905ca0ce418e92ed101a2092a31d3ad24ad51860f181e105654f4e37093d2a7bb00b49a293dca8bf00dc0f5545d814207140ba545b83aa04bc2ff87610aad51663e1810e8aff1a14349419d9126208c2f9819d0afd4c5e2ce87310f0a07249df839f262d515e213930ea8ab058c3a08590a7f71e149fd54538b921e5c9b454518296513e399835ea89b166c22384a32455512e3cb84d9250d51260e684c30be90c7e37c8127063d511e408881ca7d316fc9f454458fce1f62a21c62b07c15106985874ea7d30e3c9f4543f8e664e0aa1ec1370aad50ee2ce85b7161550e609c8558a86f1cc49c141018dea1c6207ec10101fa070aa1ac5b30b6a166c5b5543389ea15425b1c5b30b6a16b45b1543183a617242fe4dd99bb22b642518ac09bb312f42538dd8a85f0eac0ab81c2880b03643558404a85b055c1bd542b8e761cfc31254298d6e036c24d53b3824e4ecaa13c81b104d509604694238d0a09baa10c4a3097a12d454d4a8d86722a32a0fc6d90dd54bc60a685a525e1085e06b8217056d507608b811f0059506e01e80b6a83313d42aa5417811e1802a0ac29506f5504e14e9376a7eb1adc9fa541183720cd2a07c68d04e1503608e8194a8171cc43a55409a7d605caa03c85d1121501617292cca8070b941af540181ee0bda9ffc81925994ff609c8556a7f74c5c2f84cbd8192031c65e53838f0a4e0a9fcd345056d4fde1e683cb0b1d4fd606d82b6a7e71b6437453b38df20c72972c07100ee49b4972802c90b74ecc42d53f18f6221829f7c15d03854fb69c68174a7d71f3c40f53e982961ccc9c7d38f02e94f9e02280b6a6bb16dc9ae53dd84c249fa9edc12f25a54d8e0a6857c9a5f083415982b10ee234ba9a4c20d056e34be0dc83329a5707f43fc4d0989ea4a5a67dc25f1917036c9b14c3d8f7620e25dac65715031e7c419417f95020b7c697817f093e4d241638c3d176a322c69586ad0f321b2c3338d09097233ea9a6c1d326994f5639f826706f54b061d593d4a56b00fc030802c9a674c2c2f84d1b8c821042676c823029a1cc40d285450af930f695a817e966f0104939499390e2223a202c405093505fe0bf8c3d05a62a024c8c08d0c0300f405d447ba75a0f820bfca81039605fc23d899313222cdc9a482df058e2ed46978c8b0d5a34cc68d80b501664f74676838727b634ac0e987990c021b2c2e286910cce4b4494192c0a7bb1ab40ab93bd04be0dec365873b0e7e197431253db82fe34cc3c38d0927b611ec8f3817d052a4f9c397873306f633b268dc17f05be34bc1638c8b1a661e1c3569349176a072c23d899313224f7467683870e6634249f38d2b03a61e6430086cb0b92199c68d8cfb07ce0f448e453e7a7b64e0a9f2c799250d349e0e88190966f09d454081cb02fe2cdc16f82c71a5e322c3568d3327ca02746938d2b0f320a5493f81ab250d349e9df85b71a4d4f960bf8d3308f60e6c68480a11fc94f8e3b59394a7bf04540c84d138296344a9d5c15302aa00b29c9c15b03854e1609785569a270e3c9c247ef90fe2162157c11d028d05fe1578a8102fe074c16f8d2f0f3217fc2e486ee82ff34cc695847b055e1e4c54081cb05a630f416c8bb5058e322c68493db0be62234455899313224f8c05a87ef02fe33b49d581ab27bd05fe1579393150211ec16c8bb505a630f41638c8b1a561e4c0e58d0927b617cc44688ab111620649f187ef016a1ab41d789930e660e1c7988d1301b64a2c93f817f049a07440ca814906c1344e69582af0f262a040e582d3187a0b1c6458d0927b617cc44688ab27c6027444887bd1a26032407147ef8166) (ReplayFast.packedGroup 6 0x80e28885330a720f8c70e8e250da203c423682ed06ae3852100d47d28e6080c2888201007618ac29087f51c0637cc70595010616039c0f987dd0fca1ffc0fe811102de0e1471282ed0a561b4470e47f58fea200c183830b1c7d200e3fa862b0076144459388031c7d2c9e3fa862b00761444a7387e503fa2c9c073810e964f1ed41d583af164d1fd6315803b1c723b6c18894e70fca07f428887f502de3bd4295929f1dd937ee1248146964f5294a7e8e349007039c94794e68feb14440894521a8fa0804315803b040651cca798e031be6039c18592b325260eac0f9827507450806101947d28e6383ca798200840b0eac1d142019dbe1ed4721820501ce0c2c01b8f190a42539c3038609294a3afc13e835728be0bb410088030fea095a290cedf1c86039c18580370a224a3a102c7b504520c2c01b82051e321484a8181ea8a43039c28887dd0fca1ffc0fe82eb02221b440b78f430a563d2a102c0370616039c3da85210fd5080ea3e8b27040608147a34ce9804602ea66fc1f105d630ee3ff87dc8fd730ec3ee81f10c12181417587eb040d30ee3f487ff29e9148612894e2840b383ca398edf1c860c2c1d7820519060944174cebf05461ed2102ce430a423b1c7a54203964e51f4a798df32a0e51cc70182031bfe039c185862b00760efc3da83ab075a0ebc66f8ce919060ba410081f10fba1f9c102420381ce0c2ca8387b507560eb41d78cdf19d2080c6414251852237ea101c2510405093e79383ab075e33a4641824f1875080e315803b077e0764100820329353c9e315803b077e09d47935505853a53ea597c0f1165d3c9e0f982530fb93b1e1d58cda965f1b442784b27a8fa51cc5938f191c1600ec3158edb1c7e0c2ca7387dd077e529475e82530a3a520c79342538f6a07641d583ad075e337c6748c8305d2094a593d47d28e606b40da8ec71c1e380c6f98191007618ac183950103e62c9c3ee42058f6a07641d583af04092c9e0738b272a0a2cbc1c283bf0f6a07641d583af18f6080c3cd807f299d081610282030fb21e6c33a807f04e52cbe59795078a463882a82c3ab186e0e1457d550184ea09f45738dfe9d8f51f4a398ec72a01540e13a827d1bf63afaa80d4731dbe0c1c3da83ab075e5294a7e8ebea9ff0c5c1a454fb8d061a62a73d4e70f693b1e1d58ec729f638e41838ce906ae53faa7dc62b00760eac1888ce907060e140f987e503fa044a763cec71c72148c7784ec7a9f653fc28e94a529063b1aa7fd4a51c6953ee18387b507560ebca7e48bd905a22f2a3ed4731cca37dca7d947d1c5a39b418487b507560ebca528e6129fb0d5ca7e547da8e651f40a18e68a9fb0a8c63d4d198aea3462a7dcdf729e70eaca7954f78f92043a66dc18f07492c9e1d583ad19b60e14593547d9cca51f46fb8e2d29ee0eac1808e6d29f306241d254f78f6a0c5c1d683af18f20b1c53847ad8f5a20e2a3ec10728f953d6103860d05d553ce14e83a2a9e30a346fd54ef8fd20822a76c01b017553ae1f0932b09dd51f619b947ca9d30394998540187560eb4a004253840a094c3ed54e7845207c2a72c015004602e2a71c2a31d7d52961d583af0d0a5292a70c57508a9537e707827f1d7d537635e86549c2b37fca508e14a9b718bc32a54d98d961af40708abea99f0eac1d794d0a96b07c49d683de8f6b1ed4a6794b4a9af1b5c31254d5831602e2a69c08101063afca508f3aa9a30a7c3428272a99f0eb41d7824326295336363866aa5df19f497792f8a99749ec12d54c994820b1c60e54c78c261a62a62c28f15cd530ea6186290c4e39c2a61cf4f0c563a1aa5ad4b50f6953061638b72a97f184c34954bd8dce52ee30d8692a9731aec32a54b78d064b52a5ac767075a1dd41d780632956089430a94b38e5a1ba2a58c693295f186c37454ad8e1a1ba2a55c23f28d952a60c780b8a94f11ec0f8546f87560eb4a378edea94b023413954a3810202aaa50c3ab075e527e347809904e5527633e8452a9371e6c3ee81f0a933298c1648ab4a92f15d45a9483f90d620faa43c629279a2252a10c0e70616521a6bbd42124a235dc2538aa2a92b0eb41d794918c8a01bc112548d8d064b42a3dc43507cd4b7600d80b89d6b020c3f287b9015d3a6e2c092d09d2f01942084e93887e0f9a72ec53524910bfe08186e305fd38c63418692887710eca454dfb87560ebca464ae787560ebc96e47b595ce1ed40178e5d1bf600d40188e9b1c6214ec03d83e89cbb3a4c7518e5c8f6b1ed474b4c89858e322274bce931cba0eac74b8eb185320e8a74bce931cba3a8c6fd8e31075606b40da8e97032205aca4783ab075a0c24a3d4ea38536011a747c38519dd3a2e04080ae8f6b3a4c72e804b24e62b9c14d8dfb0f6a3a8c75885390dde1bb430d86930cca1d9c3ba8d5f86a21cb23dace931cba012c939829b1bf60a3c745808105323a5c3da827515ce1d9c3ba80af02e23ac429c8245048e1cb437747b59d263974025927304ea0eb41d594011d1e1ecc3da927b0f3e524474b828f05363a2c6fd8357260a181c30586751d6a0eac6af839519cd3ad67498e5d009649cc14d8dfb15ce089c7518eb10a721bbc349870d0d7619943298eb4a927023c05c54919d263974a3bc04b1d5b0a649394ea98f6e1f82751c47910a23a6a749d4731d1e51dc7498ae70492))) (q (q (ReplayFast.packedGroup 6 0xcc31485e50bce0a247a18f1b1e623cb47948f230aea549c41887e910762194a1c8b2f0c16183c76e84f109d649840048541062a3c7c9a3945f1d313e4e12292449f1b18ac5934f778bc6179c96c47158e2a22d444d4f678f3a219427784ed0c1a111c1fd4f518bc2178c2e84efb80b618cc1fe4ed58da213ba3d1c86b0f453a2611e94f29cb701949734e2b8a5e14226bec5e50bce54fa55dcabb1daa38ac6be8e5b1ea24a342978f8d1f261504aa04e5b9cb6525c7c94e5b9f2635f42888ed51c56545c7bb8abb0bca178c7448e5b00723d9c1e692e10a563bec7cb80e708da20bc41c87c9021e0c2ca844f678eee1d942f285e71f1a15047b3806525ce103430984370d961a4a744cd7d0a223b5471595171eee2aec0de85e50ee6179c29c85331f2e3a8c7c6846d1d1215d42a0803b1ece0f749a3954ca92f543420c8f669f0b11a42f5847f1b5135f66be85091f1935f6a8b8f77157617842f195131f2e15d47c985130a8237847b385eb0ac23e146be84311b6211b47a84ed5aa2e3ddc2f18ed51f2e11c4a4b8f512a8e14247c685750a3236c2aa3d4971ea200d4a8b8f771daa3e5c238808307862aec2f285e30a22551c7c683cd25c214cc77d8e5b03ba039c0b6810b0f864a443cd883507ba54341fb8f66aa8f3b5428894971ea200d4a8b8f771f2e11c455d81bd0bca1dcc2f385752a8e3e4c2a08f67268e54341ee954d906221945978efb2a97498436c83332a930d3c374554789c214f2a4bcabb0bca179ca4b852f1f1a3e4c2a08f672a7f019421a840ca92f3b54a8b8f771f2e11c404e85e5035e06dc2f183ed10a2005472d81930a1605b4a4b8f8c9dab17842f18ed51ea23cd629a85ca9dab17842f185cb2a8a396c018953f2a2e3ddc55d85110a563e347c980e90a823d9ca8683dd106220e493d87c90216059c0b58f3507520e9413a829306aa4be476a55458bc2178c29c85caaa8711bc1f15541886a3d9aa9fd5171eee11ac2378f851ea254f621e948a8a6314c4a92553b81d2042aa9cc3e3275a2c9aa9bd4f7107154d60a187650ee61cb2a99c5e30bce02643478464aa631b6417e550d8bca179ca8640cb8196033c3cd552f90aa1d1aa96c5e50bc6548aa95c03b28c60f8aa93c47907c5543e36c94b2aa133a8c7444bef8d76136a565c5e50bce5424a878dd509622b3a55dcabb0bce17843db8f8509ae1794565807b05b22fba565c5e515962aec2f385e10f6e3e1426b807b05b22f82565cabb0bce17843db8f8509ae17942f1807b2a2e3ddc22382d918012aee2f385e50bc62abc55d8acb088e545c7bb47b78bc217942f387b7159a2abc2518aba8f6f17942f387b72a2312c425e8da48f6f17842f285e71ba6129c6de47a18f6e1e82a87c5e50bce12bc2638abaaa1317842f285e71ba637ac2598acc9c1b073c3c987310b3a0e549dd94689c0338ac7118e011c1a1c4c0a18e089c1b388c700951f1c1a38aca8886270eca1dcca8788a70f8e0f841ed803b1bf2545c9229509048a389c39695218a721bbaa8fc5110a2a549470f4e0d9c56089c971951e9c0337d47158e230a46549c38680392a22189c1f088330f3e543c41c87e70bca179ca908e0d2a5237e411683111bfa2c9c9a3827504fa384c700862f0d0a194435d8694aa53089c92255279bea00e4a8886271c46148c1f088330f3e549ca87822702fe54a470686e92a3a1b646fc830b1c09549e6fa80392a22189c711852307c220e43e48e230e2638246fa9527021e54a470686e90db238141858df90532546aa94cdf506124fcc70255278bca178c07280e901ce387c70286e30a1d54962f285e32a49142636b8508aa4b03e42855523879a4b82a90c2272a3a547e11b8df8aa3b0a640fb551b848a07daa8cce13268e37f2a8bc5e30bce5456341845caa2717842f185caaa2317942f384150836542c709550f8c4e17942f38e9f1c264d1c6fe86310cae543620a950b80ca1032a84c46d08f2385aa83c7850e9d540e3a0816306f5540614e80bca6f707840ef824a918b01bc9bd45d98bb216bc4629333a6661c62a7ec52f07cd53d63ca872ca9e70d2c1994a8195021952a73c4270c4e08ce38982330cad538e13a8698a9c30d5413854a580b60822a4dc63b1c29517e116820aa873020c23894e0a52b18e42074ef585123bd23e9c7ab0fa54a4e277928f80120ffa7a5c67d010209fc22a88530ff61eec3f3825901560b0c92b4f4789c2165c2c6857508e236c27a1c68505261a62793c6850d2d3bd6188816b252a07ca776c68308c13b6e30982209d8f1a3c2314e3fa796495a71cc5cb0baa38d60ac85949c3b21b43fc4e158646088a701c83f09d937ce19182fa9a3304bc2a94cdf8e1650e261dc06508252c9e01d81f2900709940af83748feb03c418382ed187607ca290c03706ae039c12d87f724f620143ee82ed0c1207ca05fc023017d080e70182030606050c703424f8452495a101c62b00761ed410185331c3a1b4407881431c0e0c5c1158cde8407080c70582531c4a148470a824f0a3e3882290ce250ede06d4222859328fe387428c8d1884a70eac0c683a4840718ac01d950103e61f743f287ff0f8e080c1298e210a2a520c70e4253807618aca8081f30fba1ffc3f287c704060efc129803b0c560f841f18dff1c2a119c70c86850d261b1c71484271c41) (ReplayFast.packedGroup 6 0x214470854d99cae11a4724545f8d961a52140c28102e202baa1cc52b0a114fc6a86841b1c8d003ea8b800ea60b1f9c956c0330c520a1495640a988fe3bea007c00f2a8a02a20cbc19710654a4e6be8e769f2f17842f384da9e9718a492b45cf831a17842f185390b9d3d1e34282709e6b0c5c74e4ec9884e10947be4da38a5a54926bac6310c5e31b672f93471ced30f636c8b30967f11bc21383de966314e437640cf987a0f7a054c00f1c9202a40678e4b08fe392c55d87770eca179ca6c40cfaa26394c0678e45006a2aec313846f08360f7c418879d139617842f285d70bc6179c598870f0e2214ac72785411b760ffc6d28dbd0af215dc02a8059090622740d281cd155d2cc672280351576189c1ef88330f3e272c2f085e717de1942067c0cf087a14a2379c5e10bc63cd2294c5e10bce135a067ce4b08d611fc2f085e50bce36946d48e530a82393c2ad85291b4502a67238b3f001e544c007809d0bc206bc0db85e3015206442e840a99c9211bc01a8abb0c4e14441f188330f3e20e43dd883110761f1c723950d001e31b42f385e5268e38cc0ec80830786272c2f085d70bc635d43eb84530e6a2cc42e886570caa059c3c4869f015212cc419879f10621fa432b86f3113a217c24480cf01a20822598c227045a2cc26bac67d1e8638da636ce470106165c04e8abb0bc206bc0db85e30bce3d440b3819106fe35f47228627006a11bc636851107c636fc6d38dc3106220e441d87bb08aa02a433d84b1039a4e0a636ce4700ca4b9c5b5c6150dd92cfe6be8e449663547471749cb8bca179c318862f1c664d1c72348698bc6179c20f847f1ae9214e2f285e70c6218bc75293471ea9121e9f88486909b183c30592928ff717942f386310c5e3a749a38f388f471fa410543f98786170407887a2873b17942f38eaf268e3d7a0f7c5e50bce18c43178eb3268e3d8a007c00f03de2144426839d07f23d32206c0510bca179c21b840c87f311bc01a8abb0c4e14247c58083078617942f185e7109e36bc6d88da313960f8c27384e9089a20c43cd87db00a20fe43fd484f8a123e2c28a8f90873b21343b6884f10a60e74284851f1f110e76238839c90a714647a3484f88e214243b685e10bc63d142ba8f471b7e16bc6e1484d8a123dac7b98f3d08f214641cec5e10bc636c46d9859d1b7107be284809d035e06dc2f18e571c92064c727857503de2d7c2898e5283df392472b85091c9e15d4238876d1e8e17842f185b11b7d003e04e8abb035e06dc288800f1cae39240c98471010607bc426852f1c8a189c01a9527106220e43dd87e7015e05c4720839d05260a6471b88831c5d213672b809d035e06dc0c984710bc6393c2ba884f109a38bc31488531c8205c45a9485380660a4c7a58e36909f17842f18c6d287631ba426c76d036e178c14c828f1c820dec0b88b3f07022cc20f7c00f1c922aec42988311cae02740d781b703262aec5b5827508e214441d381ef1c9e213471d836304f638da426c57504ea2cbc434884d2872181c4279273005e013ca938e4490a7214c5b5c2871c81214e13a809d035e06dc0c98e49073a395a427c2851c5d17062ba8b2e873b219441d84710a220e9c0f78e4f0aea50e4597867d1c760d8c71b41ef8a221db42f281b70bc60f34970852f0dae0df47228e530dd2078c3428627006a0f8c213870d0c4a1a54419862d0d76065e3cf8650801f2aec288853b0a66065c1ce808103b607bc7c88f8b1ee63d341e2867d0c4e00d423783e3106220e493d88650b82221c77b80f10da213bc00787db0a8201443fdc62d25ce3d8a2e0c76d036e0d541bd930528ee09fc74241ef9576144429d8533032e0e7404081db013a06dc0e0809b0eda1d943b985c11ed63dbc79e8627006a11e41f18831107221943f387fb0c1e213c77386d9110e0deca3b86e91cf21cb40f78337045a5422427c5331ed60f147b7851101e213bc007854100a23d5497383c90c3250723fdc86524f60f1404081db0ff6221c77380f10da213bc00787db0a82014431692e71ea91fee3b681b706aa0dec982947704fe39e22e0c76d036e19f42e08f450aea50e4429884f0ff621ac5978ee1110e0d541bd930528ee09fc73945c18cfa11c4313803507c620c441c927b10761f9ca1c85c1110e3bbc5b588831cf92dae9e7947704ea3ca41ab92f8910f1b64404c0f705f917063b681b706aa0dec982947704fe39f21cec76d0bca06dc2f38ec11d8a3b247668ed10c4e00d42ba84272a8620c4419883b10ca1e7ca1c8b2f0c16183c75c84eb0db203dc17e854106f63b0ca3b86e9268e398c3868e8d045a4c3a0cbc5330a76144404e8abb035e06dc2f1880916d639cc7428e7d1cf2189c01a84792a4e15d40418831107220d443287bb110e2cbc73386d901ee0bf41b181971cde05c405785c1073a2cc25b5c28f279d202655d8f430a2214ec2998f97013a06bc0db85e3032e20247a28f3d1e9a3c6c2ba817116620e545b54809806618a440483e12a4e2c9e2138f90901300cc3148831107220ec43287bb0fce2c9c92b8239045a54fc2378083015e517c7988f290aea2022a9fcf23060e5422404cb2f101254267528f0b1dce525e191926090132cbc237808308a202bc22a80ab0c1e071406484f101d603bc404945f82e2050c78a48098bae0c4c40487d49f2f)) (q (ReplayFast.packedGroup 6 0x113427394449a1f0c1c1869519292e3a52606c7d30d7a1d9424f86490eee1b2c75080c50c26178caa98e77046e343c0078e3729b252e42e7954d2a1e3d8c7aa8575181a349410a823f24c23a5418195189a1f1f4c75095531cee1d9424f86490eee1b2c03180c50c2a1dec0e0803713960c2c18795191d2a0c8c11f82f906c60ad24e5c6bd03de17842f38d111a5212a49f84869818a18543248629001e21a401b8ef50a221424a878517073921a62f285e301ca03a4287950e8fa717942f393472a9610dc75386bd0bce17949a388691cbe35f474e839d0c921f4c71b85232a961054313803907c220cc3cf81ef2a521952434c5e70bca4d1c6be8e9d073a19243e98e370a46552c20a862700720f84419879f086e3a9c0f7954e8fa7552c20a8649020e170218cd5531d410316062951913961924434429181d2145c08741698a3a550a062ce5b1d42018c0f78777038206f42eb877303ba0b8c6b48e950662088c1128227047a39dc93f8629060654cc7aa83c32a4a039c01b81f10fba1f943ff81fd0f724acca8786d10fb60bac17682910632536414280830f36343c05780ab029605a406287d2852354cc7aa83c305c6077404694e905221ffc0ee87db05da19d4a7055259d4208f473b8629044e0b8c0ee81ef0c92003c71b94d929720234a8786d129d20624148941aa9d30234a998f5507861db40db8f1f06f20a0c0f687dd0fb619d4a0ac29504e135a672d8ea128be35a4aa98e769ad335a40738ea10c520c2c01b823703e21f743f287ff03fa5494368950f25674acc28453f18c5208dcaa793cb03e135a6324941483df192431686310c5e396c0f78e371ad25464a7481431d2935a6324862d0c6218bc43489cb9cb64fc20f7c6310c5e07bc3168ea11396554c6b449cb86160c3ca8c89cb1d29554e11e9244aa7f0df41d154e983de1924181830529d154662f285e72a3107be317863103de0e72a92c31506463b8c07382eaa9d354246b453f19d42272e11f87fb80c638520f7c1ef0c5e18c430285e50bc64fc4a8794b90a1214bc36b89cb0ff6143c21394e8a7e354fc0f795250c5e18c4306862d0c9235f4750945f047e018c70a831503f63b8c6b480f105d6201c0fe93f12aa300dc087553f8ff6109c0f795250c92505430280e92661144e0c585cc83df18bc31885110a1207bca8785150ff507be288862f0c621924284950f0a2e144c00781ef1cba5362a92c62f0c6219241ce951d001e5364a92950f2a7e144c28a81ef1cba1feaa9fc6310c5e3a54324951d2a1235a411c8e37001e5364022839d0e261dcc3b2872d0c0a529c3fd853b07d201ec5fe54a78076109ca5355258c925474a5c8e36aa3b06f40d78107028d546677193471d21543e2f285e71d564d1c7ad4e958bca179c78393471d2953662f285e72a3152ce14a82b72849517e11f931ca82b050c71b4d958c361a626bac03b294d35a62f285e71ae9214e0ed8279054622c22e0ce372a12003c55d876d036e178ca5c88531cfa37e4a4688512a8a39e47398e850c4e11b428c83db106221942e08e67110e21a46b48d95053a50526cac76d036e5094a8e837a9ad34984191877703820ada434c6d90eca1dcca5948539c6e2aec3b2877329b2214c026954510d23c54181950f1ded21a642895451e9a00eca5c8f8b0c523e4428a83e1106220e43f487e710d2220c7a18ed090d355140f7876d036e3cc41838ef7110e49841bd831506461a1414a808d04de3654759404d9c6e003c0268e2690a7536455d86291c6e003c2f193f11c025234a2f886910a63cf401d851907c220c441c88330fd21f9c3cf95252aa254fc791822d060e495c773827504fa498476283150d0a02346b4826eaaa3178ca4688831e863b12a92c8530c5208e418186571dce1c349f9545fa9721d943b981430e5a3c4418193f31ddd36561168d698542081a434d3f110d215d455d86290bc2179c6b4843709b61aec11b95250aea2aec6ca846d0ff63d2479c86550a8222847b3cf67251f1e749474d958bc601ec5f14d698bc2178c6c88d690b663652434c575001e4fc470094d9157638dc2f085e50bc6517c6c88d872a9615d443485410bd63d62434cf7d10d23d7aaa5c5e50bce542aa2fc5e50bce110c9a38c3b2a8e517c0a19534a8bf184c3bb8765053a517aaa3c1bd0ee6552aa92c5192a4954d6a9a8303061a3b72a9aceff060e3b62a92c5131e915366a6c95351c6d53667258abb0c5238dca5c800f0bc605fc9f88e01291a53641df803b03e21f743f287c707be0f8428895450dd61b34a92846d0a323daaa92c62903ae07bc7b98d0f0fb553662f1948d297217842f28f3d1e8a55147a685751a4634742b18f48a97314cca924e019c0238429f8c8511c6d392e11b8aba9c6f54240078abb1bea38bc31493f11c96391401d94d910661e7c41c87e72972220c71b54d98bc6523472483df07c211b428895131cad392e2f1948d1c92012472e8e572a8e5364a9e8e4aa7e310549f8928d1c89343e2f185e708961124687554f8c5208dca6e54b98c52272c3428295046e52e434b554787da14bcaa38e4eaa9b178c2f3808f08c9551e2ba85e10bca178c1f58dbb1b7e394c2f585411c9610c472355418842106c7a4404d9c020134708551d83120ea2a86c2fb06f9542600795091d4637d2a84cea31c02) (q (ReplayFast.packedGroup 6 0x8e43e980c52a82189c01c83e1106a21ec41c87c9106221943ce800b03de175c0658597287212041ff85710ade002402c80550e22042c0e495530be6222c387883d09da05343d7470f84721f4c06295410c4e00e41f0883510f615bc41c87c903de20c43ce83ff0012042c9988107001606f40d781470bca178c11f8c01262e3022240c0cb287208e43e980c52a82189c01c83e110661e7c00581ef0bc2179c2a089cb17de1952065c2390fa60314aa0862700720f8441c87c9020e002c0de81af028e01ecaa989bb01961b5c63680e50216120411b94e51099120606287d30472189caa0803907c220cc3cf81ef295a515a065c00b0fa608e401c80c52a82189c1f088390f9226ecaa988330f3e20d443d883110ca1e7408383c103de17942eb853d1a5220f42a080e9260e0fec1ff856f09da13bc5ae89e501961c3c02c87350b3e1202694c1ef0bc21794a2b8d0f97ea158c5fc49bb82ce042c07280e901ce31b44dd8eee98db17942f18aaf8dae143a4e5d553107926ee36c8df2847308e400585e50bc62abc7a286d70a1e26ecaa98e72937703943e98629006e272c4dd4aaf84721f4c00595531ce6272c31480e9006e26ee11b948084733d2406286492a1238dc73994b91e8a150406295411e921d942f287730c92050c3968f030e2608e4603807b1b19219e97a8110909b37e40b68e84907b08dc73e46cf8d9e399c1888edc8d9f0c2c1848e6e8af308f403e400b80163aba241c4691b4d002e06286490842002c2418e9d1a1e17942f185e7001e38dc6fe85311eee3aac75285411ae6361c2238d668907031421081ef0c92189c24185792a1238dc72f81d70d9e52e475546cf8782150428a83e110621e74432884d0fb61b44aa38e908af3192424186270016031421083c103de17842f285d70bce1f4c1f08831107220d43ce88650f9221ec2bc8eb3107a50e4755854109de13b44dd8d731b120ffc367873501960164240c42102164c1c388814d039206943d7889d111612042f9483d8bca178c07480e71d56548c7484579818a108400585e10bca178c2bc8d871b12166c6b345798c92120c06284210c4e1f4c1f088390f9217942f185411d560f349708e9101ce15e441e816f1d324cc418592f71cbd20f6073810a8017031421085e50bc619246368e9d0c4e34a4288800b079a4b84748848307c220e43e485331c6e50e475980e7107a15e62bc8dfc907b178c00585e5079a4b847488d290a2203142108c6d1d3a189c324848307c214cc71b86d70a1e039ca1c8023002a3acc41c87c902164cc40b3816f061602dc74c82971cbd15e60b6810a890700e401d95091cbd002e694851118da3a7431380c5084207bc75585410016219c435883d106a0ffc00083e080173aac06285411a5214446368e9d0c4e1924a8b8ea5084207bc0058f6710620f8401c85c0801703141f7864918da110c2a08d290a223a7431395171d4a10841e081ef0bc217942eb85e707b620c4419879d10761e7c1ff83fb109a002c003805900aa120c3ed84550d9e1cd42bc84db155e36f435d81cd0ca20694388889c9a5331b474e95171d4a03142f285e31ad237f46948eb30a3e142475585410aea376a6b4cc6d1d3a031432495171d4a1794007846f0fa635a42848eaa9ad315046d74d2998da3a7431380c50c9210842f085e30b9a059c0c58e370fa600e41f088390f9250e408580e91d5531b6a8b8ea5018a1bcc6368eb29a4b17ac23b8b549a1f010c687853507d1343e0628421020e17940d781b71d66343ca7e8dfd03263aac0b68541168d343e7bb8ea50bca178c72e8eb318da53f475585410aea361a636c5e10bce10f47c28ea6981b08fc191835293970c2c1878311181a31b474e8f1b1e063b8411f86d9139531b608381bd035e051c02183ed018a108418583110bca178c2f3852f0a6a343c36c8c6d1d323cc47948063047e0c8c70a854105f6184c01184651e4608dc2ba8c0093971ddc0e08063139531b636c8c6d1a230d443744d0f820e17842f281af036e3bdc77785411a1e3b9c7bb81931c0a05b45a38b67087a17ac7754d0f8bca178c2f385751ba2361c23f843d1dd531b636c95490db2178c2f382fb0046117c29a852f018a10842f285e30bce31b47558eb31d4a15042ba8dd11b0e11fc21e8ea698db1b6417c836305f600743bd81c105693036185830f06221ddc0e08f131d5e3cb4779823f00c61b644e5c323043a0be41b1927e90d312945f847d390d21f4c28885091e8a148c7c448698fa6147428b8f488fa71444a3c439d8bca179c6364319a5d24be2062cc0d082a19242e087d3063239dc11b89cb1eb2303421e8f3900760e7420a88691e3e18a475080c50c2a148c1f094a710720c3c18587e71d2a5464441832305f20d8c7614c0d8fa6272c2948f5890d31f4c4e58f590bc2179c26b87d3063239dc3148283046e3a84434823f1d2a0c340f687df0f3e07bc20a86570e260e72434c7d3063239dc141823713963d6443494d9007a18a4750806303de17842f2807d082a10f479c839d0076495c3f287df0f8e1e7c1f0933b261d0c663e9831893971f4c6068f1f0d7a1d9424f86490eee1b2c75080c50c2607bcaa98e770c5221a411b828329b255347aa8d0f1c6e00dc18889ca9a1f0f0c0eb85e50bc6179ca5c950f1a1e34446908d2503da) (ReplayFast.packedGroup 6 0x1d8ca73485b90b61222ac3c283050e3ed2ac2c5b707364b3aac1d54328a15606099850caafb16d4abe557f8f2655f69b99242aaf70e4ca795579aa8651449f8d3f114a955de01d83e2aaeb16e43a7557381fe070a46cc8d9104d55c61c992ceaadf04e419941f1807607c2a77d4ef0fb9559601d9564aadb07342b685f524e349c407154a58c665292aa4c0ff2a9155ae0e3956987364bb2ab3c87f104d5596a318f1ea7db05349f6940aaac70234a0d54ff81422dea93ac8c30e8d2e1e15c9275170e29541618c2ea84354e4a1094fea6bb1e149ae5561aab201bc35b8d24aabf08ec1179098aa870b54aa1555b97e6556c608554780d6088a766c13d03850b5e8768ecd21f10afe16a954685730ae416b82bf05a2288aa9cc2d52a7155760b1837caab7128c5f3555980de0882a53c0bb01a6529aaabcabf15ae128c55a555589422ad238ec3bb117a1c72aa7d3330be9553637b85d88573553451c82b914d5553615e82cf173955261b282fcaa8f0b4c552554385a60aec535553985a60b3451c55278ec61dc439655258f021c62a8cc0e11f69543e87c8231212953fe5c382d914a953f642f88baa4eb53f416282dd147d082693a8208a9fb28841658b72a1bb106486e54f3839e51fa0bdc08b02f553a64148811063d539e26c94e183aa4a1a9dcd3b90be94ff63c493fca9b320b41dd54b981f6070aa53c08d0561525e1f88548a903073c2b6947ea59f4cfc9679242a8ff1e4c9e39242a8a30b2416f8a3ea88b063c05e5437841a4b82058c2df149102b637b871c800702c400180aca84b10e40329294a8430b7c16d8a20a7fb1bdc35f871d115b22d445653f1858e30ba622c395070231129f7c08d01754f9e032840e89332a041ef43f9a5be12620eec1dd07f11fd636887f48a430c2429052ef87864bba9eed46127b9235e31088d688131c0c2044203a8e6080a140c081050105a601c8168967f00d459f4ef580663bd22ecc7810bb14f5e2ce9436a77f00dca10535d871a4d72463d46d118d4ea631a8d2896a303fc5a8483d8c5620f29aac0352a8512063138480a62f18c4a73530f806a549a97ac0d127ad4ba60a893a89e3f18ac78f4bef8a56520a09ac13517dd1cd62888734a5c304b4a794bad80922eb2959c38f28a149460e493be9163076c45852438f26490a6d3c0411b4d3e1614a94249ecf041ca844eb78a6651fa202c4cf0809002e0058eb69e3f00ec1ef4f13850609dc8a04eeb850609dc89d4ed5894e03240e592ed0f7e038a766c429083e437a761c3a30752055c1be4eaf8c56149441e4ea797ba12c45f24e9f8b02118a74cc18d024510263118621026e00b420485569d2b03cc0914e91807e14ec21a83e89bfb1c2c9fe4ddb8c6a18dc3be422b84560c0ca7f45d98ad217626d7c5c71b5d375637b831c9ba70e8412f95029ba30234044927e9b7717cca0384889b5f13d46d24da7848e03026d2c1590b21361e0d881a9032535a634384649a5319fc3124d258c7a103a636c069038530369288c0d156612b46d44c0d898612a45554c019802130c26084b5156930066008ad7096e2aca600c4c5097237125f7c21306652d9e06484b10909122e06886a509152d965b29043060e40aa5b2c311061242c25aec2472489080e1018e0e96a306dc0da89e5a7a60bf24e5c381070a2cca4ddc2e5062521363578624907b00eca9c4271811a09c23e9c0d327cd1ede2f193ee8e6b145c29185091e891c460e48172890707240ba448188364d5202ac1af036e178c32480551c5612042418e231f12003c08386f303263e440b6870f2a2e3dba387c57508e22d4a241c0551c56120c38786f31f151c3e24180c500aa1504379953d0f6e3e02241c0c5090201542f085e5035e06dc2f185970906150442881930e1e1c446de85a91bcd1c462f285e30b6a167c6dd470f8bc217942f18b5116ca166c5b344838b2e120402a8e2b035e06dc3248e1f001e041c0c9816d0bc254f46928f788903015471580c50bc2179c3248f771cba1204241870f1ed654f47c28f788e1f38ac72e84831eee17842f285e30a8254f43878f690aea379c6dd85b31bd11c3e3bb87650bc217942f385eb1b7a374c25286cb1bd5120e7bb8f8b1ee61504a9e87770eca17842f285e71f0211fc6e98da509761b2c6ea448180aa031472e8f911c563e247bb8f6f0aea12042f185e708fe120a2b8c29501751206a9e8f7c80ab0314324954100aa170211cd2d91edd07a62a0947480ab08e40629541001607a402a95532a5a1f4c313803907c220cc3cf883510f6041c00580c50ae206f40d7870e80ab03140f4805504721f4caa0862700720f84419879f00161c4499887352aa6120239ac1ef0616553c775471181ca31b40654481818a0fbc32481e900aa110c005806304721f4caa0862700720f8441888651cce039c182848083d31f4c11c8627018a550400581e91de6039c998830b2aa63a020f4c00b00c608e43e980c52a82189c01c83e110661e7c418927b0bc6179ca9686d92aa63e2474080e903ae4cc418783111e263cb411f8c0d06463854386821d05f60be43098e9f0542008c1b1846503d23b344588f6e80ab0154294470f8e1a30340a345719d3e4c1c41e4481890239ac636823f002a01f2240c30b1cfa150476a40cb81d2039c777405981ce0c2c9984055893e))))) (q (q (q (ReplayFast.packedGroup 6 0x32a2667c2c7199d57f6afe8ad70ada2a92afed5f30ada492e1648a6099ab57f492582c719a957f69258adcabf729fcaf38a1aabe70b2453455e58ee2235c19895f3266d329e65382c715454b7600892dc99530b1c65444a1894257944db84b51391536e20d94daabf3468c8e0841b233555ce20d9048a30b1de43bb80fb2ae5420684090fb061646123c8c79107754ee6198823f066910b69dc842cabef00ec01b90668f131e341dd44098ee2543c2aa93370a0a102235fc64d0f121afaafacfe923c211bc8e655f380560bf2a1ec63d082535866b08594a2ab1b6417d4b3596de2cd238ec78d0e3935862c984fd0ba934c68aa82a322492cd659a839b1a6133ae0378d2491af04d446b4b45aa1e50f25a0c38107260e545a249cb939635845a0839f19d557aeaf595e9abd257cc2b189bcabd757ac50355f38ada57a2af8c3451a7d57be3c687911b3957b62b68563194557ae4fc8561138957a64fa85651381579625484a3136912864e989df09422702af1c5bf0b5636fa5b7cb6f0592577e1c9839516492dbe1c9839516dd33163bc876b0eee1d8c66255cd8d0e1182ae3c91307262602470c1cf11c1067eae3819eab971de43bb959f811602240e1419f833e28faa83d507145e128c51655558022004c06e54d9946e12a4517406980d2103a55fc2e52765216e6098561180d0b5604a81c2833f01ecacf88bb05aa0b4c56e87712a8650dc54586b7057e1bdc1a0878d157e1a7453f95cb07222b3c2b2955510b657340cf94d910ed572e3b893852b6318f49f34cc5a636089265fccc5298232faacfc6a70d31560e17e8334a99314f436b86e8a80f13fc0824eeb9dd6431413c90a2a7e322ac3ea5269a4d214da6afc2bb05a629b227dc5c709f522ee45d95e32bca19946af52b19876110a619c771026a4a9c09c8d2512b21562614c5b31b75238625483f1280e17d231ac6350cdd22eeae395c31176560cae3876311c2075496493f10c065304ae08c291866577c2b28781256257a40e3839b0682572c41492eca563571c47081d511761d8c2ff8a3f025a0d2c615c539028d238645d95e32bca4ac4a6086ab2b8e1dc461695c1299223846155407a80e4e9a615d5c7185630a2a64c4c32b61530635486ab0ee21c7c097950f0aae4cdc00f840ea56301ecaf24c2baba257a2614ca4f058e30aa068c0d10952216a45dd5c72b8653040ea95c72bc6180c45d8c290ad65702613d59f149122eeae394c103aa578c30195c10d56532461392b1068a22ea958d5c72bc61aacaf294c103aa180cae08c2725621dc4a0f939aa5630cdc1a588ba984f075430186a90d564ac245dc78d2bd21bdc38c88bb10ea57ac61382c72b9a30aaaf5ca4b2b9a293aaf3c1c707260eeaaf1d5832b8e4fc2a60d5c72b86571caf194c10ad230b2a60d5c7185a571ca6483452bca1a5caf381cf0f161aacae395e90dee1c6445d8893298217d2af4cc1f058e290aaf3c6970ee22386096834b06621b6447055e5ab8e28faaf1d5c71851319e2d78c66aae30d14ab855e1854630924a4c6150c361ae2470c6a90d4e571c4708949058e251aaefd5d71421252635486a72b8e238499b82c7129130a661482c7149930ce6198a58abbb06a42aa55db86fe50b2aecd58514b1575e1638af889ef13dc2aa538d8b7a4e32197c1e103ca0cbaa04d2b3071e052ca0455d58c6a19aa34bc67f0d2d574e0fc8172ab071aecae39582909b1acc42655d1839e1e4c1a095cf8ac617d4ae5888e89f713ec6d255cd824e525aae5c8b5020155ee19c957aab93543c31255c78d5a1ac434b550f879a0f242a8495983ca0f34371862492af255c4ac8624a5631dc4ada51278ee204bc36b855498e70d145ba4c6ba5624702634cc6918e615846354c698ada159463448e3aa1e08dc11491268ea7158c2fa888f102222d418f823101591c7e27b92fc8e371c7c3a9871a91c3238c4708624ab8b075430155c394ae0b1c61855c198460b1c5234c2d985a294aadfc35129e956f63619286a6e7073c3c985b326e656ee1a194688bdb1e142f64d5f8ec61dc46af55b981ba070aa60c5e9298156de2d9839526e64bb2abec1cf072655f238bc8c9119622d442f87190e2e10849d345ed8b6617b2adac12f27ce155aad9c5ad0b622c0aad8ca4b0952291aacdc75726215306a60959a8907120c2f755818aae56042a855af812209ba90ed23b240a106c90e485b824e216aad6c731029a4e363a4938d02e5477622391dcab5722ac42c55a984ee43b2ad3c73306b9563645a88ab2b19216e1f886f910b50c76408831c98cf0e549674c499892569c63384a118bd569e25a95a6ab4746dc8d0841b232d31266288c490946311a88fd5a3223d569e2548c58ab4b193c217511fa1e208a488f55a3846e08c484855758f0255d2ad0c2bb14d1567e1638c24984f0b1c6134c33858e30ca616c2c7185956766ec8ab6ab37292c52484a314a5566693885f2ab2f1e2c2fa54c1896212f462c4a3fa982565c16682c1147d565ea608a210576288aa60c2d905a65302acac1390669541e2f484bd1d4d34ce6999506ab271e2cac8c5b724a20e7ca2048ad898215b4456558f8b6a2ad299ed33d0be51f36106824a89071f34241558d8e8e1d5c38c558b9156541a9fec27b1f5522b632693fc8d7f1afc456871e8be31e142d785f0ab13) (ReplayFast.packedGroup 6 0x19c06c92e112920bea668ca1314352a2e0e68a8a999715a42d793fa997f17149b44b358f0e0e1c97493790a6d2c765338dad02fd2a2e05085b526d92366163895c917b16fc46c471b917a1c6a080c3f10aca2a2c0804ae1917a5492560c0a1094e3f92546cac115c1206e172889f10364aca545d4fd274d29ce02d820a943b0b1c66946bfa4d2344a0a9ca1d151502b60cf87770ee22a3435f86ab14e602d405981d1015a0d2c096937b026a0374a1795e4815b02b453981d1033e02cc35f8a8d0d860a6c9a68ceb197902b653981d1033e02cc05a86bf0d5602b45468b1d11f22cd414d8cbd198e054c9d84a7394e632463b88c8786964fcc9cd4b35825a0d2cae5959c94e72a340cf829b14e632f247cc8f9058e25c258ec8fb058e25ca56cc2c7190d29e61638c9094cf32fc56c497989a617ea4b5c7790eee572cadc46bf815a1d8c35f849f29c22b5a45ac4a71bad22ce3c081cb068a51a445e81008d7f1afc3b180ad15ae4b2437746bf815a2b5c0ea86bf191233543bc82df00ee02e404580892b96228c0968acf143a0cf4459856500f632a2459ccd5015a2b5c46b8b350dde01ec3c081d50ec61dc42ff92870b2e170c26c848f270a2b3c08088b311564c4439882c719951afe66a80ad15ae1afc03d876303aa4a1c3b88ccf09b2159453346bfa98233543c68a6f0d7e286c59a8ab50b7e0d14afd8829104e22d4455959b2a491afe66a94c10d3a58041a286be91af0b1c66b48918cfe1a4a056c0ad0d5625e43c58a8d013a067c46b81cd195e29e458e80b50166074414d896b00f61ef466888910be925ae9bd8cbd2b3a038c06480c712d52c7605688d712f2461405686ab11ae32bc0e689790f1602742fa8891112e1ef441680e30d5603240638b1d19020d14af34caf897a12c41638cae94f3235c0568979033e29e48c2c07b19a133ae0be8cc694f307343c585f5112e20b4539833714f1331e35587790eee01c409e95b894f307343b5947f2c0a29e2660c5b316352c56663871f19812a5e0e682c728fe577c58a9585191929ce01e8145027a29ca53cc1cd058e51fc53c94690702327253ccc7b070e3232539d5cb0171235e05686ab0bd2553c056897927122a5c05686ab151a067c53980b501660a6c0e8937b0eee1dc465e8071025a4e6c46b80dd230a50bc17e4a73833e0a6c54685e912f202b454b86ab049632f403d8ceb09821a741a28dfd14f129b60e793c7039e51fc5368a83070e29ca54bc0ad0d5617a454b954f80f657b254bc0ad12f22a5c9c4c56d0ac601ec35586a90ee256d454f4a97815a2a3454b4409825e102254bc6ab0d5201ec19b85e909ae4a3454b93e724392a5e53a8a97155113060e784c0952f073c1ca947e94db51fca348381152d130650f947e815b25e43c58a8d013a067c3bc877711ce02b49bd84c114da02d405981d124da32d403d8071195200b4ab68153271129b62608cb5098225e464483450982553c53681cd12f21e2c2fa88910f7a322444b882d013a038c06395e71641553e2f4960294db01ec26085e912f232a43268a8d09be48ea260ca8d015a4dec473819f098202d405981d124da01c49db8146898317a4b0184c112f20d14a6044c192f229b42608a1b2ae25302260c4c12c0129b60e789790f1617d444b882d2bf6073c4bc878b0bea225c4168a6d298102b64bc85e9066e0d2c0568a1d2c061bdc0e6878b196a553aac7c2c72af62c82056c0ad0bd23004b005571ab1e55c2056c5e9033e02b4b0194c1066e1dac0e7947f2b6e58161bf8295285902b64bc85e9015a580e03d95fc815b073c1a58a8b066e1e2c2fa8897015a20b4afd40ad911e22d4056864d2c0301ec66755d585be0b1ca3f8381193556dea3f838114be2a5265ec24b00c63312649c8ab0e89287616f8c9292f32a340cf8cd50d521aac4bc8a1d016a02cc0e88cbd26f6567414d8ad0ab3b1dc409a939b01ba46140164cbd866e3354355817f013a36b40e68cbd19b22b0459187850b6656626d6c5e915c22adcace81cf0f2656da568c24b00e2089250eccd50d560274568817f0d5617a450e8ae10f265674ac84ad1839a32f466c8ad115821e142db959892f325e44814cd9897a12c46d64cb78f2655f2591c2c7196d2b461638b2295830b1c66c4a8d80f62a32536d5e714270b2450948e1954e29b45608ad915a21e4c4704a7982fe29f453a8a5b14f229ec3c588e0a4e30b1c1a2834118f117be93885ee992b0b1c19c8c94951b1b04aea4a71951a0d141a08a70951b2a340bf55ed9aee303454c471d87361bdc1a0871c951757b45454dbb8f0a36ea50fca1f072a0e6c50a4a1f943e0e4c5414979858e25e2affc019004e02e2af9c2c712c9324e1638c92abdb0b2452e54c1a982296a644c2df191153061648a7e996b12f42638adf858e32d2537ca6f05922b7a266c4cd29c132a616f8ca894cf123c9c28a66a4970e6c38e4ccfa4962a92567ccc314cf2b3c5334ad7999e2b5a661c2c71985333e16f8cce99870b7c6614ad7abe62b5a567c2c9159d334616385690ada57b4a608ca095932b24551856b0aca2b1656294c115992b262b1856d0ad22a7ca608a9c920357f44808cbf15920b1c6554cbf858e3342564c5670ac20b1c65f49018ee22a9c4808ad91206158499b856715a21c7c56455fd99aa57f416f8ccf0ada)) (q (ReplayFast.packedGroup 6 0x331c37f95dca7774eec1dd53a58d06118a39ec16327491ce639c873d0c494dbe14e936eaadb025c23146378c6e1c0c31255618d061892aadc49300d14dbe022936ea647062ca49452d8a5a4c8a995d32b07c1524e01e9492aab3023c016554f90ca21e2aa6c089011e212aa92c24900f903e607c802ca9fb1e642fd54c18dfe4bf29b7c18926dd52d614d8da6a93b1b4417554978a3220f2127c62b049d522602792729327264c2a454878f2e4c9aa3fc1cf2afd15e602080630af1519eaf68d771ad612c46b25449875a1c043be54458d221892a13c6ad19853b1e04c8ec6a78f01bc9e3540f83aa17f29f5c6590c4933a600a8ce8a7b73fd4800841b20391c3e0b6870ea78f191420753b18e0e155a9d3c3cd09f24d129c4c36b281d4de63098670a6db052c68993eb28b94d3606b8222a66703d49348460a6231b7c36d877c8ab31c0c3be86df0ab14b8614e9444a4e33bb407a926981a649fa919c6ad2443374430051f58c76088a8f1c6d50da61df28e7c72b0ddd0d76a13835ca3531bf437d8624a30b0834697828f049544261a788d0a037198ca7a500786a2092a754c701286d378626886ab0f321b2a6ebc49f0d95375621b935e9b5b064c04e8200973b1bfc2ab45078a0e1652164c2c9173a0b1c51c4d8d8c821df26c4c24503f535260e985e103264a6c3b385fe999f33946a44ca99952333a644cc8929810b2616f82c9144535fe3cb85fe82ab046c08a83af268a070c0aa93b69ac75184016934500c60ada6b0ca3b05be305a00fc229046a442200bc017003e01f2557caaf0a7935667548e8a9a930e046ac42bf857e291c16f8c529a7f34fc61c839518ad34fe1c8839919f934a637a8565292d1efe0e580e30f7e0eea676c61500d133ae0f28129025a33aa61bcc37070e30fa66cc68b08b9334e096833480ab015455d4cd183aa331e3cb928699871994660c7950d9532f6315851d01d25222089c063087e0436021807c800b044c002810c99772f041c28ae885570aac5b848e1ab4623848ce8417234d2cfe3138b3e89ef1c0c27b44fb8e7213ea38fc7030e3d32d6385956e99331914aac4b1d8bb633b2243c5df090d157e64c855f1b32156c6c64ad995b20cfc1a38d4892032c741a38cb48c7f18fcab0485b90b6240265ac33f1a7d123e2478d248c6b1b0431a4cafa422406c23792328abf32642b4855e993335fc6c185631af53256575838517853246343845c990f2f5c5ea84bb1799321664291f508424822642c42708324882640d1ef084a473263cc419084e108c9104c33a02648a4237920496e3018c53c4b4388da401a591c5a90b6a378258fc62b007652d2564cfb108ce3eba434d55b159212ec4344b1d97b20d045dc4b1597120d045bb4ad997d20d045dd4ac997ca12bc5ee4ac5810e527254bd3ad1f1911ee7c6862b007611ea546c0e90a3a4cc253cc63f044129b61169486817f005405f4a67979e128c5ea455f8abe362250ecaf1070a2f1a480cbd917aa158c5e9485b90b615942b68c0291fb167c6d848e1ab46109420f91928a1703f428548bd8c565592456c8ad08e611a48e348ada3c6119c8e7482184be055c1d0837a8e8f49444108d128e2f50642e8469d82ba3582132c265070e0e6c5a1426596e20e146b14101858e31f2056c0ad03aa1d8cade8890815b324408080ad033e1c5c93887470f1a29e437b8ad9143a1aac34e82c7039651a465d8cb3104a177c2609467163e099464c4747915a1aac65781cd0f160b1c45e856311c2099447e839528d220ac4138893115617cc3a385b30e66325a47ec97b162923863c595df248620ac44985f311c2564c66048e1964a55f465c48bd858e1aac65794f3152e0e541c08265193922b6163895b18f2320238bc0ad02021aac533817f16462a3466c81cd0b661e142f98897105a3254a34410180f60402260c395117a579a080c771190e22b40cf80ad0d5657b434e8a7109821e3456d8abd14d229f45518ab315120e5437b81010e2e55d456244c195921aacaf6878b098229b4132c1d10d821dac1d08157285a0a3c1328cc7197922b605686ab0d5219fc34e8b1d12020cdc5388c3311c11ae623791a8815b02b43b892e1042a0d2c197939b11ce1b6469440ad815a2b5c66a867f0ee2054c4568c89196a23f435c833d039a575247ecad7196a054c66a8c89067a0734afe95d48d73158c6688cc30c7a4f6c35c48ad815a5304538807b15ae57f46678c01039e56da056c8e70cfe1dc4056834b25c24e6c178832f042a1892056ccd515ae239c33f80ad033e054c47e8c8919a6321435c863d196a01ec19e877119a21a7465488ad2b1d33462b193851985321656b815319aa23f4644833d039a1dc46688cb5190a36b2669c76b19a60e840f1942c9b5b4f6c6614cd182a6335447e8ad719120cf437b878b2bfa32a4999944891fb054c538807b29822b5c4738cd5015a067c34e95fd199e22b447e8cd319a23004abd4c8d96462ada641c71f2b912c563b88c9d12fa0e0499b94f30ad22c5263cd271058e07343b888d918f2323499b954d0e3e320a640c6ab190132163c595ce99030b1c6428c8118f212c4ae84ceb85f618849364cd7836206e404d926c834337540d0835e99a71dac3bb877103a2055c1d0942d03220de4132811b022a4edc9368cd3285d235e16f88d699a7) (q (ReplayFast.packedGroup 6 0x39c61d594f89caf53c41004e4b87560e92721c6150ce1389e17291569c1f01548f14d738bca4f626a4c53507d9323e23783dc98631464315930e81f300fc07c4c2f8046006c17e82f724f2185494b8411082610dc9414a8b89764f5a16ac4bd151506861c681a084d709ac04882d4983f1c043964c1d81e252725d6cbad2632438a5d6c46b08ea433a5b9c6610c49080e1018df696a3187c34c46b98d723f447eb84671fa91ae635c919708d6465235cc4750d712ca61a98146964f466c8dc851d20a52c9630f8692962f18743494a5da52e49aa427c3af0f321ab43be47f38cca1e541a6872c8c0b1c0419845318e022342284d3ab03210ba61d683af183a0b9460f4209861205ac5944207806205ac057420598820d0463140a787560ebc10280a715ce3afc174827918420e0460e40a7840a029c147829b1d7e0ba4a378e0f06fe1ed41d581ad036a0eb41d78357191e0c5c780824525c6390c0c8816b162d029e1028e71040e0ba414a8e0f0412029c183946e814f39c401987b5045209d40f587e50f72050c05342ff8c621952053c3af07560ba4a4f8f3b010609d4721816b058e029a104c2ff0409081e10283ab075e081c75f8685052a09cc707820902860bfe1d88f0084130dfc1d581ad075e390c997816b162e0e1c59242079ce20eac1d794731dbe0d5c1838c7a840b3c641e082e91d7e1ed41d683af040a081c6d38e71045209dc5b98c1f04923c041a08c310cca5144617420787820ba475f87b50ef206fc13a829d0532383c73882ff29a600cc1148f3b041222c402d87f324f63cdc93b87dd284a18e421c925710961814a66820728de1cac18b8f00840b3c641e082e91d7e1ed47a7820504ea0a7414c8e0f1ce2534c01992ad04121f743f2805b24f61ee479b88b104b23cec33a8e0f29a60eac0df81b5074a059c05380e11e7e10dc24684d708ba17146a443ff891a1182102c2051e310f061498ae685ff528404e8e7129be00cca6987b5075e0ba4114820900b63cdca1282ff091a3c0479f824901c2288a104cebf0f6a0ba4114820885ff528417487b507560eb43ba83af284a18e421c8065091a104479f83b11e320f040708a5d062e3b7c17f92fc8783383c9b7820086e300fc74a817925350a3609683ad0efa0cd41b88b5082272d3c6dc85b71b65000608983c115761af43bb8765093e1b2c14680011d0a01040e080c1047a3acc15b83ff1f0a3b441519543185d0ffe3b280011d0a07043bb823d056e044c1e08abb0d7a127c365828d1c4e0384aa18a54851b000474283c11ece542455d8113093e1ddc3b281af036e1b2c35e829b0532389c0c98f3101c205ac50d41db809e0faa089cf812a7a3d341e08abb164e3e04089953d1e9a000474283c12a1200e455d862707c2076c41880552a7a3d343bb81c10bc6179c0ff83ff00fe117c7b9846f010e389ca598ed08227000474283c12a1254f47a685110a3a044a0edcf812a7a3d341e08abb0c4e0004742950900720f7c41895171ee61424713828d1da2021c0ed428d80023a1414680468a1354f47a683c11576189c0008e852a1200e41ef88312a2e3dcc020808303b63b441ff8eb3047a103614780c087ff54f47a680011d0a0f04a8480392bba0efc0ec879b081a016c7b141dbaa7a3d340008e850782542401c95dd077e076c3cd840d1ec6016c02a43c180022d7474241138a123e2a000c84f157618a47258113082a00041e086bd1f010f061e0843d1e99044e08983c1251a3d32000c3c11e9a577c0f78655114222a43ce87e724ae000401b8e571afa14c47b18f8b07fe15047c8484f87823d345d68112878318ac01d81132bbe178c2f383c11576392c0f792570fca1f7c3e3879f164e0f7c32a86bb1f2e4b647c084671ee50f062f085e707821e9e22084d68783179c08985e307824b647b943c1abca3e042f394251ec618ac01d95df08ce11fc1ef9565106220e4113879d0fce3bec7c68eb300c618ec11a8f150286385477b8e568227389c01995df0226392c3d384411f020f047a684750c56213c20a83e110721eec07080ab2946020c76895331ee51e9e1e085291e9a17842f38f812bca519a1e0c11328e2392a089d5fb2bfa3d346be8f630bca179c0898629157610ec715843f1f023e2c7c8847f083a15046b941139c4e020cafe8f4d0066577c0eb92570fca35f47b183c11d2657743d3805b00aa3acc12181129d27395c007853b1d2557f671380332bbe18ac92b87e50f8e213c9aa95fbaa2e3dca427c511109d57b615194eeabbf577c1418f431e6157962f38f811d92105c55d94251ec53bde1858ef6abbf09dc76855dd81d2039c77b952d1f1556363c3834525da20a4ac688269a671e1469954ef8102082293ac15d0209082693a86070c0a082412c5275a4ae0cf43ee860b24f6096219ed4ef24ad068619e82e50e661e0493a880d10320682aeacc9901b64f1aae8c5b703924fea9b1c5a526c5573e37f8550ab971b9431255c9875e1ad43be55bda66e1b2aabeccd10ddd05860b0957caab300f4aac55b78c361bb2ad1c7970ddd21563a488550f11567628886eeab37058c3a08378a5a71bfc9695479a8f2110aab0c3cb2ac1564e8f186d70da606ec2aa558f83aa4f92abfc5010aa955f60ae802caaf71c7c31255758f2a19943be80170e7155c631c8e96aadf) (ReplayFast.packedGroup 6 0xd5c2b990850ba21b640be818505fa0d6401180dc874f105421c84351e6e161c16290990c4e0f6c419886310721eec418927b086e447c35e88e31e86420c66d894f21321af414e95051e5622c497c82c306aa132c1d385eb031e425a66dc06504ea0b3c13d84c909963e8c23e85e90bd600f4a829097031e531c34c817b0ba2104c34093a2929f3e8c168c0351e750b162c38439086a3cdc21b911f11c6105403283c9046e08a400f8f1f1066218c4a782c521fa078c66d827505a20b3c142828309963ef488685eb007a0234894802d031e02fa66dc439082a11ec66d8f432219336e18881432061298e3428e90858b3c7c419886310721eec418927b045208dc01d827708f63cec7de94b71e5622c497c82c505860d5426585eb2252298c66d910c94c70c441ab9031187a43fa4a7c587082a10e421a8f371e3e20e43dd8831107608a411b803b086e447c03283c908fa298c78c92811d363cac79890fd04ee11ec79d8fbd2ab207944a790ff053a0c1c8864f3b81c2528a798c439082a01941e481e31f0a02647de9423005a0a14149803f08f6443418890309d372b1487e8f851f7a0a1474d4f1988fa036c24980d51e31298e23e8587082a10e421a8f371e3e20e43e48831107608a411b801f007610dc88f80e50046298c06d849302863cac8188ac5021e0c4487e910d0526508a531c02308fa3c7c41c87bb106220ec114823700764a045318f199e562b1487e8f8528463ef413a8e9b81c2020c0554a639e3e20cc431801f045208dc74d8fbd01c213241628a629d373e140a190fd206209dc23d83112a0a44322c3c439086a3cdc21b911f082a01941e4847508e6119c7988f2b0bce124c3418f190c5600ec11b8229003e0f8489487b51f7a20c474d803d011e4b4443291230ae6161c59790ff03ca00b407d814503853c6621c8437223e10d479b84671e561a0c798849308e611d478c947d011e4b447a69099212e08ec2c38eb3007a3cec05c4f4d887210dc88f84351e6e119c79586831e324b44798849308ea51f4239822f04623acc87d85871e76524a79fd02d061242ca79dc5e7030a3b3279bcf37211608c486c4f37846e08a48894f31a23e11d42338f2b296e3c6411b82291f793cae795823704524462795d0eb0462423a64ec61b19393c6688f84751f463c561188fb894d70b6c1608a6a9e030f24203957a9def0b641608a6294d70b645354ef1894e2fc276fc47501c228b2765d2a3220904ce1e4840702663b2a76dc0891095030611e80c09da31ab41e4928b056606e496f86851d97155428286249d67007c843823121792dee5bd82d91491007e11b801e9d633acc75840ad8d5a02b275fc341144d0bfe91d82ff22353ace233846f20253ac6914847520153abe14382069d2b1d843b886ca9d233d1c1368091056d116e22d884a952f2c7c78f82d1152d35d63158d749cff32649358c8b254e4d1a738c23b046a43e272ec6ab2879394637f855484e31a1414a82709c430734acb4df1875e075445185fd0b0e025c22f4d59825a551a002d35300093456385959499b31cfc1be4c9d84c6233a1c6c38d05ca5014a2393b294bb29749a34837a79a4ab23fec1c3028a0cc23fac46308be3b6a3f7c68b0b0a118a3f5c48d278d117e7638c8b08bd1f862c28cd88f5f088c98a806724fd19e698288a88b031c048844487a7d653d21dfc14b071e05d21adc5ab27d90d66a98947329710b8616f8a3c83e720dc374416f8a6a1bba029c16f1e56014c05381f31cfe0a64a4441f380a6029c0b78f2b0f6a0eac0d681b507460e9414e82291c4200cc0f9805b1eba3a44a3d8535032509560ca8e5d032105be12a8e5106fe014c05383ab035a06d40b78e5d1c420644153c16b050105be12a8e5106fe0eac0d681b51f1e06540b782819682523a12ac05310a2029a104c08302e211c405741f384ea1ed41e095ed1d95014e02994731de1014e02982091e565314765835703e508261d58eb083e7095472881f3013a0eac0d681b51e560644104425580a6531476587b507560ebca3b94011e563bc41ab82a318f60e5464e41f380a63a8c7104053879e0a040298e211ce20802029c28107823b2c73f94731de200ec3da83ab04fe014c18583a51ca2059c0c68f8f049e11e46ac405385020f047658e7f04fe00ec31581f30fca1ee40298f8f08f23a2c0b38e4a80a739fc14083c11d9609fc315803b03e61f843fe87e50f8e1ee43ee883b24f60204a398ef1077e1ed40ec82531ca2039c3cd805b00ae014c7ae82550cfa4d5423792f911622b140b4845529460f7c745835b054e12b424487ef26c509561298e5101ce0f04765827f01020dfc6f887b51eda1a0c34986bb04520a8c17082590fd609540e580e10cf20c5c1ac87af1ef6121c412848d25da3452140ce7f28e63bc401d862b07560ebc79583071d2a0a2414081f30fca1ee43e385811d96527c34282731eda004c03f802326aa11bc2888207015e39440b381228b030c1c14481f30fba1ffc93d808106ae096c3fa92f90c1e3e1c7b682ed0dae14ac2c080e50a193a5673f94731de23cac01d862b079e0ebc71082011f0a3b2c1ab827d0fea3e1c749c6d70a661bb2140cf8f1cfe51cc7788307007618ac3b781b5051211e40f994971d5e1f947c38e510f723adc140859329423b2a742c6c70d25)))) (q (q (ReplayFast.packedGroup 6 0xcdca348a2480af28b451e95c5146e237420a83ef126e28cc37a85630bda446c91d9205111e18c4313887105fe4e7c2a488a100ae1e8a099c2ab000610dc21a84390266073445993f50d5a518495792712a0e3d0c12f8937124e2fac5f08bc30ac60e1c79849279866158c6048bc50b661ccc1c3938291670aac0018437086a249c49582c71732158c4598b8c92870b1c5c9492f858e2e52495c2c71741249e3c581cd07de1004a838937125e24ac493894301921a9461449378802101c34895c507923c04a22870325fa1404a8a85cb126e2f7c5f6944d17ed24de2b48c33247216bc5f54133ab8a04cc206c2c7173504ce5f28937182a1a4413a841507924fd435693f9255e49c45f886cb081a3d0c12f84a70ec22f1c6198133070e4cec86291c923d2189c56e496b855610dc21c83c9033e1b2c3b08a3f298e2d4476893f8926b28dc5178a41145910266098be91476073425e81f3255e0b4c60d8793171216cc12f85f317962234201c38726b507ce51d808b858e2e7a012c2ab170e30bc14a92af007a000c03283c9180e00949d5808b017100961558003170e30bc14a92af087210dc2048c07126a1b2c3b38765053a019401e8435079200942018089253607ca201c0b9276e0652012c2ab00060a549578439086e301c36587670eca1d7c032803d2b8a0f244b58403004a02e40c5802d24da51140e184930a0e172c6acc6d9280d301e46e82c7124d009601e8023004a301a4b5c065007a0f24a5b896b025204bc5f784130b2a18642e880b3005925aeacf95b8926b2e1c21c843708121b2c3af803d2b8a10d40d3813f03a202e404781f30ba21754295859491f328941638b8c88130aac5c38c2f052a4abc032803d2b8a000c21b84350ed6397435594b70812069c09f81d1274617440f94409825e1aac3bc87772b8a25acacf80b9081205f40ac88f9125e24aca268934985f00f415594a7147d2e1e01e82f30556000c1e4893b185e067c5c38ce927f130be155800305e6019401e8295059224ec0b84a5dab0a2b92179c6bb0556000c03283c9185e4fd4a108a7f05e629741308079005a3a449a8841294bb01949fa83c905620acc069943d1d2201e401642f386a60bca520d44d14690bce35d82ab185e508413a93f5000610d421c84151482491417986bd14ba2efc8ce88bd217930be35d8ade958f18ac56e4a7f85be2372520c6bb0556000c21b84350872105492282f3177e290252ec4bf094a28ba520d0b7232e46dc314959d15b91ede16f8a2c87f3290416c8b7485e70bcc5638a7e85e70b6c16f8a24855730bc032864525ce3264a4a81e1086e0f2403c8d59005a0aac0a282f305521eda179c2f324d60aac1a781450792019461781e100f200b432292e7193252546458a5d268e03f49d38505288a52f2179d26b05560d3c0a283c900ca30bc0f08079005a19146ac92e719325254a1082f319164d9452e9347274e1bba179c2a927263d1a155c6451ab20194973926b1932078421b82f31cfe4a9c19882ab07f21c14ab042f3879201940f08645193235646178079005a49ac07b82f3028e06ac79d4f4daa3243b2617c64500ca356464c80d300464b9c9359495086e3d3493f82690132025461782fd07f2070c0a292a69e9b0f240f08c992612326435b86d714b930be38280d304d2026404a8c2f0ff93cee98486250d0a49fa798cfe901c2479252bca3b059a295a456c8ad23ce472423c8fe49e331e142db86be9db7431c1428fe88f6f1edc07e87f51d374a0c52e4cdba7ea573466d4b2185b60b6455a4a1b94360b1c5904e919a2a040e08192969ac313e429e4cdb81ea0aca603c065079200b4aac8eda97f71e5c9bf4b2fa1aa43cc28e902a95bf326400182c888b7035422d4add8076518c1f04ac785b22eca4a7c94f1ac129960e88155028d253e16d82d915b9161e0d5814689972b1c16c8bfa874f15a42ad8c0685a32b7c55a42c588ea00d41ef4003886a10e4001952911c63cdc28a851f058a08c411490f517de43ea162c2c3046e448c5f791288587424c5f790968007089c922800282e30f241598c8b056232743b8943d02664d12005c2c105b22992001c227086e10e4471911f0b0e0b14005823100060b0c85482a305a20a740b882cf074e00f495b90fb281e17ac53443a785661ab4a1042d180160b14118843911c608bc7598003058642a42c384351e6e10548658ef71916050ca5b902d1e5620bc3f8885282e322ec1598c248007002c1188439058a10dc88f84351e6e161c7dc8415006a0f74418886510721eec00190cb074e0b440b843a7846209ec0b8cf432151000e070803500ca0f2414380ab05a2000c03f8083215205c40b58f2b03c61a1487d902d1d3e00fc76390f5005a15cc07b8b2f2165002e1628587087210d479b84152132189c1ed8831107220cc93d883b0f76218c1d39089001609d413c908306b31a1434c400ba11210e484c8437223e1af421a8f37082a002c84182c31f4600d407080ab0992020c23e80f51e550b0e0f18065079200f4046829519d200b2005c439213208ec759800b0f6a10d479b8437223e238c20a8065079209341688fa3007a0d6416188b1028a04f479594b70926523464581c312ce05821acd0990d7a002c26484cb08fa17a42f594b7212e3cac04388b10cfa4be422a82a106aa) (ReplayFast.packedGroup 6 0x552c14986bf1906172c286819902c90bce21680032a96005c01287fd0c7e4fd4a128065081e249c0d581b9255e097c245807d0082010c01f803d0c82034c0d987990ebe4abc12f824d27ea1b241498cdb03224e8c38b82f3081224d4243892b115a32ec50e856d186524ae5e18beb15d62f9464a8f18890f35dc75342f39e6e0bcc24388e2891719041d7848b0efa135c97985ff0b0615523fec8c527ea542a31fc065004a0ebcaa584010f2a1df4a60812f0c7e575406d92af081e097ca41941925e518fe9459395145e49aa216c017000610b43398639284a3a5c9fa80db0d6e4d3ca109395145d132e009935e86bb1ccc1ae442d8006005c1d7954b00ca10b49fa89272a16103c69281b3035606e430986150c820acc9b38015007e508412f82fd1a2a132cae48b291286506437644cb96521ca40a3442d800624ac265842c8a1b04e43fe92790aa910b6032800300fa00fc01e80150026231493581390f1e005c9e38c8b0c7e57541d7954b07de10b40ea88a3028e15541a79421272a288c9418a3902ca29042fb85c90a19290614981988f6f1edc5f34a399a121bba511c48d1be110b6a109395144610b4517d4c124f24d02511cc01190d10b6a109395085a279660882df146d10b64a789e514460b7c51581cf0859288e5eb8bc9068a0e04a4049e5944a2ecc5d3817f039a10b2495c04126bd249e9fa8d25056d1c5e38b85d491bb1b5c79d485f8b120592265c92705b6000c42f88c524d61e3c00b93c7191619140f0942111ba132a493c00310be231493581390f1e155400b93c7191657540f083af2a9601941e489270386025407c8147069e5672493c14528424e6c12f927891bb098c641485f802e0ebc001954b00ca4fd469282b7036606ac9b3803d0086238c1798f3709b2121a146d0cb0462422200bc28d002e29aa1ffc48d1dd9005e0018c9900ca01f401e8041051a005c0218f3711c628fc179801307fe121e243911e87ff1a441ff8f2b08de3bda243c42301c211d454c4017890e000c31c8025002e552c1e486710d8a100494c957500ae50ac4a14487851a0194001807d0082010c01f801707921ed40538a3f14d608c41148e871c5a18e40298e970a46002c38f9444851b000c14682c9004a1e5451f840100ca01f4020803d0026005caa583c90d22217ca6794d1053e1df439d8373090d217e001892b00ca01f40208043007e00f41bf8927036a06b41d580a70402237476f8733074a217c0c9492780060a3416480250f2a552c200877d0e5e0dfc51f869100ca01f401f803d002e249c1d281d11286056435f81930c72375c42f4943a5e61d0c74b86df2981217e00182c91256019403e80150b2e29fc42f81cf2705249e3ca877d0d220f2439d836d090f4fac24386cb028a04f449381c2851b07cc1468a3e8a1b4c44286428d80062794146885f1256288c4a18a290ada28bc1d882c714b928be2d981cf0f1612f4a2085f294530b1c5c84a23839e28ac507856d073624ee2db8d32925f250c51648dd927628a242fc40d146d1afe01283c91d2e511439c8d7289172374365428d93ca000c164802500ca01f40208043007e00f40098c992a960fbc0ea8799148218e432086cb09a224aca8595550f0204bc2ff81470b2e0a3445183ab0f6a029c10094cf06fe122c5118a0f14520a8c35f448b9276250c4978537014211bc4658ae510be122a146c28d06a527961648065000601f4020803f007a004c0e8893729a20dfc49589e5032605645178a358f324da2517ca2f146e28d42ce8a38945f28bc20649e585920194001807d002a32642cb8a3913ca103453fc1d1004a17242e287991482185431c850d0d961344a85864125f929069f293e693cb0094032807d002a552c51b8a2514521e640d08a27075a04b43c789e5066928e65178a2b144a15b41a292ce945f0b1c5c88b8d098625ae2b6834529e524ee1638b8e925724ac51e493787424d2a493c4912aa9237631c86708f1f19043858e968c9b4a6c0c9442d8f1e19342b6842c91672ba49ae8bc0911f0c4465e47a38392167c99e467fa5fa3a5a2f6c59b0b6a16b45af44458f2e3e4c39644078b6e07249c144018c821bfc74b42ff80a6109c053401f803e557c75942f385e608a478a42f39f7a08dc7d142b988f211bc7b842ab8b6616b45ff417187a210aa012c6ab2b61000e0b884370556000c01284390f2a1b2c0328e5d0d521ab433f83c9180e449c31241718556000c56f82b92842019403c857f02e10ae653f893a826716dcab4839b2b16209a092c3c9080e535c72840578cfe1a043be402580f2009417982ab000610dc1e480571276305c0928c11281e075416494210b2e4a1c3c68763056e4fe41598c190366093412f829317920e1c35f93df15e50496155800305e6015c51c8c17004a10dc21a83ef024a2f9c0998e211866222c222885716ce2fcc9fa82c882670aac00182f300ae04945f38c170f1628e40e683ef0ac630142008bf3019230642d985f31b7622343ac8c92824b0aac00182f300ae28e460b8025086e10d420a84b101c212f45f9840127ea301415c85631fea491445e8f4c80af009417982ab000610dc21a843907de5714204896b026628dc51e8a2d0b66015ca8384010d5628cc36586f50ac61d8499f81cf111e225c438882d273e152451381250666)) (q (ReplayFast.packedGroup 6 0x14de4a1898b0a6e169c4ca45378c420f1c908853708f517be179809d12a60c8c2cb88d911d21ecc2f7898d0b9218fc4c345ef897a07342f747b381921ecc49dc98514ba257246cc2f312a6062c12c8621078e236418890670c561bb42888b6515b9236617989530316063c12c862100564174187830b231e458c3eb86e88c7f188429bc5110dd90bce4a983230c4200ac30e83c7079624ec6198597093e2364179818d030e1a64349893705fa14dc269863f131a26544bf81cf287d14de2cb89c7134a1e1c29b88cb11264cfc61789c08c7f18741e383cb12761a4c619859709a618fc47d8905039e34ca31fcc330c3a0f1c1e5893b05e61a4c2698f43093e165c1e483cd0396258c9b281b90aa6281c504863f29e5281eac68d3313ea281c4d79465268226824b1c1cb19260b1c4b9943f12c5324e163897c91b318741bf8699053e23641c083951366097c4be82c7120923664ca838711d225fc12f88d898670f1c1e58b679d6230cc8ff846b1fe9254e31086ed0646009c1e38019079a254c29e8b670172188430e86e90d260bcc1e383c907960f34ae382810cc61cf422184d30ba10bce1e383cb2be90a0614082f296cf0f341e3832312a614f431086e916ce0c8c0ea88ad192632beae28b169927244c4c089c7132e2fb63c3833909812d9e1e583cd16ce17424a9c027078e00641e58539017224ee6578bed23fe11c47fa432386460dfc4a989151926274c49d89d89927254c1bf86210dda24544da8621078e0f34649853d0b2e170c4ec86e913a2176c398814d11de071465dc8ef1482273c3cb81d52b8a133445689d51392266497f80c9024e4fc2649c6210a72321ea4386e892a7254c4e98c2f8c421ba4a2986ec92a7254c4ec83a1134e1ccc1bf81cf27f6165c2ce894313a12d9e39e83a49277072449d4577921a26544c5898d0aee5742191c25906460f1c8e68f1f10721f9c3e4803b185e18844ec86ed0dd2514c4e98c8712862d9c8f64c878a22059c1e691eb0a7254ec82e4c2f878e47347c6862100561bb437489d9185e14e482e830b061e458c3eb918e985f24548f685b7290e274a5b2c22706220c34010861716ca414c9f98e150e5640bc116907e8f67031c474432393060c8c3d94bf3a336050c83347d7869e0bea226c3cd08991ece48a839f13b10c8e12c83c707961ecc19191ff1e3e20e43f38f8d061a0c448d6814320e51ece1e383cd24163c7c41c87e71f1a0c34188844da372050c83c432384b2260c0eb862100560ef41e383c907960f3418683110f66419c5b2905320de18ac78f82fd05f620c43e3873d19be0c8c3ce89d1139e40bc27386331df611343eb47b38c42047437647a9861a0c448df814320f909666438953190e1ea464990c70792437c1e590e7078e435430e82591f6a1ecc65d8bf28f671ecc3dd883b10720f7c303808308a611fc61790ec99770f2c8738083040e050c815425984b20a548534c93a18e0f1c86a80392056050c5f9c3b121751ea612c90a7078e43541498bf284b3321c1e590e7010e19f43d487f91926096264ac02b00323a62649c2a1054642549a1807b2be623b23d4c3cb21ce19f404383c921be0f3487983c721aa00ac30e87c70f521154229857508fe43dc8768c2f07be0f6c01a8511165e491c7da4c87879a0f2c87383c721aa009c30e846d08de119c87b8fb521da180414a8c73214e40ac5978039190e4be43fc87c7185e0f82643c3cb21ce0f1c86a846f1f6a009c3008295214e0a74863862100560d541ab82fd216131ce013801929a930be3138c299d0a43e25f9c3cb21ce009c4a9860117e5305e237901c982300cca774c05936e135c2238a7f137d2fde30e94e297e711bc7da4bed88da11e48054be793020e544e34319861e0c0c186906f22ee4764443836306aa452c13b831924ad2f2638087f2938b0ce41a289970b0227125e2c01924f92ece3159256973f46b41d891e097331bc437a950f139d29ce3198a728f5b1eb4a5245438a8615f25cac3c9079628725c9c8e716a30f241e586ab09a212523c5cb510f16248a5c8c44109b90ca61948222971f0f2c1e689a50e7a26fa5c3c3c7079a490491f851924252d9e2ce89d08f1728242cf8a02890702840e283c707920f2c1e685b505aa403480c8ff72006120c3c58785088e150428a8a0d140627ec4f886ff28652d7e9ce925096a32d442d585b713f92d4648f859d12392d065a085bd0b6e27aa5a0c9190b5e247a1dfc0a1077d2ca6649888c821304249c64ae584be0a7a56fc0a12b3129fe2e2894294bb1adc1e483cb01b61272520c6ff2a1d28e61e483cd1a3128be1e685670ad6157450394c113e9288e12392e2943b1aac24a49798f3225e24a1c15927ed24d60e7838727ad24ae06d924c924f11bc4e648dd8c421bb2456c34f26e11afe93593f48c7f0cdc0a3450d98e62e22216c1d1285d059616c8a4680070594a638002802f0b645084003802e000c216802528c21ff49f393f524d604e43c780db079223742aa428187360a02265c4cb21ea08ec85c44cb846e08d48de42f385022d047474165885a000c00b82f32baa4d94322802528c20f24a2287fd04c649ac3c784cb02724e549e383af00ca0594425957f0fe90596032807d007e005414a84d10d920592245c2d91571121e16c8ab2881316f45aa41658f1e) (q (ReplayFast.packedGroup 6 0x91497b89c51fb503ae4e2918e815700241228247078e0f249ed95f9076202ac06fd1d9083647ba055d2f70013009c00c83cd04b207741058009015603ac11382a50836037c8dc90bb1fb652a4639918f111e0c8a06fc227004e0f1c00c83c9079a09240a180df27b648fc83f94a9197a0c448f742a587920f3491190df23460a940a191d9111e41ba055c0090416096420a8617079202ac85d80df04921cac33840ab84b2082c18c841b001210540108019079602ac91a9525235902ae12c8415004200649508083041611bc3158319006a096420a8621004200645d987dd0fca1fa43dc87c701564d54288807d076a0d4437543b58032096420a802100fa00241e383c92bf2090c88282c729490c8e829824920fd0c66105800904b21054310802b004200641e483cd2446437c8d1807d0286089c1a5824920de0bec913851d277e45da179d21d082e109491340eb882a008400c807c81bf437c20d90f880130ec406f800901d6182406f820b007608d492b87e50f8e082c12c861d07920bcc8ec84170836479474291ee85e7182410581dd04b218fc1f193550631037e105825907920f2c90b8417083648a491a861d1d09002600483b10416077412c8021077a0f2407581d70c5600ec11a92570fba1f9441d87db0f721f1c06f82f323b23fa420b841b0c6647948f7910b04862222179c2f30633009c30e83c700320f2418c94a91d0a4f6a18cc02700320f2ca548eb085e718fc1f142a5804e00641e494a92001037e10581dd0b2e09641e483cd08de020c05780ab08aa114c0e284ad01be05341f986a30912488c42c81692ba503ae10582590c3a0f2486f8417083630a48764009876219f400490c71e86429a004c1dd04160ec433e80eb0cee19ec30383b70b2e0f2401d823524ae1f743f288650f8e002418c863f07c6112c27585dd0a8e0bca077c621295903ae1e691eb1e86454a004c235041600ec30392570fc6205c3ee88650cee19ec30583b704b20c8c00480f101de03ac1eb83d1089613ac2ee83b507b2226c3ae887110221ec42a4841b0e2a0d2419082a506790f6637c86f506910f5e006820b046a00ec30392570fc6205c3ee883b076e0ec40ee883d09ca11442ef83d907ad0c8e10582590076181c11a92570fba2194191898287b31bc4a8789cf17321be41a443d78cee19ec2cb82f3913e22ac3a582f286470f4422584f085e72414163897d14ba278c22489d885db0bb48cd420b8c7e082a176c3b12399082e1e390d504160bb4181830b17e50bb61e3820b21aa077412c82ed0a72261a176c3cd078e482c07881d72bee419ca2c83cd078e482c07886d1079647fc1e491f7004e18741de87ff10ca0bb4277835507ee1e6c0438083228e50547fa420b878e45bc1e381dd187a419c86a82590c4200ac1e483cd05f60bf466f93f304160c3c1a7919a84170f341e5873d06aa0f1c90591ff079247dc4a5898b1312139c1fa83f1130a297410591cd07422e4c2bb420b879a0f1c90580e9079647fc105862924261cac1d8919a8417075c77a92ef089a3fd20eec2590c420f1c1e483cb079a0bcc0ee91f723fe482c86a857504160c8c29e811d0276050c2a9919b07ae0c3418191cd22de552444393f706aa0d8c48e89f3228e0fc445f85bf14050f5e1e483cb079a262c4c493f70b1a0fc40d9876b093a2612105c3cd078e482c1e491f700321054010807d044e144428d90670286498c1ec916f06060f5c31492130486444410583170fda201460e43d7879a0f1c90584150042006403e85110a36419c1ec916f01e2050c93183cb23fe15d411383d7006613cc7fa43d98286507c93083d90a6113ce0eb83cd078e482c1e591ff0aea0f248fb8021077a185c18186d103da1f743f387e90ffe21941058c1d09e6444418a83f507e208943ec8a5d0cfa2554226c295228d0f5e20a8021003214441e683c724160f248fb807d044e495c3ee87e910ca082c8888243170e18bc1ec916f0da203c41eb83f709e50f66a0f926106561fcc75488e687af1ffc0eb83cd078e482c1e591ff077a0c0c36880f10fb60bb43cd867d06aa020c29b420b80b618cc1058315062e49848b741dd8032096420a802100fa089c17983c707920f340ee931f0a3214941eb83d9244641e4226925708361f7491f87e90486448402d863304160c5418b92612301077600c8259082a008403e822705e60f2c1e681dd245e43cc23685ac83bb006412c8415004201f411382f3004e0f241e581dd242e439c20d862b007648d492b82430fca445c3e3805b0c660cf461882a32016453414a860083bb006412c8415004201f411382f308da07742d6c62b2a55077620a8021003215d419183cd078e14f40a1807d0c4200ac30b83c921be105c20d90ed21f2090c84a805b0b5a3ed401a808303ba42c417d8531299916b62ba8323079a0f1c29e811d2bfd14de8a382711fe90c8e1e583cd13d24fdc4a1858d13e2069c3af85ff16810bce12c8415078e0f2487b9211244a106c92083c7242200ec31583c9244a0084013861d003201f411382490486495c8df91250fba016c319833d0fd20a84698820b04e60c5c8c18363076247b212cc02704b20c8c4a982f30bde14dc2d68601053a1ea48f645ad92860f1c1e6895d0b3616b446c89e892bb250c6178a090b4e27f246cc11d0a79) (ReplayFast.packedGroup 6 0xac1e3801905da0f64091905687ef0e4c4c443f387e608261cd83931329053e0a7831104110fce0b58a390042082c1da83d708de0fcc2e189d713b2274429c898303aa22b41fac99906470ce419143e387920f341f143f382ce0f5c1ec892704150f8e82c854120b50f660158019079a14441f9416b82ce28e4010802b00320f340b583d907c6082c1da83d708de27341f9c2ed0a2a048c82d43e382ce0f2c1e683f3070a0f8c4d443f382ce0f2c1e6855b070a0f8c4d743d982ce165c1e583cd13ce27e44fa8a2f137a0f641c289ab07c71cf42e643d98f260f1c1e483bd13ba0bb41ec89f3029a1e8c24f84af0886198c4fb43d983920f2c1e6873d1356052c99e84a3139d0bb61e383cd0a2e148c8e5416b9472165c1e583cd05da05ac4fa89f30e7a26ac4fd873325661e141c7881911861d220b5c2ed0a2200841e483cd07b215840b583b507c60fcc2a08fad062214e47ce43f39f660c4429c8f9e87c70f1c1e683f30a823ecc1f18ff287e70f1c1e48fed1f5a0f8e1cb847a82d70f8c0b585610a220f1c1e483f50a8214e481283f320c10fd62b085110a7205ac1e383cd20ca40a41f9c289072611ea1f1c561039214442cb83c9079a082c04183d7006a11bc1ee88311076219422a84510c1e19ec1f191d708fe4e0c4ec43e38a22150427880e90a7241621ebc3c707920f341eb43d9878e0f241e583cd13fa1cf44d789d314120e3c10583b508de0f5e8e5854123890ef647a8a5d058e25b21dbc39312750ed61e483cd1fc215047f3434987361e4c0e485f3111a22ac15241a58bb606943ea889d10fe150a176c57302ce1742105c3c907960f348e9854123bd061e22388ae804328e401041759156203a010c62100421bb2066c5611371008631094ad004101763018b168043061c19b86210dd2082c9a0802106fe09644f98a03133e4ecc4068825248655ac4fe85c91239008602e81870c421ba410593410e560cdc1bf80210c2e0d4411182ed064627ec066817527650c8e2cb8e0d054a23244668811105a4eccab589f50b92246a176c5971346383415289a1119a1724416956b121d05d62cb83cb1026203c40687cf1156209492182a5141217244ec8923029a071c0ba846f1e562512152c73105231e1c3a4425987960f3439e85c70749082e31086e900561f5a0c3c05d0c7e188401583cb079a061c10582fb05fa1cf412c89f90a7222b40ea85d084b3188401582fd06c60d5417d83c903ba1ba412c829105da0c8c1a482a51fa60c3c7ce434987920f2c836830f233d0c8e897830f20690c66041827f0cfa096a176c3c70792464c1879060852300841e3801907920f2c81290cd21b642847d68039010611bc33e827b04b61fe43e383dd167e1054870807d0486160212cc61d078e0f2c1e6854104b20bb4869902921ca3ecc852841908de20bc148883085db0f1c1e583cd061e3e7c8329071206e0a96041846f006618ac13f867d07c6532c4184291a4f6538c97c4259878e0f2c1e691ab21723f648989199010611bc13f867d04b610643f88f1e8417017412c85390415096602e818713f24d044ce891b13f62fb44e7418780ba18840c681870b92171c3748259041627ec4fa89f3115a267412ec3391c190966310802b115a0bea105c3c9079a053c104830f22b215048ae420987920f3485785412155053e1e483cd2082150481e40cd878e0f241e6916d0a82459a02ec63f0c4200ac0ee86e904120bec17e8363069e26541e683cb0e7a262c39883551482262446d837f0b2e0ef41e4814f0a821514274820b04b23eb481290db214200d4041867d05221d343e18581119649ec3cd81ff00ba033412e4259948226242a0802100320f2431582591f3a4cc465e84152541096645681d111d22434050809f1079082e1e383c907963fb4866914323e64184019827f021e34ac97c414f879a0f2c39e898b06aa0c54386837f078e053c8fe91451fe64664869827f25f21fdc40b82350691053e4ca87310e02165c1e583cd04b2260480d898f25fe082c4658fb321ca40a44118035191e15f441c814f29ed0966520898907920f342b084190846263490d85f91159082e30e898108f6406c13a8694841318841e383cb079a1ba45208989041615048b68fcb041245e2105c3c707920f2c8b991671f9208262378982840f09dc1428fc483e306dc3be400997ee00220eec5391929076611a822f212902be31581f081570c5c60e880124ee29ca004c00900323ab41e380ab0012077412282ec815702ac1e580af23c200240b4c0191d5902be055800907960dfc7c98b9e8157082c00480ab08de00d400c83c91d5a49f49398b5d2aa6089c14780af23b247bc885913d08360a8c3d683de815f05a40048b5d00323e4c10580ab010611bc01a802b03b220e43dd80af0412059c0918539076246fa0ecc46f006a0f1c1e483df076257e20b4c009003249cc14795531f263ab410580ab08de00d41e383cd02d207649aa83b1164d0766041809d106220e493d87bb015e081c7dd8853207105a60418035077a0f241e691eb23b24174885816901d207649b5420b8012006431381dd048e09148e08ead076247ba0eecbc5001103ae0ab83748157002400c927d0012009c1e3801901563fd414d80ba815702ac03d8009047a09144c081dd17ce03aa0eec981047a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1742f48a39034b01ecaf5405d91ba01740d289d284b30ce44d041dd884e10645ae91da834b237402e8a3913ea008430e86990532138c105405d8b9201740d28a3905da246a0d2c05d0b92008400c8a3903aa096493e927313f20a2c1a883a503ba069202ec02100323ab402e41a58c42009c00c81470dd22d740d88ceb26020df202ec5c300ba0edc10581c713b2170c4e88731029a07542ee853f0b2e260c1ec8539197622b40d283f4876f01741db89d9073e260a1dbc05d0c3a1a4c5a895c50892139c1cd89e282d305a401040ef85321a62063c2db1271008601080c707ee12ba010c0c701de0fdc29f802105c618741e583cd138257ac51789eb2682268434c898d05ca26bc39e85d103a2047449b40c781de0fdc29f80210ab6158406395eb13720edc1719341132e17442b98b8f05ca26021dbc2e32682265c30e81d1023a1a644c0893705ca2692063c61d0d2603bc2b1844d00420b8c2cb83c7079213a4221849f099e0fcc0e480c713c2240c06480a12b321e1450640c787920f1c221849f09d602840e487932b32068c06480c7076e0b52275d34100f623ac46f833f196e23a21f9c44d078e0f242748443093e0fcc03d890511d24dcc46f43f387e601ec16c890687e70734077844d078e0f242748443099e127c2ad85970c3a1a643c985f31116223443e88ab0f2601ec1f981d10b2e171c08e893709d6280c4f192e9136513ae3a287330e6226b2274c0ef0ac6156c22683f70b2e188430e86170cc61b1c4f78b95120637644f084e90142028c49089570b8e04740e88a0d140224dc59a89b089d30f241e690110a823ff2214c42923f1139634f86a113be29744b9444d87ee03bc4e98561136a01ec47782d912590fde65780ef00420fdc0d2c2e3136a15942cb844d0b92170c48a89d713a227649a08cd11332127c47781270e6205340e284e5139229745a8896913aa1a840638783034913960e281270e6205342ee80c907e22c743d888cb10c212243aa839b0e9511364da855d13990fde07783f7162e11260ea861d078e0f241e58b510f324a1c47688f10aba0fc447985c311ee111c8f984271d0a48621fbc0ef07ee1124226855d09ca276c2e48916889b13944db444987ee03bc30e83c70792028422484b9089a15047f68ffd084e3a14802444d878e0f241e68fff08323fca224c9b714ba2d444b282cb13850fde077859707960f341fb85730e7a170c53f8449038a11345c789c7071e1ccc1df87cf11961d32226c0a1038a03242ee83c9079a15741f889a913e23ffc0a583bf0a8a4e42224c9130aba24621fbc4a701de075431084e7089a111c376847d078e0f241e5851107ee15941f8844923e64854a2584270d8e4862226c91d0b921132273c4a7078e0f2405084e9088e26fc1f884e71fda3ff421386c7200913a61e483cb079a3fec2a0900889cf0b7c4ff40ef947203ba224c9ef0b9224821fbc9b90b92244a077c44913ea03bc617891a81df11244fa80ef13ce139c4de83f711ea273c05083d1078e0f347ef8ff303ba145c7cd44e7ab8a27dc16f88f489470ef44ee807b11ea24cc258833f28fd112607789e70ad227e401082e3268226741e583cd08921cf44d582e5131111262f485ca81df188407786e884b327ec3c0837f0b2e17242e1891b139e27cc398814d11ea0714050938e81df03bc4fd837f0b2e09644fa85c90b86246c4e789f3089205344ee8447115e22143e8945d11e9096601080ef05c6262412c81d393e627ec706934102d70ce44ce40ef87b203bc48d80210b2e27ec171898902d64d044ce416b8f0e0e6c1e583cd05ca0ce44d5956b0e7a209c4f988ab281503be01085970b92171c4fd89f5139e27cc4c483cb072a0ef44ee84a3088e51fc18190c2804318840108a3902d603bc48d86e9029f053c4fd85391312171c4f981d1115a26741ca8322829f053c4fd83951311053e4e789e7029e074c53f89f3088e2774272ca5d1725053e1e383cb079a053a0e9c9fb0b2e0f2c1e689f50b96073c1de8e3513ba1cbc2519382829f477c28a91c681df074c4ec816b004201740e984e7076a00840b5805d03a6139427380ef13ae053c4c144e789ca24542cb81d10b8e04744e989d103221e1439881570e92269c9ff88c289cb274c2ad89cc88a328242ad89f083a700840b5805d07960f3410581d30a22156c2e58a090e7a0e1c4d741d38042082c0e9845113e1074e31086e9004205ac10581d3029e265408e81d10322055c1c3897e829f1884015814f05f604740e888ac829f14e40a744e394120e544c644af80f623ec22ac2d91271112e03d88f307e70b6449841d3876a248a02ec3f30896248c4f881d30aba01744e3444b87e6112c0ea89cd0aba01744da444b87e61884373820b07e6165c1e583cd0896174c39e83871221112e1058a7f17f6112c2268731162e2d44228855d09c630142bd887d11861e1c3a24451872a261a226c9e90aba26fa225c1d300b90fce2e48923122a082c1dac395121905ae077816a8417082c1da846f07ad0f6631086e885db27ec47a82ed05be27da176c3d9139e02845a889dd078e0f245608fe11fbe134c20c89bc82d728e401083cb02d60fcc17689e70b86273c4fd89f307b211244ee84471fc6028447a444994ba2d444b688f5059627da1ecc39f13110bb60b383f70a22) (ReplayFast.packedGroup 6 0x4dec3328692879705642e39376879305640e8940c878f052415082c1180d0ef601a8e8a876f04bc5ce435f8ad217c2182d0ad216e0c148134149829207840f192af164905260a4894705a623921a4cfa904f642720b1c277050a3efa0a4c1df03c6058c48581c7069225ec3c3839b053e0d7c04e896f12ce05249f4896086bf077c0f1829f013a0d6a1a4c16312f6242c4ad83a5076e05244b7416382c60d7c4b883490b2e28d21afc34912ce16cc4bd4349869225844bd895b11ca1e1c0e5835f0806209a1dbc1c706be209c45583b5873616ac152435f872a07940f092ed066e0ce499a895e869307940f183a101d5058e4ba82df11c905260b1814886770cec28a851720910cee8dc90510a464662191c52b290d0c763a787510e990bbe177837c862728ec5198563146d0bb631d824326390b2604792a885171b0c36491e284bb4cec68742598c6218a411686568417131c25d8a4884131bf432341f9807203a43d283e083a70e545ad41a580121cec39f93ea82e71aac660416b89a233420a4c1e503c61d041be40f1839216d425e8ade81a329ac16440cd8baa163a063c0090372035406c80f9028d017659087b680571a940684027a7c24c2c99f4021872a0d149214019889e1e6a004c009147200841e383cd00ba009c1ec9487123e006429e8107131a28241cf802b0f1627f406387cf11960a92063c14d02e6071447d402b804e00841ec9487018e281400c8a0900ba247c4c6839f079a0f1c29e81070c4200ac1e5873d0b1a26bc17e934113420b94959881d101626ec19b833b2602199449c40c7804e00841ec94871412263402e891f01e21774310802b07960f342728783018e1cf42c689af05fa1cbc9a089a10df2206a063c02700420f64a438a090f06139402e891f131a0e7c07885dd0f1627f40a6873125fe232c46188230a86226200cc01900ba00ac013802107b2521c4f58a0916820332013c6210dd203c42b0855b00ba00841e383cd004e244c48c807b0a7a241c083890d12460ed41e583cd039e56ec1a188291c1a202c48e83130e7a0b8c488934105ca243a013c20901e2158401083c7079a0524063853d020e05ac4e3814900420f341e380c70a7a041c0b5859f029a1c440fc888d00ba009c00c83c9034a282c3318443120a127c26780b913b2120c4f141a5a5d624120b5c59f03921e14ad640c78292072407885610ab617a44dc8451018e27b454589cc82931e4c0788561004218841e383cb079a1bb429e81a50e7a4fdc2c6816b110e052439785b72682271c4ca89b3134601ec17281270df225141af833b063a20720d2c0f10ac226fc501898b2b220f1c1e4849f0886198c4ff84c711ed05ae08383cb079a1cf49fb858d110e052439793410e221f2c3e7881911961d244ca89b32806268a078c05d00420f1c1e583cd123603c44f3853d020e26240b589f503920f644fd85b70f0a0e7cad689f30e7a26ac443940926820b944ce416b8042188464340f18042188428880f113ea07546bf86e681e3144402e891b005600642d880cd824600841e383cd20f641a428b920c80bb017446e40c7878e0f24331844311e6127c0e693d680bb00841e383cd11b1008651c80cd03a657a4af5805d0042188401583c9018e270451789eb131a05ac0c7818b034a171c4d082fb1412138c4fe833906460f5c1f180f108320c2c86040c7818e033451c81d32bd601742b082590416127c5ca84a084b326041db8343179224a2105c5970f26073c2f98897105a2604a3489c6818f28e40e9805d018e15844e182df11d9031e0668a05018e03340e98a0509be033451c81d32bd60d444e0898d00ba0084013801913a612dc10580b9034a09620e9c0cd04ba074c50282df11f509760e9825d00f6263c49e88ff13aa12f49b98a0a84bb0b7c03d82db11bd082e1e483cd234215048d841dd839e1e4cacc41d3878e0f2403d81d30886198c0ee41d3819a009c01080190172074c105859700f6171c04e849f099e07740d2825d08aa072c2f99599112e03243d9882d13c6266c19c946884bb23ec48288e911ee097447541dd819a28e402e81dd05b223ec2b1890284171e4c3c38a0883bb033451c805d1272158c4a041d38896033451c805d0ab612ba0b5d5ff004101761ec80cd004227d44c485970c4200ac1e583cd13f60e541de89dd02d626749a082fd0e7a27cc0d2891b00ba0d2425489bc834b062c0c288ac82d70ef44ee84a3067226f4254947e819b008461795fe80bb01ec49982d911e90086010805d0bd228e406682ed2bd105a60e88191029f06c40a340cd82d60f64010801924fa28e4066816900ba01ec0d289891236171c0a782e303a506960b4805d0ac226044da89c7072a082a0b5c021003249f451c805d0bd205ac0d2862100560bec010801924fa009c3808ceb1d1105ae010801924fa28e402e81dd05164d0403d83b70ac205ac4c443b793020ce44cb41dd8042006493e8a3900ba17a40d28019004249f451c805d03ba27ec2b0807b138d07760108169019a14441cd80f1803249f41a883c707920f348c39157231246340ee93070a8203c4368954f09dd033602e80cd07e628e41db43f38ab6158c4f743b793ce15a44fc40cd80ba17a452083b707e6156c06643f393ce28bc4de43b780420bb600c807b24f90a2e010801924fa)) (q (ReplayFast.packedGroup 6 0x1a7c352824d1b8a4d94659438daa5a0f8c04385e10862356c6828dc90bc2178c6df85e51b7a0e349a08d4488630e243b681b706f20e841e143e3810e06f42f08773066e0cc46a283391a090e2604385e10862341404384310b4617046ca85e107c60e246a245c18eda06dc1bc8f4306f90f8e0de877306620cd40ff83e300a90e262f08c5f1ab60e2417283a31db9168e2d183c3023a13522d1c6d90bc2021c2188c5f0dd21d942f087730b461cb41a882cd17c914960e58ab28863178c04385250861168e0de81af0e56051a292c3c30a4a1a6c2d1807b0eee1d942f085e7089e135c9c58f0e8b470f0c2cb81b726ee168c01e94ed00f9168e2cb81b726ee04742f1869b0eee1d942f28ce9155e51c421e86ca8b3f2fac2ce8be28b33006c03e45258d36021c2f185250b3e17042cc834506720d0c6db8d410b462f7a2e0c5e3068a0ce41a18dc11a862f8c2d1c5810cca07fc02a459f9a06166467f4525866e06f40d782ae8a1f546c0a344d5810e17842f184311b7e37242d18db2886310c42d785991b8510c66dc859d1b610f0e04385e10bc60b9c6e48dbf0b562d52173c2bd16b616745a942bd8b3e16dc6e1425b9de60c2c74041ed83da16c447e41ed96a616645a740878bc2179c043951704b607b415e8f3d08e62e447b442bda8e2096a0f6c0870bc2179c234847108da0af426a81ec857b11b4234825b28e211047a0425baa2e021c12d846908da0af47cb8f40857b545c12d8469010e0af41738d7d1eb10b9e2f085e705cd0af6a8b825b010e17842f382bd05cf10f426a42bd88e211a470d928d249210542888f7d00aa17047158f790aea03a42a08e03257d096e043825b1e7a11cc7cb8f6884b7021c2f085e704b613547b4928d08ee385a12dcabb04b610f435e8f6884b7021c2f085e5087a10d40218f691eaa3dbc2f583ed1bd615042978f6a810f096c3bb87650d96021c2f385e3057a11743ae80870bce178c15e845d04b6178423c8e1709ae2aec31385e70bc611740f786bb082a3a8c73c82370076195445387c707c214942e0425b810e179c2f182bd08ba51c479e84730d8e3da20f6c1ed1e81021e043846d08e211a42f085e703da135c7a041ed8bc2179c94684d71c35021e3bd87770eda1d943b984310d8e021c21b86770c8d021e21886c708e2021ca9e8e00810f10c43638abb03de0f1c20a846d07861aec751843d007a39cc2b881d70c5208dc76086550cfa021c13b88a111521e7c308927b0fce1b3412d81ed0a620d541738ce905fa3b82218c46d08d21ddc3b284311e810af63bb8765057a143c234847108da3d0470d84312519143e34182bd1ed211dc70b84731e7a4a343bb8765086310fc36542bd8d0a1a0c309861b0c3e14c40e086c726ca2aec2188ec50e7a1d347aa82bd0a1e1d3c08384150b810af62f185b30b36333463782bd15a91d362f285e70826146e00894ec8a1f165c0d781b70e9a06543638e370c26187c30d85310d0610c43428ec50e7a2aec2f285e319d2143c7b5851b0ea21d76a9e8f3c8ea300e424088390fce220c97b8e788e9f17842f1928d1e7a106c6c885a71b351d36309861f0c3614c434186c708621a1476280bd0e7b165c2f081af036e178c70b800f04f6041c0b68193286a2c32218c6c70bc2179c238873d1c02135c2188e131c461d347158e1e8e9b17842f285e30e991cf6a9e873c8e9b15d42a08de90b66379a39ec46d0d0a3b040e093650d8e184c30d861f0a6217842f285e319d2143c7a2857500aa0a8c66485b319991bee37e86fb0a611ce604a81451d991c562d9947e8e230b1c16c8b9a8de3035406c84ee8da31cac9f946218b5618821dfc1c50b7e0efa357c41920091a8e0da81ad1b591a8667a8cf70ab633ca347c06d18d919ee32f84b684df15140c9409981321a3c137467783fe4c6c31d80548c7f0364016463d839a332a31bc37d03860aa49ab462585a628aa1e4c5c7079118860a693212ace55aa2b8c08d0ae110ce341863908660fac00880130822118c2bb857d253238c2024c04901750db61b683a48c3b18ec12184410cdd185e31e8d8c8c130d14570946880130024532460380123cea2fcc00927f117c60048c9c81f3002407c45ef80122dca2eec0092b95176e00495588afb002439c4577801218da0b0c00902c1142600485088a930024ade45478012358a2a2c0092755150e00491a882ab00240aa453f801249ba29bc00927d514c600494448a43002466b451980122132283c009275113ce00493dc89e300249db44ef80125072275c009261113a6004942a89cf002495a44e580124b92271c009266d131e00488ce833700240cd44c1801249b209bc009026d00b6004802c896f002431244af895e09dc7e144afa14609ec7d8445f81ea117c648926889531b7c2c1850e89470024390868d2b95128601a83dc89071bfca7a445b8ed61b2a0f8c1b503e1009e3c38026830f169c0c344558f6a383a228c5e52b25093e01d824e889f3034a33402b8ac200aa177c15b05dd113601d8bb288971784427415d82ba141a1f4c6af08b5013e02783e88893002415081492689100e3c384c087ef1e14ac8427d84fa14821fac5bb16450fce33295be87c71cac37443d987020ce471343d78f3253821e6c79925910f1e1e383cd06a20f5a1e6c3cd07af188c37443cd8c3e) (ReplayFast.packedGroup 6 0x13c2f28d008103013c2f285e3088e3472028c5611bbd00660438001037a17840d785e30de602047088019028e14e42894019810e0004a1c86f31e8a013c7c981431ce63d2472280e90e6a00dcaa892910fc6032c3798f490286391439a8f931ce6013c043800128723d1407495510f86219401b81d7010238447bb8f3d078a17942f394250e563ce42a081e909da3b84a0f8d0d00a20062040c087000250e43798f4502de14e472280e90062144404083c5009e06f40d78147021e3e4c3e192911ce621943f181d70f360144065cabb00aa08b444a405180a21e942888087000250e43798f450bce509479c81e900b6032a0b7c087000250e43798f45009e06f42f085e50ee6179c7a4816f1c8a003ca128f390a820f0ca0f81430ea20cc47708f03100e0bb4420886d1d3a07a430883170ace35321e1c6f31e92021c00094391e8a179ca128f390a82013c2f085e50e56347c1e18d170ace1a821e1c773203611045658f4082df013c3798f490e6a1794043800128723d142f3816f284a3ce42a08d1682df041c3798f49037a17842f281af157601540b783c30abe051c03d8f93086208b473943c38de63d2455d816f03de015402787650ee61c3439683c31f2639ca040c08301021702250d4391eb50d86027808700022a34167d4391ef1096e54b82cf099108e671185e30bce119c11c4259810e000473e8da31c5d0906027817e831f021ca89800082a3185437540cb9dc21e8c74e404f8eba021c00094390942032c02786f302a21b4455d805503de1dec73e8e730a3a00e430f415184b6032c0c7875c809f032c043800104b610540a88535009e1ea20a8c0cb0eba096c0a8816f15761b440c7cf931ccd05be20a84270d290546065875d1f263a02065c15104b605bc770818f1c22032c55d825900aa08b431481ef27e61c3441b416f8482021c00080cb1576054412c8055045a18a40f785cf2872096c0b785351afa1c3437686570db222847778ef30d3e1e743084259810e000420a86950a6a0f9a0a8c0cb15760f3c0a884152a82109c26a41518196015455d822d031e079c2508087000250e40a88f890a3a0d845634151879e032c02a8abb045a18a40f784a1006e1cd41f08ac710661e7c12c86550e1a1aec9f9818f0482096c702827f0bae3ae2065c4a1006e090404380010b9e1d74a1c825b0bce1cac8e786d102de1ba42888eef1de61cf406586cd0c560924a128e4302a21054a75418f831e0902250c241010e00042e7875d04b638dc3688e3a84831284120877b010e00043d686cf06221b643b686ed0a6a3c6a3d6c0870002551471b476d894200ec1208055157608b431481ef0f16096c76e8f290eda3cb49f9851d084e1c345da83e08943090455d81ef00aa1dec3c5825b010e00047338e7d09423a0428b87ad0a6a39cc01c84270c3f189c1f088330f3e4fcc386861e8f5b1dec12d87a99cce1b6437642418eba1dec12086d10d9d090604380010f5214d429c85110bce50943ae877b0f16096c7178e531c8e393c71d8e45083200ec31583e110621e7430882411c651ea63ae872b0ef6096ca0f86cf028638ea3d2c087000214d47a44241848218ec3fd47a38482526a3c5c087287200023bdcf930ebb06f40d781470eba096c76c86d9010e2cc4000425b8eba096c18483070ef639ac3c1cb5d2a111dee7c981431c5d128604380010bc2178ca848e37001e14e42898df884b70b8c3ae877b04b63bfc7c986ce84b71deca8e877b06160b8c043800109422aec7c9943900aa096c73e85170e9a39dc0438001287239f428b81ef0bca179c9498e5b2a1639cc30a84150072189c1f086e910661c343cf8657044e000a3a6c4210e991bce04386f3000112865ae830b05c6021c00085e72872473c395825b1cfa144429a86e91ce6063c6fc8249284a390c73b8415088207a473d886b08ea20d4250418f810e00042f085e3031e17423bdc75d010e00043b6877b1c7a38dc3c58e2f2872473c3958e531c9e144429a86e91c8a00ec31582e30bce0924a128e430d3e10543c1478b96ba38da3c1d32b03d11dee04385cf00011db6720875d02863bfa218c5e10bca10c412e83a7874e304a3aec75d16ba0cdc0de875d1ece1db21cece7d0a820e723aec3370ee606f43ae83310db2021c00081af18561bb23aec337037a06bc3ae81468edb06bc0a3475d866e021c00092610b9e54d473383011cdd1d4678181bd0ee60cc477082ed1e6a30723a7ce7d253e38ba3a6c5410c2220fca3a473d9dc20c2c72246a59ba200b234fce4706163b8a34ad5410bca179ca858f388c3f08c432b46118a824afa2ebc68505261a522e0cf3d2a663b022d1c56d0ac6363a2bac5e50bc63b9ca918f6a815f55dc9d680ae8a4b1c34a2b44d5aa963d7a218c5e10bca09745fe43e3801e387a1e1c03714d90e262b28ddc86c3388c1428e80836f073c2b186f50c11054677785411dc5021e1b08151010e165c0d781b70bc60b9ca0684d482a305441b0c3c3071213542cb81b7282505462f080871a0a0d846ad838102a2178c6df85e71e5215d4a8a8f2286c317840438361071b32cc1638ab286c30e243b68821078505462f080872a5a10c46ad8d050bca36f41f18381071a371c37a878d02a2209429283ba82a317842f18dbf02a21cdc2f38da90382175c40c889906c2))) (q (q (ReplayFast.packedGroup 6 0x41e000929a81fb00046ed40f380024f4a074c001285d032e00080fc818b000427340af80024b02030c00100c102a600088c6810f0004390408180024b2a02ac00101e5013e000877c809b00040e14039874e2ff200cc1d11b0e051a007c0010d12128a003d43505cd001630a86db066a4ee49c34001819600042f380070072003ca128019000a11d401a85e32a2a013c0268e771d02096473c83dd0a82020c23f88310f3a20ec1fd860b08a5013e00387828003179c0038039001e509400c800508ea00d4027862b0002391c20b83df10721f9c1428f8c80030064002803908ea013c00082851079000604380011b4600643158005007211d401a804f01960f7c41c87e71f1a0a242e78f2d0a2a3ca201cc007003200e402a8df52a3e388a02ac007000a006402785e71eee0154a1280811c92391c233841708fe02a458f8f1f107220cc3f3886304b63e32054c0070189020604380010bc61784288851280ab14440038087000217842f185131c6d0136003801904b214547404039800a127c00c804d010200e455d8ec9045a015201cc0050032179ca128039082e108c7af40398bce509404380011eee020401c8da3003200ec01e804f0eee35d4a2188310ffe02a47ad82291d42078403182ed037a0c5460e80af1dc502a604080190076510c41887ff0f3a021c0008f770072368c0548f6b01d23a943088f6e81d3021c0008da31eee3dac01e804f0eee078403182ed037a0c5460e8ee7015f03dc35240a98102006401d9443106220ec3ce804f08f609d404380011eee00e40c5803d000a119c23f80a9158a02bc9448e8c815f0064040804f08f609d47bb80390eee07040de927f010e00040c59562807300643158007000a013c2f38e371c92509423380391c8d020600380190102189c55d80af018b52d471740af810e00040c580871ea20002040cf77000e001424f8019010e00040408abb1c6e54240f78ec91b4608e473c83db10621e7405780c508fe0fec1ce8e80815f0064002849f01022aec76480072a1208e41ed88330f3e07bc71b8e810466050c7354081800a00642f394250102105c07440818bce50947bb803d000e001400c804f0eee020417681bd062a02bc11c8e771cf238bc12c83db08fe20c43ff883b183a2b147338e6301ee02342a340af837a090c3bb81c125b649fa040c5e7284a02bc04080e9a96a39da057d4b51cbd02067bb8b5d000a006411c8e7907b64ae4054404d800e37d40268df916ba3d9a026c007000a006402780870bc6179c3159515009a385ca1284671c2600e6057883d2aee105c23f883310c6096a003d517000e03a400c851d020e032c01c8005009e021c000808108ea119c70b94b51ea208e40b388672885020602780190072001c074851d019654dc1ee4007800e545c0874007835e179c083942501960014043800128723d6c23f818f10621e7441d80070102075c77740078c1e1834003418f835e032c00c803907ba14440c741d781ce179c08394251eb6032c002804f0f3a1ffc05482eb1d560c54176410f810e043c00041af800a0064043800108ce545c087d4391ed502063ce85e7020e509404080cb000a17942f182e32a463d6ca8a857501523aac03187a31e2208d45ae8e7c800f114c00383fc820f2aec0eb80818196006401c8087000217842f1810701022aec31383e10a22172a040c1070102032c00c8039021e0f74417851d010e0004a1c8f88821f00142f085e70472091c43481af0cc6043a11cc0050032119c2f185e72a2a39e2087c10f000a17842f285e70626541c77841af800a17842f38a66821f006400284750471041e0878b5d020d043e419879f0196001400c8abb03de189ca6e410790721f2404080190072041c0278087000250e473e851d0e9d032e00c80050bca179c0654081800a00642f285e70102032e20a84170846542c7af4081810e000402780191aea1444a894005800a032c20a80808197001400c804f01963df42208abb0c4e1e2c7c48a8d010e0004729800f2a12388c740818b05b9032e00280818a523df2002c0050482032c04085410f163de2002c0cb003210640438001157600146d181af1c6d001608782cf00322aec31380cb0102150420c83cf009e021c0008e7d00760b740b3818b1c6e1cd400242dd8032013c04380010bc2178c2e680bd0a2209d423d410f8032032c20c80810a820b3c0878abb010e0004a1c8055045a39f2167cabb019602042a08019079e021c00095090e6a1204419879f287201547c993171e2106be00c83cf0e6a00e4313804f010e00042f085e30ba2059c00240cb80320b3c55d84270c4e031406581af045a39dca84803907c220cc3cf93171f263c1a065c2cf1576031400c8627084e552c21b80cb045a39ec1b09508845b0064027822d1ae90b3e2f394251eb209062f384410bc2135a0d7c019010e000428a84a081030b3c0d7808104820b7422095171ed10b7600c8419009e179467a424195760b7471b800f02860f0c389824087873c2c7bb8e0885bb006431381ef08320f3c027873509024cc49478830859f006420c804f0bca33d403d8a7b175e0b7469086631576075e1188054837b018c1219380835f013c2f285e71a1905be1cd947e821f00641e780870002145439a943907c5032e00c80870002145416740818102) (ReplayFast.packedGroup 6 0x52415d8d5f0ada0b4c0ea93e5298e522c9f3869484db0dc42a7814906a2067e12580630bc5026602983c70a9e12640a4807504ea0dc4103809904da508c317868501220aec367819f05160b5c425950b278e228c0a2824a8517052424c854f05761b24a45804f0d2a1e3c145806d15a2051402646cf86a2164a2f1c24b29ea1dd42f146a788ce4032142ce61050a37fa136c68d04d915d63a0955c8a9f09d40a495788a8f015c3a1449984ea05242a7436b8d4e17721b4c36904ee0a147e0426d86d609b2169c2d32b41116e6aa8d3b0db633da175c75f08b50a1e0d786e884bb0b3c208403984ba00e213cc06b0439052614387390aea4abc0a485790d5a058c03e803d021a000c24c4149850e1ce435686cf0aea4d9406992af00060a840a4807504ea07dc175875d04320e8c3b280790a8e0bbc3b4938504f2081a3b2c79509d2043a3aec28704ea15d439c92af298e4c72175c5750e724d9406982ea8ea31a94027474f875e0acc93f80670e251cf6033822282c7006c0b14739850e54e239ac6ad054205241d787950a86013a390c00308851c4e33b822289331a5424c4369a7fa427a143c5c1050e4abc106821126ca019c0dc82a1029201d413a945f00120ea21b1c73b096d058e0088162834735cc38384b681e3068c078428784ea2cdc2e086ad0542052403a827507520e8c1b1826906d201c403b81d1098213c42a38105050e4fbc2958192850f01dc13a807507460ea414390070ddd1a5634a8705050a1c263578fed08423fe2357c4270d5d1c1638290cd08424362382c4270832438231ec1cd0c7a1d5c2ec46f386d60e8a36dc1a11b311b462d793828d9f1e6426986ca8d9b0a2c20746a58e121c1425b42cd854205241d7826906d20b32350d2d70d411a2e345804e8d4312f4aab469f8e461ca40274697a586346212cc1d104b10a1e1508149055209a414342d785ae0a1480e9001083e404a34ad3db050a1a3e87c90d50836437a32bc03d0ae1195653182b28c9b1a1425b4207840e3ed413d90a688ab11543744637942a2a0c2038a7c8c5f0da404a8f468c4b0da4026461fa7ea135a03ac07506e309d459b406d80da0dc230bc09101b9184630891d108424712308c419084e476a307c0570d310ca632183288c1b07fc3da80f30656182e02b84b68a2703342e642cd898201320b1c01d0a8d01d60b1807504ea48cc0b1807504ea1a5c910427985a60b341894185830a05f4026416382c615d413c4499859a189223fc1d11145058e2ba816285eb0bd425b428789820902141c49d09b5058e13b828300ea0ebc13a8c8b02c652dc89c8499251a44d428992af278e44dc1438f130d8e3bac20b847f05a62a6a143c6bb251a44d401d94b7227208dc317841b050e119c23680bd227644fc26b85c90c03096c3764513850609dc0b18499251a44d403a8c8b04ea136477585131e260afc20b9425226d144e21282be89330a0c0b1807504ea48cc13a807b28410d2651f86672af10a2611f9386850f189c24c4279869209e41438fa480eb144c03a827505120274a3e85e78c0217860a2813d03850a26289807504ea178413c82871f4a37dc14445e18a2601d413a8e6d1f5209ec144909c8baf051409e804c8a9f01ec51f42c58c4e2a0416245138a26153c03a45138a26175c13b82831f0a18348a0451385060a142eb827502c6508c00983eb1fbe3fac28982ba8513508c04882888baf01ec2ac454f84ea092451f4513884e153a03ac57500ea182c2f0909d04f63ea4289928d217e09d4abc82bb0d821b1c86285d7082e4302289c60b0bc21564865824b00c6144a03ac5590c1e182c2f085592196092c03a851384ea55e42f0860b1cda156428985e30bce431a305c6110c16178413b8163251a44d413a957905761b043638eeb0bae105c89b46118c161564307c6672a85183613b8163251a44d415d842722790aee16982bb14c1182e13a85592af209dc2f0824b00c6450475e85130bc609dc89e85e78e26357a2f2c7952a4e1b2a2f1c6650f2a4c045e48677044917861d885128baf00f4a12954d0175173e0e180ba8b8309d434d45938a8653d22bac27506b1156613a8a3e8a27144c1418279050e426c7c28fa68a9f561c76d45298a8a013207bc0f70059144e85a8277050a44b47c28fce8a1714bca41400f801e177205bc3c7016e13b626087c489cf05842c844d5858229a2264c76f0b25128e1638a9e894342ec1149104890329841608a2a88f703cc17d4453945612c45e7443387560694027443182be00b2216c42d061e0c0c81f442da09e0c2c8ad43fd86160c3c8af43fb98d23154626856318a10f8e0af83dd82b600b21e2d4d9095a130c5f843718a9e346a0bbc045027604fc0e18371017205dc03043c3990a4872098c13102090e9e1d6812d00990d361a68d2e873b09a40af939924fd0dc61e381c3008a13c405c436183aa0c56097814680d701ac033804c85d709d430040598c560162173c09500990b765df8ba3068205fa000c0010c6d0b3e000868e8517000430b428980021ce2135c0010865096e000828a84b3000432640578002015a120c00108590026000800884730004135423380025722116c00106e107be000850a83af00042ac4155800205520e1c0012b3d07060009310835f00048f1418f80024d9a087c0012891)) (q (ReplayFast.packedGroup 6 0x15c3494283886e0a0a3a8c3ad0ea11ffe237901683d73e3401b81ea8d7f1afca1447d784c61f5a3fdcc8b262624aa3fcc6130cdd00de01980371f351fde5598da9096637123f9cc610416317a3f8cec72b36527a3f6d0c9046e47c23f3c1ad03211f6e7388c6a8fb3085c27941c9a5e607223ebc219096d0cbe352832e8fab1f54188830720891f568b2830b20bd1f4691a8c1724251b8e29185151f3e11bc83846e1808e2dea0f4d1f9242645c48a4920f03d2387445841978c4e065a312d0eb22f60c2c83a4197832e0f82236c62508da435c2388faa88db11b42378fb68c4b3ebc867847921d1109639180570bb906a60d48190858b109416244338f2a10ca28ec12d2b0507e628e81f8818f06ac0634603878e180a13fc27f182114261e3850882ab07440aa43c3893e0f0a2f3c3910bcd17e63b0862486d71aa41b540058dc6001215ec5b50579131ea3085f8871f16fc1c744a1878e131a117c22f09410d9e37083668f970a3c793439d81a60e7221ac43526c1093e023824e8c5f0a4c31745a5887255c20e4c1ff0b4904960928b9c82130e7c0844133839204ca1c7c38f26d91f1e02388ba8f8b541c5f247c396fe0b6452647bba33646b423391b289c70f1c29884e30c8d1db62d8876d16c11ede77b892e8f674a9c10c895885eb0374026415b82b60bd23d6c1d1265e13b23d4d5032a4502560488095020d002e0058a31058e2e5a240c2d909011666009859880eb01d40f0832c8b0f0f0c915901508de481a1e1c3c30b0d1e963d28345016e2fa23d2c0b717511e8e10c928a8f3b42dc56391968f0308dc8db453f8f022152197c32f0a7d1e6e19c95f08f171db45b685b916c11566a798be485eb0f1c17a837a883b03fc02641898ab251fc5ea40bb831202ec876830322f902ee05d830322ee105c8b74189883a0624181916b083245d220ec0bb084610741819166845f08bc3da43898712378a3c1c00728fd128625087b48efb2ba41cd8bda82bf008c0af950c8ef72ea41ca8bea8eef04bc9c2877503ad1dce6788d6f1aa235c40d08d368edb16ec2df8de48ecb2ef460a8bb1182606845e3475d870e1ce63c393ba8e4b1e1ca9792ec88b7116c6cd471b88323c7217ac26705ea0de2379c6ef1ab21ba2153c2011e5e39541d582a68db704dc2aa45b18bd22d8c2d840518ace15b402846cf96560e6c67e45b1822616bc2d88b5a8d4f1e1459485f28b0f161c90086a68d4731541a28c388d2b2cdc12541a38346013a33dc56d0e3600822f7c5ef187d19de6228c368ce30e54ac6462583c21da435280a8894308a4734436786ce0be20ecc1d90941151e0ac85468c0b14042e540b7868602da2f7c39b15f517b63c6878718ed151e0da81f102ae151a2f3c39507262c4a2e0c347067e310a10fc1ff043e16963da86768b0f481c9008ff68ab32f6c5ea85b715d113260da84c8895f0e441cc8b38869316cc1a4447786f6056c23d83768407080c100415d805a3bb40ae44699a92110a15dcbad05763eaa214c467201d0f6e17d8ec2878711dc23484731fdd0e8e0f68dbf1b6616945aa41ed8bda07b21b4c1af0dcd0d262df8af085e70f0c1a482f323ee107c909434998f21074214433188f211d47bf427b9ace09ec6b743258846109c7c141d783ae4ec425b42dd8c4e065c1ed42d788464a9215dcbad15910a163568b7084f7158c6b542078756013207ecbbf01f90156260802d00aa051a05dc0bb083a108c8664189a1ba4342015cbaf17462e345d8802b175505065e98bd10ab62f5207ec2dd016f0d1c0bf4047808e170203ac6a50661011e02386c10d8a0f1c03a8275016e062407e86670cc6196c0a0820726ca4abc0d981b901ae47d430683310ed254fa0a0c6c10bde0d4c0a0821702aa0ea213bc6a52735062605b80470d821b141e3807504ea03f4333865b040e4d9495781b301ae47d40c4826d8372161a103c0470d8a02dc1d786c1078e03f432d82d681fb02dc02386c10d8a0f1c03a8275040e03f49b292af0372035c31d933923ea18342f38604840f02dc023820704864aba103c047078e197434284b7008e1b1405b83af0d8206ba07ec6850de60ebc362873501fa19c205bc0b7008e09d41038ae71b4e0a1413b827b1bed081e0238275147e19941a480b70d8a1b1c6d382bb064a081ca70826c864b4a74a1142bb84ea011c6d38349057602dc3638325040e12bc2118368864b011c13a8a3f0cba1b0436283c705af1a140d784b683130c941d140b7808e1b0413a80b7244228fa05bc0470d820f1c03a82750312374446a8559028a02da0c4c07505ae0624a8042d7808e092402386670cca1b1c03a92e129fa09b47c286c104ea02dc6d3954d089e0b5a2f7c1b9250a0ada2f3c7950e4a10cc1d145e3807a01f205bc03d016d15666fd80770981153e352833489331cfc39d867a864b13a4040832506f90dc65e3873318290d8e274837c85af56a48a842398e761cfc2f7410382064a9a0c1c639276102061d5804f01020d8a0bdc7750376155a0a4c73b06f902ee86a841721bd011e02381490ab102663128238808f09d404c807509320524023928d25c200f40bd95010176531c0c1818901120e9c35185e715a1011e13a804701310b4e7ca846d1ee90a2e7b0846d1ea509b615d8d5f0ada0b4a04cc27504da0dc404c854f0932) (q (ReplayFast.packedGroup 6 0x3bd20b0c5d10a5649d40b084f30ed21dbca3587fa800f0af40038b5516da169c5b440f5a5aa03d21eec37510060f7212eca27146228dc51e8a3b04ba1bdc0e785d8880b1644273858d012e10142304895875a22bc07e8efc8ff7013c323857c8b6b16d460a47b385b223e227fca250582296a098c0b50166151401684ff02611c3e1638c7e8d13183413b4095812a13ba0aec5cb0baa02cc0ae467b8dbe14c2235c2a90c2d10a6214846a8cbf150c396865f0bb919365d28387176d17c60cc91ed1fd247ac8f0870f20b913a68df8fdb08f2466a183c89919050af615e84e886030c0418343918722311227ec5c709f90ab61e385f083cb1a2415640f783ca03da311c1e30c990576311815c833f19940cf400187560002306c1e50c190be61a2867a82431ecc65a41198242046401640ff85f603fc17c40b1816231823f9c8c32b361fea105c20b0fe50ab615695ae90c7225443193a4841723f410584bd14a923f652984bf18e113ae22484eb24fd22663b0889890cf01e43d6425790ce42d209bc6db026e095a1e1c597078523ee17d82f929ca2b9217bd32900f2148207dc0fb05ed13a6af184e891ef06fc3bc884a91eb2ae416f8dcc8a331a4ca5f94bb0be24d34301410d80c60432193d28319320c9a17ec63f0a32212a05cc29f0172539492a82fc8977300425d48f3a72e0e92478c20f09e523be38192fc91db13cc11248eb8e5619b224bc49706a5184647384b181a20ebc25840df8c22037c8e648e99be6185470a48e786a252c219aca9905be35b218cc293066a0e9201bc0370631032ea36821d0552032c27948e585660adc14a819091bf0eac17b48dd84c2229a247c065086e123a12bc76104ad16ee835830b22e10c667a587dd24f616ec185916922560c647e348dba91a0a7a46cc42708323d9246bc6b729cd23563a8835291a31294a4848cf91ae29ba465c4a1272e229a2bbc577270913a66e485a91bdd0cd6274833505e20df2464c0a7158e51f2459cbdb11662f52453c449056112ee4539253097e12ec55140f581ea0a7a463caf5014228ea2d0cb6f191112c659284b085b7168416c82db1549230e6458ec7125522d606c82248d430b7c53b45a194560b7c5eb44b1a97652fc45a87128747231494b949083db07b42d083a2892f1a9444f4327892e125406c8a7885eb01ac19382f4894b322c9e384a119da0ac21b2c4b10d4212920c8c1b30356064219ac1b106ca0cd245fca9d05be360245ec44924fd22ee97e87750ed9024e0498eec916b109437448af87560a022c3ca7505be33e2252c587157a1294aab463f81aa18fa454c0670935229e60092591ad9227e6698352913b15ac2ae8dec84af22642aa418184ae427a0bcc18102f201322ddd0631f360c64819446ba40611ac7fc41c9839208821fac3f50b7a16ec5f543f595ee16e457543a383da0fd41d1489ba9824a5c1a9476d825e15543b0889a83af07fc93587b50aae1d840eb45a1874616842dd8b688b1f05642c741138eda044a44dc7690ee2068a1c4c3890abd22663b487710eea068a192c0a7064a014a44ac6832ad90e2602883888b9b3ed486a846f21cd14369d285cd07850c3602b812516d64ac205bc0b70a190c06180830d1cc9223e1e887b691172f545e08bdb0e8e2ba2444c3af147d06263be818890ab28b422984c317c910262d884091b91099e444817f06823382057c0af04ce2152444c339068a353a443cd37068235ba442c0472b81220e35288d08f371e6c44142e781220b9a441c17f0682337242ac0af10a90266ad7809890db011c613483f95320b1c64f43079cd20c1c76b483d872a3052346c84b107e0364208436f86de1a32051d59b0b95027e0518aeb013e28b2367c83d0d9d114e25c84b5146d0f161e2845290c7024c02644fd89fa36923e2c86d0f89070e0e180b88903120444147d98d5a1f620a0c8630281099e13384b6910728a4515487f8d5a131a43ecc13068a2ec2436d5071de228da435d19b117a42ea2e0c5c1162921a629c884e8d1b1a343a14867958e461a036c06d0939114e2298bd490cb04bc6fe93b10445218e4318c030aba2fe2431c5610ace2fd212ecebf1475029631c825c814702940518a0e90c32f3442cca2b097a2f5242ad3c1096d1ebe31d87ae90a724ac26b484f8e4e21360d786ec8aa34a5c93585510aa6190caa340ff81fe0dea420c771282120fe28c849484d30ddc1bc826907b920de39481af106d20f61ca83931699206e640842324b516566728ccf19f9161e25f88b487870f0c2c3859510350fd61fa8b6083a7074c596839b1a1520de3a1869e8c432ccc69186211a59074e1c981d2885311d421448338faa432a2cac479168506a60d881a882c305842ca483186223e3220ece9b193103ee07d841c905f1aa4323481da8424a2c51f47058ed236ba347c7050d1d20363cb8c1e8d0f08a488a445d8d0e1172103d1550db203fc07d820705f11fde40690ec8d1725240d746878d0e1a2a258c4b10fed206e7f8847123f512c696b8ab5096236aa407c23b046a43c23ffd2090ffe48b2389d5b70d25043e08787128f031e0485b480d917a4812405c3ad0e02015a212c7290849075e9ba81d6900f57e4403919d0832469a403c421084e464a01bc03b006d20162da8b4c8ff31fe4349428d851a08dc114910c9003) (ReplayFast.packedGroup 6 0x13d400340f381e60dbc02743b38a0600b21cbc4f1028d0cee33686ed0e4e1a2a18fc33b164d07c63d285588127024c35c4097893a025c18f81f086d707840ef801f12490cc6ad9833086cf0784037802c866331d42de8b0c863f162c231426f8bce09ba18cc00305e509be13785ee860b10b418243138faa3cfc419430d91662e9a180c4c109de051a17bd50b27ce1c1c97e402b80562e9a177cbe90aca2f82065c0cb046e08c484b42dd808e0fea082c1b9020a18fa16ac7b309fd06662e38198858b1e142fa42bd828a04f401e81c2856b008c27c86da855f37f434b42a7808e570a144c07b04450a0e10693f484df0e5c25742698f8e55e41d7804e84cb0cc471284731c31097646f847a84530adc06b82288447088c01b83c71b2a1bb444494c70849095e9b2873d056508a61348654844700dc110cd950dd1077601b869a834722d424e41318e1e29da092c4290ffd03d693284e4813738c404d40e58742174205cc76d0cf6068a01bc07b01ca00dc05c807300f20494331829d05260f1c3498e3111221a0429080f5055a034207ac0f50379049607281252b8a19b2092c0e50872110405c843f006e0a4c14c8275082a0f1c33686910cb61b1436084b70aee04c410f82ed01fa0774957803904ba04948d9421f8d12220a0eec51101fa06bc3ce81bf09361f12098c3c7096e08bc0d740e5817204c401b807901ca0a7414983c7297652fc71885210e4221440a381ab0c060342098c0370262549c072807901720a7414983c71c62148438981dd290e14e417b41dd878e136c14181ab0de2051a07ac009117a0e9417780f482c3203c3c0413181ca52c2078c0f105a9039601b80b9053a0a4c14c837f078e1a4407283a12b8a0584441801f0b2604c40cdc11d0ddd058603985f920364d449f98277044504c63b280fd03a200640a38597037204bc098947f26ca0494189413181fa4b3c3b240e5806e02e414983c7074a039474a901b00e601e4374939708624bea07ac3ab056a088c0d981ab037218541be9267028d039605c8037074a0eac34883c70d861b24300865f050d00de01b88eb006e0f1c34880e4806f18440a18691017200dc14e83c701ea3a540988b6b0dde520c3ca92fd0d9651e43558c3a826304c43ca86e50a9104c60e886e927e60d4c27d86d7092e0eb4096807300f2218c20e846904dd03d634880b9006e0e8414e83c70d921b0c07a81310c02520c1d78053087a029c00585230a2a3932098c723069e1774372854726ee171c41b8743075e087c21b8208824b1edc25e840c806f12c41e38691006e04f403981310f2a04942a486cb0dca3974a3c4131878e02e4149803700f20bac74a86e926a20e941a9831905de0a1445e8288806f02e4ae286910d760cdc14e829305320dfc13a8415078e127c36486c3099e03d4386834f0e460e949638355075602042e880072a2a1804027862d0a221cbc1b38143087a14f42708131033642040b08ac7006d066e3c18bb08263001c2e8819b0c6e18840e686a70261066e840823702c3435c23682dc823f000c27140cba1f608a489440b980f6066c92280cb02c21c4c08e811f017105860b080790336491406583c710ce02e61e394bb297e1a4ca5885190c46202c05c93408337032c06841858a2a40a20b0c6110197058406586630ddd032e0b080cb0d220f1c2c986ee82c3032c1e3816110a20614333865b0cc61b143608531035e06d40d682551129061603d83c70d2205841f2852f0a6a032c2c986e90daa10149f9935112f22144288886704ee10d400380fd263a46948df91bb238645843a6910682c301ec0b04175a322461c8c58fcf220218c41624161878e032c0b0865b0cc61b143608531035e06b40dd82af112905861e380cb00e614443488275082a164c374935127e6491413b80fd0446058400f87210da61b24361825b01020c04326416184ae42d411b9190819701ec065415d858e32c2065c143019503d623086e881971a441e380e5019603d437786ed16d6066c3ca815d0d9651e4355912700e6104a0aec6ed0daa1bbc3ca86c309a6180426781f1035a01e40398d2702ba065207ac3c70d2203940658337079a03d439187950bba1b941b585470a92127c26781d1069e0f249968d27265e09540ca809d053602d42cb8201098210dc34f818504121cbc06181ff02c205d45f88c15146e2f940ce8ed482eb073c0ba419d907a2ec20bac6a703ba28f20b0c161033a073c0e583b915122b3456d874502ea0c7a0cec19d05b21ce456d4161876605840ce839505b22b6a0cec6a705b22a3c5618ad515a62ae418f8793088e0674409416182621a9c16c8a7c82630b6454140f58dd24fcc1a981d100f201cc098850881cb1cac37486c50d821b5446a40cbab8a032c37686d50dde1e5434883c70336520c2ea924500f204f41f68405000e0a9c12d81af0d560c32065d5c50d220f1c7c9807900e6051409e80e50f2a1774372836b069e1524267843d086e03d410494ab28d6070c47d829f02c2032c29e40e5827a05142888691078e1ba49a893f3092e0d4c36b86d508c21c7c11094ab050a1d449de84f303860a04072802324ea4e942e88007250617c413282bc88c31b5436486c311a90d261a485b515ed0af614087c523cd09963f68a1f04ca272c2b19511247a43bc83b90150c96))))) (q (q (q (ReplayFast.packedGroup 6 0x2440f240e9818a074409e82410756087a062c0a303a201ac09e824106a2055c1d583c7074224dc99788c1016a06544bb959b01ba063c26685cb0a560412051c6d9014502962a08acc814707440358351115a0bec14484288113022460a85a717c902262cd859e80d7050c08a8157075607441e3806b0146006c0838155011249741d080a50b021c040de94f52af102961d58157020e01ac0e881150236028c044925d07420f1c31f801b02aa029408e80c501d2069411c833a81d3057c76186dd0725031698092fb02bd02960e883ab02ae0454051806b011a024412c40a3878e0312035c18d0146046c08a8157075607441e38581074e01ac224863f0c2e06f4980942c8147063408e811b022a055c1d581d1078e10bc31f80e908fe130493080a306f203ac4bb8803099a1dac98080a5077110be1e38157031a10cc930842e886710cc930837888670694980442f82ae0f1c051837917f64c0424c84d887270f1c3e384332af10df6103837c8603000c6fe42f5a7c622da176c265167a0e045964265870a0e4c673410fa602549c0874225835606e4198421f837200f42e740bfa7ce0bca049c8c52852089203cc0790cca060c36286c1050d01e613282890126099432d80370d8e1b1436083c7087e01cc03c95c5043e04b451f861b0d061a1434084eb0012180c069869d0dc202fc0d583010a19024e13280370d8e0bd40238663078e10fc21c82ed00e6207451f86e10b8209b40aa94290fa6024a17ac28904c90a9e14988e484cb1b141e386c104ca1a440c181af0a6e0a1a135caa7153e158c55142658d32060c36386c50d820f1c309861b0d061a1402b93790e021bfc3d7842f0d1a166406e881c830751c4153803704ca1b1c36281ad250e014c0df83af0d82029c0c1849b089e3d5c20c848083071694153803704ca1b1c0dd86c1078e05ec0c1853109ee09ac17a42a7875e28fc132c6c70d8a06b49438053075e199c3328265008e2214153856d1859099632e86650cce1b1c36286c1078e14c41328053291609240538f0d08e210647ab84510b4911c61d6879a84cb0f1c32e85310cca199c36386c5035a4a1c02981bb075606fc1d687750d82113c24d88f704d6029c21185a500ca155427b85050a02176c2e582650ee509ae31c83eb07ce004494a841109ee06e40dd826b109511b621c935e888f018c2f14435806e19ba217c6130d0a095a1fdc185165d0bd61fd80a6836b06d43f3427985ea09e21ecc03d031d00ce0198eb5086907969c481e5009d01b60dc806c866300fc0a3415582760552114c02309d906161148523030908a686985172045070635b92831d8e49fa0b8c437118905ae2fe85ff0f32136207fc4d7079a136200bc017160e0cc458683d9161e571458080ff1622521c2368b03045205ac0b8855d16121bfca6081c1088d05ae1148a1107b22c3c00b8b0706622c3407f8b1102d62c1406494870b2e11b4421884510ae22ac24487550eb21d14589422987b22c3c00b8b0706622c3407f8b1102d62c14ae28b0107de0fc423d40ff9606284407f8b05002e2c1c1988b0d07b22c3cae28b01092e15ac3e3890907a211cc2388171085e56941f8864915c62c2409793851bfa4ec41f3876915fa0d0403b8807058e517c57c83a9055e08a2238c473002e2c1c1988b0d07b22c3cae28b0107a203fc582856b108a21bc23883f116123464a2d84e10b2e149a238c8490f822114455884310ae284407f8b050192005c5838331161a0f6458795c51602125c24284890eaa1d6c3ac81cb01c611c423b83b10e962c4a23bc8471172005c5838331161a0f6458795c5160215ac38c4473802e2c1c1988b0d07b22c3cae28a1101fe4f1c25194c700d103fe00b8b0706622c341ec958f161d005e508801705be2c3a00bc01716222c4c236847301fe1d843cc8b0d04de11dca3f8b09275e50ea07fc01714220b1c57c83af0f8e0a1a00bca11058e2be41d780170f8e24243ca83510cca2f2466193010b26096c1d4868501fd11b624f83d708d911de2b18476866317a42368a11039a17a423b85690ab6159c5888b0916020edc09792d307de2c140648b1306621e146dd85f30eb22234455826f0e9111de50895d7096628440e68b13058a225c41683d9161e0ebc5898477095e2c4223bc01716261f1c48487950cca0d441f98769160616cc0138aff0b261a141d48476896728443e384b316220d3c3808017058e4d2457c44b39422073458982c5112e20b4257c02115f50f6616f8a1081ff2bec57e87c701fe11dc1ec8afe89471f1c16382b715f1111e508844b2bad07063b7872f0b2e284425184d1160a0324581849f0dfe1e5c3e384e10382160c58584470af6220442e848507de14acac044a38f8e1e5c66385fb2ade06b40e0852b0dd9125e2568a1088f70edc5844473868a2bea236cb0d160612f450840cf806a033c9e244698036004c95e44638f8e22f451f4461892a126c0dc88628713199c33280510d8e0f5a028c3890abe014444e44358066495a112d49111520892218cd6d153212cc6b2442d96ce1fda1fdc3af07f61202214c015003a01f206ec05f01b9107658d82c71431104e2058556881b171c97944058946328a1fdc88f00150fb65e68bc115d228ac1c78bda802f011c00b8ae287cb4aa49559368877312743f987f086df) (ReplayFast.packedGroup 6 0x26476783a502ce0ef20fec2b9022301e47184051814e080c01c80470f6a07fc3ba847900a216b473281110e56092444f41118f6a39a418b83ad075e01e40a9405180a2029a073c0a7008e094407382531f2a11e4a3b8e87007201442d640e78f6a029c14b8e87049e1f940fe8e5904a20eaca398ef901ce0c2c1d280a7006a059c1868110852f0a640dd81ad0a1d094602387b507560ebca398e291df200ac12882011da60a5c15182e918410c3e3da80a7262e014a101c203005608020dac37f036a0bb2186c0a70a46014a17dc2d915250bc60a2928685bb01e46604165808e05945bc416382c601f20d1c41903450b4603c8592856b4dec1b54015802a0ad2145c253051501b63b8806c854b1c1c209406780ce11aa0ebc1e103ad02be1e380ae851721a4a90426983c61f5a0c1c4bf094e35e2080c10103060b1c6564183955204060808885090232a41e3839504d2329c41f828b03060b1c0e582dd194232942dc82a5119a20b41669469068a4c0a0c1c101195209a46538799051620fc1ca8a61153a16e41689303068a5384ac7849f1536060c0e38a17197e2a8415295ab25e9060e981883f153a16e429f81830e622a82145cca904d2329c41f879902020e543c392c905160b1c0e582dd16323294050835a851732a42408885078e0a2c1668aa685bb0b1c63e82c71952221424083c705ba0b3465542dd858e32b465482c7107e1e6465f82dd1631060e6548799197e20fc98182f1058e060c65682dd18f90bc69818ca90f3232fc41f8a17155229d416ec34508050a2e6548269194e1e641458aa105a7170c993428b82020e541a28ca904d2329c41f87990e62169c29f81c72592285a134c101039e0b44981834505162aa41ca8021036e38344158827080a2a8444988ab06be2a7418e84f5260617a4080859728aa2a440d0826915090a2e1638cad072a008441388ab05160c72168c885090232a41e382cd8df60fca164c339150904060808a74851716cc41f4269a606329c0e7826914ea0d14a3481b71c1a20ac2028aa111260d7c6848a9c84d30b1c0808345072a06dc706863d080a32946848ca084b31aac26b4241897a29d211cc11d09d908be225861e813f027c00b94ff14410266342829307820262115c0790d95087e2aa85530c82103a103c0470f85079601e835100f906fe01e824b00f9042e359849500061acc42580d526a206ac30c861506a2139437640cfa7ea1914a14400d80620f7c41c87c9019e0034085417b82f62ae201dc03b0c52011c11b8f4b2796536a0dec03729150696240887f05b5068e2a08d7a832b06542df85b3169106564028d9a8327531c6ca86990c461a0c4688c8b0345062ea5f866a830b01e474a948b05e6009466193510a5619fa0c1c2c7163105ee1638cb882ef06cc0d5819282bf3b1c46d4151a54e183465a41498ed636946b4410786f6041c39d9266828300ac0bb408fa9320b7c16840518a3e014a022c35718f500e60a1822e805700ac14d93ce805700e401580510286014c78b8889075e000c7828421006e120201cc02b00a20eb419b948501f900ae01c872b008a0144236817b013a51c4a3e80a700a60eb49308779037e0ebc117808f0282126c015866301a100ae1d683af078a3c347748303005505061d5849f0882050408e8e4b05021c6c186408f8ece06b466885ff08d24aaa01cc05300a21d9c022809d011e11b40bd822f007216641f2885a8073023c11780530ece06b420a8441250e222401c82750291023e1d692610f6a07fc3ba889e80a3023c028876f0ece1dd40a8866504d10546047815f00a61de43b381510dd601ec33584510711057e0d687670a7217fc0dd87750a661554047805102be19943b787670eea09a20afc05300f60b72047c7b503fe050c1254051844e027413a807b258a029ca3e80510a2214e40a485ad00a6109c0af832511b20b4c04783fe82bf09d403d92c5014e0274a3e822700a214442d6805302921064299853903761dd42aa811d0b4a524c145405182861ed40ff824b00e20f1c03d92c5014e089c13a809d28fa11343f18817075a49843bc81bf0ece06b43ba815f0bfe0614028954d093603e40c1405180a61ed43ba8050830b06b43b385ff00a601c40c584c9030a3adc26e94251a320e220c5c3c7059204542ed41858ef206fc3ba84c9093a3adc0c1d2fd0b49057e03d92c5014e089c13a809d28fa11343f188170fba20ec1d692610f6a062c991815f255601fc0c184d90d2652f42e9847d0cea1c342b984571e1208ac772415f80a61ed43bc81bf0ece1dd4a70884b00a350949c2805107121c349278ee904563c320a4c5110a762322083c37527aa0bc425b8105842a220a062c79926b1028e0e8944a80d70e440358c3f070633ba035c3990ced003e051806b03a21cac0a380e9115a06e41d58207001e1f1c427400f814601ac0e8872b028e03a40ab83c7001e19643309420801f0eac00783628147074403588ad075602440a39527260206e405180e9018a1e54a7a81af0dfa188a075c185061e0c0c81d8515208103a60e883c7074224dc99780b50981031606280772841031603581d10122051c45693010372028c4c88169059a55e2051c15706f9024606280a300d604f4120815707560f1c391872901d2349c048814919b21bb4a6385dc8123)) (q (ReplayFast.packedGroup 6 0x1cd439781cb0262055c26b8be519164fd47a18261052a097c5e18387126a1b445f18bdf033215f410d811882af00ac098805d011e1ab43ca9453109904c60418beb0dc201740478a2d03961a4439a872f078e1e54575839b0a861cb4072c3370e49020e02e86e105b200ac55c808f0d221cd439783c70a861ab4660849f0f2a020c50c800f15260e1c09880e5039e121c65f88370e5904c61a18a7681cb1a4404787350e5e1c92041c1c70736101c24394870e5a165c041408f811e05ec09880e5068a055c436816d083a0f341c68e0d02ba0f240ac85c7282505b607283450f1a055caf3882711560ed40ae815f02660e320afc79905a505760ae8ab081cb039464641578dde0396047886d078e0b343db40cb8c861cb2050c2f914ed0166006822700b2028401580630652032a050c059044e055c05080e508de53ec0af40a1807a195c674846280b30034113803700b2018c03e85990bc6000c01f80e502ae11bc0af8683274a3a7c26587db0aa214540b690e10d1e068c2a08a9f0b8e02845a3416d846a18ac82a91a7100e15040fc80a1153d057e8d7823521d5055e8ce823521b103967dc82351fb9016600680630056089c30886c30d92003401b8691026a039400185990bc6055c02c87410b120a7c13982a90bad055e01b8611044e003436186910d9204d40728059028610a42f188e9053e0c4c16a82a9272a1b543a140598ed200341138f4325c2050c21493850fa223a42548059240643ac90c90750c4a48c43158419151901663e8804700b2483c8358517058207a202cc6e308de3ee47e686af00b23e82072c6c90d861fac3f78585003603940af4135805607843a88107009d03960158329009e16143f088c31bc203940e440cb8c1e1b2434d40a5878e1eb200fc2d91531003600f8289003e3e4c1138003001a04d447180cb1e6e10640a180a502ca0b6c080803d255e4a2c12f8157052606420abcf93074a0a0414640cb8196522a09ac68721c1032e113843d01964fd400f81351f26447c021813d0286055ca10809906ca0e9417894312b45055e43f92af0d5a330431786f2826b007c7c98073008605140a183c7051a04d401b826e826b151412a40cb844e00dc51f400d801a007ea94801e814b10a40d2400d8056089c118800d046e54a47d185e1007a0514001823b019602941448429031e04d4138829502ae506a09ac3c7005a229c0398100819754a447140a58842109c84691031b12443a018c1d10a110036a948231046e08ec1138003210e238c8468145001a54f40218d490a16424484b85fd2126346407085eb014900361188237044e08ec8438143203e00c4001908d11c610840238f370512189c291800d07c2032c161883517de07e42a08a8d10f6346454f8d8f0ade03841fb41078a860d4a006c47902da0032081c02b00f21a4c4488681010e52c2025d2e30db2498402581350e021ba2025c6d910124b8c9e7804b03be0f8c08340e7805620dc37740b1808e3122053c047016102761478579255d026612f88ca81070cdc39c40538b561cc441388ab0521014612f837503660bd2003c00703a6479a022c10306cd00e60ee84de8067096426f402b806601eca45802a806700ac1d781bd147d00ae019809d00563a8c1004033808a531401c8045006619243da81ff07560ebc1258a3f01a21a4401b859904e500e67c980450f6a07fc0dd83ab0ef206b41d7809914c60a24a6880390b31011602280330f6a08c40418e610546014445087e9294a39d401c800280a31ed402880330462014a041c05100661ed411880a7049e1f7c3cf805380721ed40198631014e0eb41a9852500a50146041804500661ed4118864903fe092c75d8e071cd2000c15180508107011401987b50c92029c0ff83af066e080c1258a3f000600dc080841b061e19e473a405184fe016c7824045a48a00e61d7803900f6040201cc2ff0067029c1d583af00a200cc01c808301ce0114714846f1eea527c14f8f9307623c5a022c0e701061ed41d583af0056094ca398e591da63be4151804481cf039c1d782b881cf06d401c8051053e1a1403c86928107014479981b500a23ccc01c8033014e0eac1d78e0b08de11d47908f25293e1b1c14b829e8073014401c80831e6500e601c8083875e094201cc3ab0ef21ed40ff8a63075e3b4c02382a318420d5ca398ef88067014407381fd1da6094c71483af0756527c7ba8f33008e020c14580391d0e530c13280328517039c0fe94c51da5020e02880e703fa0ebc1d58ed3293e3dd41298e2901063ccc05387b51cb23abc3dc87e5049e53147434253813a00ac72b41b5813a00ac5ae820081cf1ed41d7804705463094129828b01ce0eac14d81b484a70a2c0288252857301e414bc24701a10a2e073824d00a21ed41d78201008e027414f95e081cf0934028802b01ce011c14f87b5075e5782073c05101ce094e5ae8f3281cf1ed4151940107560ebc0fe8ef906ae325a022c30900890146073805103fb0ebc03c808e822301c403b802c80a3014407381fd0221094603c957882230804053846f0f6a0eb41d78251022201e40a983171c623c22128c0790c21044610080a708de0444a398ee480a3014407341fd96ba039a028cb5d008e500405387b50ef20a2c10180511d06093c3f287b903fa06ec1d581ad075e) (q (ReplayFast.packedGroup 6 0xb3a07cc02b04b5015e015805681ef00ac11640ed805607ba071c02b035d0336015818e819300ac451406180560182043c02b010d013e015804e809b00ac02640bb806e4a32055c0471846291c1658c52814f00ac2c093410e020f1c36c80a70c761c9c30540a7869e1c04a7a94211d5255e2047c2d914b1021601b94bf09b202fc16d405d9c7e194a01ac685006e1a62018c02b057900060188001047e00d404787c706b20aca011c0130046017201ac031011e00d4053928b01ae4abc05086ad010a0f1c27882a6814f08fc00040a18026029a028c3a100a1021600380358062239c0004007811e0004018800704be08fc9574007806e0e9401a80850ee6023c0008031014202ec05587fd025e000404780a124ca1e643af876100621ab403b823f00ba4fd41178cdb0e2e1a74227800681571d7c3b086ad047e4fd41178647015502ee1248000814300ac04786ad010a0a1a049c6910d5a0f1c12f9395255e06cc10884b701021b741b140858002023c1a8806980560f1c33287950d5a06bc2988211255e02ec1254055805652c4448869e806b00041a58031800201dc038808f078e01540aa80a10d5a00c4114805c8063023c0008071078e01540aa8167019a028403c824b03fe1f3403d8047129a25445248c471882072c01880c51bc20f341b0849f18b2316c62e85df0192157437c83f12742049c43988770f7a211c42e87ab102a1ec4071842b090a0c8404280ed006a1e849e24031808e000403d8c471492023c03883c700aa055406680a100f21f3403b8c5f098601a434282d1006101a6023800100f6311c066808f014201e43e6948b1916129426b9427040a238202ac02b011e0f1c0008055014201e40dc80770356070c066824b042201ec06d806908920aa4a4580470126311c6328017073602e61d480de812714c4479829e80ab00ac000808f019a028403c824b04221ab41e3936500aa1e641ac81af0a61015604783c7000202849b2868505a201dc2b880cd00f21f3412586ad00aa3a54000808f042201eca45807700e20f1c049812f0aae4bf49f381c1250611641d940938002023c1088227008e1ff404982f324e2113c13d842c80ab02840008079019a023c3e69365078e1a1416880f700f6522c1138047093e1b2402a87fd100e09ec43540558056023c1e3800101424d9434282d1019a01e412582110f9a01dc03d80710d5a011c0978055027e02e4018405580560b9c02a40f7849a000403d948b011e011c102888704be0a4c176881b01ee0d0469a8b3b1a8a1d1c6a540f7956e04646e340f580560744294403198c6311c9f7820518be3194a4080e506fe00c400b40cd81420004047823d255e02ee1478b36814f008c46e40a181ea029c000808f00f601dc19a84d90142008c13088bd114e1ad412180aba91602fa050c02b01ea000403d84d9066a023c0508071078e055409f813b00ee089c27780f900aa03dc1f3821f03661ff41798b5d0486336cabe84bb019a144c0f6911d22fe46d491b921f017602aa07ac02b0142029c000808f078e322c06d93f504c2083c03b813f00a902860538001011e0f1c05081d500f601c407a84d91916036c130802b00ee01520abc1d509c903d600080a1011e075405383c719a21bbc07a94e08143055c26f80a082af01ec00040a191ea0cd425d80a102ae000404782df1a0e36d46e2839512d6159c6e594f31d520ce46a341578002023c53b8aad15660e544b58567156e53cc7548156814312ec19a88f5014e000404783c702ba1a8416f8ab3072a25ac55b8ea9150e0ce403b80a101ca008c11c8a1882bb12ec19a88f5014e000404783c71a0e37141ca896b1b963aa403b80a11a8e008c19c823901ca2d5a0abc339150d028603b8071078e0174016877104c250dc453823d22aa0c12041c4c509562aaa02ec8f1098d0006000805c803f01e49ac4001810605740ab801f0002121c245864f05b202820aec1570002020c3868a2d17ca2f342b684c30ef607c20abc0370dc104c6096800881cb16dc0b740018dc200dc041870d011e00046f0933927e90006098800106aa03943cc80830e1a01e4006931d0152185497982d30dcd04c6000835501ca1b84041870d078e1a4435284290262390c99c851c8263023c35683c70dc21a443cc8751001a086436a84b68003039404786e10d5a0f1c17d825f272a0acc0d981ab0372000404786ad0dc20bec12f82b303fe1e64041870d0f5e1152072c08f0dc21e6435680830e1a28b45e68bdd039603945e1825f17d60acc25281ff02622f8c398815715b22eec12b86f70c86057402882e30636204c9c2887505de4e845f0415d97d60dfc3924157811e1ab43709395037206ac0d9825f05660f1c000c21900021cec29840018432112c195800082630acc3a08575258e0cac3a740e582622f8c0ab8a2d011e072c37087990d5a0f1c3488beb0d4a1d4439983870afa1e8c10c81b901ca0cca0abca2d0396020c3868ad917d61ccc1c387248263020c386873702622b640ea816b0b2e28b40e5875d17d504c62b98355145a023c0e58bcd0dc21e6435680830e1a0f1c10b869117d61d443a192f30dbe103c66f82ef0ce22ea2041c08300f2017208ccb591aba4f0c6e7408381062fa416c8ab68107023c1e386e1010628b45f5805d0d5a330424f80370d22) (ReplayFast.packedGroup 6 0x415407686bb013a011c15a800101920084a4590492042092c01d806320964f1c0b887eb092241342378f99038202f2076c09d0d35039623a84671f32505c826409d813a00dca3880e52092089c31a87f90d8e027c8278001020211d40b1803d1f31039607a904f006e51c482480e501da090c0008467020241340508cda81db00dc07a904f28e203945e680ed10b103d601b86c709b2187401b93f50202027ea45904900f20394827809f010f18e4247866b010e1b54042409fa0961064829409da0aa03d4825809d083e106c827953d2091027601b948b2092027404f81d50202051c16d8129078e01c403b84c109e6499446b409d81ea412c82a80370d7600ec080809d204103d608d8037078e01949f38e97000604bc1b080770256027c0128101094a036c9ca829301ea0a04823412b806e522c824812b20a9046e82a80370236412c32280030496522c1479049094a0404095c42720a5046e30a9055006e046c810948b209200ec35d94be8237415401b8579051e1284a459573020104161e38613020901d64ac807481cb41242119052819300dc053c07b0041027e26f84bb209d023e12b86850bb90086a1080210f2a28fc1e387c71b2a531c31184b71016095a010c0a7008e023c5c48b8b008e28840e5809f0042032204fc51102365084269800b000202f404f83e702ca0f442b58ff480430d7c44b882d00420fe2047c12b011e029c288811b2842011c07280c909a6002c00083e702ca005c1e8856b07360ea48e640e582560d1c04780a7008e15a463383f8814f011c05380e5040e046c24f9421008e04b45c48b8b029e05ac00b414f808e2e2c1808173170104b607280470256023c16c812d0602293a096c047029e1bd408d9421008e134c0058165002e06ec32785652495039602385ed0236127ca1085c102a204b4072812b011e0b6452781790192134c0058165002e06ec32785650e3905e60e7875281cb04b40a880470b822e245c58b81024e039400b81738016053e06481b707f1039608d849f2842011c072956b019220a426984d110e205946948b7c825b011c2e082070236127ca10814f002e04b45c5816b81ca55ac064882b09a2057c411800116fa061c5c1412d82365084023808f05b204b4ab580c9105613440af88230002292c0c38a5082a3011c5bb82d91485053e08e81d106a60c52096c5e9023628fc469800d27ea1e9a047c047011d04ae16c8a568237508403c87c72842330411041158016135a087ccb5042a054207dc1a7029d03de38884d5146d03b666883d70ce503ae35f821c81d316cc60540e789ae166400592ba81ab0ab419740cb8f32170c0bd40bf8f3629c42618266816f0b7c509408b85b2022a053c0b7017e029c1a1833916ed032652982d9170902fe5ba80b7067e029c61a40b3806e137a051c1c1075100c603c80a300621792051c0310f2a1cac05180bb006e4d6466081730d5202fc08040a38f2a1c8c02b86988063028c36180f90f2a032414487230062151c0e881ae811b02cc04640c98cae028c36386c301f20f1c064803d1baa032c1048531147d032e05186c70f2a032c9c340c98f2a49fc95780d7021d028e1e382cd1d4633a428d86c3007a195c45e819f05120792046c3c7086e00f426092bb0016045426b4085964a52fc035c5070cd601ac25b405f891a019402f406b8d02021a030c14106c1017e26b87e10bee055202ac141016a029200cc41109260322005c00b002757140ee400b801600642e4869b02da0f5a005c00b028600642e285c903a2004c02a89370c220f5c361869101cd015601e817d0199004e00c85c9001600461a886ee801700642e481d1001606e402f80d5028e046c03e8055001606e41e3805f001204040e8800b0372051c02f8019031a046c03e80f70b920354a85948b0dde003c051866500d6037a005c061003200442e4800b00fa004c02ac05501461bba02ac3c7059a1bba009c0190022004c005807d0b9255e43e3879924e6067c0d140138032004400581d10392051c09483c7005a0184009808d1ba24d94ac4401380c200642e2845f03a200440e4814702520f1c005802d0a4209841ac400b803201840e880110392051c09681b12916004c03b803d1a4e002c02a8bfb07ae19cc042942080ab17dc26c928b26ca02a414993888017006400881c903a2051c2e2804100ee03dc09685c901da522c51f800b01d203ec02a82d480c30064ac785c90e25015618f83fb01d60c0c1fe904280230f1c008801b025605e4276401983a217fc0b5876300aa035400c80650256018424e8159033100660e8816b00aa03542ff87630ebe0f1c0e081c9028e00640968129264a00f42ed802d093a02cc0468e970c2a0f6a0e4c3c7023604ec07a40d583a20f1c0dc805f01aa0e5a02ac1d10bfe1d7c51a805483870f1c03b807101e904561e3849100ca03d207bc5c50b920f1c0e8812f06c2045408d80f700be18fc10f852d0c2a1c0cada41c1825e074419880f4815b02b411541bb838e005a015c02b0bad06d601582e6835f00ac1ec41ad805609e2087c02b021d0696015846081e700ac07940fb805603ea0d1c02b06d102560158094833300ac4314179805605e20c8c02b106d063e015880082f700ac22e416f805610920b6c02b0c010576015828682ab00ac36641198056)))) (q (q (ReplayFast.packedGroup 6 0x1ad42ee40f1801e1652076c37f0b2a4ef404940b7816e286a06aca5f19360b1c54a40cd9a5e098406a40bd8562210415940918b621e2c066408981b24f42039c0ed00e6002c04840738b2e03b405e85b301e2022451b81cb078e2ec407a87570e5e0dc49be84fd1b5e003c023860910b60f2c03985da81eb03c405e85b3033a279451b81cb01ea21f439240f58b6600bc07b40f1801603b205ec0ed001603b42cb8089147a305425e82e11832305451e83c707960f241bf82c717421ab405e94f300420cdc6e880b5047102f605e8c090796158c018804681db03d41a480ed15ee169c0788aee81db03d42df85a901da303a07ac3f515da16fc5ff40ed869203b4078ca0f02be0b7c57940ed869216fc51e815f05be3062074c0370041039630d86152a8e075a01ec1d1265e00f2070c0210f8e330c00b40bd82b202f206cc14303360474adb83c705a21a4a061c4b9030500a625a8240802b00a400a40978696041204ac3c707b9023e0f180948117186c36c827680ff21840478854808f253c03f8c13008e002c57a40479476059c0238b8918360e6c5f488c703e61ab404580d301ae06e40618787147601fc609893f2b8a2f6425c86ef09de4ca419b87be81174e5493f8097179501fe60d878500fe2bd41cd8a3b01e22fa203fc94f01c2306c49f80d914762fa404586ad00fe1c5407e8217026101fe03f8c1a81c328ec25e8be881b328ec0e68c1b0f0a2fa425e85b30be6225c416833728d205fa066c4090225032e0ee948a81930bcc08040c1859229d2058c5af28fd02ae37e8659105d027606c849302161042022ccb5008a2d12041c431010636ac2568ab4802f005c0238c3918aa315c523800b18a234fc351863d036e38346258c4d189e1c149d74017808e30e462b8a47002e07141cf86a325da209c45583b5189e02740998c50813b057c37740878e2a000203fc39502fd01ae013810080b7016c0ed40618192522a01ec3c702d200f4276405f8de209b202dc07b03f501661e382fc80ab2aa450b81331545010e55382df1b39009e01380430d5a1842021c0270286008401b800302c60acc1538043049a097c149861100f200341f680498502037a013c021006e016401086ad055a1a4a009c0132a7a009c02a869a804f466c02a8027006a42ec00986bb00f21b2436191c1004200ec8d1843702e24f1c0878192806b010406040278026009c85d910500aa0764010824b087601e48cd824f0fba1fa40729578804f015459b401380aa004c59b90ba802701540f380210026466c02d80e9044e011c435401380aa029c8d9801307ae009c02a80b0804f004c3558027236601540708fdb2a9a0122009d48b008e0154009820b2365009e02f919b00d647048d98055008e1f1c35e8a5504560bac3cc8a5329f6576452c801700c2165c01392cf291600d4aed8a4480c301548df937d0b3a294202fc00100b70f3c8d980550f7611d4a0b8fda80ab00040de805f2176466c02a8fdb09d211bc23a91ad236602ac8d1805b0d7601e401d91c080ab466c02a829d231e0a54899805f2176016c01b92bb25ba524c35d869100f2050403f81bf235a47043ed809d0cfa00ec1888cbd04fa468c8dc915f0c8a256202ac29d00a9017e02d8079006e0a6c147948b0af23f6c957919b00020404274846f100e03a402f91ac80b7032c06684152916466c07484d90002016c4038065091a46b42378fdb053606fc03088c480b7033420a948b233600041ea83d301d2136413a861d010e44148d1805b0c664fd453580d1048e42ec19e857f1d9503a68d9806b05ad033600080cd037a466a066c0cd1fb611bc71891ac819b00dc13a829b052a0a740a090bb2266463c04e883102021f741508c8b24f622c4a5b91ac819702cc8d98037097501ae0359471233501ae8d98079019644140668227048e42ec12787dd0fd20394abc8079019646cc0668227220a091c85d824f0fba1fa407283c7006e03a48d186390b4a12ec03c866b00d655ba074c4170201039688282a127ea5294a1291a2819b0084001803701a250a43398cd1249d032e121809f8c76027a042d4bb010901ae36b806a817b04bc6714097849a0e3a044c08917c603a46074091855630542dc8bf8811f114c42c405d80f219aa017c079005d01660b18225056d00be35680bd005e1ab41e3879500b253d407186030e0206ac06984e5011d016601783c702dd00be01794c70f2a4c9c1e3861305a21bf43568cc1006e135c9fa80db0c8a025c015402f8f2a0f1c30982d106a20d3c19b86fd046618b4288809100621ab4660870d05421aec34c8bef0a6a14e413a803711361ff407285d10322230c0ea80cb06aa097c9ca81b308524914066825d005e0004076868f00ba1f4402c870901ea4c3493d87dd089a16ec0f540f5a29211bc8a7405d846e18a402e40ed80021aec07a8059046e065c07690cd0b9a4c1c86940f595d22f6c2018ba681db21ec452887924f6065c32886070c520602072c2d30b0a214a048c79500621ab41e380e501da0b4439a854301c617742a38091081a4dda076c0e50d5a33043ca86130d0a202c645825700f603fa072c6ad017b05b466040ab886e017a04fc43500410276064809d0f8e008405e8243013e01e479382b3015502f600080c9013a522c82480bd01ca413a05ec09d166e) (ReplayFast.packedGroup 6 0x2aa41ca9469105220ac40887cf001e0d4406983b7004a22fc54f92f127662a84171801c802f007c0218aa50002161c16d810115220e0400b84a5069a2a1406087911052204455f83b7153d005e00f8a91049a005c54280330087073c0e38aa30016285a019c587003e010c554401f8002161c16d810103960b7c027801f006609347548d3d1b3e010e172833907020d74a3440338b0e013c00f82df0396000416d8101094a0d3469e8d9f28ca019a000c2bf05b604040268051041a000412f803305620acc1bf81b32731000608082db00a2083402682df0396161c0218345003e0e043c488251032367c00080bd1a2a09346c58d13036e2d2c0058d968003161c0218345009a072c16f8d9f003e0e04399853f0b2e1e244128819057e040416d8051041a028414182e324f2000496695a71696364c126858f02920aca028c04d05be161c0218d3d00aa0134027c2df0b0e00cc1ca8d9e809b161c02183452bde0afc080804d15520e549f98051003a009455080532bcd0136026801785b60afc08083c7009e005c07487cc80ab007c0d08d9e80030b8c1c2814b289e207c3e783bf000100ce15f82db05be072c080825f094a00cc0128055069a34f40348d93003a161c96182e31b3e0ce43c383bb105220449d995cf1b1501a6019802500aa0afc16d82df039604041e3814d0b0e367c3c38731021222fc1a880d280cf0edc6c5403385be040415f8cfb1af20e844108dd3073a1cfc2328d930002136401991dc80ab0b7c67c95ef0086040415f825f094a0b6c16f83452bce20a441388111156001c6978d3d1b3e0d141da8d93003a0b8c15793b31b15013e1a582da803f0b7c6ab401783ea08340664015802a04040178016802b04043568015078e001c034802302ae1bba00ac101000e01a403c86ad230a1e6c00f80010046013c22d80150ec2057200fc0010202024c9de86c90742007a027c44f19f6013425e845a802b1e6c1e38595009a013c00a80871b42168ca79404f8b2a1e6c0278da11b0a15a4a794015802a0442027c79b009e02c46c1404f8c7a33cc6a981a11a7101365428aa714ea2a440d08aa880930dbc048403b810a01e416d4031800e1a52015c28101321682014c3a5009100965a582df142d007612f8574803700b40da88a68033092c0104011a9d255aa003c0071b2a531c012400780560d4400c8007006e04540158245006e522c00c8611006e00ac00380110f32113c00e80010ec601e4175801b0d221aec19b82f302024ccc41080ed078600ec149947f255e083422d401d8036184401b802b00f21aec14d80bb053a0bcc01d80ed020100469bf8010803700643088037000e01e400e87950036055436a82eb01fe1bb200ec019006e4d449f34019800e03640148007003200740468019005200742488007005606a40e14029806e0a74014401d8c221a4400386ab01fa349c30880190d921aac018815c8033184403c8037003202ec14a8c8b0192001c01b8019016a0a74308802b00f23a546f083c700ca1514044804d027a0a9400e85308053184401580190d921aac1a8815c803b13dc30285548033184400e802b00f20bac6f08007003200a4205804d813a04f40e14019800e184400c81d10d5601e40d283cb07ce0322014c611078e14c400380d90d22006c0158411060e04bc0e181772ab6172c2808e388033033c00c9428803b184435582dd0441006e00e801b078e04440154025878e1ba40b786ec800f050c003401189ae02b2003c04d037a013c0088611009a00dc0158079066e001c1798185004a0b74a644007800e007e03c86cf0202007c062877f00aa065403381c700d633dc014947e80d70eec415889300d612f42f9406b8806366a033cb49097a51fa008c01100550136026804f8056184407c8d10809b0a24308804d04de0ea403c80e1103647248f4842723c90136144948a8067030c041402b896200ac026803300160ea2015c02b078e013403c80630d8600cc3cc8691009e1da46f0822303aa002c1b683a50b3202040d6802f04320d4a015c3c7009a01e403186c300661e64348804f1bc20a4c11192af00160db42cc80dd0055013603c802100d600cc3cc869100c61b0c2688073026a088c0199245088e1664214813d028a0a7c9938067009a0dcc42f406b8042018c010822300661344073803309a24914361829f02da088c09e869100661e641e3815f01c601ac298835301560c8c17b4073801600ca035c6a501e6153a019c611004201ac03986c9006e00cc0ae406b80e603e4017869100d60f1c2a1834f28d6047a039c06300d701e4475406380fa0cdc01b8e9529160f5c18c806300fe2f340398bd500d60624078947e80c700dca45859900fa3e4c34883c7001a111c03180eb1dda000415d8237024903ae18c832701d61fd4080942919161ff41348501117501f634880371d2a1794a4583d7063201ac00682850af2018c07b816100fa113c01f826d093501ae1eb948b179a040403580030d5a50a49388447270a216c5b3403ba3d24724862803b23a9013e3a88107009d00660e892830d06497c08c801881fb06cc9e440f7993249ac4628121252d021603c8084807b036401e40f5a58649e465a87a881d303a4042c0f50cd2021207ac1dd031503a6074808481a703d49ca80d704da034c27740f58d62)) (q (ReplayFast.packedGroup 5 0x1c00c924500e2004c00794c0803300040028013000e010400a8b37014a49140388b5d0af20f1c37794af26a200ac1838411002f018406f401580823ab2009d4770002036409d80410af23a4c9e78a23258a004c09186ed16d61b54477815b1d2e00a2009d2e300e2288c9e78143027e036402083c70a72045c047801b00960254002832d0502233c05b80d51912054c40d8b5f03422b5ca438cd480231694462824a80174f1c26e824b0015003ea4184f909060f1c0208ea30f9600b407d826d0135002e001800a801b001434d400b85e60002002c00b0d560014007849d001a0f1c003805f02d9003e341800d0d920f1c00586ab000e003a006c0790016001450e94fb006e000400284150021002e006802100f600040058415000a01e4008d48b05e5002e20a800d0d8e54f426b800b000a001c40383b10171003600881bd006e0014000807905e500160068005014d003603c8007001a120c377871f0dd1003600a8005801a01e41e38007006e1a441688003044e00441758e95000a092c147805b0536019400993510821004e01e83d7078e220c35d812f11761c5c02480f506ee0a048f380bf02e9001603c800300223a543488037078e001c322806f118a4f1c29886ab00ee001445d850511d900169da8139000a4a5a008c007078e1a4436186c9001f0b440ae400d80f2003400780630042003e03d800d00f2004c00888c5001e3a5497e40118022004e0068079053200d474a8013002b531c74b400d80f200340018007086e05c474b824b0532531a006c0030d9201e400a8057086e004c2bc800f252e003434c401380264bf200ac707078e1c0c29886990d0a001c03c870b086e234434a40138026152c3648057000e01e4077824a802701e400980070532092c0314013800e01e400981f70031004e03c80308023001c03c824a801f153403c83c7000e191403793c7001e031c051400f800e00343488074801b001c125829311a1002617984430003001c0008101002a00841e3800f25164abc0dc80d7049a097c01d800d00120fb2007c001002a0044214800e8023000408086ad002a008403c802f03fe0f1c3cc8de100161a449e3877700220864344401180020054480801d00262aa450b8011153d004e16c81cb008e1df45e994e90f11003e0808001005e005401083c7002e2404009800f10b60b64135400fa4d6003a00ec001002a2ee416c8a84802f000400a802100f2018c24f86ad005e0f1c3ec8217007e0104098826d26ca4e54001824d1bfa222c16c826b0fb5003e43280e5043614c2000c2bf05b604041e385870002007c021801704be12941a68a850182) (q (ReplayFast.packedGroup 4 0x1c00894c1020600740058e930dae2fbca4186451ac2004c02c400f806e003a000c037000a0054339800509be00640004015806e001c00f8017006e001426f8001020601dc1f582f3278e231403786452922234401088ed00461a1431185050029008635b8cc4802f00dc0008025006e001400b84df00330c6400c810d004d005e01b800509be001c01b8025003a084c04b8077230a0fac01b800705e610443c792a70042005a012c037000a017404b8672804300dc00293c70746256426f83e8803f040c00ec00f0495006e00280b2803300140684003800a0344003800301b64fd400c801b0d7d006610c80190c05006e00d800327ea00740028038803b1e5c40693010151000e00d80050042549c98080030f2e20343a782630d25000e0028021000600dc26e40038006006c00280cb0011006e0138005013d00661e3808a802f0f1c0224015878e04da009c3c72ac1003e00c8b5d000e549c59b80050026010400a80a50af209b415b80fb0002322405b800f088a1e5c06586fd080202bc06f838b01a9003e0008b5d000e2cdc0028013008200540528579001e00ac00b400f8002003c0098007008200545ae8019166e02942bc826d2a4e0adc2c083ef000a054c05b8acf15ae00ac46781c70df2049c2b080611036264c162400f96ba) (ReplayFast.packedGroup 1 0x294b1000a00040ee87130f2e063c71881d50f2e001400385ff289614e403693288003003400d806102060024000800300ee003c00d8037000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33899 : (runProg 6 (evenMask 217) (s33899,get4 s33899 0) p33899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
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
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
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
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h24 h32 h68 h72 h76 h88 h90 h96 h102 h108 h118 h122 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R Z7004 u108 108),(R u1 Z3 1)⟩,⟨Z922,Z4704,Z7744,Z922⟩,⟨Z1796,Z5298,Z1796,Z1796⟩,⟨Z2504,Z6044,Z2504,Z2504⟩⟩,⟨⟨(R u1 Z200 1),Z3738,Z7167,(R u1 Z200 1)⟩,⟨Z1084,(R (R Z4824 u72 72) u90 90),Z1084,Z1084⟩,⟨Z1983,(R Z5423 u90 90),Z1983,Z1983⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6216 u108 108),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4042 u72 72),Z7332,(R u65 Z450 65)⟩,⟨Z1289,Z5078,Z1289,Z1289⟩,⟨Z2121,(R (R Z5553 u90 90) u102 102),Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z6454,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z710,(R Z4384 u90 90),(R Z7618 u108 108),Z710⟩,⟨(R u32 Z1501 32),Z5202,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2326,Z5771,Z2326,Z2326⟩,⟨(R u63 Z3265 63),Z6640,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,Z7041,(R u65 Z27 65)⟩,⟨Z966,(R Z4768 u72 72),Z7779,Z966⟩,⟨Z1826,Z5315,Z1826,Z1826⟩,⟨(R u113 Z2537 113),(R Z6082 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z262,Z3793,Z7193,Z262⟩,⟨Z1129,(R Z4863 u72 72),Z1129,Z1129⟩,⟨Z2031,Z5466,Z2031,Z2031⟩,⟨(R u63 Z2815 63),Z6260,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z503,Z4184,(R Z7383 u108 108),Z503⟩,⟨(R Z1367 u31 31),Z5099,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2149,(R Z5574 u90 90),Z2149,Z2149⟩,⟨(R u122 Z3099 122),Z6502,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z731 15),Z4456,Z7653,(R u15 Z731 15)⟩,⟨Z1534,(R Z5221 u126 126),Z1534,Z1534⟩,⟨Z2353,(R Z5788 u126 126),Z2353,Z2353⟩,⟨Z3321,Z6898,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3649,Z7101,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1005,(R (R Z4785 u72 72) u90 90),(R Z7843 u108 108),Z1005⟩,⟨(R u68 Z1863 68),(R Z5343 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2634 113),Z6128,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3868,Z7239,(R (R Z299 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z4881 u72 72),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2047,(R Z5493 u126 126),Z2047,Z2047⟩,⟨(R u118 Z2886 118),Z6312,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u76 Z603 76),Z4248,Z7441,(R u76 Z603 76)⟩,⟨(R u32 Z1401 32),Z5134,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2191,(R Z5618 u102 102),Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z6544,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4576,(R Z7679 u108 108),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5248,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2373,(R Z5809 u102 102),Z2373,Z2373⟩,⟨Z3399,Z6936,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3688,Z7128,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1052,(R Z4803 u72 72),Z1052,Z1052⟩,⟨(R Z1920 u102 102),(R Z5387 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2682,Z6174,Z2682,Z2682⟩⟩,⟨⟨(R u24 Z369 24),(R Z3986 u72 72),Z7262,(R u24 Z369 24)⟩,⟨(R u24 Z1205 24),(R (R Z4903 u72 72) u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2083,(R Z5517 u90 90),Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6412,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4322,Z7574,(R u79 Z659 79)⟩,⟨(R Z1471 u31 31),Z5174,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2247,(R Z5704 u126 126),Z2247,Z2247⟩,⟨(R u127 Z3249 127),Z6586,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4644,(R Z7707 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1736,(R Z5279 u102 102),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5843,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3491,Z6983,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,Z7010,(R u1 Z9 1)⟩,⟨Z940,(R Z4720 u126 126),Z7751,Z940⟩,⟨Z1800,(R Z5302 u126 126),Z1800,Z1800⟩,⟨(R u49 Z2511 49),Z6056,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7177,(R u65 Z221 65)⟩,⟨Z1093,(R Z4834 u72 72),Z1093,Z1093⟩,⟨Z2002,(R Z5428 u90 90),Z2002,Z2002⟩,⟨(R u113 Z2739 113),Z6224,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z478,Z4126,Z7340,Z478⟩,⟨Z1294,Z5082,Z1294,Z1294⟩,⟨Z2130,(R (R Z5557 u90 90) u102 102),Z2130,Z2130⟩,⟨(R u127 Z3062 127),Z6462,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z714,(R Z4400 u90 90),Z7634,Z714⟩,⟨Z1505,Z5206,Z1505,Z1505⟩,⟨Z2331,Z5775,Z2331,Z2331⟩,⟨(R u63 Z3269 63),(R Z6656 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,Z7047,(R u65 Z31 65)⟩,⟨(R u24 Z971 24),(R Z4772 u72 72),(R Z7798 u108 108),(R u24 Z971 24)⟩,⟨Z1835,Z5320,Z1835,Z1835⟩,⟨(R u49 Z2545 49),Z6090,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z269,Z3800,Z7199,Z269⟩,⟨Z1167,(R (R Z4867 u72 72) u126 126),Z1167,Z1167⟩,⟨Z2035,Z5470,Z2035,Z2035⟩,⟨(R u127 Z2837 127),Z6270,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4216,Z7392,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1376,(R Z5103 u90 90),Z1376,Z1376⟩,⟨Z2167,(R Z5581 u90 90),Z2167,Z2167⟩,⟨(R u122 Z3110 122),Z6512,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z743 79),Z4488,Z7660,(R u79 Z743 79)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R Z5226 u90 90) u102 102),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨Z2357,(R Z5792 u102 102),Z2357,Z2357⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3660,Z7108,(R u65 Z68 65)⟩,⟨(R u68 Z1016 68),(R (R Z4790 u72 72) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1874,Z5374,Z1874,Z1874⟩,⟨Z2647,Z6140,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z309 15),Z3876,Z7244,(R u15 Z309 15)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z4887 u72 72),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2053,Z5499,Z2053,Z2053⟩,⟨(R u118 Z2899 118),Z6328,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z618,Z4256,Z7450,Z618⟩,⟨(R Z1418 u12 12),Z5153,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2214,(R Z5623 u102 102),Z2214,Z2214⟩,⟨(R Z3200 u58 58),(R Z6552 u108 108),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4592 u102 102),Z7690,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5255,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2387,(R (R Z5813 u102 102) u126 126),Z2387,Z2387⟩,⟨Z3420,Z6962,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,Z7133,(R u65 Z127 65)⟩,⟨Z1063,(R Z4809 u72 72),Z1063,Z1063⟩,⟨Z1926,Z5404,Z1926,Z1926⟩,⟨Z2693,Z6186,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3996 u72 72) u90 90),Z7268,(R u1 Z415 1)⟩,⟨Z1248,Z5063,Z1248,Z1248⟩,⟨Z2096,(R Z5525 u90 90),Z2096,Z2096⟩,⟨(R (R u122 (R (R Z3013 u90 90) u114 114) 122) u126 126),Z6422,(R (R u122 (R (R Z3013 u90 90) u114 114) 122) u126 126),(R (R u122 (R (R Z3013 u90 90) u114 114) 122) u126 126)⟩⟩,⟨⟨Z682,(R Z4336 u102 102),Z7589,Z682⟩,⟨Z1481,Z5183,Z1481,Z1481⟩,⟨Z2254,(R Z5756 u102 102),Z2254,Z2254⟩,⟨(R u127 Z3253 127),Z6604,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z875,Z4656,Z7715,Z875⟩,⟨(R Z1760 u102 102),(R Z5283 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2454,(R Z5856 u126 126),Z2454,Z2454⟩,⟨Z3498,(R Z6987 u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7016,(R u65 Z19 65)⟩,⟨Z950,(R Z4752 u72 72),(R Z7759 u108 108),Z950⟩,⟨Z1815,Z5307,Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z6064,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,Z7181,(R u65 Z232 65)⟩,⟨Z1110,(R Z4839 u72 72),Z1110,Z1110⟩,⟨Z2010,Z5439,Z2010,Z2010⟩,⟨(R u118 Z2783 118),Z6244,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z484,Z4144,(R Z7357 u108 108),Z484⟩,⟨Z1305,Z5086,Z1305,Z1305⟩,⟨Z2136,(R Z5563 u90 90),Z2136,Z2136⟩,⟨Z3088,Z6472,Z3088,Z3088⟩⟩,⟨⟨Z718,(R Z4414 u90 90),Z7640,Z718⟩,⟨(R u32 Z1511 32),Z5212,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2344,Z5779,Z2344,Z2344⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6676 u108 108),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7065,(R u1 Z40 1)⟩,⟨(R u24 Z977 24),(R Z4777 u72 72),Z7805,(R u24 Z977 24)⟩,⟨Z1845,Z5325,Z1845,Z1845⟩,⟨(R u49 Z2598 49),Z6106,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z273,Z3854,(R Z7222 u108 108),Z273⟩,⟨(R Z1176 u88 88),(R (R Z4871 u72 72) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2039,(R Z5476 u102 102),Z2039,Z2039⟩,⟨(R u127 Z2847 127),Z6278,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4228,Z7428,(R u79 Z550 79)⟩,⟨Z1390,(R Z5110 u90 90),Z1390,Z1390⟩,⟨Z2171,(R (R Z5585 u90 90) u126 126),Z2171,Z2171⟩,⟨(R u63 Z3127 63),Z6520,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4508,Z7667,(R u79 Z747 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5231 u90 90),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2361,(R Z5797 u102 102),Z2361,Z2361⟩,⟨Z3347,Z6910,Z3347,Z3347⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z7112,Z88⟩,⟨Z1037,(R Z4794 u72 72),Z1037,Z1037⟩,⟨Z1893,Z5378,Z1893,Z1893⟩,⟨Z2668,(R Z6150 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u15 Z320 15),Z3881,Z7250,(R u15 Z320 15)⟩,⟨(R u24 Z1195 24),(R Z4892 u72 72),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2064,Z5504,Z2064,Z2064⟩,⟨(R u49 Z2932 49),Z6336,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4279 u102 102),(R Z7469 u108 108),(R u15 Z634 15)⟩,⟨(R u76 Z1440 76),(R Z5159 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2236 u108 108),(R Z5663 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3232 63),Z6560,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4604 u102 102),Z7694,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1723,Z5270,Z1723,Z1723⟩,⟨(R (R Z2398 u102 102) u126 126),Z5823,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3458,Z6972,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3719,Z7146,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1074,(R (R Z4813 u72 72) u90 90),Z1074,Z1074⟩,⟨Z1933,Z5412,Z1933,Z1933⟩,⟨(R Z2697 u114 114),Z6194,(R Z2697 u114 114),(R Z2697 u114 114)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4020 u72 72),Z7275,(R u1 Z426 1)⟩,⟨Z1274,Z5069,Z1274,Z1274⟩,⟨Z2108,(R (R Z5542 u90 90) u102 102),Z2108,Z2108⟩,⟨Z3018,(R Z6430 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z691,Z4354,Z7594,Z691⟩,⟨Z1492,(R Z5192 u126 126),Z1492,Z1492⟩,⟨(R Z2266 u12 12),(R (R Z5760 u102 102) u126 126),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3257 127),Z6614,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z888,(R Z4672 u126 126),Z7727,Z888⟩,⟨Z1770,Z5288,Z1770,Z1770⟩,⟨Z2477,(R Z5935 u108 108),Z2477,Z2477⟩,⟨Z3517,Z6994,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7023,(R u65 Z23 65)⟩,⟨Z961,(R (R Z4759 u72 72) u102 102),Z7773,Z961⟩,⟨Z1820,(R Z5311 u126 126),Z1820,Z1820⟩,⟨(R u113 Z2533 113),Z6074,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,Z7185,(R u65 Z239 65)⟩,⟨(R u118 Z1120 118),(R (R Z4859 u72 72) u102 102),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2027,Z5450,Z2027,Z2027⟩,⟨(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),Z6252,(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨Z492,Z4164,Z7374,Z492⟩,⟨Z1344,Z5092,Z1344,Z1344⟩,⟨Z2141,(R Z5567 u90 90),Z2141,Z2141⟩,⟨(R Z3094 u58 58),Z6494,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z722,(R Z4436 u102 102),Z7646,Z722⟩,⟨(R u32 Z1515 32),Z5216,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2349,Z5784,Z2349,Z2349⟩,⟨(R u127 Z3298 127),Z6889,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7077 u108 108),(R u1 Z44 1)⟩,⟨Z985,(R Z4781 u72 72),(R Z7823 u108 108),Z985⟩,⟨(R u68 Z1854 68),(R Z5330 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2623 113),Z6118,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3862,Z7232,(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1183 24),(R (R (R Z4875 u72 72) u102 102) u126 126),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2043,(R (R Z5480 u102 102) u126 126),Z2043,Z2043⟩,⟨Z2855,Z6300,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z557 79),Z4240,Z7436,(R u79 Z557 79)⟩,⟨(R u32 Z1395 32),(R (R Z5114 u90 90) u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u122 Z2181 122),Z5610,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3162 127),Z6536,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4564,(R Z7673 u108 108),(R u79 Z751 79)⟩,⟨(R u32 (R u24 Z1626 24) 32),Z5237,(R u32 (R u24 Z1626 24) 32),(R u32 (R u24 Z1626 24) 32)⟩,⟨Z2365,(R (R Z5801 u102 102) u126 126),Z2365,Z2365⟩,⟨Z3378,Z6914,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,Z7119,(R u1 Z103 1)⟩,⟨Z1046,(R (R Z4798 u72 72) u126 126),Z1046,Z1046⟩,⟨Z1912,(R Z5382 u102 102),Z1912,Z1912⟩,⟨Z2678,Z6158,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z344 79),Z3886,Z7254,(R u79 Z344 79)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z4899 u72 72),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5508 u126 126),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6404,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4308,Z7569,(R u79 Z648 79)⟩,⟨Z1464,(R Z5163 u102 102),Z1464,Z1464⟩,⟨Z2241,(R Z5671 u126 126),Z2241,Z2241⟩,⟨(R u63 Z3238 63),Z6576,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4620 u102 102) u126 126),(R Z7700 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1727,Z5275,Z1727,Z1727⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5833,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3465,Z6976,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3725,(R Z7158 u108 108),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u24 Z1078 24),(R (R Z4818 u72 72) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1942,(R Z5418 u90 90),Z1942,Z1942⟩,⟨(R u49 Z2713 49),Z6204,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4034 u72 72),(R Z7284 u108 108),(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),Z5073,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2113,(R Z5548 u90 90),Z2113,Z2113⟩,⟨(R u63 Z3037 63),Z6438,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z704,Z4364,Z7606,Z704⟩,⟨Z1496,Z5198,Z1496,Z1496⟩,⟨Z2313,Z5765,Z2313,Z2313⟩,⟨(R u127 Z3261 127),Z6632,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z913 u114 114),Z4688,Z7738,(R Z913 u114 114)⟩,⟨Z1783,Z5294,Z1783,Z1783⟩,⟨Z2495,Z6036,Z2495,Z2495⟩,⟨Z3524,Z6998,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,Z7005,(R u1 Z4 1)⟩,⟨Z934,(R Z4708 u126 126),Z7745,Z934⟩,⟨Z1797,Z5299,Z1797,Z1797⟩,⟨(R Z2505 u108 108),Z6050,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u1 Z201 1),Z3739,Z7173,(R u1 Z201 1)⟩,⟨(R u24 Z1087 24),(R (R (R Z4825 u72 72) u90 90) u126 126),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z1989,(R Z5424 u90 90),Z1989,Z1989⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6218,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4044 u72 72),Z7334,(R u65 Z452 65)⟩,⟨Z1290,(R Z5079 u102 102),Z1290,Z1290⟩,⟨Z2122,(R (R Z5554 u90 90) u102 102),Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6456,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z711,(R (R Z4388 u90 90) u102 102),(R Z7623 u108 108),Z711⟩,⟨(R u32 Z1502 32),Z5203,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2327,Z5772,Z2327,Z2327⟩,⟨(R u63 Z3266 63),Z6642,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7043,(R u65 Z28 65)⟩,⟨Z967,(R Z4769 u72 72),(R Z7782 u108 108),Z967⟩,⟨Z1829,Z5317,Z1829,Z1829⟩,⟨(R u113 Z2538 113),(R Z6084 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z263,Z3794,Z7195,Z263⟩,⟨(R u24 Z1130 24),(R Z4864 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2032,Z5467,Z2032,Z2032⟩,⟨(R u63 Z2823 63),Z6262,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4188 u126 126),Z7385,(R Z510 u90 90)⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2151,(R Z5577 u90 90),Z2151,Z2151⟩,⟨(R u122 Z3101 122),Z6504,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4468 u126 126),(R Z7655 u108 108),(R u15 Z732 15)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z5222 u90 90),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨Z2354,(R Z5789 u102 102),Z2354,Z2354⟩,⟨Z3323,Z6901,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3652,(R Z7102 u108 108),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4786 u72 72),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1865 u108 108),Z5350,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2635 113),Z6130,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3873,Z7240,Z300⟩,⟨(R u24 Z1188 24),(R (R Z4882 u72 72) u126 126),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2048,Z5496,Z2048,Z2048⟩,⟨(R u118 Z2888 118),Z6316,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4250 u126 126),Z7444,(R u76 (R u68 Z605 68) 76)⟩,⟨(R u32 Z1405 32),Z5136,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2192,(R Z5620 u102 102),Z2192,Z2192⟩,⟨(R Z3175 u126 126),Z6546,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z757 79),Z4580,Z7682,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5249 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2375,(R (R Z5810 u102 102) u126 126),Z2375,Z2375⟩,⟨Z3412,Z6939,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3690,Z7129,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1053,(R (R Z4804 u72 72) u102 102),Z1053,Z1053⟩,⟨(R Z1922 u102 102),(R Z5388 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2690,Z6176,Z2690,Z2690⟩⟩,⟨⟨(R Z375 u4 4),(R Z3988 u72 72),Z7265,(R Z375 u4 4)⟩,⟨Z1235,Z5057,Z1235,Z1235⟩,⟨Z2084,(R Z5519 u90 90),Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6416,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4324,(R Z7583 u108 108),(R u79 Z660 79)⟩,⟨Z1478,(R Z5177 u126 126),Z1478,Z1478⟩,⟨Z2248,(R Z5707 u126 126),Z2248,Z2248⟩,⟨(R u127 Z3250 127),Z6588,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4648 u126 126),Z7708,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1737,(R Z5280 u102 102),Z1737,Z1737⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5848,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3493,Z6984,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R Z7011 u108 108),(R u1 Z10 1)⟩,⟨Z941,(R Z4728 u126 126),(R Z7754 u108 108),Z941⟩,⟨Z1808,Z5303,Z1808,Z1808⟩,⟨(R u49 Z2514 49),Z6058,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,Z7178,(R u65 Z225 65)⟩,⟨Z1107,(R Z4835 u72 72),Z1107,Z1107⟩,⟨Z2003,(R Z5429 u90 90),Z2003,Z2003⟩,⟨(R u113 Z2743 113),Z6234,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4130,(R Z7348 u108 108),(R Z481 u12 12)⟩,⟨Z1296,Z5083,Z1296,Z1296⟩,⟨Z2131,(R (R (R Z5558 u90 90) u102 102) u126 126),Z2131,Z2131⟩,⟨(R u127 Z3063 127),Z6464,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z715,(R Z4404 u90 90),Z7636,Z715⟩,⟨Z1506,(R Z5207 u126 126),Z1506,Z1506⟩,⟨Z2341,Z5776,Z2341,Z2341⟩,⟨(R u63 Z3270 63),Z6660,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R Z7048 u108 108),(R u65 Z32 65)⟩,⟨Z972,(R Z4774 u72 72),Z7799,Z972⟩,⟨(R Z1840 u4 4),Z5321,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u49 Z2551 49),Z6092,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z270,Z3823,Z7218,Z270⟩,⟨Z1168,(R (R Z4868 u72 72) u102 102),Z1168,Z1168⟩,⟨Z2036,Z5471,Z2036,Z2036⟩,⟨(R u127 Z2840 127),Z6272,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4218 u102 102),Z7413,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1382,(R Z5105 u90 90),Z1382,Z1382⟩,⟨(R u122 Z2168 122),(R Z5582 u90 90),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3112 122),(R Z6514 u108 108),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4492,Z7661,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5227 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2358,(R Z5793 u102 102),Z2358,Z2358⟩,⟨Z3327,Z6907,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7109,(R u65 Z69 65)⟩,⟨(R Z1018 u88 88),(R Z4791 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1879,Z5375,Z1879,Z1879⟩,⟨Z2662,Z6144,Z2662,Z2662⟩⟩,⟨⟨(R u15 Z315 15),Z3878,Z7245,(R u15 Z315 15)⟩,⟨(R u24 Z1192 24),(R Z4889 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2056,Z5500,Z2056,Z2056⟩,⟨(R Z2910 u88 88),(R Z6330 u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4260 u90 90),(R Z7456 u108 108),(R u15 Z621 15)⟩,⟨(R u76 Z1428 76),Z5154,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2229,(R (R Z5624 u102 102) u126 126),Z2229,Z2229⟩,⟨(R Z3201 u54 54),Z6554,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4593 u102 102),Z7691,(R u32 (R u15 Z766 15) 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5256,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z5814 u102 102),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3451,Z6965,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,Z7134,(R u65 Z128 65)⟩,⟨Z1070,(R Z4810 u72 72),Z1070,Z1070⟩,⟨Z1928,Z5406,Z1928,Z1928⟩,⟨(R Z2694 u114 114),Z6188,(R Z2694 u114 114),(R Z2694 u114 114)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4000 u72 72),Z7269,(R u1 Z421 1)⟩,⟨Z1259,(R Z5064 u102 102),Z1259,Z1259⟩,⟨Z2104,(R Z5528 u90 90),Z2104,Z2104⟩,⟨(R u122 (R (R Z3015 u90 90) u114 114) 122),Z6424,(R u122 (R (R Z3015 u90 90) u114 114) 122),(R u122 (R (R Z3015 u90 90) u114 114) 122)⟩⟩,⟨⟨Z688,Z4340,Z7590,Z688⟩,⟨Z1482,(R Z5186 u126 126),Z1482,Z1482⟩,⟨Z2256,(R Z5757 u102 102),Z2256,Z2256⟩,⟨(R u127 Z3254 127),Z6608,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z885,Z4660,(R Z7718 u108 108),Z885⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5284 u102 102) u126 126),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2465,Z5857,Z2465,Z2465⟩,⟨Z3500,Z6989,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7017 u108 108),(R u65 Z20 65)⟩,⟨Z951,(R Z4753 u72 72),(R Z7760 u108 108),Z951⟩,⟨Z1817,Z5308,Z1817,Z1817⟩,⟨(R u113 Z2530 113),Z6068,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,Z7182,(R u65 Z233 65)⟩,⟨(R u118 Z1111 118),(R (R Z4840 u72 72) u102 102),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2016,Z5440,Z2016,Z2016⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),Z6246,(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨(R Z485 u12 12),Z4152,Z7359,(R Z485 u12 12)⟩,⟨(R Z1311 u58 58),(R Z5087 u126 126),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2137,(R Z5564 u90 90),Z2137,Z2137⟩,⟨Z3091,(R Z6476 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z719,(R Z4416 u90 90),Z7643,Z719⟩,⟨(R u32 Z1512 32),(R Z5213 u102 102),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2345,Z5780,Z2345,Z2345⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6680 u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7072,(R u1 Z41 1)⟩,⟨Z979,(R Z4778 u72 72),(R Z7808 u108 108),Z979⟩,⟨Z1847,(R Z5326 u126 126),Z1847,Z1847⟩,⟨(R u49 Z2610 49),Z6108,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z281,Z3859,Z7224,Z281⟩,⟨(R Z1177 u88 88),(R (R Z4872 u72 72) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2040,(R Z5477 u102 102),Z2040,Z2040⟩,⟨(R u127 Z2849 127),Z6280,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4232,(R Z7429 u108 108),(R u79 Z551 79)⟩,⟨Z1392,(R Z5111 u90 90),Z1392,Z1392⟩,⟨(R u122 Z2172 122),(R (R Z5586 u90 90) u126 126),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3128 63),Z6522,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4512 u126 126),(R Z7668 u108 108),(R u79 Z748 79)⟩,⟨(R u32 (R u24 Z1620 24) 32),(R Z5232 u90 90),(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨Z2362,(R Z5798 u102 102),Z2362,Z2362⟩,⟨Z3372,Z6911,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,(R Z7113 u108 108),(R u1 Z100 1)⟩,⟨Z1038,(R Z4795 u72 72),Z1038,Z1038⟩,⟨Z1894,Z5379,Z1894,Z1894⟩,⟨Z2669,(R Z6152 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z340 79),Z3882,Z7251,(R u79 Z340 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R (R Z4893 u72 72) u126 126),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2073,(R Z5505 u126 126),Z2073,Z2073⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6338,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4280 u102 102),(R Z7474 u108 108),(R u79 Z645 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5160 u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2237 u108 108),Z5665,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3233 63),Z6570,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4608 u102 102),Z7697,(R u79 Z788 79)⟩,⟨Z1724,Z5271,Z1724,Z1724⟩,⟨(R (R Z2399 u102 102) u126 126),Z5824,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3460,Z6973,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3721,(R Z7147 u108 108),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1075,(R (R Z4814 u72 72) u90 90),Z1075,Z1075⟩,⟨Z1935,Z5413,Z1935,Z1935⟩,⟨(R Z2699 u114 114),Z6196,(R Z2699 u114 114),(R Z2699 u114 114)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4024 u72 72),(R Z7278 u108 108),(R u65 Z434 65)⟩,⟨Z1277,Z5070,Z1277,Z1277⟩,⟨Z2109,(R Z5544 u90 90),Z2109,Z2109⟩,⟨(R u63 Z3019 63),(R Z6432 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z694,Z4356,Z7597,Z694⟩,⟨Z1493,Z5193,Z1493,Z1493⟩,⟨Z2295,Z5762,Z2295,Z2295⟩,⟨(R u127 Z3258 127),Z6616,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z889,Z4676,Z7733,Z889⟩,⟨Z1771,Z5289,Z1771,Z1771⟩,⟨Z2478,Z6030,Z2478,Z2478⟩,⟨Z3519,Z6995,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7027 u108 108),(R u65 Z24 65)⟩,⟨Z962,(R Z4765 u72 72),Z7776,Z962⟩,⟨Z1821,(R Z5312 u126 126),Z1821,Z1821⟩,⟨(R u113 Z2534 113),Z6076,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z244,Z3767,Z7190,Z244⟩,⟨(R u118 Z1121 118),(R Z4860 u72 72),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2028,Z5451,Z2028,Z2028⟩,⟨(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),Z6254,(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u76 Z496 76),Z4168,(R Z7378 u108 108),(R u76 Z496 76)⟩,⟨(R Z1363 u31 31),(R Z5093 u102 102),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2143,(R Z5570 u90 90),Z2143,Z2143⟩,⟨(R Z3095 u58 58),Z6496,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z723,Z4440,(R Z7647 u108 108),Z723⟩,⟨(R u32 Z1516 32),Z5218,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2350,(R Z5785 u126 126),Z2350,Z2350⟩,⟨Z3317,Z6891,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7097,(R u1 Z45 1)⟩,⟨(R u24 Z988 24),(R Z4782 u72 72),(R Z7824 u108 108),(R u24 Z988 24)⟩,⟨Z1856,(R Z5333 u90 90),Z1856,Z1856⟩,⟨(R u113 Z2624 113),Z6120,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3863,(R Z7233 u108 108),(R (R Z296 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z4877 u72 72),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2044,Z5484,Z2044,Z2044⟩,⟨Z2859,Z6302,Z2859,Z2859⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4242,Z7437,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1396,(R Z5118 u102 102),Z1396,Z1396⟩,⟨(R u122 Z2182 122),Z5613,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3163 127),Z6538,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4565,Z7674,(R u79 Z752 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5238 u102 102),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2366,(R Z5802 u102 102),Z2366,Z2366⟩,⟨Z3380,(R Z6927 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3683,Z7122,(R u1 Z104 1)⟩,⟨Z1048,(R (R Z4799 u72 72) u90 90),Z1048,Z1048⟩,⟨Z1913,(R Z5383 u102 102),Z1913,Z1913⟩,⟨Z2679,Z6160,Z2679,Z2679⟩⟩,⟨⟨(R u79 Z346 79),(R Z3918 u90 90),Z7257,(R u79 Z346 79)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z4900 u72 72) u126 126),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5509 u90 90),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u113 Z2952 113),Z6406,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4314 u90 90),Z7571,(R u79 Z656 79)⟩,⟨Z1465,(R (R Z5164 u102 102) u126 126),Z1465,Z1465⟩,⟨Z2243,(R Z5676 u102 102),Z2243,Z2243⟩,⟨(R u63 Z3241 63),Z6580,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4624,Z7702,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1733,(R Z5276 u126 126),Z1733,Z1733⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5838,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,(R Z6977 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3729,Z7159,(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1079 24),(R (R Z4820 u72 72) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z1945 u54 54),(R Z5419 u90 90),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2717 49),Z6208,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4036 u72 72),Z7287,(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),(R Z5074 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2115,(R Z5549 u90 90),Z2115,Z2115⟩,⟨(R u127 Z3045 127),Z6440,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z705,(R Z4366 u126 126),Z7609,Z705⟩,⟨Z1497,(R Z5199 u102 102),Z1497,Z1497⟩,⟨Z2316,Z5768,Z2316,Z2316⟩,⟨(R u127 Z3262 127),(R Z6634 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4692 u126 126),Z7741,(R (R Z914 u90 90) u114 114)⟩,⟨Z1786,Z5295,Z1786,Z1786⟩,⟨(R Z2501 u108 108),Z6038,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3525,Z7001,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,Z7006,(R u1 Z5 1)⟩,⟨Z935,Z4712,(R Z7749 u108 108),Z935⟩,⟨Z1798,Z5300,Z1798,Z1798⟩,⟨(R u49 Z2509 49),Z6052,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3741,Z7175,(R u1 Z212 1)⟩,⟨(R u24 Z1088 24),(R Z4828 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1999,(R Z5425 u90 90),Z1999,Z1999⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6220,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z455,(R (R Z4048 u72 72) u126 126),(R Z7338 u108 108),Z455⟩,⟨Z1291,Z5080,Z1291,Z1291⟩,⟨Z2125,(R (R Z5555 u90 90) u102 102),Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z6458,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z712,(R Z4392 u90 90),Z7627,Z712⟩,⟨(R u32 Z1503 32),Z5204,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2329,(R Z5773 u126 126),Z2329,Z2329⟩,⟨(R u63 Z3267 63),Z6644,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,Z7044,(R u65 Z29 65)⟩,⟨Z969,(R (R Z4770 u72 72) u90 90),(R Z7787 u108 108),Z969⟩,⟨Z1830,(R Z5318 u102 102),Z1830,Z1830⟩,⟨(R (R u113 Z2540 113) u114 114),Z6086,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩⟩,⟨⟨Z267,Z3797,Z7196,Z267⟩,⟨(R u24 Z1135 24),(R Z4865 u72 72),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2033,Z5468,Z2033,Z2033⟩,⟨(R u63 Z2826 63),Z6264,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z512,Z4190,(R Z7388 u108 108),Z512⟩,⟨Z1371,(R Z5101 u126 126),Z1371,Z1371⟩,⟨Z2154,(R Z5578 u90 90),Z2154,Z2154⟩,⟨Z3106,Z6506,Z3106,Z3106⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4476,Z7656,(R (R u15 Z741 15) u31 31)⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z5223 u90 90),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨Z2355,(R Z5790 u102 102),Z2355,Z2355⟩,⟨Z3324,Z6902,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,Z7104,(R u65 Z66 65)⟩,⟨(R u68 Z1010 68),(R Z4787 u72 72),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R Z5362 u126 126),Z1871,Z1871⟩,⟨(R u113 Z2636 113),Z6132,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3874,Z7241,(R u15 Z305 15)⟩,⟨(R u24 Z1189 24),(R Z4885 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2049,Z5497,Z2049,Z2049⟩,⟨(R u118 Z2896 118),Z6320,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4252 u126 126),Z7447,(R u76 (R u68 Z608 68) 76)⟩,⟨(R u32 Z1407 32),(R Z5137 u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2193,(R Z5621 u102 102),Z2193,Z2193⟩,⟨(R (R Z3198 u54 54) u58 58),Z6548,(R (R Z3198 u54 54) u58 58),(R (R Z3198 u54 54) u58 58)⟩⟩,⟨⟨(R u15 Z760 15),Z4584,Z7688,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5252,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2378,(R Z5811 u102 102),Z2378,Z2378⟩,⟨Z3417,(R Z6941 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3697,Z7131,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1057,(R Z4806 u72 72),Z1057,Z1057⟩,⟨Z1923,(R (R Z5389 u102 102) u126 126),Z1923,Z1923⟩,⟨Z2691,Z6182,Z2691,Z2691⟩⟩,⟨⟨Z406,(R Z3990 u72 72),Z7266,Z406⟩,⟨Z1236,Z5058,Z1236,Z1236⟩,⟨Z2090,(R Z5522 u90 90),Z2090,Z2090⟩,⟨(R u122 Z2994 122),Z6418,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z669,Z4332,Z7585,Z669⟩,⟨Z1479,Z5178,Z1479,Z1479⟩,⟨Z2250,(R Z5753 u102 102),Z2250,Z2250⟩,⟨(R u127 Z3251 127),Z6590,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4649,(R Z7713 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1753,(R Z5281 u102 102),Z1753,Z1753⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5849 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3495,Z6985,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7012,(R u1 Z12 1)⟩,⟨Z948,(R Z4732 u126 126),Z7755,Z948⟩,⟨Z1813,Z5304,Z1813,Z1813⟩,⟨(R u49 Z2515 49),Z6060,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z7179,(R u65 Z226 65)⟩,⟨Z1108,(R Z4836 u72 72),Z1108,Z1108⟩,⟨Z2004,(R (R Z5430 u90 90) u126 126),Z2004,Z2004⟩,⟨(R u113 Z2744 113),Z6236,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4136 u90 90),Z7350,(R Z482 u12 12)⟩,⟨Z1299,Z5084,Z1299,Z1299⟩,⟨Z2134,(R Z5560 u90 90),Z2134,Z2134⟩,⟨Z3071,Z6466,Z3071,Z3071⟩⟩,⟨⟨Z716,(R Z4408 u90 90),Z7637,Z716⟩,⟨Z1507,(R Z5208 u90 90),Z1507,Z1507⟩,⟨Z2342,Z5777,Z2342,Z2342⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6664,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7050,(R u65 Z34 65)⟩,⟨Z974,(R (R Z4775 u72 72) u102 102),Z7800,Z974⟩,⟨(R Z1843 u4 4),Z5323,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2594,Z6102,Z2594,Z2594⟩⟩,⟨⟨Z271,Z3828,Z7220,Z271⟩,⟨Z1171,(R (R Z4869 u72 72) u102 102),Z1171,Z1171⟩,⟨Z2037,(R Z5472 u126 126),Z2037,Z2037⟩,⟨(R u127 Z2841 127),(R Z6274 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4220 u102 102),Z7423,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1388,(R (R Z5106 u90 90) u102 102),Z1388,Z1388⟩,⟨Z2169,(R (R Z5583 u90 90) u126 126),Z2169,Z2169⟩,⟨(R Z3122 u108 108),(R Z6516 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z745 79),Z4496,(R Z7662 u108 108),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5228 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2359,(R Z5794 u102 102),Z2359,Z2359⟩,⟨Z3328,Z6908,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,Z7110,(R u65 Z70 65)⟩,⟨Z1023,(R Z4792 u72 72),Z1023,Z1023⟩,⟨Z1885,Z5376,Z1885,Z1885⟩,⟨Z2664,Z6146,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z317 15),Z3879,Z7248,(R u15 Z317 15)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z4890 u72 72),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2061,(R Z5502 u126 126),Z2061,Z2061⟩,⟨Z2912,(R Z6332 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z622 15),(R Z4277 u102 102),(R Z7463 u108 108),(R u15 Z622 15)⟩,⟨Z1429,(R Z5156 u126 126),Z1429,Z1429⟩,⟨Z2230,Z5639,Z2230,Z2230⟩,⟨(R (R Z3202 u54 54) u58 58),Z6556,(R (R Z3202 u54 54) u58 58),(R (R Z3202 u54 54) u58 58)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4596 u102 102),(R Z7692 u108 108),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5268 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2396 u102 102),(R (R Z5815 u102 102) u126 126),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3452,Z6968,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,Z7137,(R u65 Z129 65)⟩,⟨Z1071,(R Z4811 u72 72),Z1071,Z1071⟩,⟨Z1929,Z5408,Z1929,Z1929⟩,⟨(R Z2695 u114 114),Z6190,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4012 u72 72),(R Z7273 u108 108),(R u1 Z423 1)⟩,⟨Z1260,Z5066,Z1260,Z1260⟩,⟨Z2105,(R Z5530 u90 90),Z2105,Z2105⟩,⟨(R (R u122 (R (R Z3016 u90 90) u114 114) 122) u126 126),Z6426,(R (R u122 (R (R Z3016 u90 90) u114 114) 122) u126 126),(R (R u122 (R (R Z3016 u90 90) u114 114) 122) u126 126)⟩⟩,⟨⟨Z689,Z4348,Z7591,Z689⟩,⟨Z1483,(R Z5189 u126 126),Z1483,Z1483⟩,⟨Z2259,(R Z5758 u102 102),Z2259,Z2259⟩,⟨(R u127 Z3255 127),(R Z6610 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z886,Z4664,(R Z7723 u108 108),Z886⟩,⟨(R (R Z1763 u102 102) u114 114),Z5285,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2475,Z5858,Z2475,Z2475⟩,⟨Z3503,Z6992,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7018,(R u65 Z21 65)⟩,⟨Z952,(R (R Z4754 u72 72) u90 90),Z7769,Z952⟩,⟨Z1818,(R Z5309 u126 126),Z1818,Z1818⟩,⟨(R u113 Z2531 113),Z6070,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R Z7183 u108 108),(R u65 Z237 65)⟩,⟨(R u118 Z1112 118),(R Z4846 u72 72),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2024,Z5441,Z2024,Z2024⟩,⟨(R (R u118 (R Z2801 u114 114) 118) u126 126),Z6248,(R (R u118 (R Z2801 u114 114) 118) u126 126),(R (R u118 (R Z2801 u114 114) 118) u126 126)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4156 u102 102),Z7367,(R u76 Z486 76)⟩,⟨Z1341,(R Z5088 u90 90),Z1341,Z1341⟩,⟨Z2138,(R (R Z5565 u90 90) u126 126),Z2138,Z2138⟩,⟨(R Z3092 u58 58),Z6480,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z720,(R (R Z4420 u90 90) u126 126),Z7644,Z720⟩,⟨(R u32 Z1513 32),Z5214,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2347,(R Z5782 u126 126),Z2347,Z2347⟩,⟨(R u127 Z3295 127),Z6690,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,Z7073,(R u1 Z42 1)⟩,⟨(R u24 Z981 24),(R Z4779 u72 72),(R Z7809 u108 108),(R u24 Z981 24)⟩,⟨(R u68 Z1848 68),(R Z5327 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2621 113),Z6110,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z290,Z3860,Z7227,Z290⟩,⟨(R Z1179 u88 88),(R (R Z4873 u72 72) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2041,(R Z5478 u102 102),Z2041,Z2041⟩,⟨(R u127 Z2850 127),Z6282,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4234,Z7434,(R u79 Z555 79)⟩,⟨Z1393,(R Z5112 u90 90),Z1393,Z1393⟩,⟨(R u122 Z2179 122),(R Z5589 u102 102),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3136 63),Z6524,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4556 u102 102),Z7669,(R u79 Z749 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5233 u90 90),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2363,(R Z5799 u102 102),Z2363,Z2363⟩,⟨Z3373,(R Z6912 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7115,(R u1 Z101 1)⟩,⟨Z1044,(R Z4796 u72 72),Z1044,Z1044⟩,⟨Z1896,Z5380,Z1896,Z1896⟩,⟨Z2670,Z6154,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z341 79),Z3883,(R Z7252 u108 108),(R u79 Z341 79)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z4897 u72 72) u126 126),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2077 u102 102),Z5506,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6340,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4284,(R Z7479 u108 108),(R u79 Z646 79)⟩,⟨Z1447,(R Z5161 u102 102),Z1447,Z1447⟩,⟨(R Z2238 u108 108),Z5668,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3234 63),Z6572,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4612 u102 102),Z7698,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1725,Z5273,Z1725,Z1725⟩,⟨(R (R Z2400 u102 102) u126 126),Z5825,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3462,Z6974,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3722,Z7149,(R u68 Z177 68)⟩,⟨Z1076,(R (R Z4816 u72 72) u90 90),Z1076,Z1076⟩,⟨Z1937,(R Z5414 u126 126),Z1937,Z1937⟩,⟨Z2700,Z6198,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z437 65),(R Z4028 u72 72),Z7280,(R u65 Z437 65)⟩,⟨Z1280,Z5071,Z1280,Z1280⟩,⟨Z2110,(R Z5545 u90 90),Z2110,Z2110⟩,⟨(R u63 Z3024 63),Z6434,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z695,Z4358,Z7598,Z695⟩,⟨Z1494,(R Z5194 u90 90),Z1494,Z1494⟩,⟨Z2300,Z5763,Z2300,Z2300⟩,⟨(R u127 Z3259 127),Z6618,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z902,Z4680,Z7734,Z902⟩,⟨Z1773,Z5292,Z1773,Z1773⟩,⟨Z2479,Z6032,Z2479,Z2479⟩,⟨Z3521,(R Z6996 u108 108),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7028 u108 108),(R u65 Z25 65)⟩,⟨Z964,(R Z4766 u72 72),(R Z7777 u108 108),Z964⟩,⟨Z1823,(R Z5313 u90 90),Z1823,Z1823⟩,⟨(R u113 Z2535 113),Z6078,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z247,Z3773,Z7191,Z247⟩,⟨(R u118 Z1122 118),(R Z4861 u72 72),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2029,(R Z5453 u126 126),Z2029,Z2029⟩,⟨Z2806,Z6256,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z498 76),Z4172,Z7379,(R u76 Z498 76)⟩,⟨(R Z1364 u31 31),Z5094,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2145,(R Z5572 u90 90),Z2145,Z2145⟩,⟨Z3096,Z6498,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z726 15),Z4448,Z7649,(R u15 Z726 15)⟩,⟨Z1518,Z5219,Z1518,Z1518⟩,⟨Z2351,Z5786,Z2351,Z2351⟩,⟨Z3318,Z6892,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,Z7098,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4783 u72 72) u126 126),Z7827,(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R Z5338 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2632 113),Z6124,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3864,Z7235,(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1185 24),(R Z4879 u72 72),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2045,Z5486,Z2045,Z2045⟩,⟨(R u24 Z2878 24),Z6306,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4244,(R Z7439 u108 108),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1398,(R Z5129 u102 102),Z1398,Z1398⟩,⟨(R Z2184 u108 108),Z5614,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3164 127),Z6540,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4568,Z7675,(R u79 Z753 79)⟩,⟨Z1659,Z5243,Z1659,Z1659⟩,⟨Z2367,(R Z5803 u102 102),Z2367,Z2367⟩,⟨Z3395,Z6929,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3684,(R Z7123 u108 108),(R Z113 u4 4)⟩,⟨Z1049,(R Z4800 u72 72),Z1049,Z1049⟩,⟨(R Z1918 u102 102),(R Z5384 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2680,Z6170,Z2680,Z2680⟩⟩,⟨⟨(R Z349 u72 72),(R Z3982 u72 72),Z7258,(R Z349 u72 72)⟩,⟨(R u24 Z1201 24),(R Z4901 u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2081 u72 72),(R Z5511 u90 90),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u113 Z2953 113),Z6408,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4316 u90 90),Z7572,(R u79 Z657 79)⟩,⟨(R Z1469 u31 31),Z5172,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2244,(R Z5678 u102 102),Z2244,Z2244⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6582 u108 108),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4628,Z7705,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1734,(R Z5277 u102 102),Z1734,Z1734⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5839,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3488,Z6979,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3733,(R Z7163 u108 108),(R (R u68 Z190 68) u72 72)⟩,⟨Z1081,(R (R Z4822 u72 72) u90 90),Z1081,Z1081⟩,⟨Z1977,(R Z5421 u90 90),Z1977,Z1977⟩,⟨(R u49 Z2719 49),Z6212,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4038 u72 72),Z7304,(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),Z5075,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2116,(R (R Z5550 u90 90) u126 126),Z2116,Z2116⟩,⟨(R u127 Z3049 127),Z6450,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z706,(R Z4368 u126 126),(R Z7613 u108 108),Z706⟩,⟨Z1499,Z5200,Z1499,Z1499⟩,⟨Z2318,Z5769,Z2318,Z2318⟩,⟨(R u127 Z3263 127),(R Z6636 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4696,Z7742,(R (R Z915 u90 90) u114 114)⟩,⟨Z1788,Z5296,Z1788,Z1788⟩,⟨(R Z2502 u108 108),Z6040,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3547,Z7002,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3560,Z7009,(R u1 Z8 1)⟩,⟨Z939,Z4716,Z7750,Z939⟩,⟨Z1799,Z5301,Z1799,Z1799⟩,⟨(R u49 Z2510 49),Z6054,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3746,Z7176,(R u1 Z213 1)⟩,⟨(R u24 Z1090 24),(R (R Z4829 u72 72) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2001,(R Z5427 u90 90),Z2001,Z2001⟩,⟨(R u113 Z2738 113),Z6222,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z459,Z4124,Z7339,Z459⟩,⟨Z1293,Z5081,Z1293,Z1293⟩,⟨Z2128,(R (R Z5556 u90 90) u102 102),Z2128,Z2128⟩,⟨(R u127 Z3061 127),Z6460,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z713,(R Z4396 u90 90),Z7633,Z713⟩,⟨(R u32 Z1504 32),Z5205,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2330,Z5774,Z2330,Z2330⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6654 u108 108),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7046,(R u65 Z30 65)⟩,⟨Z970,(R Z4771 u72 72),(R Z7788 u108 108),Z970⟩,⟨Z1832,Z5319,Z1832,Z1832⟩,⟨(R u49 Z2544 49),Z6088,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z268,Z3799,(R Z7197 u108 108),Z268⟩,⟨Z1142,(R Z4866 u72 72),Z1142,Z1142⟩,⟨Z2034,Z5469,Z2034,Z2034⟩,⟨(R u127 Z2834 127),Z6268,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4194,(R Z7389 u108 108),(R u15 Z531 15)⟩,⟨Z1375,(R Z5102 u90 90),Z1375,Z1375⟩,⟨(R Z2157 u58 58),(R Z5579 u90 90),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u122 Z3108 122),Z6510,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4480 u102 102),Z7657,(R u79 Z742 79)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5225 u90 90),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨Z2356,(R Z5791 u102 102),Z2356,Z2356⟩,⟨Z3325,Z6905,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,Z7107,(R u65 Z67 65)⟩,⟨(R u68 Z1012 68),(R Z4789 u72 72),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1873,(R Z5373 u102 102),Z1873,Z1873⟩,⟨Z2645,Z6136,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R Z7243 u108 108),(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z4886 u72 72),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2050,(R Z5498 u126 126),Z2050,Z2050⟩,⟨(R u118 Z2897 118),Z6326,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4254,(R Z7448 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u32 Z1412 32),Z5151,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2203,(R Z5622 u102 102),Z2203,Z2203⟩,⟨(R (R Z3199 u54 54) u58 58),(R Z6550 u108 108),(R (R Z3199 u54 54) u58 58),(R (R Z3199 u54 54) u58 58)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4588 u126 126),Z7689,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5254,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2381,(R Z5812 u102 102),Z2381,Z2381⟩,⟨Z3418,Z6961,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R Z7132 u108 108),(R u65 Z126 65)⟩,⟨Z1058,(R Z4807 u72 72),Z1058,Z1058⟩,⟨Z1925,Z5393,Z1925,Z1925⟩,⟨Z2692,Z6184,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z414 1),(R Z3992 u72 72),(R Z7267 u108 108),(R u1 Z414 1)⟩,⟨Z1242,(R Z5059 u90 90),Z1242,Z1242⟩,⟨Z2095,(R (R Z5523 u90 90) u102 102),Z2095,Z2095⟩,⟨(R (R u122 (R Z3012 u114 114) 122) u126 126),Z6420,(R (R u122 (R Z3012 u114 114) 122) u126 126),(R (R u122 (R Z3012 u114 114) 122) u126 126)⟩⟩,⟨⟨Z671,(R Z4334 u102 102),Z7588,Z671⟩,⟨Z1480,Z5179,Z1480,Z1480⟩,⟨Z2253,(R Z5755 u102 102),Z2253,Z2253⟩,⟨(R u127 Z3252 127),Z6592,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z864,Z4652,Z7714,Z864⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5282 u102 102),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5853,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3496,Z6986,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z7013,(R u1 Z18 1)⟩,⟨Z949,(R Z4751 u72 72),Z7756,Z949⟩,⟨Z1814,(R Z5306 u126 126),Z1814,Z1814⟩,⟨(R u49 Z2518 49),Z6062,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,Z7180,(R u65 Z227 65)⟩,⟨(R u118 Z1109 118),(R (R Z4837 u72 72) u126 126),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2009,Z5431,Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z6242,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4140,Z7353,(R Z483 u12 12)⟩,⟨Z1302,Z5085,Z1302,Z1302⟩,⟨Z2135,(R Z5561 u90 90),Z2135,Z2135⟩,⟨Z3079,Z6468,Z3079,Z3079⟩⟩,⟨⟨Z717,(R Z4412 u90 90),(R Z7638 u108 108),Z717⟩,⟨Z1510,Z5210,Z1510,Z1510⟩,⟨Z2343,(R Z5778 u126 126),Z2343,Z2343⟩,⟨(R u63 Z3272 63),(R Z6674 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7063 u108 108),Z35⟩,⟨(R u24 Z975 24),(R Z4776 u72 72),(R Z7803 u108 108),(R u24 Z975 24)⟩,⟨(R Z1844 u4 4),Z5324,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u49 Z2597 49),Z6104,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z272,Z3830,Z7221,Z272⟩,⟨Z1174,(R (R Z4870 u72 72) u102 102),Z1174,Z1174⟩,⟨Z2038,(R Z5473 u102 102),Z2038,Z2038⟩,⟨(R u127 Z2846 127),(R Z6276 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4222,Z7425,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1389,(R Z5108 u90 90),Z1389,Z1389⟩,⟨(R u122 Z2170 122),(R Z5584 u90 90),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3124,Z6518,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z746 79),Z4500,Z7664,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5229 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2360,(R Z5796 u102 102),Z2360,Z2360⟩,⟨Z3345,Z6909,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,Z7111,(R u65 Z71 65)⟩,⟨Z1025,(R Z4793 u72 72),Z1025,Z1025⟩,⟨Z1886,Z5377,Z1886,Z1886⟩,⟨Z2667,Z6148,Z2667,Z2667⟩⟩,⟨⟨(R u15 Z318 15),Z3880,Z7249,(R u15 Z318 15)⟩,⟨(R u24 Z1194 24),(R Z4891 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2062,Z5503,Z2062,Z2062⟩,⟨(R u49 Z2926 49),Z6334,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4278 u102 102),Z7465,(R u15 Z631 15)⟩,⟨(R u76 Z1430 76),(R Z5158 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2235,Z5648,Z2235,Z2235⟩,⟨(R (R Z3203 u54 54) u58 58),Z6558,(R (R Z3203 u54 54) u58 58),(R (R Z3203 u54 54) u58 58)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4600 u102 102),Z7693,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1712,Z5269,Z1712,Z1712⟩,⟨(R Z2397 u126 126),(R (R Z5816 u102 102) u126 126),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3456,Z6971,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R Z7140 u108 108),(R u65 Z130 65)⟩,⟨Z1072,(R (R Z4812 u72 72) u126 126),Z1072,Z1072⟩,⟨Z1931,(R Z5411 u126 126),Z1931,Z1931⟩,⟨(R Z2696 u114 114),Z6192,(R Z2696 u114 114),(R Z2696 u114 114)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4016 u72 72) u102 102),Z7274,(R u1 Z424 1)⟩,⟨Z1273,Z5068,Z1273,Z1273⟩,⟨Z2107,(R (R Z5531 u90 90) u126 126),Z2107,Z2107⟩,⟨(R (R u122 (R (R Z3017 u90 90) u114 114) 122) u126 126),Z6428,(R (R u122 (R (R Z3017 u90 90) u114 114) 122) u126 126),(R (R u122 (R (R Z3017 u90 90) u114 114) 122) u126 126)⟩⟩,⟨⟨Z690,Z4350,(R Z7592 u108 108),Z690⟩,⟨Z1491,(R Z5191 u126 126),Z1491,Z1491⟩,⟨(R Z2264 u12 12),(R Z5759 u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3256 127),(R Z6612 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z887,Z4668,(R Z7724 u108 108),Z887⟩,⟨Z1765,Z5286,Z1765,Z1765⟩,⟨Z2476,(R Z5865 u126 126),Z2476,Z2476⟩,⟨Z3506,Z6993,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7019,(R u65 Z22 65)⟩,⟨Z960,(R Z4758 u72 72),(R Z7771 u108 108),Z960⟩,⟨Z1819,Z5310,Z1819,Z1819⟩,⟨(R u113 Z2532 113),Z6072,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,Z7184,(R u65 Z238 65)⟩,⟨Z1119,(R (R Z4848 u72 72) u126 126),Z1119,Z1119⟩,⟨Z2025,(R Z5445 u102 102),Z2025,Z2025⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z6250,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u76 Z489 76),Z4160,(R Z7372 u108 108),(R u76 Z489 76)⟩,⟨Z1343,Z5090,Z1343,Z1343⟩,⟨Z2140,(R Z5566 u90 90),Z2140,Z2140⟩,⟨(R Z3093 u58 58),Z6482,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z721,Z4432,Z7645,Z721⟩,⟨(R u32 Z1514 32),Z5215,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2348,Z5783,Z2348,Z2348⟩,⟨(R u127 Z3296 127),Z6692,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z7076,(R u1 Z43 1)⟩,⟨(R u24 Z983 24),(R Z4780 u72 72),Z7819,(R u24 Z983 24)⟩,⟨(R u68 Z1851 68),(R Z5328 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2622 113),Z6112,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3861,Z7231,(R Z294 u72 72)⟩,⟨(R Z1180 u88 88),(R (R Z4874 u72 72) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2042,(R Z5479 u102 102),Z2042,Z2042⟩,⟨(R u127 Z2852 127),Z6284,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4238,Z7435,(R u79 Z556 79)⟩,⟨Z1394,(R Z5113 u90 90),Z1394,Z1394⟩,⟨Z2180,(R Z5608 u102 102),Z2180,Z2180⟩,⟨(R u63 Z3140 63),Z6534,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4560,Z7670,(R u79 Z750 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R (R Z5234 u90 90) u126 126),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2364,(R Z5800 u102 102),Z2364,Z2364⟩,⟨Z3375,Z6913,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,Z7118,(R u1 Z102 1)⟩,⟨Z1045,(R Z4797 u72 72),Z1045,Z1045⟩,⟨Z1897,(R Z5381 u126 126),Z1897,Z1897⟩,⟨Z2671,Z6156,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7253,(R u79 Z343 79)⟩,⟨(R u24 Z1198 24),(R Z4898 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5507 u126 126),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6402,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4306,Z7567,(R u79 Z647 79)⟩,⟨Z1452,(R Z5162 u102 102),Z1452,Z1452⟩,⟨(R Z2240 u108 108),Z5669,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3237 63),Z6574,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4616 u102 102),Z7699,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1726,Z5274,Z1726,Z1726⟩,⟨Z2401,Z5832,Z2401,Z2401⟩,⟨Z3464,Z6975,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3724,Z7154,(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1077 24),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1939,(R Z5417 u126 126),Z1939,Z1939⟩,⟨(R u49 Z2712 49),Z6200,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4032 u72 72),(R Z7283 u108 108),(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),(R Z5072 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2112,(R Z5547 u90 90),Z2112,Z2112⟩,⟨(R u63 Z3025 63),Z6436,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z702,Z4360,(R Z7600 u108 108),Z702⟩,⟨Z1495,Z5195,Z1495,Z1495⟩,⟨Z2312,Z5764,Z2312,Z2312⟩,⟨(R u127 Z3260 127),Z6620,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z912 u90 90) u114 114),Z4684,(R Z7736 u108 108),(R (R Z912 u90 90) u114 114)⟩,⟨Z1774,Z5293,Z1774,Z1774⟩,⟨Z2494,Z6034,Z2494,Z2494⟩,⟨Z3522,Z6997,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z7037,(R u65 Z26 65)⟩,⟨Z965,(R (R Z4767 u72 72) u126 126),Z7778,Z965⟩,⟨Z1824,Z5314,Z1824,Z1824⟩,⟨(R u113 Z2536 113),Z6080,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z261,Z3774,Z7192,Z261⟩,⟨(R Z1123 u88 88),(R Z4862 u72 72),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2030,(R Z5464 u102 102),Z2030,Z2030⟩,⟨(R u63 Z2814 63),Z6258,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z500 76),Z4176,Z7380,(R u76 Z500 76)⟩,⟨(R Z1366 u31 31),Z5098,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2147,(R Z5573 u90 90),Z2147,Z2147⟩,⟨(R Z3097 u58 58),Z6500,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z728 15),Z4452,Z7652,(R u15 Z728 15)⟩,⟨Z1519,Z5220,Z1519,Z1519⟩,⟨Z2352,(R Z5787 u126 126),Z2352,Z2352⟩,⟨Z3320,Z6895,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3647,Z7100,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4784 u72 72),(R Z7834 u108 108),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R (R Z5339 u90 90) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2633 113),Z6126,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3866,Z7238,(R Z298 u102 102)⟩,⟨(R u24 Z1186 24),(R Z4880 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2046,Z5492,Z2046,Z2046⟩,⟨(R Z2880 u54 54),Z6310,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4246,Z7440,(R u76 (R u68 Z602 68) 76)⟩,⟨(R u32 Z1399 32),Z5133,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z6542,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4572,(R Z7678 u108 108),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5245,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2368,(R Z5807 u102 102),Z2368,Z2368⟩,⟨Z3397,Z6935,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3686,Z7125,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1051,(R Z4801 u72 72),Z1051,Z1051⟩,⟨(R Z1919 u102 102),(R Z5386 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2681,Z6172,Z2681,Z2681⟩⟩,⟨⟨(R u24 Z356 24),(R Z3984 u72 72),(R Z7260 u108 108),(R u24 Z356 24)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z4902 u72 72) u126 126),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5514 u90 90),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u113 Z2955 113),Z6410,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z658 79),Z4318,(R Z7573 u108 108),(R u79 Z658 79)⟩,⟨(R Z1470 u31 31),Z5173,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2245,(R (R Z5679 u102 102) u126 126),Z2245,Z2245⟩,⟨(R u127 Z3248 127),(R Z6584 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4636,Z7706,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1735,(R Z5278 u102 102),Z1735,Z1735⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5841,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3489,Z6982,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z194,Z3735,(R Z7164 u108 108),Z194⟩,⟨Z1082,(R (R Z4823 u72 72) u90 90),Z1082,Z1082⟩,⟨Z1978,(R (R Z5422 u90 90) u102 102),Z1978,Z1978⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6214 u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4040 u72 72),Z7329,(R u65 Z449 65)⟩,⟨Z1287,Z5076,Z1287,Z1287⟩,⟨Z2119,(R (R Z5552 u90 90) u102 102),Z2119,Z2119⟩,⟨(R u127 Z3050 127),Z6452,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z708,(R Z4376 u90 90),Z7614,Z708⟩,⟨Z1500,Z5201,Z1500,Z1500⟩,⟨Z2319,Z5770,Z2319,Z2319⟩,⟨Z3264,Z6638,Z3264,Z3264⟩⟩,⟨⟨Z917,Z4700,(R Z7743 u108 108),Z917⟩,⟨Z1789,(R Z5297 u126 126),Z1789,Z1789⟩,⟨(R Z2503 u108 108),Z6042,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3553,Z7003,Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33899 ok33899)
