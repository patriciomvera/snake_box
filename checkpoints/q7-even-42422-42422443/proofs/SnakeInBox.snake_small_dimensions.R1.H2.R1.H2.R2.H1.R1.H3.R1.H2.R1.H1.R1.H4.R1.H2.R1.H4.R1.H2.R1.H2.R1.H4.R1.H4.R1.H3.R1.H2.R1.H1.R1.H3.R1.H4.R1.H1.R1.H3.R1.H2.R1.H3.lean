import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s34104 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 9002902928456405270596) (lf 57349)) (node (lf 2214830097) (lf 954868685393788968) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1044940128319766570) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 747678904554389524) (lf 16040714415) (lf 16040714415))) (node (node (lf 40133852274697) (lf 954852740864573456) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 9150566947541339553850) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 50033618231379) (lf 107759388057668) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 107756703318052) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 6198808649475800924176) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 105012756471820) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126020317460381850) (lf 74770012209160) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056431) (lf 882796793678037030) (lf 2056431) (lf 2056431))) (node (node (lf 18143619751945) (lf 119859653066776) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393243) (lf 105013292859412) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577781959) (lf 666609713886167052) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 1098989367538040880) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3260771) (lf 1098987168514834502) (lf 1597575)) (node (lf 30239724199943) (lf 9298113868637915480104) (lf 30239724199943) (lf 30239724199943)) (node (lf 6107553867) (lf 127550328922160) (lf 6107553867) (lf 6107553867)) (node (lf 1974510) (lf 882786895388868628) (lf 1974510) (lf 1974510))) (node (node (lf 1138699) (lf 136352529055768) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1117009268706312276) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 1044946177043005514) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130805) (lf 101162317971492) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731932296) (lf 7822239221555506102288) (lf 9731932296) (lf 9731932296)) (node (lf 134153036562580) (lf 74773166325768) (lf 134153036562580) (lf 134153036562580)) (node (lf 942187) (lf 828737101985349640) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1044928579018031146) (lf 3350935) (lf 3350935))) (node (node (lf 10537361547) (lf 1117012562409111576) (lf 10537361547) (lf 10537361547)) (node (lf 1581245) (lf 945837291984273428) (lf 1581245) (lf 1581245)) (node (lf 108807751456828358694338600) (lf 945832893064970252) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408183) (lf 8560199075189475590194) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 134148204101712) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 1135012670891589678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5033730061) (lf 1098983324385181746) (lf 5033730061) (lf 5033730061)) (node (lf 16846315699) (lf 9002839851673342902292) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 113262583898190) (lf 13624369291) (lf 13624369291)) (node (lf 61026049777679) (lf 1117009263874179144) (lf 61026049777679) (lf 61026049777679)) (node (lf 1745093) (lf 115461539594322) (lf 1745093) (lf 1745093)) (node (lf 16980598971) (lf 111056043720740) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 8855364976076177129488) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 945860934235734024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929278100447367282850) (lf 8560117987306438590472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 1098971775352045610) (lf 3326229) (lf 3326229))) (node (node (lf 10477894764999764770828) (lf 1135012669683630108) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953567420) (lf 111063492804644) (lf 12953567420) (lf 12953567420)) (node (lf 1925227) (lf 7231952416195958210572) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 9002893914660080746552) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 1116998272918945846) (lf 57727649128485) (lf 57727649128485)) (node (lf 113813011087502) (lf 945860937725395004) (lf 113813011087502) (lf 113813011087502)) (node (lf 16443662549) (lf 1098959680724140052) (lf 16443662549) (lf 16443662549))) (node (node (lf 5301739535) (lf 116561319460936) (lf 5301739535) (lf 5301739535)) (node (lf 1369121227842846736) (lf 8855401038958056620110) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16577650839) (lf 630578721870413832) (lf 16577650839) (lf 16577650839)) (node (lf 14020102025499227553852) (lf 945847186716229670) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1237015) (lf 927827290380009496) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 860290892316508172) (lf 12953526441) (lf 12953526441)) (node (lf 1892455) (lf 7748524298456525225992) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 103359462211632) (lf 3473695) (lf 3473695))) (node (node (lf 270359) (lf 783718698971414568) (lf 270359) (lf 270359)) (node (lf 125357547602052) (lf 882810541465698342) (lf 125357547602052) (lf 125357547602052)) (node (lf 1957999) (lf 8560181039900245147660) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 8560172059089269456956) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 90119) (lf 3490135) (lf 945863679390908484) (lf 90119)) (node (lf 352291) (lf 1135012670488936488) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 105015708942384) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722695761) (lf 945837291111481364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79791760605864921497911300) (lf 107214597963800) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32438747488267) (lf 119859653066824) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438002440724053245970) (lf 108864469598278) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 115454224236580) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361882121) (lf 7895909104260166680592) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685041813) (lf 12818571312) (lf 12685041813) (lf 12685041813)) (node (lf 16980336853) (lf 74772159692808) (lf 16980336853) (lf 16980336853)) (node (lf 1958079) (lf 8560199068592405823526) (lf 1958079) (lf 1958079))) (node (node (lf 10330320810210796666888) (lf 116553870278680) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227824150619963546) (lf 105013292957716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908841) (lf 7453151215494289850380) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 134148203872304) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3178857) (lf 1098987168515063878) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 8855256906177794457646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181262859) (lf 134153237332016) (lf 7181262859) (lf 7181262859)) (node (lf 7986913395) (lf 1044916484390125588) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033287691) (lf 92369916067880) (lf 5033287691) (lf 5033287691)) (node (lf 1392780) (lf 1117010368217940054) (lf 1392780) (lf 1392780)) (node (lf 1531287650685304900) (lf 1098989372571549770) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712114409) (lf 103359462211620) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570207763) (lf 954868683783176208) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 105012487651336) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990885) (lf 74772159791112) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 8560090984400371990570) (lf 3260681) (lf 3260681))) (node (node (lf 14698111123) (lf 8855193845887406506012) (lf 14698111123) (lf 14698111123)) (node (lf 1548445) (lf 81371108990996) (lf 1548445) (lf 1548445)) (node (lf 132506789404841) (lf 747674509326467084) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 97863783284786) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 8855401021365870575662) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315529741) (lf 891817741928415288) (lf 7315529741) (lf 7315529741)) (node (lf 66528306159701) (lf 7305793440084505690132) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1946296333) (lf 116561320345684) (lf 1946296333) (lf 1946296333)) (node (lf 91277957943849737030778894) (lf 1135024762163740744) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295802005) (lf 127550597431391) (lf 14295802005) (lf 14295802005)) (node (lf 16846119099) (lf 127550328799268) (lf 16846119099) (lf 16846119099))) (node (node (lf 46730922074117) (lf 8855391997673941401616) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339772715033) (lf 105012488142856) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 7305757404690416893960) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 945853783786012720) (lf 3473689) (lf 3473689))) (node (node (lf 10478020867438799912972) (lf 1080949679992668188) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 614467) (lf 115455096930340) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 828739304498331660) (lf 8255266891) (lf 8255266891)) (node (lf 3211591) (lf 9002902921859335503928) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 1135007169977581622) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465225) (lf 891820491177246788) (lf 5436465225) (lf 5436465225)) (node (lf 16712114389) (lf 828753594659684388) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301723143) (lf 1117009268907638868) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 9150566958536455831630) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 6567707497755597504520) (lf 2040023) (lf 2040023)) (node (lf 139105000128700) (lf 7231925408891845099558) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 5838675991) (lf 92363808899096) (lf 5838675991) (lf 5838675991)) (node (lf 1116998273120780456) (lf 891789698409218060) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7047274535) (lf 909801896888844296) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 891820483057057840) (lf 3195173) (lf 3195173))) (node (node (lf 778267) (lf 9297942731852075089960) (lf 778267) (lf 778267)) (node (lf 47834058006599) (lf 945860936248999974) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960527) (lf 8560199054298754662412) (lf 7449960527) (lf 7449960527)) (node (lf 3490127) (lf 909830484191166524) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1044942872938086468) (lf 1106053)) (node (lf 1466531) (lf 981877083783888936) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 108864469516336) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454063665) (lf 747678905225494548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 92918464454791) (lf 13086818328) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736874783047434250) (lf 954876383585796174) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 1044943972181205062) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621122665) (lf 909824986230177828) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 82209907429028706310520840) (lf 7600815242275805528080) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16443220153) (lf 115461539487826) (lf 16443220153) (lf 16443220153)) (node (lf 138553096568988) (lf 747672308155727880) (lf 138553096568988) (lf 138553096568988)) (node (lf 8658034801) (lf 1098969576328790054) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428900450345582600) (lf 136347495497752) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 173726931304476) (lf 882810540257738772) (lf 173726931304476) (lf 173726931304476)) (node (lf 57731273269289) (lf 9002677717688710758412) (lf 57731273269289) (lf 57731273269289)) (node (lf 3309873) (lf 127550597431344) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3244397) (lf 1098989367538090058) (lf 872488965)) (node (lf 127005338443943) (lf 8855274920576303972398) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173398212802) (lf 882803389875388466) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986896947) (lf 7748434233061047418900) (lf 7986896947) (lf 7986896947))) (node (node (lf 80396297311661228071944203) (lf 105565331415094) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1433647) (lf 1135043458425127032) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 127556167467088) (lf 14295916741) (lf 14295916741)) (node (lf 1121531563521933496) (lf 107757508788260) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 1135012668878323728) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 860290892048072712) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990887) (lf 1098953083654111240) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 828755795293700138) (lf 3375377) (lf 3375377))) (node (node (lf 8043618171440365453450) (lf 9150368772665060474908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 12818186276) (lf 516155) (lf 516155)) (node (lf 136904835899561) (lf 882782497342357516) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 9003056040948131495986) (lf 3391803) (lf 3391803)))) (node (node (node (lf 882786900221427845) (lf 3375481) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31339370061863) (lf 9298276001523035996206) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523139655) (lf 945860937456959544) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681444) (lf 891794095449096212) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246859) (lf 131954281152579) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260774) (lf 1117024657037197384) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 127550597431332) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10182981046450943836164) (lf 9150548910053085855760) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405154423445192728) (lf 666609717040283660) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 7315693605) (lf 7453367386077380771848) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 882806686598234160) (lf 3391773) (lf 3391773))) (node (node (lf 10537361549) (lf 8043708243428550230044) (lf 10537361549) (lf 10537361549)) (node (lf 1663171) (lf 12818677796) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 846753703007846412) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 1044936275599687736) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826477860678582308) (lf 927847088837476410) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 44535523123217) (lf 107757508788287) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147495) (lf 91264834125860) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745239183) (lf 105562780139536) (lf 11745239183) (lf 11745239183)) (node (lf 11289920815357025861650) (lf 9150566961834990714964) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765696389844703002650) (lf 7305577260705321746440) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1056831) (lf 7231952430489609371686) (lf 1056831) (lf 1056831))) (node (node (lf 14429642899) (lf 1080959575597105176) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 76972189941772) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 74774039101448) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 1044942872669356080) (lf 3326245) (lf 3326245))) (node (node (lf 1269911) (lf 8043600163634562908200) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 105014769352746) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194347) (lf 1044912086343876620) (lf 16175194347) (lf 16175194347)) (node (lf 3342673) (lf 103361341423676) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 909835983628353606) (lf 1597573)) (node (lf 10773348921001831055364) (lf 8043708250025619996712) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12101424440460528091144) (lf 12818448432) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 111225898279995991730552880) (lf 765693303735009300) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 756683911430455428) (lf 116561319460888) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15772016811) (lf 1117005970171428942) (lf 15772016811) (lf 15772016811)) (node (lf 8043744303020015894674) (lf 111063492853834) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 882806686598234148) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 79724123619464) (lf 8855220860888101011472) (lf 79724123619464) (lf 79724123619464)) (node (lf 134153036562610) (lf 630578720997998600) (lf 134153036562610) (lf 134153036562610)) (node (lf 843877) (lf 747672310303211528) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 882798990016774186) (lf 3260675) (lf 3260675))) (node (node (lf 3959644179) (lf 981897974504865816) (lf 3959644179) (lf 3959644179)) (node (lf 1548475) (lf 909808494965243924) (lf 1548475) (lf 1548475)) (node (lf 66527500509225) (lf 846753699786424332) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277107) (lf 882803388868755506) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 115455969345616) (lf 1409392645)) (node (lf 127005875364007) (lf 963875885051199534) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 97862910869554) (lf 5436432453) (lf 5436432453)) (node (lf 16443662547) (lf 828743700665794580) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 107215270133818) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 1080977167783411784) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416787) (lf 134153237332048) (lf 16443416787) (lf 16443416787)) (node (lf 8255135803) (lf 1098986069003108388) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 1080943082922901520) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 891787499385962504) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 9002812823478508863496) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 9002893906963499352106) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 954868684588482588) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 105015977410596) (lf 1564859) (lf 1564859)) (node (lf 1080992019110461608) (lf 1044912086343614476) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3350935) (lf 882806687403638840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 954868686333313078) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 882810542942093372) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250566740) (lf 909808495837659156) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 702640716170477700) (lf 138551351337084) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189333009) (lf 8043735292514105196622) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650899) (lf 7231754255613330292744) (lf 16577650899) (lf 16577650899)) (node (lf 70926889492541) (lf 828753594659766310) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537312389) (lf 9150666003643397701648) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 860280996711710732) (lf 12953526455) (lf 12953526455)) (node (lf 16443580645) (lf 882780301003620360) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 1044936275599491120) (lf 3522845) (lf 3522845))) (node (node (lf 12684861589) (lf 8855419025868775440412) (lf 12684861589) (lf 12684861589)) (node (lf 97926681115941660810297348) (lf 105014500917286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194667) (lf 8560172032700990390284) (lf 7584194667) (lf 7584194667)) (node (lf 3457353) (lf 1044936275868319800) (lf 3457353) (lf 3457353)))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 22541129293831) (lf 22541129293831)) (node (lf 128105521160329) (lf 1116998273187381306) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583965201) (lf 945863680263340100) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 93463857414180) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 981863889643962384) (lf 11745222791) (lf 11745222791)) (node (lf 12550824083) (lf 9298239994716249522262) (lf 12550824083) (lf 12550824083)) (node (lf 14698569883) (lf 8559955857719852957704) (lf 14698569883) (lf 14698569883)) (node (lf 974959) (lf 7453367402570055188518) (lf 974959) (lf 974959))) (node (node (lf 963870385950048390) (lf 12885491736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 105012756578316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257863) (lf 1044909887589253128) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 1044943972181000240) (lf 3326247) (lf 3326247))) (node (node (lf 1564823) (lf 837761894499958824) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 891817740988891178) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943823) (lf 945832894810177548) (lf 16040943823) (lf 16040943823)) (node (lf 3293523) (lf 891820483728162884) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 909834882237677636) (lf 90117)) (node (lf 2214797329) (lf 963875884648546344) (lf 2214797329) (lf 2214797329)) (node (lf 44535120453701) (lf 105014769844266) (lf 44535120453701) (lf 44535120453701)) (node (lf 8855513644349823500462) (lf 81367081975828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 40134926016521) (lf 95668450738200) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044936279962468488) (lf 113262583201864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63227757764691) (lf 1098986074036666436) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880247) (lf 108856349163556) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854093) (lf 6420169578360718196752) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685090995) (lf 105013293342740) (lf 12685090995) (lf 12685090995)) (node (lf 1794261) (lf 828737101985251336) (lf 1794261) (lf 1794261)) (node (lf 2056383) (lf 7748524314949199642662) (lf 2056383) (lf 2056383))) (node (node (lf 31338296188949) (lf 131954281152536) (lf 31338296188949) (lf 31338296188949)) (node (lf 102816351084699) (lf 860278798225293332) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 6789068428839538032652) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 115454224498736) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204363) (lf 3309923) (lf 8560235114981610897478) (lf 1204363)) (node (lf 56628540203047) (lf 9298239969427482083368) (lf 56628540203047) (lf 56628540203047)) (node (lf 7181295691) (lf 7248273456) (lf 7181295691) (lf 7181295691)) (node (lf 16175186152) (lf 909808493555744788) (lf 16175186152) (lf 16175186152))) (node (node (lf 2885787659) (lf 105564056289308) (lf 2885787659) (lf 2885787659)) (node (lf 12684976269) (lf 1135023667215827028) (lf 12684976269) (lf 12684976269)) (node (lf 46734814781461) (lf 1044946171204460618) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130793) (lf 1098979471933243428) (lf 16712130793) (lf 16712130793))) (node (node (lf 1204243) (lf 864793392700669968) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 860278797419986952) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 846751500763267080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490055) (lf 93465736511530) (lf 3490055) (lf 3490055))) (node (node (lf 12550643867) (lf 864783497901178908) (lf 12550643867) (lf 12550643867)) (node (lf 12953559197) (lf 1044940126843371540) (lf 12953559197) (lf 12953559197)) (node (lf 108807751488355205487591464) (lf 1044912086343516172) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 9002920932959310135346) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 1044950569519480914) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 1116988373153153070) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315480589) (lf 860290895269298232) (lf 7315480589) (lf 7315480589)) (node (lf 16309182643) (lf 7231970434992514236436) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 113262785462350) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 981902372551442504) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 2007253) (lf 115455969452114) (lf 2007253) (lf 2007253)) (node (lf 16846315739) (lf 1044946171204288548) (lf 16846315739) (lf 16846315739))) (node (node (lf 46730922074131) (lf 9298086833846011674640) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 945830694914506760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 828737105475076104) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 1044928579286925354) (lf 3375385) (lf 3375385))) (node (node (lf 10478020867438799962132) (lf 927827290380369948) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12953567416) (lf 12818448420) (lf 12953567416) (lf 12953567416)) (node (lf 7449976939) (lf 7305739392490930634764) (lf 7449976939) (lf 7449976939)) (node (lf 3293509) (lf 891813886658396216) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 1135012671428460598) (lf 31338833158153) (lf 31338833158153)) (node (lf 130855776895118) (lf 1044940129527726140) (lf 130855776895118) (lf 130855776895118)) (node (lf 139104933028069) (lf 1044916484659019796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239499) (lf 131952334995528) (lf 3154239499) (lf 3154239499)) (node (lf 1369155862660497448) (lf 9150548944137946316878) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1108003719927611542) (lf 9002641686692668473352) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980599029) (lf 1044926379994775590) (lf 16980599029) (lf 16980599029))) (node (node (lf 1677910035) (lf 783718697226534936) (lf 1677910035) (lf 1677910035)) (node (lf 16711688377) (lf 882810539720867852) (lf 16711688377) (lf 16711688377)) (node (lf 7449944167) (lf 8560181037701221892104) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 945859281344233520) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 7822203205952626606120) (lf 270351) (lf 270351)) (node (lf 1026937276495052932) (lf 909832139229970470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211047) (lf 9002902897670079692812) (lf 7584211047) (lf 7584211047)) (node (lf 3408207) (lf 882808888305942588) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155655) (lf 3539287) (lf 1044942872669454404) (lf 155655)) (node (lf 417827) (lf 927833887450136616) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 105015977410608) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722695729) (lf 1044916484390027284) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79791760605869319544422404) (lf 12886237208) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 58827831894059) (lf 131954281152584) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020455122562727954) (lf 108858027147334) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 127550328537124) (lf 2039929) (lf 2039929))) (node (node (lf 44533509398541) (lf 8043483056850111528976) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443220147) (lf 105015306608690) (lf 16443220147) (lf 16443220147)) (node (lf 2072789) (lf 1044909887320260616) (lf 2072789) (lf 2072789)) (node (lf 137455464202430) (lf 909818391442309158) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 10330428900450345598996) (lf 117653516124184) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 860285395295158292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642343) (lf 666609716033650700) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211569) (lf 1044950569250865200) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3211625) (lf 945866977925791818) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 9297978763947629002798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 860288695843356722) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255348851) (lf 81371108605972) (lf 8255348851) (lf 8255348851))) (node (node (lf 2885902347) (lf 105564794544174) (lf 2885902347) (lf 2885902347)) (node (lf 12617859212) (lf 1135024766727454806) (lf 12617859212) (lf 12617859212)) (node (lf 1531270608053633044) (lf 115461539381328) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905641238713) (lf 103361341259812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570453523) (lf 963875883037933584) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 860285394489851912) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876163) (lf 945830694041813000) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 9002812842170206535722) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 6715398554930970476572) (lf 12550627467) (lf 12550627467)) (node (lf 2072765) (lf 1098983322371915796) (lf 2072765) (lf 2072765)) (node (lf 136904835915945) (lf 747674511205515276) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211577) (lf 1098976173398556722) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000375941) (lf 3309941) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 9150566940944269787182) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315431437) (lf 891813887665029176) (lf 7315431437) (lf 7315431437)) (node (lf 68727329415253) (lf 882786896194338836) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9887580933094851559428) (lf 117660630409302) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 1080983764853276744) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416725) (lf 1099005865245966440) (lf 16443416725) (lf 16443416725)) (node (lf 9298289549712696230074) (lf 7248412708) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182728842672787832836) (lf 9150539902853831098384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136297) (lf 74774039224328) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258149) (lf 846751502105542664) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 1044932977064558640) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 1116978477548503068) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 127556167467044) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 9002839847275296391180) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 909828285167910968) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 8855419040162426601526) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965263) (lf 891820484734795844) (lf 7583965263) (lf 7583965263)) (node (lf 16980549861) (lf 846767993437601828) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301985295) (lf 1080983768276009050) (lf 5301985295) (lf 5301985295)) (node (lf 63225878470707) (lf 9298140911126400680014) (lf 63225878470707) (lf 63225878470707)) (node (lf 2040021) (lf 6789068426640514777096) (lf 2040021) (lf 2040021)) (node (lf 1056887) (lf 801731998506172454) (lf 1056887) (lf 1056887))) (node (node (lf 3691175943) (lf 927833887449874456) (lf 3691175943) (lf 3691175943)) (node (lf 1531963) (lf 909832137485139980) (lf 1531963) (lf 1531963)) (node (lf 7449927719) (lf 909801898767892488) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 909834881834975280) (lf 3227941) (lf 3227941))) (node (node (lf 778263) (lf 864791195287994408) (lf 778263) (lf 778263)) (node (lf 98531217821735768226848834) (lf 1044940128051331110) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927727) (lf 909804097791148044) (lf 7449927727) (lf 7449927727)) (node (lf 3539279) (lf 909830486070214716) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 9003056050843736145988) (lf 1138821)) (node (lf 1315073083908046852) (lf 1080956277062434856) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729259970569) (lf 108858027065392) (lf 57729259970569) (lf 57729259970569)) (node (lf 111225898279995991999184976) (lf 7231871355800711905300) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 92918464454789) (lf 113260637044760) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 963883582840553550) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 108864469827654) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926621122617) (lf 97861903990820) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 82209907429036952849072140) (lf 7822176171160722800656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443187349) (lf 127556167467103) (lf 16443187349) (lf 16443187349)) (node (lf 778331) (lf 6789149491433807593480) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 8560235097389424853030) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 138546787188760) (lf 1269787) (lf 1269787)) (node (lf 173731159187514) (lf 882786897200971796) (lf 173731159187514) (lf 173731159187514)) (node (lf 66528037642313) (lf 747674506507878412) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 1099005860212703280) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 945866979670638666) (lf 1409359877)) (node (lf 100616656707719) (lf 105564793798702) (lf 100616656707719) (lf 100616656707719)) (node (lf 981897982089117834) (lf 891817741525762098) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 8560090972305744085012) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 107215270101046) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 954876376337989704) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 127550328922192) (lf 16443416787) (lf 16443416787)) (node (lf 8389615731) (lf 945863679390810148) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 927820693310603280) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 882810539452432392) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892547) (lf 7453286321284087955464) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 882798990822244394) (lf 3408145) (lf 3408145))) (node (node (lf 1286173) (lf 864791194482688028) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 105015306240036) (lf 516151) (lf 516151)) (node (lf 136905372803241) (lf 891789696731316236) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440955) (lf 1098976173398786098) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 864793395250806838) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 1044940129259290680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936103172250681428) (lf 8560181044298291658772) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9731940485) (lf 131954483134576) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664260750) (lf 1135039055815114824) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 630578717038575624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732019261) (lf 1099005860212703268) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10182981046451145187332) (lf 9298122862643030704144) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1405189058262908968) (lf 105012755988492) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 7852564549) (lf 882780299124572168) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 891813885987192880) (lf 3440925) (lf 3440925))) (node (node (lf 12684861595) (lf 8855364982673246896156) (lf 12684861595) (lf 12684861595)) (node (lf 1728707) (lf 7248535588) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 7305793435686459179020) (lf 16846250155) (lf 16846250155)) (node (lf 3375433) (lf 101162318168120) (lf 3375433) (lf 3375433)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 954868686601748538) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434513) (lf 107764957970500) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 1044926379994693668) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 79169669234704) (lf 13892722831) (lf 13892722831)) (node (lf 12550856883) (lf 9150666041026793046100) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844702937114) (lf 7453151213295266594824) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007735) (lf 828753596270444582) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 1135002771930857496) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 945860934504169484) (lf 67623924949035) (lf 67623924949035)) (node (lf 108203214782563847118569510) (lf 1098953083654373384) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162407) (lf 107759387836464) (lf 3162407) (lf 3162407))) (node (node (lf 1269903) (lf 8855256902879259574312) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 860285396771553322) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194343) (lf 76973062357004) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 1098981670956695612) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 945864778902536262) (lf 1138823)) (node (lf 1315106069256880132) (lf 8855364989270316662824) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12101532530700077023240) (lf 6375997488) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 111225898279994892218925104) (lf 7231889370199221420052) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 92368171745412) (lf 117658683621400) (lf 92368171745412) (lf 92368171745412)) (node (lf 12550758539) (lf 1135020368680943694) (lf 12550758539) (lf 12550758539)) (node (lf 8929188018558074372242) (lf 111057050402890) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872496543863466164280) (lf 891813885987192868) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 79724123619464) (lf 9150368766067990708240) (lf 79724123619464) (lf 79724123619464)) (node (lf 1098981675520901268) (lf 860268901815189512) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 942181) (lf 8560036922513145774088) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 891806189405732906) (lf 3285391) (lf 3285391))) (node (node (lf 6107127819) (lf 981901273039798296) (lf 6107127819) (lf 6107127819)) (node (lf 12685107357) (lf 105013293219860) (lf 12685107357) (lf 12685107357)) (node (lf 108807751488355205487820872) (lf 882782497342259212) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309875) (lf 9002893911361545863218) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 1098993765584617552) (lf 2483134469)) (node (lf 127005875298439) (lf 981890283560714286) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315529803) (lf 945860937054306354) (lf 7315529803) (lf 7315529803)) (node (lf 16443662515) (lf 7748461254658811691028) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 12886237256) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 963886874261880904) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916693) (lf 134148203995216) (lf 14295916693) (lf 14295916693)) (node (lf 16980599027) (lf 108857020432420) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 1116971880478736400) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 909832137216704520) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925283) (lf 7231952413996934955016) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 891806190077001770) (lf 3195157) (lf 3195157))) (node (node (lf 33537319477269) (lf 963875883843239964) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 107764957872164) (lf 1564855) (lf 1564855)) (node (lf 1117020816129425576) (lf 76973062094860) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3547567) (lf 7748515317645549535288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 963875885588070454) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717199) (lf 882808887433527356) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028083) (lf 945837291111841812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 138551351017539) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 8855392031758801862734) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134423) (lf 7305541231908302716936) (lf 14430134423) (lf 14430134423)) (node (lf 68727329366077) (lf 882796790993518630) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295474325) (lf 9298239956233342550032) (lf 14295474325) (lf 14295474325)) (node (lf 12416639145) (lf 105012756086796) (lf 12416639145) (lf 12416639145)) (node (lf 15638241477) (lf 9002893888271801679880) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 101162317971504) (lf 3359007) (lf 3359007))) (node (node (lf 12684861581) (lf 6715398561528040243240) (lf 12684861581) (lf 12684861581)) (node (lf 125908377182341) (lf 860285396503117862) (lf 125908377182341) (lf 125908377182341)) (node (lf 8389501035) (lf 882782500026875916) (lf 8389501035) (lf 8389501035)) (node (lf 3162443) (lf 7305793462074738245692) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666164743) (lf 3539327) (lf 22541666164743) (lf 22541666164743)) (node (lf 101166412513416) (lf 1135012671696896058) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843385361) (lf 1044942878508122180) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130803) (lf 97859890708516) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 1080943082922508304) (lf 13892706439) (lf 13892706439)) (node (lf 16308986035) (lf 9150666044325327929434) (lf 16308986035) (lf 16308986035)) (node (lf 16846119115) (lf 666607518889443336) (lf 16846119115) (lf 16846119115)) (node (lf 974943) (lf 882796791798988838) (lf 974943) (lf 974943))) (node (node (lf 13745439023113) (lf 113262583201816) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648939) (lf 76973062479884) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257831) (lf 9003056017858387312648) (lf 15638257831) (lf 15638257831)) (node (lf 3506473) (lf 108858899480624) (lf 3506473) (lf 3506473))) (node (node (lf 1564815) (lf 8855274917277769089064) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 909832139498405930) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943791) (lf 1044912086612508684) (lf 16040943791) (lf 16040943791)) (node (lf 3342675) (lf 7748524331441874059332) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 8560199085085080240196) (lf 155653)) (node (lf 303139) (lf 1080969474960392232) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 1098983323848310826) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 882786895388770324) (lf 1974385) (lf 1974385))) (node (node (lf 40134926082057) (lf 107214061027352) (lf 40134926082057) (lf 40134926082057)) (node (lf 127555698237576) (lf 116561118134344) (lf 127555698237576) (lf 127555698237576)) (node (lf 102158438020456222141603906) (lf 1098986069003329604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 111055640854564) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854089) (lf 864776900026007568) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416606357) (lf 105014501302310) (lf 12416606357) (lf 12416606357)) (node (lf 2072795) (lf 882780298319003656) (lf 2072795) (lf 2072795)) (node (lf 2023663) (lf 8560181054193896308774) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 136352327729176) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 747678908379611156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15503777959) (lf 6936642381429482881036) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 127550328799280) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3342691) (lf 1044943972449714246) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 864791195690647598) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7181393995) (lf 12818677808) (lf 7181393995) (lf 7181393995)) (node (lf 1974504) (lf 81369229557780) (lf 1974504) (lf 1974504))) (node (node (lf 5033271307) (lf 107215269888028) (lf 5033271307) (lf 5033271307)) (node (lf 12617859212) (lf 981902379396579414) (lf 12617859212) (lf 12617859212)) (node (lf 64327135158293) (lf 111063493083210) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456441) (lf 891816085010481188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 105562780532752) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 747672311309844488) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 882780298319101960) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 7231925411090868355114) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 756690504137375772) (lf 14698127515) (lf 14698127515)) (node (lf 16980123837) (lf 1044916484390510612) (lf 16980123837) (lf 16980123837)) (node (lf 108807751488355205353373736) (lf 76973061996556) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473719) (lf 945853783786258482) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 1099005860212736104) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 9150512897748741242926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315529797) (lf 882810542673657912) (lf 7315529797) (lf 7315529797)) (node (lf 9224480056519836713138) (lf 846758099175309332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 116561118781524) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1080981565829988424) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1745045) (lf 1098993770618060882) (lf 1745045) (lf 1745045)) (node (lf 16846250203) (lf 111057922768932) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496389) (lf 7896161305839299887120) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 1044940126038065160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 9002839845076273135624) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 882803388063301680) (lf 3408153) (lf 3408153))) (node (node (lf 10478020867438799962124) (lf 963856087936204828) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 565315) (lf 6375997476) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 7453313345080875483148) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 8560181064089500958776) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 981884780365283382) (lf 57728185999397) (lf 57728185999397)) (node (lf 130855776862350) (lf 1044938474623066172) (lf 130855776862350) (lf 130855776862350)) (node (lf 16980582645) (lf 1098959680724369428) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301723147) (lf 136352529055816) (lf 5301723147) (lf 5301723147)) (node (lf 11216124826914795094032) (lf 9298122896727891165262) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761493) (lf 666607514057605128) (lf 1761493) (lf 1761493)) (node (lf 16980598973) (lf 91266713255974) (lf 16980598973) (lf 16980598973))) (node (node (lf 1677910023) (lf 819747494782369816) (lf 1677910023) (lf 1677910023)) (node (lf 16711622825) (lf 882782499154460684) (lf 16711622825) (lf 16711622825)) (node (lf 7986815079) (lf 891787500258377736) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 1044938474622779440) (lf 3522847) (lf 3522847))) (node (node (lf 778273) (lf 8855220874082240544808) (lf 778273) (lf 778273)) (node (lf 1026937276495052932) (lf 105014501179430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211023) (lf 909804095912099852) (lf 7584211023) (lf 7584211023)) (node (lf 3440975) (lf 891816085681651772) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 107759387934788) (lf 155659)) (node (lf 1368227) (lf 954855485617012776) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 107764957872176) (lf 57729259986953) (lf 57729259986953)) (node (lf 70926084186161) (lf 81371108507668) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 79791760605869320014209030) (lf 13087801368) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10994520702000933650442) (lf 136352327729224) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020456222074355730) (lf 945864786217418822) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440393833) (lf 7248150564) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44533509398537) (lf 864783497095872528) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443138197) (lf 105015709261880) (lf 16443138197) (lf 16443138197)) (node (lf 1745053) (lf 74774038741000) (lf 1745053) (lf 1745053)) (node (lf 8658067577) (lf 1044926379995037734) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428896601853558792) (lf 119852807815192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 860288693830090772) (lf 1548349) (lf 1548349)) (node (lf 66527500755017) (lf 8559955859918876213260) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244337) (lf 115455969345584) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 1044946171204337738) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 864793394713935918) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 860290894866645042) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 1098959680723877908) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033385995) (lf 105564793757742) (lf 5033385995) (lf 5033385995)) (node (lf 12617859212) (lf 1117024661869101168) (lf 12617859212) (lf 12617859212)) (node (lf 1531287650685190164) (lf 115455096930384) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712114361) (lf 891820483057057828) (lf 16712114361) (lf 16712114361))) (node (node (lf 10134659219) (lf 1080969473349779472) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 801715506838388744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 1044909887320358920) (lf 1876131) (lf 1876131)) (node (lf 3457291) (lf 7231952432688632627242) (lf 3457291) (lf 3457291))) (node (node (lf 14698111115) (lf 864786796436111388) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 105014500835364) (lf 16980091037) (lf 16980091037)) (node (lf 136905372803301) (lf 765688907835981836) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277113) (lf 9002956961756329164850) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221601413) (lf 3342709) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 9150666020136072118318) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254455284170764) (lf 105015709139000) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 68727597867093) (lf 8560172037099036901396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720907) (lf 117660831973462) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 1117012562409111624) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295802005) (lf 134153237332076) (lf 14295802005) (lf 14295802005)) (node (lf 2072701) (lf 134148203872292) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046451145187346) (lf 9298113855443775946768) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279136281) (lf 1098983321566609416) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 8560136001704948105224) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 97863783039024) (lf 3522841) (lf 3522841))) (node (node (lf 103914386186389) (lf 7822347314543632957468) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 127550328922148) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 7231970430594467725324) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 909828287046959160) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 9150566945342316298294) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465169) (lf 909834889686761540) (lf 5436465169) (lf 5436465169)) (node (lf 16980549845) (lf 882796790993436708) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731956875) (lf 1117012562409111587) (lf 9731956875) (lf 9731956875)) (node (lf 11289668611578869858322) (lf 8855401042256591503444) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16644751572) (lf 6936642379230459625480) (lf 16644751572) (lf 16644751572)) (node (lf 1056879) (lf 8560090982201348735014) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 954855485616750616) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 909804096918732812) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986798663) (lf 945830694042075144) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 107757508788272) (lf 3260709) (lf 3260709))) (node (node (lf 516111) (lf 819747495990444072) (lf 516111) (lf 516111)) (node (lf 98530627489893313900199942) (lf 105014501408806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449731119) (lf 9002920912068589207564) (lf 7449731119) (lf 7449731119)) (node (lf 3211601) (lf 945859281344397372) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1098986069003436100) (lf 1204357)) (node (lf 1315106069458231330) (lf 1134999473396187176) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 57729796874249) (lf 111063492804656) (lf 57729796874249) (lf 57729796874249)) (node (lf 111225344864161882050265136) (lf 747678907372978196) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 756683911430455428) (lf 113262784528408) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12550791339) (lf 981897981350068302) (lf 12550791339) (lf 12550791339)) (node (lf 133605092909203) (lf 108858899685446) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 97863783039012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907429036952849055752) (lf 8855193839290336739344) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16443220117) (lf 12818677855) (lf 16443220117) (lf 16443220117)) (node (lf 778327) (lf 7231871349203642138632) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 945847188461338662) (lf 3187075) (lf 3187075))) (node (node (lf 3959660571) (lf 954876376337989656) (lf 3959660571) (lf 3959660571)) (node (lf 173731159187484) (lf 891817739512496148) (lf 173731159187484) (lf 173731159187484)) (node (lf 66528037642281) (lf 76969035464716) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195187) (lf 134148204101680) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483101701) (lf 3211631) (lf 1044946171472969802) (lf 2483101701)) (node (lf 127005875314855) (lf 927847088032170030) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053955576127045770) (lf 909832140035276850) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 9002812830075578630164) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 954870335600754742) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 963883575726948424) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916693) (lf 12818677840) (lf 14295916693) (lf 14295916693)) (node (lf 8389615707) (lf 1044942872669356068) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 954842291477479440) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 882780300131205128) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 801715505831755784) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 7748515309948968140842) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 105563585839132) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 97862910623780) (lf 516143) (lf 516143)) (node (lf 1117024664621465828) (lf 909804095509233676) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506491) (lf 7305793459875714990136) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 105565330669622) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 105015709368376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724918087124272316500) (lf 891794097328144404) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537279629) (lf 136352328081528) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664227982) (lf 1135043453861691464) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 630578717843881992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889558125) (lf 134148204101668) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312403) (lf 8855419019271705673744) (lf 10537312403) (lf 10537312403)) (node (lf 11511308765289750265880) (lf 76972189581324) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7852564517) (lf 7748515291257270468616) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 101160438923312) (lf 3473693) (lf 3473693))) (node (node (lf 103914386137229) (lf 9150512887853136592924) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 134153237332004) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 7453367388276404027404) (lf 15772246187) (lf 15772246187)) (node (lf 3408201) (lf 8560235107285029503032) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 963875885856505914) (lf 128105521160359) (lf 128105521160359)) (node (lf 7583965257) (lf 107758515519556) (lf 7583965257) (lf 7583965257)) (node (lf 8121147447) (lf 91266713174052) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 954842291477086224) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 8855419057754612645974) (lf 12282388627) (lf 12282388627)) (node (lf 14698569931) (lf 666607517010395144) (lf 14698569931) (lf 14698569931)) (node (lf 1007727) (lf 8560118003799113007142) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 105565330522136) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 945832893937762316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040927463) (lf 8560235080896750436360) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 1098986069003108400) (lf 3211559) (lf 3211559))) (node (node (lf 1564827) (lf 9150404808059149271080) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 860288695306485802) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 1098955282677628940) (lf 16175194319) (lf 16175194319)) (node (lf 3195219) (lf 1044938474891575356) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1044943972181082182) (lf 1204359)) (node (lf 1368103) (lf 8043735271623384268840) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077006856) (lf 115461539381296) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16175186152) (lf 765693305882492948) (lf 16175186152) (lf 16175186152))) (node (node (lf 92368641532038) (lf 117660831105048) (lf 92368641532038) (lf 92368641532038)) (node (lf 15772115115) (lf 981901279884951636) (lf 15772115115) (lf 15772115115)) (node (lf 8929206032956583854226) (lf 945866985240674378) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 101160438923300) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731948684) (lf 9297942718657935556624) (lf 9731948684) (lf 9731948684)) (node (lf 134152768077972) (lf 666607518017028104) (lf 134152768077972) (lf 134152768077972)) (node (lf 876647) (lf 9002758780282980319240) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 93463857463338) (lf 3293443) (lf 3293443))) (node (node (lf 6107389979) (lf 1080981565829988376) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 81370236452884) (lf 16980091067) (lf 16980091067)) (node (lf 108807751488355205487820840) (lf 891789696731217932) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326259) (lf 7453376416366379712562) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 127550597431376) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 1080969475363045422) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436432397) (lf 1044940128856637490) (lf 5436432397) (lf 5436432397)) (node (lf 16577880243) (lf 8560117993903508357140) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 12885491779) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 981901273039798344) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 1044950575089516626) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599019) (lf 1044943972181000228) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 1134986279256653840) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 105012487913480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990851) (lf 7305739390291907379208) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 1044928579018293290) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 1080969474155085852) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 107758515421220) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465768) (lf 801717704855011340) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178821) (lf 8560172056890246201400) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061861) (lf 981890284097585206) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405532684431) (lf 105015977574460) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114419) (lf 1044916484390387732) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973579) (lf 138551552901244) (lf 1140973579) (lf 1140973579)) (node (lf 62125695688721) (lf 9150539936938691559502) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577650887) (lf 630578719991365640) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227619436) (lf 891803990382477350) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14295408773) (lf 783712100156669976) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 860285394758287372) (lf 16711622839) (lf 16711622839)) (node (lf 16443547845) (lf 7453376393276635529224) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 1098979471933243440) (lf 3408159) (lf 3408159))) (node (node (lf 846763051944411276) (lf 6862972514117985091624) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125358554259650) (lf 860288695038050342) (lf 125358554259650) (lf 125358554259650)) (node (lf 8389533805) (lf 9002893890470824935436) (lf 8389533805) (lf 8389533805)) (node (lf 3391821) (lf 7453367414664683094076) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852209159) (lf 105564056190992) (lf 40133852209159) (lf 40133852209159)) (node (lf 127555698237606) (lf 1080966172667084858) (lf 127555698237606) (lf 127555698237606)) (node (lf 12396716465226540187664) (lf 1044942872669577284) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130791) (lf 101158828245028) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 1116971880478343184) (lf 13892968591) (lf 13892968591)) (node (lf 16308920467) (lf 9298239996915272777818) (lf 16308920467) (lf 16308920467)) (node (lf 14698504347) (lf 9002677715489687502856) (lf 14698504347) (lf 14698504347)) (node (lf 115457138689183988937637950) (lf 7748515307749944885286) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759301653) (lf 116561118134296) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399648923) (lf 1098983321835044876) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911047) (lf 1098953083654602760) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 111056043720752) (lf 3162411) (lf 3162411))) (node (node (lf 104463940632718) (lf 105564391145512) (lf 104463940632718) (lf 104463940632718)) (node (lf 1035941177349128326) (lf 105014769614890) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 9003056020057410568204) (lf 16040911055) (lf 16040911055)) (node (lf 3391829) (lf 8560181070686570725444) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3473751) (lf 909834884116725828) (lf 286725)) (node (lf 319523) (lf 1116998271979421736) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 105015306240048) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946281) (lf 81369229459476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79790579942186610048679940) (lf 100066497314840) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 117660629778504) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 909835989198389318) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 5369102372) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175837705) (lf 7600761199080276983824) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443187379) (lf 105014769737770) (lf 16443187379) (lf 16443187379)) (node (lf 1794205) (lf 891787497707962376) (lf 1794205) (lf 1794205)) (node (lf 2023615) (lf 909818389563260966) (lf 2023615) (lf 2023615))) (node (node (lf 84626873552489231146975240) (lf 138551351017496) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 860280997248581652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266164902) (lf 7305577262904345001996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522863) (lf 7248412720) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597579) (lf 3424615) (lf 9003056051943247773766) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 7822239238048180518958) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6107521035) (lf 7248535600) (lf 6107521035) (lf 6107521035)) (node (lf 1990771) (lf 945837291111579668) (lf 1990771) (lf 1990771))) (node (node (lf 2885804043) (lf 1116999920441557020) (lf 2885804043) (lf 2885804043)) (node (lf 1540266) (lf 1080981571198910550) (lf 1540266) (lf 1540266)) (node (lf 64327135043605) (lf 111057922941002) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130745) (lf 909830483788398628) (lf 16712130745) (lf 16712130745))) (node (node (lf 3422724115) (lf 927847086018904080) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508531) (lf 860280996443275272) (lf 65424767508531) (lf 65424767508531)) (node (lf 1925349) (lf 891787497708060680) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 801734197529428010) (lf 3227913) (lf 3227913))) (node (node (lf 12550627475) (lf 7600815248872875294748) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 105013293449236) (lf 16980123837) (lf 16980123837)) (node (lf 136905372803303) (lf 1098955282677268492) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 1044932977064804402) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3228021) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 9298113871936450363438) (lf 1384489) (lf 1384489)) (node (lf 5436383245) (lf 882806688410271800) (lf 5436383245) (lf 5436383245)) (node (lf 2007157) (lf 846758101054357524) (lf 2007157) (lf 2007157))) (node (node (lf 1946263563) (lf 116561118134339) (lf 1946263563) (lf 1946263563)) (node (lf 91277957943850287122137102) (lf 1117010363385823304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416773) (lf 127556167499880) (lf 16443416773) (lf 16443416773)) (node (lf 16846250171) (lf 115454224498724) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 8043735258429244735504) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 1044909887320743944) (lf 1515577) (lf 1515577)) (node (lf 7852597349) (lf 7231970428395444469768) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 97861903990832) (lf 3424537) (lf 3424537))) (node (node (lf 10478020865789331144716) (lf 981870486714122268) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 581699) (lf 115461539381284) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 828739302619283468) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 891813888537444408) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 1080963973643829302) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071970524325265550) (lf 105015977803836) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712114405) (lf 91262686642212) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239495) (lf 1117005970372755534) (lf 3154239495) (lf 3154239495)) (node (lf 1369155862660448272) (lf 8855419053356566134862) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16711868629) (lf 666607514862911496) (lf 16711868629) (lf 16711868629)) (node (lf 16980549821) (lf 1098969576328527910) (lf 16980549821) (lf 16980549821))) (node (node (lf 3691192343) (lf 105564390883352) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184553) (lf 891817738975625228) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047274567) (lf 9002902895471056437256) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 103361341259824) (lf 3178789) (lf 3178789))) (node (node (lf 221199) (lf 9150368779262130241576) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 91265841102886) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 7748542315054057996300) (lf 7584210991) (lf 7584210991)) (node (lf 3457359) (lf 8560181066288524214332) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 1098986069003206724) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 963862685005971496) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 107758515421232) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722499121) (lf 1098959680723779604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 79791760605869320014209028) (lf 10939334680) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10994736881380318601250) (lf 138551351017544) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092925651) (lf 1044943978019749958) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528440393785) (lf 134148203610148) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 82209907356971112272592904) (lf 756683907067609104) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685090965) (lf 107764958093380) (lf 12685090965) (lf 12685090965)) (node (lf 2072733) (lf 1098953083654012936) (lf 2072733) (lf 2072733)) (node (lf 8658067569) (lf 91266713518118) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428900450345598984) (lf 131948912115736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 860290892853379092) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500754985) (lf 666609717912698892) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260721) (lf 1098993765584617520) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1089541) (lf 3342697) (lf 111057922818122) (lf 1089541)) (node (lf 96218610196615) (lf 7822257252446690033710) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410416439435) (lf 882810542271004722) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 801722102901522452) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 107215270035502) (lf 5033517067) (lf 5033517067)) (node (lf 1540236) (lf 1135039060378615920) (lf 1540236) (lf 1540236)) (node (lf 1745107) (lf 127550328799295) (lf 1745107) (lf 1745107)) (node (lf 16712016057) (lf 909834881834975268) (lf 16712016057) (lf 16712016057))) (node (node (lf 10403094675) (lf 1116998270368808976) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 860288693024784392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 74774038839304) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 7453313361573549899818) (lf 3293453) (lf 3293453))) (node (node (lf 14698373275) (lf 7822203199355556839452) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 105014769303588) (lf 1564735) (lf 1564735)) (node (lf 132506789388457) (lf 828739301008605196) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 1044932977333436466) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 9298239972726016966702) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 101161445752888) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 9002893894868871446548) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731940491) (lf 119859855229018) (lf 9731940491) (lf 9731940491)) (node (lf 855780147877691534) (lf 1135026961187029064) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 134148204101727) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732084845) (lf 1098993765584617508) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182981044251920580612) (lf 8043744265628499492880) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279021593) (lf 860268902083624972) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 7305793433487435923464) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 1098976173398310960) (lf 3375389) (lf 3375389))) (node (node (lf 10537361557) (lf 7896134290838605381660) (lf 10537361557) (lf 10537361557)) (node (lf 1630403) (lf 7248273444) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 846753701128798220) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 945857082321141816) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 105565599105082) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434569) (lf 909834883244310596) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298276040563618513108) (lf 909818389160312868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956871) (lf 1117012562409111619) (lf 9731956871) (lf 9731956871)) (node (lf 11289920813158002606098) (lf 8855419056655101018196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 7231790284410349322248) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 9002812839971183280166) (lf 1056863) (lf 1056863))) (node (node (lf 12282159251) (lf 105564793585688) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 76971183169548) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986798631) (lf 1044909887320621064) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 945863679390810160) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614215221262) (lf 7896026211044618059816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217785703672605851654) (lf 1098983323579875366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 945832893065330700) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3244369) (lf 1044938474622943292) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 909835981749305414) (lf 1335429)) (node (lf 10773348921001831055364) (lf 7822347321140702724136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12101532530700077023300) (lf 5369225264) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 111225898279995991998988336) (lf 747678909252026388) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 79174032212100) (lf 116559171977240) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452171) (lf 1080977173152399438) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056162730178) (lf 1098987173548294214) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259515496) (lf 1098976173398310948) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 79724190736521) (lf 864786795630805008) (lf 79724190736521) (lf 79724190736521)) (node (lf 103366442500244) (lf 860264503768612872) (lf 103366442500244) (lf 103366442500244)) (node (lf 778319) (lf 7305658325498614562824) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 801734195516145706) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 963883575726948376) (lf 6107144219) (lf 6107144219)) (node (lf 12953559227) (lf 909832138022010900) (lf 12953559227) (lf 12953559227)) (node (lf 62129453998121) (lf 828739301008506892) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227955) (lf 828760193340211250) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 1044950569250865232) (lf 4630585349)) (node (lf 100617059360903) (lf 954868685796442158) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 105015306485810) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 7231952420594004721684) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 1135014320695902262) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060971) (lf 981897974504865864) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916741) (lf 7248535632) (lf 14295916741) (lf 14295916741)) (node (lf 8389615675) (lf 107759387836452) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 981863889644355600) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 891817738707189768) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990891) (lf 7748434226463977652232) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 8560172049193664806954) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025429) (lf 927847086824210460) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581247) (lf 105015708942372) (lf 1581247) (lf 1581247)) (node (lf 9150666052579048063144) (lf 76971183046668) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277117) (lf 7453367412465659838520) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 927847088569040950) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 1098983324787834936) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798484) (lf 909808493958610964) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537246853) (lf 136352529645688) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 7896161339924160348238) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 6789032397843495747592) (lf 14430134471) (lf 14430134471)) (node (lf 70926889558077) (lf 801731996492890150) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14295408787) (lf 9150566924451595370512) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058262794264) (lf 860278797688422412) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6778560549) (lf 8560172030501967134728) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 945857082320945200) (lf 3490077) (lf 3490077))) (node (node (lf 10537312397) (lf 8855401011470265925660) (lf 10537312397) (lf 10537312397)) (node (lf 5704851525) (lf 860280998456541222) (lf 5704851525) (lf 5704851525)) (node (lf 1126030764498567338) (lf 882782498147827724) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424585) (lf 9002956965054864048184) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447402121) (lf 1080969476168351802) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436416017) (lf 945863686705791044) (lf 5436416017) (lf 5436416017)) (node (lf 7986798647) (lf 93461709930532) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706443) (lf 963849490866044944) (lf 13892706443) (lf 13892706443)) (node (lf 16308953267) (lf 9150566962934502342742) (lf 16308953267) (lf 16308953267)) (node (lf 16846119123) (lf 7748299118475156291592) (lf 16846119123) (lf 16846119123)) (node (lf 1007711) (lf 828753598149492774) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 105565598990360) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 1044912086343999500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 9002956938666584981512) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 108857020432432) (lf 3227943) (lf 3227943))) (node (node (lf 1237135) (lf 864793394311282728) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 882810541734133802) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 8560235083095773691916) (lf 16175194287) (lf 16175194287)) (node (lf 3277139) (lf 7453376426261984362564) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 108858899562566) (lf 1335431)) (node (lf 56628540153895) (lf 8855392010868080934952) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 127556167467056) (lf 1663051) (lf 1663051)) (node (lf 16175186152) (lf 828743699055116308) (lf 16175186152) (lf 16175186152))) (node (node (lf 92368641532036) (lf 119859854393368) (lf 92368641532036) (lf 92368641532036)) (node (lf 129205167055019) (lf 1080980471687282772) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 945866978798223434) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125199416) (lf 1044936275599491108) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731948680) (lf 864791193677381648) (lf 9731948680) (lf 9731948680)) (node (lf 134153036513428) (lf 105012487553032) (lf 134153036513428) (lf 134153036513428)) (node (lf 942183) (lf 9002776794681489833992) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 945849385739485226) (lf 3326211) (lf 3326211))) (node (node (lf 10537361555) (lf 1080983764853276696) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 945860935041040404) (lf 16980091067) (lf 16980091067)) (node (lf 108807456308923179341512744) (lf 76971182948364) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359031) (lf 9002902918560800620594) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 1099005860212703312) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 1116998272382074926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315480645) (lf 105015306715186) (lf 7315480645) (lf 7315480645)) (node (lf 16846315731) (lf 828743702544842772) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 13087801416) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 1080980466318344264) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470319253) (lf 1044950569250971730) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599003) (lf 108858899480612) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 7822347307946563190800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 74773166686216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990819) (lf 828737103596027912) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 93465736773674) (lf 3293461) (lf 3293461))) (node (node (lf 85835946946058649289785356) (lf 1116998271174115356) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115624304824) (lf 108864469516324) (lf 106115624304824) (lf 106115624304824)) (node (lf 1117024664621449384) (lf 9002812825677532119052) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195205) (lf 882806689282687032) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79187223900077411688054791) (lf 3187075) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 26940786647049) (lf 1080969475899916342) (lf 26940786647049) (lf 26940786647049)) (node (lf 130855776895174) (lf 103360469008444) (lf 130855776895174) (lf 130855776895174)) (node (lf 16980549875) (lf 81371108868116) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154255887) (lf 116559171977288) (lf 3154255887) (lf 3154255887)) (node (lf 62125695639569) (lf 8043744299713359953998) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430036119) (lf 8559919828922833928200) (lf 14430036119) (lf 14430036119)) (node (lf 14020102025499227619388) (lf 91264834207782) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 954848892909928580) (lf 105563585478680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719529) (lf 860288693293219852) (lf 106115288719529) (lf 106115288719529)) (node (lf 134155989721284) (lf 891787498379329544) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440927) (lf 882808885621522480) (lf 3440927) (lf 3440927))) (node (node (lf 270363) (lf 864786797241417768) (lf 270363) (lf 270363)) (node (lf 116561454579844) (lf 860290894061338662) (lf 116561454579844) (lf 116561454579844)) (node (lf 13429788193594314408036) (lf 891789697402585100) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490125) (lf 882808886426894396) (lf 3490125) (lf 3490125)))) (node (node (node (lf 22541666230281) (lf 107215269789712) (lf 22541666230281) (lf 22541666230281)) (node (lf 127554691580040) (lf 1116994970222919738) (lf 127554691580040) (lf 127554691580040)) (node (lf 1728595) (lf 107764958199876) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 103358119936036) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 1134986279256260624) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 105012488036360) (lf 133602945163411) (lf 133602945163411)) (node (lf 16846119067) (lf 747672307484622856) (lf 16846119067) (lf 16846119067)) (node (lf 2056439) (lf 8560172046994641551398) (lf 2056439) (lf 2056439))) (node (node (lf 31337759301641) (lf 117660629778456) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393259) (lf 1098955282677751820) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911015) (lf 666609713080860684) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 111057922768944) (lf 3244331) (lf 3244331))) (node (node (lf 2214830105) (lf 927847087629516840) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575395639430) (lf 945860936517435434) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 1098955282677858316) (lf 16040911023) (lf 16040911023)) (node (lf 3490133) (lf 891820485607211076) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p34104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213c3f7478d909e1e322f7c8610bdd1fb643087ec8f5721843d5478b90c21e2a3b1c85f0ec51c4e42f87128fe7217c3f946fd90f61bf2411c8750df9208643c86fc903f21dc37e481d90e21bf22f7c8350bdd15ce41385728a4720842914765903e148a3b1c81d0a451d8641285228ebf208c29141ef8ec607ba3adc76103dd1cb63b281ee8e471d7c0f7471f8eb607ba058c72d0161017e391805e801f1c7c007471d8e3a003a38cc719001d1c4e389800e843708142a6821a86ef0ec41bb437987620de2269c51509a5135628a84d488ab145c22a448b8796122a889c3b922250f8e1e683e287cb0f341f2510187724402884c3d3221143162c290c4a1830f4486050a787a2429a842c551210942d61e890b4a13b0f1c84e43e1879a0f82834c3bd20d144be0269056a0b7156c82d4795809e1e52168c3bd05a10b5e1de82d687bf0f341ef43dd879a0f72219c3d1086510c61e88430867f0eec19f434387760d0a1a2c3bb0689125e1e9849687170ee41c5438587720e12121c20d048508fe106823e848b0834122449987a6126211ec20d04790ffe1e783fe867b0eec19e434187760d02180c21106010a8610782a088030f3c20043fd879e0ff21fcc3cf07f10fee1e783fa886b0f4421a443787a210da24ec3d3093906861e881a0a23f0f3c88f507d877641f282ec04d20b9418e1069062899f013c267512d823e01a4120474790ae1d1a04ac2cf01f203c404a512b89f207f23aec75d03dd44a602083d89013206c40447a390ae1e8a893c06903f9449632a83d90f86212a891c1272215448639f884aa23f01c42c28400a23b084436086bb060103d607c80f500590f661e283d8a23714cc0108240a23325e452a834913f9126e1e9849aa22f06540e1511581da07f23acc7bb0eb113c60ce86b9090213c2889c6c107090f8e02483e2a22315ec2dd510f8be617c42a0485590ae2152886d10d12ce0d344f5510d869e0d2c4ba510b878a01040a790e507b1126e321849a9f1f442c4c24e2d9eea38b42518f8e893704f424d438787720e1a885ca0706922982884c1330939441e2c1857f0e150bbe10582eea20b0b7451f510387a604cc24d51018d820e1a87fc3d3093520b6416872b90321caa87ec047013543ee1a190f982e6026a87bc3cf0af20ff287ac20d0af608fa1c4c3b9071143ce06a811c85ab0ef416a50f18a921682877c2d121db17fc2fd8540a1d7104c2a483d8a1d343a469081091b5d43a6085810d19ad1f0e40c87c2a1cf04a401f84a520f241d40a7473f90321cfa872c7c50e831ee43a050e38a5e14c4365504f8b0a413a870c0f308c50efe1db83be858b179c1da82dd01be0b1286fc0f102391de606a80d10ef201a401650dd806a420286dc77d0ecd436685e870a8d4b1a9438550d7815e0a4286ac297053210da3c9c85f0f25434e16d8916a1a303cc08d50cfa19e15542a89014a19f3adc2a68eb8a19b097c1298e6ca1973a041268edaa19343248068553208143262a6854f201d0cb61d9832ca18f1c943df50c58662413a861c02d20a20bfc1a050c1817210ca0cfd053005a067c0fe478390e61e0a85fce03049a38423a8c8670ea142f635e86bb0a8142ee078811ea1733a1c76f824d1a5142de2e686028483083412050b5817210d2827c20d209d42ce7c3843f1ef942a6858900d2152400a858d0b1088210fc6f950b1a05e112c6f250af849a3b2a856cd531ae210fc6b443c3876e0f0a855c19709e542a6221843f1bad411e07e9046a14f02e421b50a59aa635c42258cdc874f0e9c37450a3809604bc01650a187721b2438543e1809e0f8284fc4a7024e054210cc54b043142762b8805d07e1426e05f85350a6614bc15081a7005942661269097842e425604490938ed21c964308724a12317dc310508f840a1d9c10c508d900221cc3a1508b8e2a1ef2844c261042d421e295852507f94216102803b0435420e0d98150a103081410d4831909e20c283fc6db0cad1c6e38d88490cad41f63448177068141ee252812902a141e62aa821aa0ef054483ac76d0e7b20dc39e507382d219cc838c18f20df1a74836c74b1036216a835c5f50c4141a62fb82d4a0cf0ecc0b38675065e1a7404fc79f10e6214204ec09f00220272832c6a30e1541861e89060a0c715ec13a833500da090a830c5d5018610d282fc5410c0618dc385412f825e04b40fe50478c02118a169c3bd05a51f6e30084668ef3072c06881fd025a083406c802d0396411a390c7210ef11f3e40c87ce8c331bf430c887110e620e23e3c85f0fb51c5638a87c6899f0f34267477d90be1df2003c0070006171c14847f78e361fda415c56707dd1c5e38b882a8f331c6c3cc47c98e2e1f223cac3cd09920f7a3bac77510c21e52267c55d099d41761e6855b07c1133e26783e2859f0ef4167505b899241661e683e29b47366c2ad8da28ee7217c3b95057879a0f8282ac7970eff213c3bf4735907e1cd2829c17102ea00b2828c17302de00b21e0c3b70781413e038824283db07b40f386b706f21b84826c7af10e6218a7ecc091012600b20d2c6110c1e3f620d0c1a1034a10da825d04b1f9a112c7db504b888611047df4ff5841a00842998244842f081410b4f6791a621fc16e88ae9ecb3d9c30786091ec93d9e7b386111fe94126034904780da07f21f2c04d07c9) (ReplayFast.packedGroup 6 0xf8622583e117c148de1dc83bd0b82171415080c317c548d62678be0a43f487c10b5233829e41d410c43f1881a159c02c83f0a46300fc0a79075042d48be38386b1244a0a02916c4050ace43c2881c4d7220548ae26b92298af20ffa913c63302561222912c55d098e0f8a911c3dd17c14886840921f8caa4876412876ca437012482b52198c5e195290bc26117b1485631c9108a4270eec1de921180ca08f2907c3b10d6e2072906c53107fa1252320c20f041a0b4224ac49509c518f6320863ca4171adc370519f805a03d48cf5209807e084a903c0c904020712902c55d225d480e16982d5053208c42a052018e0a187a8ffc67302d213528fec03504c615548fdc08b23f3424c10b51f781da03bc01651f5832a1adc1bb51f38cf205b4197436786ce0f0a8f8c1690ce6134a8f7c7a30f6547b63d88822a3d71dc43b051e99ef2101c7b851e79f2235e412f8ed0a3cb098c74551e38aae0f628f0c363078521be1c7886ea3bf477c8f08e9f04be3d628f0c26d04ce39f28efcd211a82098468151dda0a200b417a8340a3b70be41c350a3816e083c85151d986c20f0a8ebc34d23ab059c33a832ea3a705dc27151d187420aba8e7c13b026e07f28e6c3a10781472e009801b013547261d283c0a38f068c1cd81dca38b0ee40d181fca31f02048c751c3845a0b5a8d6c60101fa11928a6c16d2359185e35c914c82cb080438780c902c916fe40e86168b7b16f429285be906f180487380fd05aa20dc117823107fe119a8e0c0f9046e0b528c6d18d0225061e0ca83b1040247040df8103020e1c8c3a38186a3831d4c3a787470e3e04140c351bf80ae08aa8d7c601235d46f6040818ea3771d2c3d35151a2a207228dcd1a5038546de0238096a36b05bc19e51b38f521bf2522c0e101be29128d8c0f505a946be07e82d4a35b19e41965171a2e21f9243cc8790ea546ae39687eaa35306a40fe51a78eb207128d2c7570f6921be0ca86b710de07128d1c7470e4546863ac86dea33f0a5c169519d87621ebc38f837702c20ba41a0519b872e0f02873c0fd21cd21d643a827aa33307cc08f519780920f7a8cac1ff028e064489981c0a3271d440e2516b835e0e1a859d0b31ed921d608f828501de16a412285410d0621d2875d0eb08a5210e0a381c08f3345ac1ec41658bba210a0b1c16502c60bbc3cc8718a3230a1c8bcc195071e45e28c7c167031d463639a875a9073203c3f146179072185a8c5c6810e15462621085ed08a518f631e870aa30f16848c2c7170ed1460e3178762a303019c04b517f8ba60a828bec7130ece4202421c0df0bce210a875d0eb0225106e3eb841aa2f706548bcc6b706f145d62fb80f10c4645d408f517787ae400a8bac27720d145ce13b8cdca2e3201426a516f809a0f7a8b6c21722d71dc43e2516987ae108480151678d72108427951658126034c0905163a0a20d0a8b0c0eb08a9457e3648500a2bb051c0c5515b81a6033c01651598cf205b426a45e38f261d8c17786770bc6207289dc5e52275455e02580d8a2ab03bc08f5153852a0b4a3a6c5dd0e1e065c35a84210dc21d3427951518ea61d1c0c5486f8dc21d663ac886ea29f03cc08f514d833a13ca8a5c2a10551452614382a8a28f03c4879514580ca09028a1c57b048145060b4818ea27f129480448178b0a0ffa3a6c7b910d91bb60a381c28c371d3440b46158c361bb430a513d81e20b4a89dc0e108a544e62ac85baa26f11146d851358bca0fa422a51338ea21d12898c46921f710841f49016a1df0fa420d50eb8fc21cc2873c60105a5435e14390d5818a0aa2869cd251a62129c67350cd8ab60f723aac7350ea9432e3fb87c0a187096c74550ab8f861d7a84fc06100c607f284cc1ef1041210e08986170e6f1cdc42150898bea119283cc5532249419e35a882a9f1f17d4311487b8942388243cc747031d1de6025877890ef154c84748758776430a439c3bb21f521c61de90ee90cf00d484c4865a19a432a430c55520fd217e1a6906689e3144c2784857806e43aa427d10d1f1d212616f90d2907f0814873483d8b96435a41bc3d121a920ae28990aa90370f1c4154819807e41e210cc20504312056020909e8f77152c84442ed84160bb2109c20504250a3e104828e85270824149429184120a42215c3c908550fae1e383ea87e30f1c1f8432f87660cba115c2070455089e10382268453081c1144225840e0892163c3b5058d0dd61d8837485930ed416442c3876a0b0a10ac20504290a36104828c85e3082c1784489879612221f6c3c707d90fbe1e383ee87e70f1c1f9448587961212246c3cb0919121e1e5848689e7144c27944538a2e114a396c7bb0e591ea63dd87a88f0f1eec3c3474d8f761d3239bc7bb0e6d07be40d81ee80bf206c02f47ff90361ffa3abc81b0ead1f7e40d87de8fd3206c3f447b9903620523a5c81b0e95003e3dc800e8ee31ee43b8479d8f721e7238ec8190e391cbe40c872e8ff320643fc40b1907e02c241ac83f10791f9e41f87e68fb320fc3ec4785907e1e122b9c8570ae5201642b88048faf215c3eb482790ce2192407c867101d1ff643387fc8fbb219c3ee47b190ce1ec240ec87310391c7e439871e901b21cc406480190e620023f0c8730fc11ebe43987ae8f3f21cc3cf4825906e21223dbc8370f6d1eb641b87ac8fdf)) (q (ReplayFast.packedGroup 6 0x42043b787c3093e13045f083d9081e2f92463cbed16ae11245f24847864e2fac5d68bd904c20dbc5ef854b058600fc840876f0e7e16dc1db81511346129c13e831117dd0dbe1c682af108e2f6c1b78bef07720ef4463836d17ae02dc1508bed0baa2f8c21f88da918f0b0c4238bdb06de2fbc5d6832717d6152c01f90810eda1edc3b387930b6e0ee41db82f1072218cc5f484b914e6051c4bb484786de2fbc1938beb175a0ee41db8307247a2f745f48265160a231c4234b05975a0c9c5f5836f17de0c1c5ee8265247a2fa41c6854b058600fc840876f0e7e16dc0a081f507760edc5ab81dd037a268c4d9814b02a20d3425189bf245e2f82463c36f17de2eb41938beb0a960b0c01f90810ede1cfc2db88c7160a0542463c36f17de2eb41938beb0a960b0c01f90810ede0e3c4638b058946236e9028be0908f09f44fb436f871a2eb41938beb0a960b0c01f90810eda20940a0864706960c7c91e8be9094a21845f642c3975a0c9c5f5854b1706236c1a3830f060a2f7c5ed9217048e08543b687b724720dbc1b682c317ad0dbe1dc83bb076e294c4bb839123ae059c0ff87a70e96062a161cb8311b60c4c5f7832717d648e4348868d175a152c90b8247042a1dac418830517b60c3c5ef8b050e060ebc1de83b7050e2fb4374884720aa1b6c520836f0bbe182c1615239975a0c9c5f5854b242e091c10a876d104a2e0c46d831317de0d2c1878bdf0ca21b6c5f652179706236c189830f24720c9c5f592171759488e3b688250ca1236e5ee8bad064e2fac1328709076e0f861f08bd911b6187c50248db8c162fb21f0c27d064f2eb4193855117d90c9e5d68327007e42043b7876d0f6e0f845f78559247e231c91188db072a0eac5ef48db893e1b9c5ef81bd16ae0f945f68be1088a2f92463c73f0b6e2eb401f8205160a0ee41d783bb077a0edc0a7815103fe236c5518a73146e29644638665032a059c550924523ad236e39f8bad007e16dc0a8814f03fe081458283b9075e0eec1de83b70cd219b455888db14f6298c52091d7032a059c922c7a703de039c071871ca47f0f845f78bad064e00fc840876f0e7e16dc366922302a248fc26183b907760edc5398a59071e0bac5ef830b17b5488e19383e124462fba921c6a9248318e43375223893e1564354866f0c722fa42519222a47f0f845f78bad064e00fc840876f0e7e1d9c3c985b7076e053c0a8923f16ae06f45ef831106162f745ed82ef069a1aa42618aa0a47f130c591c0c503fe2c141dc83af07760ef41db8a73146e29641c7819502ce2f7c0e282a30e9e2f5c5ec82b50e3d0d2e317834b17b516de094812717d248f45ed43e1975a0c9c01f90810eda20943b7873f0ece1e4c1f085b717b6049c31782ef247e2c8c32b523f893e129c8668be096472eb401f85890caa053c386885e8b6f2eb4193803f21021db4412876f0e7e16241dc83bb076e0c0c1a5923d17be2fa483d84a5107e195c32a86d7071e217c52943e18c8e2eb4193803f21021db4412814117ba0c741a5923d17d2129441f8655030a2c8c2db834f07c22d5a91ec3b907761a3e09e8643060116de5f6844b17c215ce2ad921a87c3191c19381410642076c5f68bd9175a0c9c01f83e121021dbc3e18bdd0eda20943238141063a0d2c32a905d17c20f641e2868f06421dac3c687670b12081458283af20aa16dc36a86cf0bba0b8c17382a302022f5c15b881f087e1d8c5f185730172101c06c8045164517ae2ad83e48b6f2eb401f90810eda209432b83e1894e48f21a5c3b90776189c3168301027a2fa2193cbad160a0ee41d783bb077a0edc5c185b7071a0c3c18a830917ba2fbc5ed85550c5e2fb482a83ab07520f845ab82a317b22f5c12e82150eda20942f588db14f6298c52089c10ca20dc41b98327069648ee3a781c68bd72eb45c185b7062a2fbc2aa830f17ba0f845ab8bd904ba08543b5878d00960ea45f685dd05ce040406c80b917c610fc91e43e197060f845f6434b8aaa0814349834b103a08542f591eaa46f48ec531505b809e416a2dbc5b717b60ee41dd81310602189c5d6830d17de15541828bdd17be1c0c1db8bed0dd21b6c53192370eda2094328923b869a261a91bcbad17de155491d8214a0ab171c91b8bd6908f2fb45ef870307720edc5f786e90db629ea2dbcbad17da15445ef85b70e060eec1de83b717b24154189827917de1ba491c83690c5e1b6c3458a410ca20a9c16d8847246e48d641885dea0ab2fb417483b9077a0c6415782a7016e0a842ea8be3087e48d2001c003000a0a4c82a82f08b6f16dc5ec51b389ea14421f0c44b17c2156c1f04787955a0d3452f42c38bce0b0c3c386fc8b6f2eb4591803517be2c141dc81fb075e0eec1de83b704be084c3b5878d0b6e2d5c08c8107121a248c48f891705ce09ec1b785e706ca23c4497867523ae1c448d945b7854e2f7c5d68b23006a097c109876b106216241dc83bd076e02dc5f682a10aa248dc2978527247e48e42db924113ed16de50485df0cca18142db5241876e0e3c0eb89a2a4732fb45ef8703076e48e45f7523f975a2fb42a88b23006a097c109876b10622f7c38183bb076e09ec189836517de1ba436d89871562298c2ef860d10bd48f682e8be0a4772f7c5ee8bef0e060eec1db8bed0dd21b6c5318349130d48e637486db1411) (ReplayFast.packedGroup 6 0x49e410b4b2797b631a42b3921304e6091c6068c450c161a5410a8877a30a16722ecc48317b621dc9348cc70bb22f440218b271692484c139824718aa085c34a8bad8ed21c5c9164b27808610142b3862f04160f1402c826724b2493c38a876307b20fbc250844f0846330465284f5175917666638bc30c5e0ee41dd83bd0bb2091c133823d047e484c936801b0a5e171c1508b2690ef120c5ed8bf9191e2f2c61e8043247a21dc65e8247094232c410b4bf9878a2f6c5fc8bbf1866324c1028043247a21dc64682470c5a128410b87670ede1db43e1882510ae195c93585db0ec52fe62029277247a21dc1238bf917a2330402184a121571e6410b4bf990ee091c91e84050ace0f141dc83bb077a17645e3862d09422fe4122852f0a620c04011813105422e045d780410412171c85583d897f310141e283b907760ef4029801b003a01941808b1f0a6e215c15087bd175e0824922487787720eec1de823d047e00748c345d9808608142028567078a085c43b876f0ed21f0c38b83d9245a167c32485d90ec5120e5ed83b907760ef45fc926524e649dc241801d00ca0c04298863b047e320c64b8b4d17aa3334123803724b9120e93b83bb077a08f412282470ac2120c5dd8c7f042a49e63b487170b3e498e3058c0ca4bf01640c2808a89070ee41dd83bd048a14c41808131047a091c91e8bdb24c6120c5df8c8d24be2e52931cbd119822e9c92fc0430432128c3cc4c878f860f62241c3b907760ef41228531060204c401185610a5e08f4123923d09062f1c5c084a300820f643df87170b3e182c5d84483878a081402182190ece1dbc3b4925f0e2a1f0c38b843f07b2167c64385d9086a498c3b1844f09060faa93bcbdb07760ef46178c33176630fc0219277047a091c10c82470ace1da438b859f0c16301a93bc04300ca2cac133925ca4e70ee41dd83bd24e6320c617863b06020c2c011801d048a14bc93ac2a1054d49ce5ed840508262efc6198c97192610fc1858c8724e3495c153526598f6323c5e58ccb187a010c91e830d197a2e8c251908119631dbc3e183d9080632c25fccbf9198e31ea92dc0b7054148e60ed82a6998f331c2228cb097f30eec1de925b24ca49ac5fc8c83166631fc909827300ca091c6068c45048a182c292852f0a6208543b3876b0ed21e4c41887170b3a1a2c91c849f0966132c63b8b910c6604ac01f8be9069a0bba91ccc7f0cde1b3491c85df0b8e2fda5fccbdb07760ef40218bf916923334649921300ca101412382450a4a14bc29882190ede1da43e1871707b248b424f868b0cde48e4929c6e7054d48e61dc83bd05420eac05b82ae97f3010c9358bdb087e321c92b92530b8e2c9c9098bf10c162fe4202824724724202929c43f190e49b4313863324e1321e021926b17b62cec6439213080a091c929527187760ef49318247047a08fc909801b0a5e2d04937c4f5086d498e0218bdb07760ef49378b371682101410b876f0f860f64225849f24c62c5a937c04324d62f6c1dd83bd00ca0914292852f042e1dac3b488310e2e49bc3058c1d08960f845ad526f8b3e16742ef84050d161b3464b8c8d096619ba936c43f00860f14935820b0eca1d843e4877124da091c10c526d97b60eec1de823d047e484c029801b0a5e2cdc59d8435080a113c40d526b97b60eec1de85610ace09140328b36a4cb496c5ed83bb077a2eec58f8bbf17aa2f44202921300ca159c1238bb1048a182c298859f1052499421f8bc0a4cb0f141059257175e171c9328762a4b7082c5ed83b907760ef492d824704ce08f411f8bbb177e2f545e88053003614bc2988561078a104c1508baf0b8e10fc5e08435089e206c3e492650ec9496e5ed925b18d249a66498bdb088a322292dd25b24cf2eec5e88bc3888a2f0a932c633178e0eec1de844b16a612e4931c4f50172127421b801d24c314bc122525f806e1114225843f21d5496e2b3840d00b200d492d82190ece1dbc3b487150e561c5c40d80890b3e11cc639524f806a493a92dc03524b64976222844b087e0864875c567081a01643b3876f0ed21c5439587171036022c044859f04060384305860721d5496e01a840d00b2496438a881b04321dbc395808908da32d292cc0350ece086292bc3b9077a49562ea80c30541494e10b8769182a1c5c928c60b0b3d493e3e2924d8ee20862925c035043149162b383c7248949261618bdf077a0eec29282450022491e26083dea48b1c543b1881b0b96171c2278435194948fe3b38214a47346142cf52338b8e1d8a917c3170dce19ba90bc107021230628c3c53106014156094862d09112fbe2a5918704312fb6849808a97d7145c07581ee97d3049c9194be58ece1dbc389873f018e05425f1c7f90edd2f86319876297bf13041ee4bdd8e3a1dba5edc3bb077a2f662c2807104892f5e01f818524652eb61dd83bd086210cc297801b04892e0e04b8b5780360362591c77121012c1626b83fe91b70d9413e48c78ace0faa423c04b0b6f075c0af43e189ea429a1b7c4d70697019c1ff43278aba0f72161c8c711b60b0c8b78be085870f845f7834b11b60dbc5ef88c703b62eb41938beb0a960b0c01f90810eda20943b7873f0b6e211c25386571646053a1f0c36f17be0c9c5f58bad0e120edc1888bdd04ca0f8246dcbad064e2fac2a582c3007e))) (q (q (ReplayFast.packedGroup 6 0x93c10c876f0f860f1491e922f24f2495c93d84a310ae2cea93dcc9d087e330259dc3b907760ef405b82a10a6e0c0400e80150b120b0c10e83d91676103c04d8cb9060e09f293cd23d17fe128c931c3d9081e2ff2917c0430586093c10c923d245e1da438b82c30ad2498c2cf8cab0c223072931c40f195548be3b787c3078a0b0c2b4858907720eec251885707b2103c917830119720c1c00e8015058608741de83b704fa026c59482b313bd48be313863b078a0b0c10387670ec6171c666459d8586093c10a876d0ed2209438b8c7f24c631fc1618569049e162410e8709076e16749178c83060e187c13e8a04a4ef040404b526d97ee49261598c0ca45f48f463b86950c5a3114181830518b22e442528860a42f10542b380590b3e022423983ee88a301642284c97881a2c9a646c5670c1210242cf4bdb8c22167a228c45107dd000e1b6800296b32d6492b8b6a9693182c2ce4b3d8ace167a59bc2dd12dd1ca631c90fe8e4f156426390588b6f04a40a744838c4216d2161c2c307760ef4924848321ea09dc9368c8d0e5249e42db8043006e2c7a2dbc3bb077a15ec122801b002243d413b8bdb0b6e2efc58f8bd5080e2cdc393810125011c9e1dd83bd21ea09dc2bd8245163e2f6c5df840700a6091c04487270f1a0eec1de90f50ab22ec42bd824725252cde58f81fb076e046493d89248b6f155c1dd83bd0af6091400e8053002243d4123827717b6085c3b7876d0e561f0c3db85b718222ca46148407061a02241ec8c07093e057c18a8c0b166e03149464b37a42e2d6a2dbc55707760ef487a8247042e1dac3c6876f0f861cac1dd83bd0af6091400d8053002243d41238bdb0b6e2cdc93b81d7245d2cde3b787c307760ef487a8277166d2cee92b8b3b087e2d222dbc3bb077a43d413b85b7166f2d3418a83bb077a43d413b8bdb166e15ec122801d00222cf41ec849f02be075c15745b787760ef42bd8245003a014c00890f5048e2f6c9488c97080e02241ec8107093e16dc5be529187760ef42bd90f5048e1564948808125271aa42da860505cd4a461dd83b70d524a3e52a834d15194a360d9849f07220e541b686cd251a075c5ac528d8ab20eec1de857b048a006c1dc82a10a6e4a2e354866ea4f31ca464683bb077a15ec122801d0036004487a824704ee0ee45dd8b33190600d42ac830d185e084c3b687b709961aa40af81b3062a31641c8839506da1b345fb866f0a6e0a82394cc8d24da0eec1de857b048a007400d8053002243d4123827504ee1ca45dd8b33181a49e4942c55118fd4a0e35485b4a4f32eec5c88185006a085c3b7873f0e56021c080810716c603640d983a902960c5c58dc12925091ca61dd83bd21ea09dc13a857b048a007400d80530022091c5ed87290aae010c93c8b1b172a2e2420382170ede1cac044810d173549e60218557042e1dbc39f872b0f8649e41ec9283029e054c093812903664a149178b2aa507061459e8b36a4f3127c25192852506061493c528587720eec91e83010c763312941c0430aae085c3b7872b0946127c93c9277245e076c18b52799682490e18b831d0ab21b9c921522fa4ee021c08080d88e530eec1de90f504ee09d41238bdb177e2c7c5c08bd5080e00dc0c28559164e1ca439e8bb3029e127c2518bc70d5248f431c922e9767049c0948bb3247a2f1a646d26d07760ef42bd82450036014c00890f5048e09d413b8bdb191a4a0c2a99279177e2c7c5c08407006e06142538b27218f431c1ec52798aa6191c02182170ede1f0c93c928b030a2e5420383d909424a145cf528b8aa62cdc58d84a707b22cf62018b3ca5131a2c32a5285a47a0c7293cc5530086085c3b7872b0e7e49e408080871636129c0a7812702522cac91e8b40a4f3154c02182170ede1cac39f92851636129c0a99279250f06cc06c5285811649dc20380d9172a06cc2538152a5072eec5998c0d1722155401a8185042e1dbc39f872b010e04040838b6301b206cc41f814b18ee049c91e8c2e991b0eec1de857b048a006c029801121ea091c13b8bdb191a31a45dd8b33181a155401a82170ede1cac9418089081631ca941c101020e2d8c940c1d701b149ee5d8810716a532361dd83bd0af6091400e8053002243d4123827504ee2f6c646927b24ff075c262815ea4fb00dc93e527b8aa649ec5df8bb1163e2d4c01b8407020e49f61ec90c7011149ee0fd81190aa60edc02182170ede1cac3e183d924f249dc04084c5125149e658b844b169132362a98647093e1284939815f03b249ec02182170ede1cac64692791681323618c923d16e630746468107080e022293bd277011549ee5e39279a47a0c6293bc087080e30440838b66a4e7127c2db526d87760ef487a8275188a0eec1de90f504ea09dc5978bdb1892101c5db80430aae30242bd824500a6091c936876f042d49b63958089021a3132935c4b321fd49a63958b26890749242419265a4ca152c2a48bbaa4cb31ec2ab8bca8907492424182c2a4bb1e8c39152598fce201a927c321230e0c62417c82f248b1dc410a521382561c4a8c3c3b90776448e0988300998f41b40c54cb185ba28da647c4d109d92fe627a84969787129c8914bad80862eb410b4b2780b2022a2ecc03f030a098c8fd448389062f6c2ec8c6918f62eec63f8567164e2ccc2068267006a) (ReplayFast.packedGroup 6 0x186c1248ba3060e30a230dd23d1682186c02183b90776085c3b7873f029e05440d98c6117060c0431d8b4d030a1abc62b4811808648f41dc83bb094e204410b876f0eda1cfc41286550c4e0c04091908318c1204602182c3040e0924125881110312d0625186a91989167691e859d093e128c2538cc50ab218ec33786e7198210fc9388c9c8b3b2d0491786470b3a49761d483208b3b0b0c10e83b907761672917cba300860b0c10e83b90776186c10b876f0e7e05440d9859d98c20c0429885290b3a2e0e0228b8298c3005401180d8974748bc1614b4187760edc5a08369060e091c13c8b4d060e010c10b876f0f860f642088cb896830d1c021923d05d20b0c1dc83af07762e8c28f86270c5a18a41808b1102460c0c6309281048e09e410b8c1d16821d9c3b780570ee61cfc1158229029e05440b3832d057206040db925ca4f7093410b4ba387760edc1b48347008648f41238217253e1db44128cc110c20c0c6304b8f808648f45d18b9f24f62e341838bab094218b41818b8f0d5e4a0412382170eda20944308ba6a5030eec1db8368a4f70d1c93d83210586092c02182170eda1edc1dc83bb0c760c0400a80230d522e3c2ac80d903660e5426186cd0cdd49ee91e830b0586092c5cf80431756128431682170eda1dac412878d0cae2e24161824b05860a8c5c38ba7056617741714c49801208920fcc69316c231240fc927aa4ff1774172527b8586092c0808043042e1dac3c68b8924f62c6e5c3853da4ae2e5c21f8ba683f30b0c624824b02021a4c0218b61084a48f410b876f0eda1dac39f872b104a1e3493f92870a7a07e42518c1d19564a0466041f98586010c080824b042e1dbc395927f0ed61e343e181f907b1186e0918b1a83f30b0c125861b03f2040416185370c7649cc65c8c29180a11d415982e483f301141a382c3043a0ee41dd8301003a026c13e92990d5207e294cccb9088a33320fcd23d03f21c1c2ac92990af2138c94852998e12120a948c4c309d9186e1a382c3043a0eec1db8b45169a1aa430d453da47a0ee41dd83b7094e14f45a081290c5a41ec0a786550cae060c927c34d06ee0e3c529453d894e493c31386550d1614f2927c4a70c8e0d1c1dc83bb0602493c09192912532053a29ec045094e191c1a3923d04220ee41dd83b7109e024419092912532053c0918129060232ac29e8439005a02e464e5299894e060c94c5291a47a41ec9485299871a48f41bb86550c5a4a46655844519810dde17483b907760edc1a68a53032a07143a787af06ee47d43158656a50f07ec08e4c498d262d8421292870202010c91e82c325224a64624929d094e085c3b3876d0ee6209494f8b4100ae20441818cc118c2218421f851f193a08a492b82b317fd4a7e10b87670fe604a494b862d0a2a122294ec307199a10fc654830324e1312602182c3043a314c5868c51165e128c94b805724fa315c203855918921aa42bc859ca5334a4494c929b989a111462a5299808648f41839295162632f466592978152085a948d29117194a5613c83bb076e4a4e3578368a52348f45cf8307175618b42508043174e085c3b6882510c20c0c5c7528d882249f2943c2c304922e241618249250e30a41838c08a50f0b0c1248043247a4204408cc1d161202a2349cb61084a48f41618c7b161e2d8c63b8b91007e204494386930152085c945c249181902a631684a502520f2c1618207075e1d9c3b7876d0fe61cfc4128489091641ec0a786550cae19cc0b486b5032e07fc386869d20e6216c02b87b903de1c4c05484f28d2718b42528101007e04a416183b907760edc12582170ede1db43b5873f104a1e3483d814f0caa195c0c1834d0d26294c6068c73250221ba943c101007e0b0c6418307188a092c10b876b0f1a30346398c7f2503183c173527f80ae06140434811807e48f463b812905860ee41dd8c0d0492085c3b7876d0e7e20943db881117ee0a8c05b927318b231fc29385370602005483f8c8324fe1b3406c81b302a2127c945527fa50e0e5283fc4a50c5a41fa408c2c3181a092401f923d18ee085c3b688250ede1cfc3b387f30efa04a4103870903f60a1c159883d18da49fc252862d107e41ec32a86570912122c0cb867302d213bc35a84f31022201486084d507ce119293fcc8324f30c2c1534b61a30e14dc1848b6124f22d8a93dc2b305c149e693982a696c30c14161804316c221343b88217245f09241258c0896c30c248c38627061a48f49178b7316fa2d84250886116f149ce1dc83bd24b548be098804b24fd186e13d884e8b3b09ec2dd4425a47a0b0c127859d0086109418691870262189c18282190ede1db43e18825245e012c30d927307b148be5b98b7d245e2d7a30dc40f0b121c1c35882c3043a09f430d522f89422cee34a86548c370eec1db884f189910962ce80430586093c21282190ed21c5c30d82c30ad2167c5cd8611171120ae02182c3049e08643b787c307b2186e2078b9a884b167402183c5058615a4127923d040e08643b3876f0eda1cfc3e188251676129c42b83d9081e32ac3f981290c5a41ec0a787630912122c32a865703fe05a421286b510561a5430d818e9677010c161824f04321dbc3e183c50b1248f410e83b907762cec5b98b7d094618ec42b8301162e005400e830704fa026a59dc0430586)) (q (ReplayFast.packedGroup 6 0x93c2ab8043042e1d9c3b9877d0ee20f1416185690b12081c3ad88110622333461485c705661d8414782eb044d204638485890c3e0b0c10e83bd18aa30243c7c27d0566182c4f2475b858608741dd83b7068e0c9413e89ea87230a8c161821d0e120eec5c384a3094e2ffc602831124862fd46008c0317e2187c13e83250496182c4f942bf8546155c02182c307222e1c15f824f042e1dbc3e19262857f0a8c5f981270aae010c1c682c32102300c3b3876f0eda1e4c3f9873f104a054421f844517f6177c15f8c048bbf18bc17782f10cae1954192832b22f61b5434e88550f650e462ab804305860e442ef86d9187a1d6c595824d042e1dbc64382c307221b6461e875b165609345c58c411616155c02183bd080e30cc60382b313c60c741a38365252e13b426b8c3a8eb7301c16183bd04920acc4f1827906391b662ab80430586093c10b876f0f860f642078c368bbf0e442ab8043078a0b0c10385df024e1b64127856917d2085c3b3876f0eda1e4c39f87c3104a05441ec81ff081e32e431786570caa1d8c178870d0b8e21ba36cc3910bbe0e343698ccb024e0e442ab804305860ef4840876f0ed61cfc3e1878d199a30a41d5831d029e0f6412482b3148e278c2ee827905ca02045a646d38aae010c161820710321aae31781270ece1dbc3b687930e7e209417782f1102a053c32b8655064a0cac1b881ff0e1a071434e88550ea5177e2ab8043078a0e34161820707720ebc1de8b03175618bc8408ba717121db43b885c7056620943b08a2f0752195c2b7856b06e20dcc4d786d5103a48ea29ec55710550e461c8843f0a790e461c88ca5088a32621c8c3910a7b30fc16183bb077a30941598a2706220c9462a439187222e2c21487670fe6076c373851109de13d45cf82bd82560af2214c557008642021c8c557008642043b387f3088a0afe0ed86e70a2213bc27a8cab025230dc15ec633091502c60588c5918ce111462e41b797d62082058d26703f202c45b18b5d169e010c2ab90810ece1db45bc87930efa2c040db843f16b10a365ac81bb887e2de2058d26703f202c45c8803f185e2c3c1618317063e0a3463f855121021d9c3b687690efa1e4c38b81b717ee49cc2938537181a19bc124868b0d5631ec2b48b48836f1edc09382c3075e0db42e381b705e20bb414782930db21b4c3188329057e0af405588210f1e07bc0ff81ba851b2e44366866b0cca31fc01f855121021db43b587b7106206dc5fb92730b8214bc60685df0c1618142da8c7a836f0db41c940b1862e0c7c05881b7050e0a9a0dbcbf324ae30d421f8c3e8163010c2ab90810ece1e4c3be80b1036e2c6c1b68391051e0a34290800d05e10e4640882c283770db43db8390836f010c2ab90810eda1edc0db836d0f1e051c1c841b78086155c840876b106206ec92b92730b8214bc2938537036e495c65284391969088e2078cb4836f088c36681b68447177c21f8605182a1ab430585b5194106ee601844517f906de356866e8163155c021853d1066420409383c50586081c1d783bb077a0edc3b3876f0e7e05440dd81b7162e296451b832905d6088c11087630e26170421480e324e602c4583875a962f0ee41db8a7290670ee41db836d14e514f616183b9077a14f45c3836d145e20461598b8885770b0c1d782b9057642623c7c3b9076e25da349c207014e016c007464f8266057a30dc5270a6e19ba2cec57906dd10960c2896486ef089c28f82ee83f348f40fc8bbb178e0ddc5ea830d1702128c2128baf05860ef41db8bb10566130c51b437783f22eec1bb8baf084b495c327437783f22f440fc923d178e18b42128b531776128430d918717020ee41dd8301002a048c011801d0b3a195c32a8041058641fc5dc830303b62edc06c8bb104a2040415986930e7a05440a781ff06ed1a4e3c7927e8c9f2f0421f8bd08b3b128431683c50586081c42288250efa1fcc244848b09a213bc32790a71782167441e464f8586081c2e0852f0a460ffc2b88bbe8c372f4429b9273175e48f45e384a10c5a0b0c2e3861b001a2ecc5c0830917721b6c32b88450efa1674148461b8a6e49cc5d785c70a5214c491e8bc7094218b43498b8106122ee436d861b0c9d1a4e29b923d178e128431686931096204432b46938c5a1a4a408c53724e62ebc91e8bc7058608741de86db17720c0c0ed8bb71762094415988331022011458f827b030a258a419d273175e171c31680a105221a4c3c04811858649cc5d782b304a218b406c869302021e44170464f878a0b0c103883310961d7c2ef864f0ad2181434585b517951a4e251861b8ff2122c277843f214e2f022cec2b3176110960fc8bbb0a9e2f420fcc1f90aae4a120fcd23d05860ee41dd842516c21a4c02181f90b3a2dcc5a781290946186c5be863b060e0c045af8015003a092c10b876f0e7e053c0c28097162d186e3498b61084a07e42ce8b4f247a2dcc25181291602010c1dc83bb076e18b430d8217252e1dbc3b6873f104a053c0a886550cae07fc927461b858609245ad459da47a0b0c5c7859d197a186c4088249183d204625181291626010c10b92970ede1cfc0a78151030a06cc5c18b448c3748f465e84a30252010c16183b90776332c31d83070602314c00a801d0496085c3b7873f029e061404b8b448b3b0b0c2ce868b1022) (q (ReplayFast.packedGroup 6 0x3b147658567081a11423bbc62d0f361e4c3fc88450da71954345875a884f150c29286d3084e091c137825b0eee3a843908e748eef096c13782470a861e3c40887770f8d204629282430f8f39a41818e6a8f1f41fc0de884b0e7e41ea3bbc33123bd1dd624484d107fe3aea213c5250a861b4c31681290eea211442587f30e7e122483d814f09a206f4213818507fe103474d83031d491dd62a186d30c5a195434586950eb61fec3a0907b037a109c20a8ea906063a723adc62d02521b6664784888da718b409483ae8bbf18b409485df0da60ebe13383af042d1b4e6d286d90da6091c137825b1b2e364c390c33104851b66316884d0caa41fc34a8d990606365a369cda50c5a04a43a0872120f6053c0d981851b2e1b4c18083031b3241fc42287f3091613bc28886c10dd11b4e19183311b261aae2b491be8bbf177c13682671b29177e31681290bbe103420a86ab091213441ff8dde8d571fec3b882191b3d177e506831d06c22a1203ec1290a861494017801100fa369c67182670bbe36fc31982170ece1da43f98717091213441ff84ed1bc61a2c2f1c567081a16822efc1291b4e099c5eb8dcb06060aba28ec4150c12167a03ec1290a86149401783cb00fa3b546be82670bbe3ecc76a82051afa147410b45df84ce04a401780110c66085c3b3876f0ed21c543f9872b0e2e122426883ff2052485c820407d80fa172e2248d7280fb11242a18ecd025200bc1e5820504ce01f410b456f881a206a03ec76f0e7e053c5f2807700fa048449a451d8ede1cfc0a78be500fa109e50682af07230c0c142400f86e2003c03dd0451bfa112481f400f8a4e150c292802f0026004403d8ed11af237ec10283910c5a04a401780130022122424584d109de0ffc21b9025206a0164052800e80f718b409485270a86149428e8da319be01ec007853d091613bc21b84271bd114f610283918ff61dc440c407b825201646f083ff09a212243fd87410ee2053c03d8216801f0814316812907961c4c00788450ff60e4228ec4b908923b2225cc62d0252081440c83af8ece1db43f988250723122432a84d10d1613b21b8ce631b1a112472e42eb8cd61ba215fc68923a50aee00d8434851b04ac17882ed2101081e11482e50f1a1dda057c249042d02a60fc80af01520a32058c2f1102a0e3c32b40a9815e07e405484c3063902a693380b1015e127c0fc80a916ba2d3c15f838d0aae010c16182bb16f102a693380b1015e07e415183470aae010c1e2849f0586081c1d7831101522e2c5818b87174e2eac2e3862f210214f43b3876d0ec620942b7856b0cae195436786d5103a088e428869c81530c441a3849f01524a64151838d0aae010c16182eb180642043b786ab0f86088c1ec42eb871a155c02182c3057742043178127078a081c3b3876f0eda1e4c39f8825102a195c2ed87630ad21aac2ef40a98aae010c24f82c3040e2c2c62086d9103202a42578c3a816302bc24f926703f20b0c6178b9101620c94194832b188a0a341758c7f072200fc0fc8c2f024e2d8c1518bf721021dbc39f8151029e07fc3b5878d0eda20943b387930b8e0e3458782c3040e0ebc1de83b70c5e0bc432b837106e61b540e28c0d057622b43a782490bc60b8a175c55507210a36261831e81630b0c9458127007e10ac6418213024e1d9c3c982ef0c6612e463b40afa4ce07e416180b1015e30bc5b18b91054600fc0938bf7051a0bac924822688571554317821706ef0bbc176c7930ecd0bae94582c2844f0bac3b382170a3614641778775044d0bae3b9879306ed0a36933828d16c607e461782c3064a311417582ed07230c4464142ed85860a8c5fb8207094a31dc40c8c7f181a1d9c2e382490efa1dcc41e829118da00241f084f5045214dc24b857109ae31a2175c2c316c60a8c936428d96c60a341de83b7146d0a361518bf724920b0a057c0b124ce07e4057828d169d0afe1888b7c851b07e45ae828d024e155c02183c5071a0b0c10383bd076e0afc1758b5f06222df431786d3049e15a410b87670f261d8c178828b146d0bae16183bb076e0c9452c42bf824e155c02184a3094e2dcc5be8639057e0c445af42bf85860c9412582170ece1dcc3c987c705de0bb4290851f044e08ac144805300ba2d9c26b83fb092e113c27784f508562daa057c2c3043a1c241de82a3057e02bc5c58bf30946129c61d8c41062230ac9218c3f180e092c61e861f0f1d02be15f839105d6147425384a3024e0e442ab8043078a0b0c103870903f6172c10b87670f261d6c6658cc5063a4a545a680570e2602bc65484f507c2430429b849709ae11923adc4a3058608741dd83bd0dce0c443ad82b31022314c13e832513b5204625384a3024e0b0c2ac92431682314433783250c4e0bba3adcc1f248630722e5c2c30492092c614831118111476161875b175614741248b888a3b12845cf855700860b0c10b85cb0ece14742b085710f8e2e5426b83f907fe113c00e849909de13d45cb80af08551d6e2ab804305860c448408b8d174e2e243b383250496171c159877d0ee6312414842eb8586093c2b4875b05d62e342e583111755172e2ab8043078a0b0c103862f0942085c5cf87670ec617042e583e1172d0bae1618569049e155c0218325042e1d9c3b987930456002c177862f05d51d6e25382eb8586) (ReplayFast.packedGroup 6 0x30160938b4c8b3f0b742cf4779841a1de2146c63305193006320919e97ff43b49014bfd8e02188259dc54716752fd601d81b88b1f010c2c745cb8a8a172a5f4c03f17d12eb62a48bac97e7080c8c7416588f205925f5c03f042d2d262a48b4897cb15146464bdb876a2faa5ebc0eb231106760ce9166974711bc89a46ab84ee2e8a119c1730465096e12d86aa892b1a0424a4bd5871e47d25e8c4b52205215e1e28856907b082441e4819840a206225fc4bf24292f3e0799088978f3cf41598f0c978307cc08e48c1918211a445d4bbf8812103c7564bb3911e11a44494baf802e00648874791894a1e425d5d1df04ba09ac6854ba78b8e0a42065c3c9014a032c3894ba38ab21aa48884b9f8aea15dc385432d8cea0cb25cdc7050e0219148874b978a6614ac2da4b95972a10542048d60972b408c2058d74972301bc1fd4b8f803a05c49064b8d84f202725c5c57d07f92e1e03581fc846708cc1a14b7384d209bc8f24b67970e2d9c5bc840d16e52d9e5c38b671aa610246ab4b8797162de45c38b7297172d9c6a74b8796f210547fc4b7396e6402a5bcc41116f12e06202840f1d752df65be8405080640fa5bed027081e4082114c56904512de6209840720392dce20a840b1ff92d9e5b38d6f080a357a5b3c40f0806358a5b1c2c3049e092c6294b61a3f2021a5afc2c3049a09245944b5d81e607f25acc5f90a812d4e31d866e969f030427e84368f2300fc3c84b4d8c5e0bba5a4c40522512d161c681dc968300fc83b8216965720044284b23840a206486d883c8f9f1f3c3b74b1b8066497a58bc4a50ca9164602083d90f7a1e4c09382ef23ae442a2c7c5190a3e164489283d90b1e45b22c8c5190a3e16342c8921e948f487410b4a2f808642aa513c209056620f24f9c82f0b41279602b91fa93c7152c1308bda935f08242a29232915b18b432a486780ae219a425c03b0f7520ce2b4805704b608a2418c633064a0bba415c3cb0942215a40dc743031d205e8d584529023468c0c447c7808e09cc3d2c06501351e86132821887df01742b883ee8f2318b43c0907a8e331fdc38c478f8c5e195a3c2c34f20e51c6e38d87c0875b005424c40e9875a1ba2072c0e501d21c4a3c0d1210cad1dde11a85408eeb0acc114475b80ce0fea39cc6c9035e0e22390c38f12ed1c76106827c8db301c440b4693873a44022efd1cf24d5172e13692508b170174114456f96461fea28ec57b0e4112e6260845180f60f72211c6850a810f6e297824086e3175421b41b98a8a32348c2821680f70134024804f005e004c00883d50aba0f6c2ad800f0372129403d8d7d0b96338a03dc011002600bc0dc84a500f604a429385430a4a0dc46ff8da704ce085c3b3876f0ed21c543f9872b0e2e108c6f183ff09a2114424684ef086e37b421d8df488a312942a18267042e1da438b851f0a3a37d2211d2171be90dc60088013005e06e4252837108463b52213c26d1d1d108e2248ecc86e30044009802f0372129403d854304ce0dc410b876f0e561cbc82084150212023c0448009028e032e03b80ca86e30044009802f0372129403d82670a86085c3b5878d094a11241b885271f12182c17282b1075f0aa4157839905410dc608381091f1106e61b881b919f633442248cf48373149c29281b90846109c29385430a4a0ebc2248e06875f0ebc21b843504ce085c3b38715089e07b42248e5108920ffc22c8b9b09fa137c0fe44279cca383472c862d04ce0b1c21b84350ece1dbc277844f0e2a1fcc39581ed1caa0ffc2688e5f091a1054084800b0111108e2218426858f099c92541b98a4e150c29283cb1b1e35fc6c8820504ce18b416387670ede1da438a872b0e2e06e46c38567242e1d8c2e290ea83732d3c1fe83ff09be11446c4843701cf13f403ec45903f9003e2938525005e004c008800f00fa039c0dc8d8f1afe364431682c70ece1c543f984231b12114621d8d8a884710dc21a84ef089e12140f684d107fe361a163c267043106e629385430a4a0f2c1638e651c1a18b410282670372395484785670e2a1d8c0f68423089e10d472c41b984ce18b41ff84d10432109c3b38e590fe606e421b4427887a397a163c5270a8614942248e07089239841638443075f112472b42c78c5a099c10b87670fe61c542248437086a13bc227848b090a002c26883ff0ade39420dcc4ef0909039e293854319f6339467e8cd10c5a42143b3876d0fe6209432a88610d2a33b4675830319d20af42778437088633ca03ec543005e0054009801100fa039c25c8cd31a1a112468440e78c5a04a429485430a4a177c21383af0c5a04a429385430a4a0f2c0dc8449058e082c073873f0ff241ec3ba8059018e1c72163c4491d2507b62b3840d00b20fba073c84b0c5a195434580e70e721fcc3ad40e7909618b432a868d0d2a1a2c0dc86570d9e1e3c2248129079641ec0a781b502f61b643fb8e930f36082c17782f101ce163c0f640e781ce15a40f6c5db0a45039e3c88781065e1e843d287b10f0a0de42e380a30a460a4438c85630b16039c03b82e7058d06e6316812907962f4c5e78e950eee0bbc17884511096195c32a870d0d6e1a2c346875b0ff61d0483d814f037a06e40da817b0dc221a443687a303de07b43498695065d114631681290f9e1fe4244848b09a213bc1ff84371d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x233444688c3114a233c1da8515102d321e090862501aa16bc973929d023e03bc0f9905d019e034c2fa824704ea4ba42768c8725de230444448e791ce11a447252f1912211a444a52ef917e11a44614c8789da130c24f860502024324643821525db1dac3c682e6911317c42f98541257e0bf48ad47599112227444887591129321e7388cc11a12321c75852e98bea1394931802902be230497452eb8c9a3c42974c8bb1116228c94288c4a5cf17d42f992d1023d4b9600d82a0a5c7083c15452df8c064b7496f4aa5954a26ec5498aab0e9a2a9a959d2b315154b862ba92df8afe09fa96ec7090e022e7c92f85270c054b6e0cb819515014b667e98fb925af10fc7e545398a6614e2967c7090e024b3a96ac5cd08694ace54792b31369498e3829262a5a702d405981fca5a301ac1fe52cfa20e0912966c1f106814b2e2e690b4a5932a642348a8ca58f008c0af52c58be617d4382811d178204840fb80ed1866498a961c9b708d226d2931c4e307a6498a960ca9108d22a12931c5f50e121c148879053171e498a95fc4c3095e2e6a95ec34d25414aee93688b0a2f716248bd52b9a09a482a958d2b10e854ade1b083bea56b11ac210902ea5672a0c3a68a88a5431c340ff81470c9a4a82958c517241d45760ff915c98ab0bec62a52af8cbe1912956c88d069a22ca955c20d04220d12954c705046641f40bb8b8b247e138a953c7010e0a0bdc32284b506394a9668c825f1ce14a8e2ba85b8a4d7007c1fe50eb813e319a5becb7d21d51ae6106827a89231244322419d8a2e067435c926aa543059c33a8cc6a53f0d6c91d516b85f645aa0b9c341067e05cc120529d83ee047a94cc1f702394a5e16387cf07e14a36013910ea517091413d5285828e0f5c72545398a72180a940c147198d49f62ee927ca4ff164c633527d88ea31421cdc1a3073649c61798386a4db0834108833e81d31c04074526b901e208a931d1f703f9497e2ba85b486bf0d7c1e14b598bfa2d62928c709249f04bc0af524b971e3f62924c7010e0a123c3308644a487012c0af523f84220f4c3218540a4770bdc1a05235808a026a34fc67902da1c0438288050f461a7a111c80104454536107820d18911a7e269914d08fe0ba4322469b8d3e1bac34d52338ce61a725d5cbab04d2477a90ad215148148be1eb8efb05663cca41cc83917ad487e28081f109c5440e075875982da440a0e1c7590385487628b80eb08d2205a898ca35146628e48988a3aa42b28fc3268a36a41b087413e510387d219e4881481782d210840cb81ff102d346e13082491a35480e7e88fc3080a3ee28fcc12916812df65be9013081240028f6d1ed1d920924786512da28a44b28fac78b0ed147b613082551ce139ce136825304be39ca8f2c3d70899474e0b48188838f051c0e34ca986ca32a2663ccc70d3146ae179907ca34705dc1a2519f828e33d2705c25f1c15463e1d183c09e233d041598f10a31340fc1308ecca30f05b4269517b80ea09fa4f7c16702d227ba8b8c22d04f945b6180831ca2cf37c434a8df498a3164c628515199ba37c42098dd6a26b184c41d869ea24b100c75a51218e96216c633510b85e60c7a881d17108a932660d38c99070d42365c08ec889ab05a426a908d031d412e0b3834d2096319a20ec3d7083943be116835b04f93cee79d84051e6543ae5be900e97032e0475844d582d2135286dceb504be355a855c2f321561a4a847d08f04da098468450ab83e20d12196c1670659423e764825f1add13561f4867309a9217e2c9885ea113342475884131d9142162b38beea1073a9459e408980b2022459e458b8b1635c283bc675069a1a72836c13903f9412e836818e9b8b412c6e48dc1087e3712837c2b120530b943c587690429408e2b883f29ffb06bc0d3849c9d7f00d4163840d00b2425275dc18f20da1a62752c8290ee60baa74dc2b31e1d3a560bb83429cd739ac1754e9389620f7a42fc71110bd39d602182169cd71dcc91f4e63803a025a72cc64d0d3d39566b8903d081a407a706cd792022101c8124879a46a1daa2c5d00d080e407a175c5710b15077e7dc8d3f080e3f0a0e4c78b0ed2085a0e3c1c703be07220f0c8790389064638082ea831b1a7c42d874b032207840c64dfda2f21adc8f64ded87fa03e41674de39afa01c43008b8a9b4b04e418e4da3834e3f626ccc26b04a239ca0d2c1a51fa6182c7e84d93869e260a6c6c06d048533fe134825119fd362618892470abd361e02480969aff018c2714c3b98763adc2238da49afb01c41204d7599fe09546854d638cea41bc5f94cc19a1233047584d5f9ace35ec2028d5a99e701bc26f83fe99db182c8064ceb99d618443078e6299d7397c3058e5c99d319d40b3909899c701940318344999b367c0838d08986b33343078c34999b3b443088eca999713048b74cc580e20ff261ac60b1d911f960098c348837106c3f24cc1880e3aea65ec3e921de135440087d299531c1433385b10d613286086928c993b00cc6824c99826a07f2646c3e909a920b620684131ffd02264168088990f015c93e4c7783fe4542634c22d0685319e33a869c98af019c87b4c5583460e1a628c7110cea184c34e883b90aa20ea624c0f1059d30fe35785bc987b0b343014c3b888a11246cd4c358036025a619c06707f930ae317812705e1) (ReplayFast.packedGroup 6 0x13b40f08303102e4afc00c802701b1225605b88950b5e17c492d820f221e0bec95f488f8e2224b2428c7090e021c141d582a70dd2083c32f8b590b9e417a039c27504f215d496e8b970b6a14b442880d101ae17e41d482a724b6068c980802d00e61434276407381f6414c1fb807290a30d842c4827925f6214444181e111120d1c1ad92df110e223c44cc2dd155e224c52f485186c221421d3c701074d21460f08851110d225e1d482a7041e496c62a8540912b006406c489397e61c34890488391062a2a448c5dd1481223e0f08889110b28f43888a331ac62892428c1e1124a22241a3835b25be245c4968711120a247c49881ff02ce217c63382b310b621443a5879f0f5e062c196917902820ba44428922911724ac51c82dd154d222649791051559221e4c18b3711e122161cc831e91070b745194875816e036240bc017004a03623acc01116ad07860f0835f81aa231217fc3a90549081e1d4815503b9078643a809103c217d45c585f10be61c146d282070eb2445427685030862205c17f835b24d90bfe6d2809105fe0d7c4454817912a4bc4448889d21f6227a3acc20703c221d404892cf0eb2024c92385f509ca205c1078883111e225c5d9922e902f139404992471b4a02442fa8b8b0be24b1406790b52256295c44a92f11122227c8b488988eb3081c0f085f50bc21d644498883111e2ecc443910311351d662f0887503c217d4103875909da024c6d28091257e443c1af92c28eb3225444292f101d61d621afd2c9257d081e0f08da510ea02442fa8b8b0be217cc2f08705040e0d7c88a84ed0a0610c4444834724da205c08e80db01da4bcc17f48178e0a081c43a81e111120d1c93685f50be217cc0488b8b1b4a0d7c88a84ed0a0610c42f080cf05fe44c4977881701d6230a444c5f50be217cc6d2835f222a13b428184310126491c38288b1023a4a64076927f25de2222458c5f50be617c46d2835f222a13b40499247019e49fc97788c105fd222695582ffa57e443c17f8fd8840f07846d2887501261c1444488b1040e0d1c1a683c3255a4aec96280cf14ad081e8ec81e1116221d41038da50bea024c95980cf243a230452b521d8bea4bba895c709022e42d45c784db22552e3e3808705243d295e2fa87052496443a458c88914ae22c41a3834d0786295252bc1e10bea17c443a84ed0a0610c44448091171617844588347069a0f0c8988a5714b629744d983b5243922c60f08875171e13b46d285f50122189413c83c325de326446092bf25924a64154837b11614b2608b8aa522b52e3e0f0887509da17d404992470be2140c218927e911322240f08da50bea21d404980910e0a476446a88d7258a443c5c7915aa5674b8c962420790ea0244967887503c2024c92380910bea2e2c3028101048e189413c8fd31f863ee4779805d0ae2081c1598f3120c24b5a444c1e110ea024c04884ed256613142618da5068e0f0c46a88d7063a222488792c385fa47dc08e52b383c221d427685030126491c8ec85f50be210c4964927f8c4a09e496c525f880a2cf288ac35b255136962d7862499330abc06781171931368e1d582ae9b130e341574c5180ba081a552c709026b04d483648c587520aba458c70925fa02fc88a41ab8356368a451c0f3023907860f082a9055e0e6497e888b81da047226ac34104e60d1205fc0bf25f907868ec88750a72045c06780d5012602443828da519320e3445181f112fe31441a38273068a0c446c483ab0732078401488d50362140c44541e190ea033c29c897f022e035406280750e121c042f087051fb2473c0d486450a222d6427281e1118a13540b48aa489ab4acc55284d5116107864c281e102ce2982628c70506824b3c13e497f842204e47ec48a390ea033c08b853919323694049870903fa497c43a83470e12045c0fe8161071a14e406780d5018a024c03a87010bc20eac1ad839911464b5498a8fd920a6473c28081e125662a9445884d5118b25fc4c144d583fe1352458d2c3137a26cc9878c5089ab063c26a874b152e295c42d871124fd07864c289bf03fe4b6c0f048a38bfa17e4679931308c2429c28188d511172364458888b11464a8446253158a6a14ec301525f8e3a09f4828930299330a9c64c820f1fb1369643a8539022e033c04987090e022e7c92f827925ba4bec293852d1fb204bc6d29313a0a633cc27684610a06429a29cc3cf0a7136966d281fc99331c2438082a719324bf24bfc71112fd44d62c9871122693fbe7f8860b1fdd4c4698886110c1635c2988cd6f0c1e35e229cc3d10a724ba6079846092ff25bc4bf897b12ee26041da92e8844719cc11191f0a61f17744e0530d81de01ca985c70105460e1c97e530985660baa2e5c5670b954c1e02c9305806a425a84ac035212a084a981c06d259d4c0638082a723b64bf297fc23323b94bf62e782a0a5bf1c041d592df054e0644374820f24be197c931802116b14bee2ac925ea5f3156c92f52f78afa0fe243ac8750e124a748cc811f16ba03bc96e9262a5bf0eac96f85cf054d4bd655789bd071e29da973ce571cbe10fc725526384fe0a141ad92ce990f0eac32f86e890eb476409085f50be242d406780d301aa1c042f086250b5e4b9c94e811f01b607cc643827b041a21d493183d30a024bce9778816a5d319cc0ce4817a262)) (q (ReplayFast.packedGroup 6 0xaa4150801b0fca09ec37592ce8447088c1ad86ea8447068c0f085f1073201cc15482a10fca006c3128589050e1c340ff87010e0a4b3c13d83110606191423f82230de245e463387b314b61d1c42a84e51cb222c2378ca531ac629ba375c2f720fa227234fc4211bc9198601382af05520e6497e41879b4a07fc2fa85f30be21c1446c8a9b11ba29042a0851701c20ed4157838d073229ec0ca86eb0e3e1d3c0c38347069a298c17b8c550dda2a8a0c3c5f51536038428b819503fe29041da8723100a23742f985f111b215040c38147154619842728aab23e21a7c23f8a6305ee2e6a375c16102ce4a7c53140ff859207fc0d185f50be617c403981e10bc21c146d280ff0e1a21f448b892710fe0ed407585170a820abc1cc8923032a1adc674891f06b6291207fc1a301fe07842fa8943127903fe16481ff034617cc2f8807303c2178438289310e1a1bac28b82af0732369437888d5068e03fc1a692bb122e21fc4918541076a065435b8a45a47605840bb81ef125619cc41048d583c2068c123807303fe0abc1cc86f10a2e1c3430285e1122e0b9c49183b50f16065435b876919d2247c1ad8dc71d3a00ec10946f181d6245a375c5f5124d0b2655882c90dd60d1c0d185f51532291446a851711ae07fc03987051b120abc1cc8da5221e29e40ca86b70de20bdc8ce874f0dda315455046f1832a28fc1da85f51532145c0ff807314c2059c3ae82a90f624642375c2c9034617d45588a9908da068c2fa8a4511aa2a6428b88d703fe01cc6c482af07323694887916915521bac3788a3f14f229840ca816703de1e9c3da9131065d45a61ad80c91b8d2aa60ff85e1147e0ed453c8a61032a1adc0b381ef030e1ed4410814717aa19e455082e924922aa28a4c05d0455426692a82a8966f0d6c44a48b587320aba0d1c1a3112f01cc46241a3a3b201cc6d181e1110e225c0d1835b112a452411992f5116a29dc0f0888904061c3451e90990f6a1d5c59b5149846622d416e835b112a28b403991490f6a1d5c895c195071e481a44bc0731b4607840d1893103c2225c4965099832a1adc1d885e10e0a2f548bc82e9056a41f41a0888b02c214543399098912f01cc1ad88950552078444b8889111e0a1c8955149a29245e287dc7af2321225e482838f1245068e8ec81a28f3f177490541a3a1f60784444888701d2068c1c683990756225c11988b514ee28f40ca879f0e9e481a44bc2030e2222d411980c9112d1e7e3cf87af23ae44c61599178a2571774482892322434ae48bc50fb83c2068c1d589310732221c8828889111e03a4039890512460aa4633c167069a0a1c2e782a122f2006c3d992cf0e8e21540c7917b18cd068e03982ae81d303a448f4073a1f601cc0f080d101ae068c0109120a24f011406c51219136498a88ac6110c1e4112811c4e309d9068e811835b07521c24153820f25fa068c980802d213e09fc9708d1e996332c454f510583fe241287dc1e100e61d645c19262a0bf0e641c450238e3a1c1497f828504fa01949674f11954a00b268fc7092606449c1224d1d8e02321c45b910e8eab1d540874cbd924a31de234892698ab1c1493692be976704f424e4b979a8a101c7e04b57a01e40842038d7281d303a452f494388d2250a039d1d900e521d643a82a691830e648b648b5937a226616e89ac912f0b7444c886f1459225638087050732221617992cd070d08ce55782dd148101ce03985890e0a08cc2d785f5112e22149368895113a443c45f88d7111a233446180810ce605a42388cbc910b08cc2f885af00e615d40f08884912f08cc2d780730aea0784382889724da225444e887f221d227644e84ec912f17c4442c701116a225c44248b580423fd444d827a910b1d645c1928a85930784497423380e615d42c480c503c217843828889110e16d445b88c11106080c04088850466226c13d821d116a28f406f8477021e1cc439987830ea20b2414382a7071a0ea41cc89bd14ee2cde0ca9206916b11ec6b8889985ba2242442c8b51106226444248c18aea16d445b92f903c222240398589018a17843828925111e2304119889b125a24c423a85dd0c2621043ef91e51252139449283ff0b15295e2ee8fd2918322244438925116e178407f892d123e49f449848b78756064245ac34d01d21e1a44fc05d2045227633092a69137011404b48958aea16bc2f885f525511d0e49788f101ff0d3448f40e985ba2892039c3611136225406880730bea17c42d783470aea16240f0870107520d6c44b82a7004222fc92d80ff03460e1c174830701d247142868161111a1d0c46b489b80e617c444a85af0aea0784380887f112d225603985f504ea09e41a38589018a07842f0889509ca22741c682a306b60e6418783ab0622226c45a889f12f225ec4b7897d130e11c4975489f916e2304326869b10b61d2c44f8f11021a347c1598d1c91832a3c4e08a9b010211c48cf48b794b229cc5518a91116219d438692b0916b26144df8a611542051c0b38c7691370d1c1ad83ab125e226c478489d912a139403985af03c222741534743840602040c787430e961e7c42d832d0d3622dc32688b491632a145f98a58913f28cc5f98a24913b02dc44e8baf01b122762f8925b0e02321c8b585109137247c49889292542241244ac0730b5e07842768895054e) (ReplayFast.packedGroup 6 0x16e25eec205049a015c420cbdd042513ce13a8c3e83cf10842f2870f0bba1ad430988410f721fa427981e708a542a62ba9282a0ff392c2028e509d073a2c74384091d05417e061925523b600b2538c9b714e20e3c54d501b934628241c789f69f6f129c214483b8c2620ec34b48d9a40623647de84031f891e462aa87909d2b153483f416585ba059261ec5cf187939662ab8e589a4f075c6934d7d84064412643c6bb190d0cb61a6832c90fb1b248b5458d8bda458224ac6891d29088e2c28d7c819705c424a40318062032a0b1c16702c500ae01583ab04460b2638085750b1a1ba2111c22310fa00ac1648baf07561c0438286e90cbe19b428284ed093a35fc04d80d3055d35fe0338d7e8b1b19ac2c64f119dc6092c7454de38afe378a6f5c24f1db136be7ad8f51089636ba6e4d0a91bd61114224843b1ba936766ce8dc9088a11246e04dc99b8e112c7dc4d9d9fa63efc2238dc890a318041e8901b25a90e9621d8fb68447088c164802b0bee36748e48705074a19ac42843a5874a088c3578624975f005400e809a874b1c0437482230bee00ac1648d9d0749214632f8665175e3c4487c836884471c041d586e9060e199445b91c9059200ac38291cb06d2338c04d88510032034c855822325fa0ab21d2c3a50e0a29ec28584eca08b01249234deb9bd610f422390069bd7376c21c8deaa03700948764ff5894610a27ddd1ed1fe9007e00b801f013538b60338b8a9c1f3a1c2148f6c9c1327f454582db1465378602392509b3b01946f048e591ca3eea633cc671b3a383a633c4a1094e382243dcc6710f638b27face871f0a093c76f4fd7898a49425cacb95206e406c2068d6c9f77270c23589c884470eac1114f119e220da27b5c57f047d315614a905e8f331e6462a4f5385e6444a61ec57f18793c4618383449da3479c739cd2f04ce3a32720cf0f215e35c266dccdb080a337a6bac413080e409a164c2c90241346e10782a68f3339cc68d8d74885310a42ab80430f3138ee71b8e41094238ea688c2631a2121462bf83ab054e0b3488d88509d9f0c8444e83189d830c84198831e9d7315547ca4eb38a964112111d14d044535ae8568439088a35aa72cc54f0a923b42713c54b0aa2155c8084dfd88723c2a6f0c57f0481372e765843f1d8135de7ca84a71c5535561278bee99fb33f425384a31fad33f67e084a51f7533de6aa8cef19ee128467e4d559aaa129c2518d769aab356c2528d549b3b128c7674d278096347625d864e98ab34746968c551a01347668e90c31ccd3476133824d1dc5326669682651a01319e71684a5094e3dba62ac267049e344232bc62d0cad31467598e05094a3ae2164c02b059215d438083ab116e1ba42c6c6650b7514e62c68f6d0a7234922c6c58d0a72100c693458d8b1a34a229cc40b08223da2164c62521760b2462893150a72033c45b83ab253a4664384870110a24c04883930d22b5314630085fd0a723142164c3cf0afa31545c5801f116e0b244284c558afa0f3c3008c51916e21425d9c2db12dd2e6e5cd8d291f0a104c7b64b9b9736103c20a8d24973734b42088f70966f4a748cc811f16ba4b42555c2bf09d92aa65548d2d1a4e10146924aa9a3d210342098f68954b10e47424a0b942611ac5054a998cd62a620c8c7010dd2064454cc65f221d29ee1b483032345298e2fc90a725d129867dc8d3f08263f4252dc457216d29161088f1093a7010425390789383016402b8edc9287366c2038d9c91d3190c5d948c1807e33ba44bc551042d1b8618b86e7063907862a790ce805700ac2fb86e103c217c48ec87010756368c06782a70dd2083c1508d1d166e3fd444b88c10c4a09e490e8f54912f033c2fb827b060e466498546e18b66225a2c6c4071eed068e7a88f53080e3482015c70107561ba433288e9054e0b348a682c90bf618046d190b501aa034c15891d9048e04040d190ef0e021ba433288c1034600ac336815f0c8e0f341e785e10dc222fc45092ef211a16342a882150ed61e34172860b205a10fc805458da07a44d4787901f0b1a3142474c94311d1261621d84451ed5250e1d58539193122864a188a11ee2100c7bc49439eda3ddc2028f8491d31c0496f88e78cca0eac37448e588ea11a44e948d9a406103c2048fb491ab473c24c48c1a55a235a458c7010e0a4aba453c127085521ee43d8e26914310242078f68913b04c40af48978e0a0d944024893880e3782421c1ff108521f638288058cca1ac23bbc35b24da05dc74a923b0eed014618480508e8f0a5c06782a88e471adc0ca81c28de30a541cf82a68dc3228447288a711ce4a1447441c383861b82375caa506011986180831e8be70a541cc82a685930eac111c7010dd222dc32f90ec83471c0497d86e881ff230419040bf9a8a041c6e540bb8e12173c15080bf017607f2039c89700e6368c07f91d912be01cc0d180ff116a47644c282230e0a0d6c93680730346369415486eb251a4bf2111c9870e1a17d42f082a9050e25ec4b7897512ee145c1da86751bf903fe8ec80ff044626fc03981a31b4a17cc2f892e305520abc1cc92fd0c4a009c2c485410dd60d1c1ad89c1136a224c4d9422381fe078448241879b8e041c69f40ff80e64b8c330807303460b2407f8da5030e17cc2f88541055e0e6411183470dd7078403981a30be2))) (q (q (ReplayFast.packedGroup 6 0xa4c2a983d507a2066422388450fe2129c02083d908ee02a48c885f50e16138425d8b5d110121163de87f3108a4aa45d048458f8a1dc43de87f3094e3a5440c8bc88fe311145d440e7974a0104865844708062ddc64884df01cd1fbe2238b748f9f000424190b5088a1f362238b7a8f9719142a04765802e00a40af459b80264b1a2bbcb650892320225dc5770d021502241c4fb00020f8c0cc84e509d20f7463e8b0f232232042248b65085b41ac85a400187c6066429785cd097613d42168001088a139427483dd090631f2000c3e303320a4c28b85151992330c5ef8c810aa6128474a87f50f92166c8658001006e0fb45a58c331929166e2018411192a315c5a544bb8b9a12ec0cc83e3199214bc2cd44bb8a5e066425d84e507ba18141f1819909d216d425c44bb8976173429781990b3713a424144bb8b9a17441f181990526144c58984e50c3a1c2c57784d9197e0f742508c7c8973111463e43e3852612e422283e3097610ec2248c6f16ca02e4324859b18f1192626b84af09ea49bc29b84968b3711142cd81d718b62e4c42284a5255d166e2a3859b0ff61dc486e8bbc8b3718b428985151d2a123424f84a50246490c5c9447d80ce226a1f1c4b9088a06641f18409082a31ac90d8b3887c712e4222819908fa31ac260844907c511f625c860908760a4c22285470332145c1e38567118e1f343e587150f9220943fb87ef105211f42cd8449020219243b284c107c51d9663c8c6f16ca02e495846498a8e12bc1f18c6f16ca13d41f088e9253e1704618864904161d921f1c3e307ca2c645b48b550f9e0b1a25cc4b9097706645ef44b99902111c25c8c810526151c2c484bb0942432c0208ba9184e189430884c5157d12ee25d8439194d12ee20f8cc3251a13d429b84bb25562ea23a0c4a716da327c6938b988b6f17d487044b98332103c20a8c8120ae486c1ee84b9108d066614985250b6e156c0cc874119922f4c2048415192a2d2c1b7804900ce330c8cb849f09923a545d4809b0ff600fc123924c8e831fc42ad852910961d0465f484b89620f7c8cb8015168e43fc20584d719211fc620a84090a4a332c3a087f1096211245ba484789622d0a3f8c3df232e004459c8b0516851d0603d9246833316dc3a0855b0332211c31286090fe1211e0cc855b184e189430887f18a2a2b14272916e8fdb00740af419983322f4c2248b54833314a40cc84c107be0054024807b16322dd487f82c70ece1c5446384d716d106660cc8449184d1e4622c92d08e8316dc2ad874116ee156c2248cc88e8316dc2ad8bcd1992149c1498741036610ec65183e103ae076c65f8ba518ca1b6c3c847418b6e01342ad8bcd19920a4c28b8c210c1e1d0406c810108fa1fc43b88819174a13348b74741817210ec65145b78a4e0a4c28b8b7f22123204224843b16ca31bc1f08c79108e1fec3fa87f30e821dc43f68845177a16dc642847c8333145c308884b02160662958cc5b1d2a036425292b08b6f0404293854301720f8463c8c5b01b200bc02285b7042e01fc59a52b180962e4a3e7c7cf118d4abe3f98e94a55b012c630815ea557129c257929ea2130a4c5bf9108a53f144c55e5109888a4a7a25dc4bb22114aa62508e94a54f049c1928b4ca53f150c5e98043253e432e25090caa53f111c21c929ea1970f648658e94a53f149c946cb7b194e0f846614e958a261454316848481cf039c8534b7f96fe3204224843b16ca4a346374c5b83ae076c5c98e9518b54a3629383e118f2211c3fd8771177a150c86ec81917264a3486e8b348b6f00bc0258b93094a16da423c62d0a2614542468485024604a424f884717254a3602284c503ae057c5d7824704294a2e05c802c999f02dc0164c858c1e303a5bfc411080614b429585270a4a111c222843916f62c5464a8b4b194e42d422c804500ce33cc85380b9235200b2149cb7f052632125bfcccf0892332c5bf5285816602e423148c78a2e1454463527f84ca2faa93ed0cb24d549d624f83dea4d7144c28a8129090d498e099802ca49701641f64293888a333a0ccc47d0fde1daa055c77d01560a4c0cc8712a49318cc17740af8aae02ba84bc03501b2040484b523b877619fc3854785840601fc3c2437181860dc2917c071243948862d685a70a81487e8248244a43b16141fe52078a5e149c2dd51a5832a45e48d29206a407155491051b9832a46e48bc51ed8d021c2c31f84e2a3d3212c130876b0f1a0b8a834d0f70af24b4403890688393072417151db8af6090a31ac6370c6a1c2a8ebc6b50db946f60aa815901e919ee33e867b0a81023e10191bc804b009421b408d811e000404647818aa620543178780a2db156c82c4f11a2da2812658ccb1125137ae6f58f1104ca0964733519f87f24bdc8cec5810e1546465cf85b4a2f745a42de4883910624925cbcb971f9145b64ef82dd121945ae36c82d50c024bda83fc641005a03d403282d49deb092412e8ef4a0eb41fc72e414b807e085c83a814aa2d309ec2bd85b4a2c314c42da51358a6a49aa898c53125a1026604c806100ce11926f5cf591bd639f288dcf8b1ee2128c714420783e603540ee820702b247da889c04f07bd4416380861ea1f33d947b050c3803649d285bc5ad0b4e42f2857c5a90b5e42f20a9c557094604a4918414d82a600140a650ab8af2) (ReplayFast.packedGroup 6 0x271c413850f0cde2b3c2ac88e10db9046e2898001093e0c9c012898d09d22b3432386fb03ca07ac3778465057e17e42fa8a65069a1a6442d874b031e429c25c8075023506862fe83f508c90096274814908ca0fd40124149800217d422b92fb00fb1fbc207840918d50096012846509ba0eec38585d10f9e01f2012c4e9004a119426e840f161e1c2c2e8858909be023c00085130dc6187464086cb0c1247144cf8afb13b229ac57e81a12541009623284dd011e00040a48b0f18fa0094385414988ca137424f808f09d2000420881490e16009465f8b4709462e94023807d025e073c0af40258ba20f442ac802482932c4c2ac906b0b69023e00085810cba1bbc0f581e50a261bdc37d8001109618e431d86270a2a023c47688ef134220c431a83bd07760ee4161925716222c2c5838741149629b45408221025612340a482890e3120c628985f50f3b11d457d408f8dde07ac0f285130dee1bec000884b0c72191c04787410c6a17d422b82bf0342331c23a899e834306841a7834d14ba47644f847418c7218ec31385130a2a0b0c5888b0b160604ac24683130ff62c343ce8830811f1bbc0f581e50a261bdc37d8001109618ec2948537011e429c451874083430d1c1e18980811f050424f8513028e023c1a3834d20fa0f0c52e408f8002191c37d851303ca07ac377869910b61d2c0c7808f00ea10440d0890b214e43420d0c3dd214e0684623831103b9212e31d85370c8e13a44c68acd11ee331c34c8141028e214c4e388270cbe2b3c85381a1168a1b7a2c0c0010c7218ec294849f0c8e1bec37b85130dde118c2fa90a90b02212c56584e90c12263456688f70d32214c41388b10dba2b3a47bc347069a41f4532484b893e23dc42588f98a520f7247bc49f000214a48548581082a103c47b45818a520f742c048f7990248945a548e1888a182463e48df80021574465c84b194e10e4640484b8876111463741a9835200b2423c34d1ac5009601285408e8311dc47c45b788ee255a25cc5b709722b2a2dbc47708ea25521f1c5170a260f8c23a8ab701e612e623c893687c7145c2898ae7159603cc23b89548527117c230870503ee138a0ccc1af22bd027e83b809f0659000600085170a2a0f8c25c84eb108e0a4c0cc8ad7157611d42bb85b715d90a4e28285170a2a2b24572847508ee2be42db895283330f8c00085170a2a06644c5899708ea11dc4ce85b711ed066600083e30972211c2838881033213ac1ee829310961d041b1838d077d220628b8515138a273c23a847713ae16dc484484b833212e4275884707ba0f8c00082930a2e14543a0838d071e29d44658a871526233443e847716b243844954741828e1bdc0f481e50dde070c3a0843b18dd211e1f18001108d1606651843918f912e61f180010332145c28a88470a0a140c1ee858115ae15dc25c90e08b03212c149864d0b01212e28b851515c62b1c25c847721c225422c0c2930a2e14545648ae508ee12e48708580908f144c28a8ac30a2a144c28b8adf08ea11dc57a85b7129d0f8e1f184e503320f740008293108e1d06250844708721d02423c00118de10ec64043e389d2139400081990a2e144c1f18ab3157a237c4708a85076e0f7425c845f09ba0fd44ca43e389ca212c28b800109d2211c1f1819907ba0edc23b84b909ca144c22f90e1079e13741fa89471102265638586c38d861b142a043e387c6145c4ca80e723b2285a425c4e50a2e2a4400084e509d206641ee84770972438449444b987c6066438087090bea464425c8cc8908f2b7423a847715e616dc4a547f18a262a723f7cc91080631f2073c08501cd1f2e07984648847013c82c40e7869e1f2a000c0010a2e144c28a80e708462b7c561847508ee2bd45e7894e884713f427a80e70002066414985170a2a140c28283dd08461fbc56b8ab515ca11d41eb864d15c22c3c6358c7915c6102c25285b3166a2e4c84f90fc8fdf000407384f50a0606641ee8423052613ec28285070a2a1fbc2fa845b0fe2211655d847515d91fc63f88445089231e45b284a51726012c7eb47f19902128466147ef8a2a11940fd80f30e161a8c2bb858108ee2b243268ac68b03254c32689508aef2aec23b894488470f8c1498515197e324463e84a108062aea073c0e709fa13ec27a800107c60664149850307ba108c22c84570aee33cc1a581fd161e1fc401b8afe8aef15e42c08b130e15108e1fc919f0af22c4a073c0010a2e144c28a8adf1586115c23a862115e900060cc800101ce108c85384370026415c2bb442381ce000421187cf818210da3e5c6fb03ca07ac377907089771c1422b84e28847039c00084310846135c25d81fb0e12119225dc42309b600040fe80bd24dd108e07380010526144c21184c5214e10c43f784a1088e2af4580840316d201f626f807c88470a4c07380010845120e28b851309ca2b62211d0a7086e02f43f784470aa62d44580804103fa432c26f840316d1039e00083e3052613d427d84fd0906154c3e7842f09ca13a428384bb162632fc07383e3197e2c4c1e881990eca1f2c82981fd08b2116c27191ed08451f2e149855307c600bc02390cb09c310445a344bb87a2066414984e10eca12ec3e5802f008e1fc48c885f50e151fc62a98b1115fe104486547cb8eca12ec829815f09c604c42bc87ca89c3)) (q (ReplayFast.packedGroup 6 0x4440f181148f3b0ecc0b3872c8e830b0c58f825317610e1e0f883868e331a0c17b83448df71c3c3cf46f78496093469044f79a223b6224bc4f7092d1bbe67e8e3a8c3b18746ff8ddd088a37d234cc12b24910bb609582ed249118ee2a582148c3b187422386238896410230ed0150892403a2dbc5b7088e112c81e45b7a022112480545778b5616c42a045438a6a14b42da44bf91d212fc18c44e18aae152c7de44bb888e112c76544b98a5e149c2da44a9877a17dc3854483877605bc836845d8cfe0d0222dcc0d0586116c2418b3304a612a422e80a9054e0c3c25d445b895207e46178c0d08ba116c5fb8c7f05860ee438483bb077a31ec30f860b146228a41b6832518b2311418780a88907120c25d8279097112ee63f8bbb0aa2117415384a9015207e46178bf70b8e303422d82c3188a0c9410a8767062a1df43c98c83052200345a644b988ba0a9c25480a903f230bc606845b05860eec1de89db064a0c3c62244a988ba4352241cc0d058609245dd445d98fe0ef41dc925518da10ec639445b85860acc5fb442f8d5244e21f1c5ed2205028e10480a30e25081e23c886683d71554523865683d304a4252862d091507960f28e35094238c20f2c4a709463eb20e1c04d01b106b611180fd245d039e06f918c80fb203c4014025a21e188a000c5150dde07ac0f281e90a26145c37b86fb0002191c012807d15be120c274899915d2039c4e89281068e2a5421783bf0dce2baa073c51700fa0094289851515be2adc2748ae91332039c50c8a9507464ada0a4c20721e5023e2bc83f880fb009400085170a2a140c193814909d21aa455a807d0eb6023a0a4c0010a06145c01285070a0a0c9c0d689c3139a25844ea88e508ee0f5c0738149120e2c3c4d3866f0c6a45d40398c0e835b145c01291cd12f6000428285030dde07940f485170dee191c0128507064e47340a4866f15364b042c0838d10fa29c20a4c527004a237c85a81490f9a32020d4c1ad0351063e022928a829311242228b648237469c36f40258002130c08d80250a2a211408d80250a2a05244a280f3179e3e3c2bc834b023d052628a8025023604042bb411b829211dc2748001098605240128513157a14141938479157e17d408d41498002130c012851309d205244cd8abd15e2039c50e91d90fe1052627480250002191c37d81e503d61bbc0a4893513122b04079818f069e2a148ec8a0c831f3aec03a811e81cf1664073414980020c9c28284e9004a11d40a4818f02370f8c337811b0c69063e0008327129203cc0e190e08293000419381491195009624f818f0d160094276442f828e1604663838d068e0efa0d0c1af0d920e1a0c7c025093e063c283842f034213b401280010a2a1aa423a8f8f133906860128001093e0c9c28384ed0d421aa403e808f069617f422d81a11101116e00086a9011e01d432381e503d6051c0c487450ffa0f5c256442f8002191c37b81e903ca1bbc28a8ac7138a1ab44c5842f0a0a2b22217c581071a0efc54342218af20d2a0c7c0250a26145457b8ac30a26009428a80010d523e3c23a8af4804b144c01280f3031e088427485b715990f8e2ac861c8443127c0008327085e0094345818f01f603cc0fd81f70002191c37d86ef07c6162434b885b0ffe088422d845d08062ce4355889b171a12545b48c4b18260f0c085874288bb156432384a908fe138c37f906b2321116e208840b18d5088600086470df6144c0f281eb0dde263449b82211d7601fc50891d915110f8e012818f1f1e0f8a217c0250d16063c07981fb093e0004289845d09ba18d438586e30cde156430e84b8811f023c2708c7c831f00940fd849f0002063c31a850709d2141433785430ab2187446f849f00020c9c07b80f308b213d403e842f11c21c64568442f8c76320406c87cc831f13a4382802503ee117427180010c72116c24f850511be19ba047c40f082a2cd2012c025093e000428384e9064e023c0c788cb038610bc1e8849f00020c9c2fa845702924bec34c866f0a8614b438c84f5097618ec82947198002191c37d81e503d61bbc22288e118d631f45de89c9131e231c0a38cc70fa20d3c922469988ae17d41e880010c8e1bec0f281eb0dde14fc31c82bf0976414c31d88e11392263c5338147069a331a31dccc31902128c2238ba900962dea2c0d1a10dd9063e2828024811f009428280250a0e023c000849f064e13a40c7858108ca17d40a492fb13962b444c888e1028e11e45d4893b24a2378406990d08b03137422b90a0831f0094283808f0002127c19384e9031e070e23284dd0343046c27d870a831f000424f83270dee07a40f286ef0292272c4c88ad514fe051c1c785f525f62b4447081c282372c3c2228b14811f000424f8327119500960d0849f0002144c047802508c611842fc85f5079e13a40c7811b0f3a2b320c7c55d20b2005c2a0411b89d2144c08d88df08ea23ac2a0411b8002144c565811b131900961e8808f093e00042898327004a127426b802908ca17d45ac855900fa2b2c274898d159a046e110818e804b000424f808f064e191c37d851303ca07ac37784e9004a2b344c6811b08ae0884663818f028e2b2c4e3861d0a1e0fd62ac866e84430d1c47b8a8906160efa0c7c513159a127c00086470df61bdc0f281eb0dde331c34c814710a6) (q (ReplayFast.packedGroup 6 0x22e62a983d8916710347da48af9a7a10146a048a5880e104c7e2487f8c5a010c43f488d9d0e2eb47b644f78dee13da3d5c7ab0ed121fe2509202902719fc1a1480d8e3e1d3c0df439d8d820e7437447e9805618823f3c347078501f63f3807d09e106761d88711033906de28b81b688431c4421047839bae1e0c6f7419d8bca06723f3c481230d1f5e73084a11c951e0e2508df48e9b128481c47338056134a2f6c7f3244d14ce1cc82f3062d14ae398810e8843164c4234019a39a00621e9c38f222d06de2f681b687a31c3c43743cf8492345a1e6c42120cd0e1e2ab8e74867f19fc19f42c58a2a144c2464293840a00ec052917c83cf08142a885c523d642020e2c2f3067e0cf437f8386833315c48a44165845a09ea075c7d71bd500861d582a6803303ac46e8505119e00641e783d125d2142c46182931191006643f80eb11ba00642878198803303ac46e8505119e144c01080191ece234c457887f01be0ed4287850b114a232423c8201032e044c8c687310e6605943c1880d0ea2233416281c509e205b4143838d11723d4c45941998192229200cc0eb11ba079c00c88c281d703ac4528507119e1434464819903ce230c149c42113b1066607588a50a1a232428388cf079e0f441e988d30bba4ad4461829325d2233443f848108f240e20b2c3cf07a60afc4598167111903ae01088af079e0f441e980eb071e22e40cc83cd1186079c469816525d221fa1e6c8cf004222bc227842120ce204c3f392ef17ad03ae0d986cd01d6234c0f388c30c4a188497783d1004214ac29983cd0e9a233c288842109d63df403985ba879b0f341e783d1202e3fe421f901e8e9b0f3c1e883d3171e275a0f3c3cf07a2273a075c021115e0f3c1e8816510fe03ac97488c281d7008445785e70e1e0f441e9851701d61d34467819911721bec43688630fd2483c4ea88d7117e2e8c27488cc80430f341e783d107a6274401081e713e2473446188a511ba4244469870f142e286445c85dd0e9a44844678287227a22fc2818b8f119223341eb83e91ffd286650b89f103ce473446e909111a6274446188a507a20f4c0cc874d119d285e0f389f1239a2374452838f0be622e24f8d1cd13a2230c28288cf0842142c46489d9879a0f4445f92ef22ed079e28791cd0a0e233c46e909111a6274446183cd079e0f442ee842103ce40648038405117d00868e68020804f17747c34021a122008200cc87f004e0f3400c83d10a1e141428588a501b2233c46488bf019210841eb8dd493af23341f488be93ab0f3c1e986750ce622cc15f88cc8d3f0bcc18c42a5852a0a92010c9d110fe230c469847300420f3400c83cf117e1a7c46e85dd012e162a34fc87f004e00641e8850f0a0a229406c88cf01921a7a4e8c601079e0f4407e8466939f17d422f47db81fa1f6a012c5250a62169c01249cda09e46ba4e5c1ad05a5026e04d8067013a48d407889c7114648ba0e9c0150026074c0d849c7a35e2e2c16a49c586220aba4d3c38f224125161ae845c927738f47de84a31fa9026e04e8067003e48d404d89a700ea0f9c1e789c5239a251445183fd0a4a14c40128a071c1227fc502859312752716033923523a2277c4a2c067246a026c4d382230fae2514451875a928b0da43448a7b055d24ee237841b88361632422ce61094640ea04dc9a700ce481c04d444188961104652437f8ba60dfc15047d7927636644a244198fae0f5c20c409b813648d445a8844934f269c03392351145269e274875a9343259c16f88f086fb0a541be499f8cce157a4cec99b1d6e10e4762499b888a10ec7574999a35e4b5483082d0932f410c2229036932b49541cc905e932318e424e46639c4e396475b85451d69196e32d86630a81263e4c7861119d9263e805860f202126365038aad05be24ba4c5d1af20c1260616f8a0092fb3d947f7497b841e019c1e78045199d002615985c70452002414845b78b6e37ec2db897b1be12586222896092f716dc2228dd892c310ec8024957946e0b6c54f4955946e0b64494495392a639b412a8eb492a709841248efe92a3254413082491e11254676182551cdd23ae29b88ea9093212451e82d912590e8e1d183be929f03cc0768434928f365c2238e9c928b24ec73482551d3d24ee1308ef4926f03442cd490b8bee01ca484c2af016e0a9a483d1cd12f923e612e88f78aae28ba269c0f105a9114622883de83cf11ac0f344538ce605a423985e501c2114c92c84d291df1a248d148ed89ea23a21c5c29d0d8e0e2a475c29910e10f6e21b88e107b523962e884fb086d23861b890e70865232e29885290b69003e225800f08923e6203dc24321ea01a4169400f801e11243ca8e2e801f1304007801507bd003e47c807b00ea050422484430896031447088df11960f7419383df001e3e92470c8f900f6110c465844907ba15747d584a51f49232e87f84d7119621f47d088df8ab62f7a465d0ff09a221f474892971f3922c6934876e91031c540f6407b888601ea43ec4f5093901ee1ee919707be149c699801300f649bc69b485b90961d3c87d82a6909706541c781c4908b004c022914a9063099c75f480f94120b7c4984803a40a07723ffc4cf08b51fc629885290b751fbe31e83008f9b0a64153479fa2f2413437d437d87320a920f1c37d0601045602392628223) (ReplayFast.packedGroup 6 0x44fc7254c7b99ee104467b840b200239242528ffa98f3240404089a498e731cc13d4c75822e04bc37c41e18aa6155c0f08ed498e715ec90f4c6f830a054a636c2cd04f504fe181830f027d045608a80a9239d1a1e3448acc8baf055c01644ff8dfe175a1c0cfbf1a86101c7e341d3870213fc0e945d78bae1a1a4ecc9d9211a449475e4c138036304a635cbd920fa1b62632c1fb0231317e57383fe98b7130428846e58dca1c2a62cc54b029530e603482429787006c5e148939872336c2098892989f13a457383fa86870d0c18183449897228c5ef4c478cfe0d744024c45a20e090a61ccdd31bb2103466c4bc380222f0a342d18b0d0a1502558d237156130c652a8a8d23aa25e2617c6c70a8112463618490984f26541fe4c219842393467c84071ca530866108413080a33c2610ccef081a3922343c6870d06150260dc5d10e15304e0118178981f04bc18e4c0d8d4e1c2a600ccd71b82101c6e14bff83f6047a59bc11f03f62cda5fbc7090c3d2fce22d8b310826318a5c8ca9d17212e7679d8f3c905b38344168d59080a359233dc67b0d6122fe45f8b9d1fb52fb68b38dc697cf3cbc79684391e612f7e8308dc897bb2f145e9c6ff10092b5e33f86b083bb346c0f98ad703b92f361918c049797346c0c8861e9793087416181fd1566487a5e2c6650dd12f0e00e8ade977f1bfc3584bbda1122ef468284151d692ef620784111a152eee0e881fc811310340444ba980ce48bc4e34ba58c6a18f418f4ba3894236825d0c17903f92e767f384131a912ade1de82cd0af616d433d8ab6973301248c04b9386b62f625c7c13100592e3674d8f8697170ee417c92d300592e1e1a18b818e0a18825bfc1b103f92dee29782a08f0f1e1c4c14b778aaa2faa5bac2db14812dce74e8f5504923bca5b8c25104ba39c25b6c5f525452da6312905d0ae604825b2d0b316c726147bf8b5f88723dca0b7c16f027d23a639c88e896b315e467940998f960262408c3b302ce204258ccb1904be09846bd4b55894e00fc2aa821702a607ac3b3870d0fe6235c5a24b518826099c47b4b458c5a2baa5a1c05904de10340c2803301152cfe25388f69673154c8944b33894e205487288b8965722e43df871721e2147c83c49cb9bc6272c1114b1f839607f258cce8f1f26099c6984acd86b62b3258ac2cd25f92c4e8b0866e9623154410a4b0f868e2dcc5d58c988237065435b811a92570b6449541b595ce0ff2092c125036a0542586c06504ee450a585c5310a5216e2583c5710ec52c163b4871716792c0e01a8bee93cb00d412689e49603154c5e149af8c5a26ba57fc4c108a12bf601a8057049a022a28ec2750a392bee01a826303d52be61298ca0880315e4200436d8af616e2001c36d00051e3e2aa878e95ef00fc6aa4af587721b044ca4af387be0f74008908688ab080c22a4af19b4a2aec3104a9596c62a52390c72112bd2bbe333865d0a8105261d4814895db0d1c1e1884e95d704a4251848895d312c4866483987fe2d9a1e6c83907992b9e0378b868d9306bc364839924e12b967fe910095c7010c1318bed070d122e094848a93771afc3744841935a26cc4db83e31375169630f85a38e0a1ac2295c2051081115607081690102115429545198b4a14642d149958afa467200cc0191329196e00c865a804b00640124ae1803246c2475c01911d5045600c81148aef00642bb418f8032063a361c0190d8506a600c81a895bf006483f4add803242ba56cc019216d19ee00c867a95af00648de4ad18032458a567c0192441291600c8a449533006454c4191803206423bbc0190eed06ae00c81aa959b006497f4acb80322d62564c01918012b1e00c91f6958b00645ff4ac380324772560c01921452afe00c90ec957b00648ad4abb8032443a438c01910e11de600c8778956f006486c419f8032067a55ac01921792ace00c9050953b006482946f980323f62016c0190059150600c85408d2f184c37c86968c630b341544377824e18bc1bb41638c62058a54dc211041a0d7419f4a9585862f2c12c8bb6952707d4385452d8a5a14d42dd46f784921bda057c043015d2a1e2ac90a8892f18fc24b474196be1d020f1c13903c52a062a5927e94ff131c1934a7b80022e7253ac001183529c60008c7494db000459f4a6b800232ca533c00117cd29960008c3894c700046274a5d80022f12525c00116e1291e0008cb69463000464d4a2f800232b2514c001197528760008c8a81eb0064158880101e928661d98ce88e470e3c39141638416058a50bc3d51ad527c653187ca8ddb07fc37649d9977e2e022efc6390bbd15fe2bf8d1e93af0d345f949d589ee399c73e82571a0127461b28318939f1abc18c49a1806a2f72455c00118bd000e3198003051921467a3836d1e3919e647784ec80fb19e403e48019002205e320914d0a7e14b442888170a5a083c00b850d20b248e46e44801900222aa4bfc97f102f205c971497f8752346a400c3a11a35135619691ef17a902d600c80f3077605dc34484d516ba25fc05a811c88ab0fa43f0880108aa1be46464981931631220a4c019029124a630092d491bb135c36c48d7a4662cac8ff48d38d421c2a467c1d70cfb02e48ab45878cfa161a466c8491e21232654f89811251230e4d08982917f22fc6a3840d1fc122fe20384051a99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x306a2e8c5cd0ba2303224cc4f5093109ae135825d1d9117f63ad834b0bfa43826eacf6d1d0e3e247db8e24988b48ec6224da5a5fa0dfa6aacd551d3902ee230845f235a07dc05d4b91a35e0eba56fcda5243614a42938049175e472c8cb84c9244a2e4415791d1075e2b7c1b480fe8363204c0d84db59bb236d46ea8dba9b6b112421d8db49bb336dc7be84431f0d375621e8f7e87c70f8c5014c4b98960aa26d2cda52396374e1d78dcd855237062ea8dc89b4b02748e582a90532228c64c4a1b88ea11a450d4aed8b322bb45564da195da28126c9c2a9235a2f7a6a4c99916d134ce45a9254939b27348d642db85b626f2674c8e50e15284e0d288d91425336e27c849c84730a6411c4cc387562f72650c67f0b4d2f9e83e88ed057d2f3e5028d93155916e629785270b712e8618782ae86ff1c2c269837e92af255c5004b9189d6465a5b8cf911c563a341c18ee496d30dc40d0925495bf2ebc8e5881715be1c1464f4b33940229641a4890696073d4470f84a31ead2be6565846495ef32844fe4af1a3822b22576c5970b26281a16dc9a305b626b211cc2390a812b862a5826103912b161d08368958700d493d4a0f84ce2c0a4f3c05715f11156238845493bb44d45c849db80822cca092c039024919063208ae091d7149c4754781894e1e023bbc6890eed26de40b8ac490e3205c438424b8496330a4cdc04323c521ce239913a908313d425b8527086e008c294849c8fd30874507458183fe1602149c3c9052506de1da81b68157082405546ef871e46e2375c38f2349169e9368ac28323346c0c8452da08e088a1c1c56915ed0d161a2844525ad0d167e684391fa5056e0ad9156803317543e7801885fb255450041e3924a0b6451941b1863a078c19041398fd204e20abd235175e06c484f41398c4a04e435785b3179e1aa42d685a709d618845fe85f102ae04848cc80d5216a1444280923f1a4e0c720abc6210e1204e42d98bcf0d5e42442d3912d0d521a8c27584e90b1201d42b98baf23964b540ab80d501a6045c921851110e62e8427c83c305fa35243778a0085fb0f0c88c82fd140627fc4ef83e908d2106a17ecb7116c6094412e899b194d055e09c85b30c42472c1c14139a12218842f88139023e2da44a78b0d02720bf431081212122047c07780d301aa4a742ba906b1a422e04896842f0a5a0d1455e89b7063a055c327902285fb04e408f80ef0242084455e86eb05fa2bc2375c6210272048406a811f0be2253c0778211157a04f494e906b1a422e0427180d316d215d4848912d05ea26dc57683c31a060ba41088b8b017621045f389db13d2258c4f384d513b904e631085f120d642442b986eb216a04e4586c07316c904e68488b0d0c4215d409c86eb022e033c0698b81085e14b466d89b70dd6035418e8ce3898a33a266dcce319b51bae310811d01da0e0e8488d32827318843848da101a6033c08b8a450122427c3f881390dd6078c1c141398c423684067811701a62914031909102720bcc18180bb054d368631085f1212204740768d9985520dec150438387060a9a6b5cd6b1b7644dc6db4d6b9ad63db46cbc44b1f0d35ae22484471ee535366a68f54970f34fc12f8e9c8273033c10880d315660eec09c8b869acb10c4219852f003609021bdc2a906f60aba6b1d061055104e6108811700ca04e40fe4947928e3a626aac2611fa12b469368ad0827304e455e4d51803a43da6a6cf5b088a3d426a4cb7116e6111477b8ea104923d6a5f3cbe716ca0acc7798ef7088a3bc2125c2c3049609445d84cc399860b0a5b9cb731ea1351e68d8ac69a8734ec2258d429a833d642078f50936f352406789b716d218943578d47229e188496a890b16c926de6a08624908326d44db84691081254e4ec8fbb04c209244a984031e0925467dd89510872254a0d3c1a71579352609086251a8f09e46a0c6af1a6d34f604986f9153a473c2714d37a39a0da2699c5f1075d2b7656e870a9a4343dc62b91549a3f0bdc19f46858d0a1c2a689c21d058601948cc90489a0713dc73e8d0304a639a237bc5f71ed513de27b86f704be09746894cc3981209245db4b739d32092477840c1818210ca5b8cb7316e2330a688c4af098a05ba685c6db1ae5326e21d8d50979f228c5e78c9b229d2b6656c86a90dd133f60aa8159005933de2048d6699df3fc46e7844b1fbd33b622284491b992a4e2058eac83a7074c5494ce9808e2ebc0af4c5f90f24202508c21d047e283e161910691df23bc11182be93f314bc85349ed932a317a0f3c3c903cd01f64fc89ed1422283c03e8a0c994332844bc4cdb87762acc01681fd02720d123e7c1a90f9d333e43b82189743427c5d04b0f961e477a664c501198f12bc87f4cc39d0e3b7c1258f54997f2194692465b9a36196c3744b61806a2d82530ca61197e10542088fbc997f34ec2078d40997710ec6f44c9f8f4a327a65bc5250a6219ba659d01f201a101481e4cad9caa32b481284151ac932b6204840b1af10d0e1b484ff0685329e7878dfd1e01328e77d843f1e0d32861a78a8c993f472c55983429937019c91a4c99886a372264acd7104c63b2a012c0252402187c35885f115dd32462ae9056991b104c6974c8b9a0210447404c85a51e25e217cc2f90df1320e2a485451ee532060208e0298ff154475c4c7da01e) (ReplayFast.packedGroup 6 0x7a6a4c0151cc5350e6bf84ec928311d423484771281347e0678c749a33128c7b64d178c5a123207ac29701e9343e1b2801e831f25fc630818e9a0f026c71691af00e5021e01a80869a0721c45ec4233846624c2438d0e710e10fee8b580f901fa0fea438c871245e14946f64adb9d1e3b9c1268d3081d703ac4a4846d15b533fe086810b19b12c6612982491a1102ee92a80ba9317262c92a442796323b4c2138d0e99e3487c13f4cd199ce042c66840f581ea0b3a671ce6708523b6a66dc26d04c2341266bc305034131464fe8c51124932e601b804119c932ae7408f7104ce349264fc1cf0fd9322606880d70059196e10e82c30cb52e4e5c9822298cf041c6d34c5d89ae126a628c2df151521c6873922f10e244c41674c4d843a0b0a61dd08f1d0e3e141338d28986f03d41694ab591ee3a1a4f6ca8f14de0e3c4da4467844608f47b5806908cd1196034846491ab125c55a89ed09f223520e7c1cf03f92f0e23a847712292ebe7588efb049a354a5bfc5552446420233cc67906d1283622d8cb9094232aa4c4c989141a01fc49a47ed80221fb2073c3b501cd04460648110807b00f46cf46ff8dfe1c14383868491d323a43474b719abe35d4800840d20251b0e361850096670f5c17e4ae7888a10ec7ee4ab583e607ec4f64a939212455a459cedb03323da20dacab50dd103de57381fd036a03dc016419183221882457c8af15263412457c4030822341a452c34d14a50aee1fc83fb0a5e0aea22ac8b3114a22ba128c62516e22ccc2d984e90b5a0f0c09c897f0c4241ac55d92f71bd2031468f911904a2259c48689ff08aa280a5becb7d094235b42018d6096fb27546b94b7196e236725b9cdef0946362a5b8c6210be241ac85a8344966709ec599906b1bd12cce1e184f7240e04e483590b5068a2bdc4868477155642b256fc40319e109a64bb834914a5095e1cc909884a314e412b826904a234642018d16955702044b34a139fbe3fa421f8ff093ab100c6b349bf9a523a1c7c28b511ed926ce6c081091c49261e0618d4892a7075c8ab49519a86335a49fc9b312be0d344df48b39f7a22cc69d431b8c7a18d418d4879898a130c19047ab81ae034456847a5a5a603620f1c1e313f91c8631a83f48e330c64891832084af095c12882691a29095e69282571db5196e0aa87788cb309741348d088ca700441ff43a590f2085a1a2c3451f7e0e947dc45d78e42261a2e8c3570f56085a296d1db09ed03ee23280fb2285140e7438d2904c63d5227bc9d51a0613dc67f4187a1d2061c7aa44fd973e150203dc57b00f512ee0b990f485af07cc16b4495825e490a230c6590a36194a1f7c52d223d05760ae85d686873f4469f82671d390bce565845e85b7111c7f142bf98ba103c63141d18c66079a0d8ca8d0b2a2a2a0d4c9b915460e3c53941938732442a0abcc6718a103ae2358479127d03060d480c081331c541f74095987612ea00fcadf246a019c04e8045003e1c2404c82c307761c1c1de83b700c604e404a8e0901d6092c50d8c89189a27fc1f489eb14060c94271923d186d03ae04e8139003e0ef404a83b715be48d47048067008a1c2404c83bb018a0da43458ccb0586116c0fc80a924ce155c05783d7062609243b68a1b104a30dc90c8cb8812b2b7c91a8067013a011400f870901320eec1db8139183202541258c092232281423789fe812b007c56f923500ce304460c83bb076e0da43458ccb1762031422d81f90152100c0218c07062630a431790790942349c60e401f803e2b7c91a909f0396338a00fcadf1996055c56f809d246a427c09c801f16161abc3548adf008a1e9491a80630361007e56f809d246a427c0ab81d109d613a40c9806300ce045c09c80450f4a031403a801f0786204c075809511b22ccc17989ff14360f5c7fc83e91405025688c8094803f055c8f0801e812b25a44d291951419007e0ab809d15be1ab41a39235213e0744275819300ce045c09c80450f4a031403a8095057e27644a98b7d05e6286c83a82db16ee2f0c3b5878d003d0b6e5d98da105b50bce23087cb0bf22d3a15fc09d15be04e402287a51c1226044a889fc812b055c56f86ad246a427c03380450f4a22846ea80950ba2261204ac68b16e1007e380809d15be035408080450f4a007c1588c4911d602542ff82e5054625f432d901a82af055c56f809d246a427c0318067022e2ebc8e583c30782074469b8b7f0a0613e4555415795be332c27e809d15be035409c85bd246a019c02287a502ae0afc42788d91c1226041a28b7314250afe56f923500c601143d291cb092a0cf4276850305e5055e56f9235013a04e42de8063008a1e941b4871901aa007c15f8157193e0a8c18887050abe0d0a27ecadf1996027456f81390b7a48d403388a115ee353456f923500c601143d283690e322d940abc09d15be035491a909f23960afc27e839902ad0afe56f9235213e019c5d78e0d09da336c15f4e0d95be472c2618503063e0bce1798156812b2b7c022829501291d9668d81d50ec92cce1a38813166537f63048e2a9bd70eec09a91b489ff1c1427f4bb392ce2ecc4c14da1a32a255a358c7070d612bb65768da09bd32f7c1544de184c223da6eed26f0a6e21f22e8c5d1169d3766606843696ff0edc1cb8b7e89773ac425d8d9e98370e5c92a4c0d8b9a)) (q (ReplayFast.packedGroup 6 0x6b4142838b1d2e3ec47a788311f3e48bc7d9860b1f1e24e2171ce97035a3ec47a788311f3e0b1c3b5878d04c2088c1588e531f65079615882e4835b06b4007cdbf001e3eca0d6c9cf05c63d3c3bc81ad1f3e01647d98e9704be1544982810120ba3e6c47b843f093e3e8c0ed88cf18c2079443e853707c106b603882e30af60ffc0d682751d791de617187791f3e3afc13a81ad844606b46f182a305a53afe3bc8f9f00e215ec1ff82e31d7b41f41518d028ef3101c3bc42e385c60c7a4e7cd390f8f09dc00f42e39f660b8c3bcd05d1f350b8e171831904ea13cc8a18139003a10fc3bc867d1f450b8e171827506310b8e1718d390f8e0c62171c9cf05623a5c02185511e9e097c10b876b0b7a1e3430282e29d7710547d54b058a96099c163840d16093ae62a58b0517d53ade2a58267081a016474d4eb588164c12757c6d920fa340a756c02101393aae27a83709d4f09cc00f4a93861e2a4a750c5590d52130c27e83f49ca32afc97e4e499ca2187a0dacd1b0b5616c40da44fd8dc618d427e4e0d87760c4c50882508557429c1554deb827244446d2c09d04a10e962a883a4996b156c888465387ba0f7c2928652992709f400f4c19807600d466a4bc5848e007c58749af879626ba1e7c8651632104420188af079e14e258ccb1921712236135888c96d709dc8d74b138122007a506c01f024123e600f811e88830edc1dd884e837711040dd8b6a8a8715542ab8fc08a030c94215437f8552030c6e4411581860eba010c02106fe0aa2010c0cf003e09e409c80210df208442a184eb0d521d9418e40218042007c08b8091018a15cc08a837f054e09e413b8deb0786091c280845b0152499c18a84c511f20884274929b1626321247cc45b070e1d9c3b9845b141a23e494d4a0d9832111461248f988b60b0c58988f9141a1114601930919252c4e09c83d715462a7c2ee8475196914060108117003e09e409c812f026a0c7426186a90ab22c4a010c02106ff0dfc08b80c5003e083c7508023012203541518573022a3694062813903ea1c0c054925724e6140426284b9178a14426d2c01f06fe045c1078ea1054609e40978e0c86ff007c1078ea1004609dc4518bc121be4a1c72485ab0d460abc1bf8da49c9304e425c90df1c920472750c093158e1be405b811c9d3f111421f90169d3b166c18f4d439a86025a74dc03523f539b626f8e6c99af0c3c66b446597b211941224b339666078a4ebc9d723760cb2748c067236d39d6275836899e30ecc52a4ced9b2a33541338db8991b18bc5bf4b8b99da296e6bb8f728c070aa492a8dc887170d941c541cf991a3dca0aac15502b2073a1c5c13f1742296c09f838b060a0a9c0678d1b0272047c077815d097242ec06a91990c05296e09f838b054e466413f80d5019e0c141ad8d1b19e242ec689852f02ba180e92d81a10d2614421c5c30f027f296c357838b027e0aba1c5ca5b027e0a9c069813909720c7c94e811f217603bc5c5925a86ff0aa409c837b05360a541c5860306fd04fe1d5813e9cab40e421f902a827f0ea48b28a5b253a466409c83650a86047c563813f095e13b424985109af713ac2884cf1a17633c252dce5521760c0c1ad82a7253a048413f916519e2344c5c5852f24b515f62be8a5a99ef35ec20a8cf69af7409c2058d7a9cdf35cc81f840d204139b603781789cd310346ef4e55863e42ec72a4e599d0e34a47c288311eed395613f8b93041a4a741d5919922ca0d841ad8cf1023e14942978ac7129e04fc72c8b671caa39a45b18c3519d6263c7db91149cd32d9c0808e2d1cc717745474e59896e416272ac1391515394e30582e49a8f47d4172422b8ad208aa678d19919e1073e0ec8d47039d394638086e896332c649524e4981da0eba57cc52715f12dee753843b1d5525f64be90f88d87346c0d08b7b0d8538f66e58eb099572e1c6554e3b9c723ee42518fce98e731cc14241e183c2433a718c20d00e200b2716d01f1ae23b2c418903c8dff1bfc2714e1f85460c5a706c135062d37b62038e509ba300dc8634d559cf239c41598e86867b0cf41a0858322591c6e2a9871a905b1b6c4164d158aaa4c12001c5c7000506c657681b09a0b2af408c4ced9ee623dc7464ce1853a0a9a66dc07f1a510b6e67682da997f11146704c9b99363562432ccbf10ca34141248d1485b70b6c6e84b8799b6436a446cf85111a3dda453cf751c423d144538e808cb332c4119864d111117b626885ec8a07140c32c8b8684d737b41358d549bdb3e1474382651ea91b766b98df5020e3e222d3c70d0db908ee11d85a69bab041c6c54ce584c209b46724cc1926e254a1a1c343198235bc1328d08998309bc1318ec8817b02f457c49f38e56002c04543558a9627ca12ac7ad06a9002612a8008915f22bc660418f8eb2063a650c35d19412b0e2aa8ac291d7205c4754da786b6007a5c7c211171d238e4bf813911c504560148114986332146184ab7841a2ada5c5c21117152f261068bc89b4312d462e4c6999ba099c6f8468398d207dc8e141738a621a0c0b94d81957e0b4a6bfc4a10cad2b468e082370e0a2b42428c8511ec135d616e89228ef3087416187789acf03244d647438e86032449f46138e22184a3edc5931add198600a804f0cc1119e82787db08cd35864078aae9abf08bc5644d4d84f2) (ReplayFast.packedGroup 6 0x24c2058c553024e18bc058471b8e3622e23d4c7a9082237b23d4cadf19e91ce61e38b068e131c2470380331a111bf63168b3a8df7209443046c9908212dc82c8013002a37722b7c5510add000e2a880028d8714fc260845107ba21046fb453f8a7e166e2cd843f199610ec80546b5807e2ddc91889f30edd095619182548b5f48c40058b608b3740b44b0853f22de13044b0453d8a7a07a229fc53f089232ea29fc6c31be112460fc8c7488633ad489643cd8cca16ba15cca9b08610a6e1e5859a847b083c72842398a92497a0b1c53f02c5078e0fc8ac0835f0f545b241a1848614c410685251b0208f200cc20f0031058e2988490828b083c11c413f88f211b455c40c7827e031c0f181391466382415780d5151226d40cb80c512f204e454581450056058c541846b17ae1f8c3a8850b10862a120b1ca95054d051654482af01aa26d40cb897903fe033c062851302722a2c2f388bb151e1c3c42d86b514de0ee40b18a83229e35ec63a85330289058e23583cc828b29541da8979151a19d450c86fd05721ea4618413f83c6031c4bc81391c120abc06280d5136a07fc2828a8f10b629bc1dc8739034206bc364829b18e60c1c66b813e818f0ea406383ab151d031e4da81e302722a2c2ee870f12f207fc1c68a330bce0ed445e839914de1bec35b81950e4621bc4368863104e051406280c70f5e2f544518a830a2e2f6c0b188228b5f0d941d581b4886319fc566439f8b5e0ee41cf839d19c213f20f1c88303c610c45dbc90b0c4114ce1ad85328863078c441897f0b660d9401240bd886e02f42184ba78e221c3c56a4b3183fe08044784b2f99ee39ba54ad0e10a0a0dc2196d0eb0659259626e83fa85f3135c1fd429b841e0a6c17c4899a2d20a12384c035007e33d2239ce611cca1c242228e4e813300d410b88670ece11cc04c480589d616f23ffc247003d1c263848ccb1b211c2673284491cc11c1e021854b04c208648c2925e8e0733747348df08d87110c816468191362e0c0308063177501a610e82c30eb201a40368bba8cfb131466044918d021242334c83f2011166e105921286ab13142cd42bf898a4ab20fdc9bd113224120fcc79524ce075c0fc84eb0b361c2468781fb023e455a0fcc3b9077a19a41db870907760da4161821d03f209fc25c925b0e0e0a9a0fccd27057e0d543ca849f0e124a5438380c503f2075c74e81d70e0e03143ca81f906aa1c0c0fa83bd0abe0a9c37492570d86144215fc709252a19f4383879508b60d5438183b9076e23dc26282bf03ae1ba40d447098e0e03143ca81f906aa0c62383c4c503aa166c18791571d8a2ffa33ec247003e1d02334c7090c3e19a4161821d07760edc756905b25260942334c2470272417422d9267070e1d9c3be866902720b0c33e843f184a254c05b8a27180519f61618ca5182a254c05080b717f60acc5d346698cfa495c0ea82a68b3f075433e43559d86167c18a83548b3f0c4c7068c53176e0b0c5978c090b3e1ffa1aac30d1a863834334831306aa2a541dc8707076e110440281d720350d5654a82c307760edc5dc8c63188630b42b4910d121a0c941aa89650102027459846699a8638d42208669062638343838805062a2a5408082c307720edc06a901b189a133c5dc8bf31bc62cc271ac3151c1a350c1898a9502020ee41db8c531886035480d84cf0cda116c6268e3508262cba761cd43003d38366a18703077a3ab482d86a91c1a16f26a1c2c3043a3b0c1898ed31d861aa426583130ab20b0c10e8707009609ec7628d430a1e4902769c02104f53b0e1898ec29d8b012c0af8d4900423132761d20d0585278e93082a0905f152c41789e2989b045c24a8c4d19253afe26491969d7b226c75dc06519252c7e6a4889b2486018c0308b1e9d734bec2ac863915753ad607888f89d2f0fec8d64e3585862edc5978de3a4ca219a677c38b05092f7617b817285b70b6c67746a78d4e13b258bc62d162d2b6668d8ad8836b06d45ee4dbf83260da269cc36b24a9347e0058077029531be5e2857b09ed310609c8c3e9673129c59c4bf584be4c124f3c26318dd273e0808abd00a64c12046c2671502061404648d78ab24a0a3bcc04d0e4d114e15383230d162b12124c62d02521cf44128657029e1954386818511ad06b62aa803504c6085a046d093011901762f18b3d03da0fc42298b26801f3a5c0d68eef001e3ec41278fb316223eac0078fb1035a3ecc7a78eef0ece1df43b9800908763cac3bc8fa2801f003c24f805d219a3e6a02ecfab088a3eca007cf4f00ba3eac0d68eef1d2e003c7cd855713ce111c69c8dbf004211f2007c55b225e003a02ece971f5606b47778f9f00ba3d3c12489cf1f3615cc69c810d081642524e7c40311ed20ce0868eb48ef3261c1cc898a8b3f15a405787690e2e1d9c3b985570492104c419859f10cd0b8e0238d1c835b06b47d88f4f05c6182c7d942e39f661de474b81ad1f62273c7cf8b051a720124032927705c5273e3bc807105c604047a78fab021604346df8d39009a025a3bccf9b088a3eaa171c2e31a72007c0d68fb11e9e3ecc30582e31a723a5c130820d18823eac31287791f3e10245fa8eb9127236fc68f8e348ef30b8c69c8273035a3ec47a78fb30c16019474b82610a9616141ff907d20de2f62171c1ad1f623aec620807505c6))) (q (q (ReplayFast.packedGroup 6 0x247e0548ea0871702a41c541558152055224ac0a9092924560548c728f4b02a43d248d581522352473c0a9193d234e0548ce88e4302a439048bf81522eea07bc0a901ed0c6e054831a917b02a46ec4135815204d245dc0a91819228e0548c44910702a469e468581521a12431c0a917491b9605486e4909b02a4613482d81522652411c0a911a51fbe05487ee8f7f02a49694635815218d23d9c0a9243d1ec60548b5c8eeb02a48d4470b81522e7a31ec0a90c791a9605491ce8be302a4352419f8152067a097c0a9025d106e054870a83fb02a40fe43e981521afc5cf4349827241ac1a48cbd08ee11b454143498c4a16cc00f87b3027225fc31285ad0c422aec84885b30f620fa44ef808312de16cc4ef86af1a7e0d245ee8a2487d31ec43d9813912fe18942d68621157617c483590910b6616245c087bf13fe259c040841b0d521abc1f383e91406139c50087751aa641642f58013075d1dd62d983d516fa1dd432184ba8f631ecc31290910b66031c3d889fc900701fc4bc47bf85b2020c69447b3827218942d9909112fe16b43108abb124a243400f88f1010a1abc69f834917ba247a3d8ccdb12f11e8e3f883f48e9747cc3d388090e96456420691408d832dc441688be8b071b04473423b8b0608ea3cecb75141106c60d88aed13f91e6605490648ef3124400f45df8026008c2ef40f5802603d23a3c399034d1d0609c8601187a31b4010827c8bff0d942ff46d38cbe19ac2a041a781e2205c0d345ff815203c4167822f227a17ec2ff881715de0aa43a380d3157a291460746b19d7a2312320c65b118903d601180f48bbf357c3204567819e2b321c4c0a91a36124408b8388836f05a40db439f8272159c64383ab1796368c484839f0a1e31844a99127062e09ec19c83008acf02a456e861e846b0d941cc8234891302a426b85de88b7382c67c4441848e007c3cc4425895e21f207dc5f5235a03ea1ddce471c8a0eec2248d8487770eec6658e4280131df43b98008884713a41fd43bd84a223321ddce47088a39121dcc407260d0ede2ad912f055d0e2637c8135063d08e67528238865b24a489e42a58192269211acd1b0cfe071434f8885046a199c32e8c2e834f0a5416982cf045e1c0415281a707110b0e31684a50da50a4e04e8b9a85072a8c2ee8a9e849f25342ee89488497242489382ae8493286c50541f99f0a159c7bb41f58aa2152c7c841eb8102244a0f3c76d104a2c5a0ddc4230a522f420cdc5550d69038e5988d7d12bd02a607184c10151038e07180a9077a0edc0dd819b119a007c8b78c648337066c05482c3043a465c13f41bb97ee066e86680a881c70b0c5d880e3049e07e460f40e381c630a405492250336079c34581bb18120b0c10e83bb076e09fc1b441e7837630240718c2903ce02a20cdc1bb1812038c61480a90336079e1888779055d066e16181bb1812038c61480a9043a0edc91286ad04fe281a071cbb103ea2e2401f80a90586038c60f85690336307491e8c070c5e30940f386c91829066e1618bb101c6307c12781f5171200fc10c876f0e7e1d9c3f980a90c5a12940f5848b20f61b3427781b318b5038e5d881f51712155401f81bb18120b0c2c481f9252a2ddc59487670eda1dcc3f9882501c6301c91e8c1d0c5a04a425281eb162e1224918870d04920cb40cc40e3976207d45c481f916ee1db4412876f0e7e1d9c3f987930ee60b0c0dd8c09252a2ca402b85890aaa00fc58481270c5e30141258c1d094a07ac14d848b244e41ec58b92310e1a066c12481ff0f3a038c175424b858606ec60492951652015c5d881f5171207e45bb87670152156c2aa803f07720ef425885eb20b22d6c0088293245630546089255078e028c5f841f9815215cc3a041f58f2a02a20ddc0a9068e06ec60f81f50376307c0fc8c2901520d1c82d8b890d160b0c5d8824b0aaa2ddc3b3876d0f26209458b8c1d247a4a9c60341f98376307c35481bb183e02a41a381f585860874220857304f506ee1a380a9058608741dc81f5076e162412c81bb180e07e4141830b04fa302c401901b0cca1102141c5890376301c0fc8b89247a307461485470d2a2c5c426877115022ec20fcc34705860874186827d03f106ee05481bb099e0b0c19282590b120d1c10e83bb18521ac434a827d13e906ee161832505d20d1c0dd8283063906ee5c482c304b216241a381ba8507489405441bb843a0eec1418425165102a60dd80c5015106ee22d83b9077a42640dd41f98d621102054c1f901511dd609c8da48ea718e45e845af830a16ba38dc6e30fd112ee2bd84ba8cef083455d85f702e61bda324c4d70e51181e01080ed003e1c7437c426f8d2a09bc2f145ef9d9a41046b9903f2042182c58241099b7604247c345c3820e24122c8c107021a37ca072c4d701c915c6312891480ab153431780330e362ce44e986d50d9e1ef402a87be893319dc3a9874f0f4620742b5832e858301642b882530ee9039625784990046192202ac9db160207fc3c98c2b032a301431781270416129c02083c501ca0de42e3876300aa1e742b18a1880ab0154053871281cb19d41d98167024e082c02083c50f661ed43d887a310aa07bc411859120ee03942b186070b860b042f7485d89a218cc57540b1894e02c242dc1bd1b6d1e763ce885d20ed1f8e5208a0905b2) (ReplayFast.packedGroup 6 0x213a35ac6e3083510968c984248a8f0fd431240638a8e099c35a406180c2018c47341a1834211022bbc9db0aed1d767aa8d291c4a3db44f38f828eb718c4039472d871609ea17dc39905f60c7a2d4c237194105d656282a6811b0ff49688175011903de2d4813901ee41ac87b4729887e3a12390c03511811c7e26892288b67403c800840b1ab50fd62d98bb711be41ac1fa8d6a821316440844649936604346ea463598ce3a3a2fac37b0fdd13f679c8f35094a386a1facbb70c424b2c5b243bb827a03fa1cfc56f244d000e2618d4d244a1aa42ac8deb0d520e7c0018720873f35341cf42ed85da2c42001c5b307ea18dc313855924822d4c123890b0bea17dc31a84fd04f20c4418984ed09a229fc0b983bb0c9214e4426801b0d56000c1c387290ece3e0c38f8e2480073dcc7a28f6f0aa2000c1468f1906d64bf2394c38708221d9c6958ce70e3f1fcc57546ab99163a1a324c1730d561924373ce8d088a3a02355cf831c4a346470746498dce19243558d248dcf3e342228f6e8d570f2c3248f731e8a3b6c2a8812b00060a344d08f1906d6028497e464991ee128c2228e2a877739fc7af83bb1a463d8c7b084a3082223da27ec63504f615cc27e46358b6615642fb861b0c6a13f496780110e4d18d63bb84ec89fb17d4354890b16ca4b2c6b5439f827225fc54c86e709861aa427e813912fe0e7a25cc6a9150e12e4465891e8c33097c1298e0086670ccc19c827a8b7f1fa4120454fa0723b2c7e98e5f201a279c6b8451b827225fc55d45178562200455f40018002203224cc00109310156000805481cf0004073451580022042289c0010b7d13660008618899b00048c644bd8002207a212c0010eb907be00081ee87e7000438f43ed80021cb21a1c00110410b16000881c8397197c505417382e632047404173808600fc710413b8bee05cc7b58250819b37c43058df2815f12cc394408d917e1d62002c5590c6a1502000c001027610942ac85790d5216d42178bb714e900060028a1d14d602bc3c08a71082629742a580cd14c601d40008343118e10940e58a2f0ea6101453d8123030a02340a5810107d9072e0e58a7b07e60e1c5f182c4880b12cc32440cd915602bc53580cd14f6072c51780e5146210fc52340cd86261092057c405019a29b421280af027628bc35684b309ae13b209dc005143902be0028a1d118e10940338a5d246a0c4c1398a7b14ea299c50d8be3015d03365318a6d118e01145358405000a109450e8a5d00ce033453d8a810ece1fcc50d8a2f0966135c324875b026e04ec3d88096819b231c00f8425099646dc3b28ec5019a1242202c425080a48945384405918e10949028b348397128c93e885681ef006c4bf915700de007402581cb01ed0fb60d98c60800b0014517878114e2291c21284b30c72231c21f8a31017213d426c8bf8800b22ac00284a3080a0b143fd87f50ee21f241f643f387e61092202c42514f60fce1868a64800b00143de87c50e2a1fcc3b8926b07d9001621285170a261454202926b058a121c24280050016146c28f83d907e6101c3e88771097a2c741868b2c897b29ec212801f061a091c1c38bb4880b1fec3fa87710f9213341f6ca01113e231c21283ed14d61aac0108b850996257a1f6c89f07da2c942a78b47080a12f22a7c4250ab21aa48888b4b1642091c0218896899b1fd43e4889f07da1fec3b88425099a28a45a38b250ab21aa48888b4b048e153c5f58b20945313343fa87c9113e109453386ab14d5286e251926a941719ac56548c794b2292a455c42514fe29c225ec8c7097a2d1a162c63302560b123c0ca7f0849136626c88bc899b10145058b48897b145c28a924a884b29645148a4b084a133451784bd14e2129c6938a7a899b12846658a70884b29645258a29084a29c43c08a2f1d2a1fec3b8916f099a29ec40c8a5c8f032964525842514e2013474944259452291c52c8a4b14ba22ac5178a1b0f0210fc51883e10a6e31842124a1b887e28c450cc4f5218203944f848ab8086286a3c0c1b303ae076c53d88ab0db61e0453284af11da10fc51844bd94522964525804d097a29ec1ef851314ba14f450c44bd8992114425e8a2e94b3291c52c844b14e1296652c8a2f0d92110c5184a5988962bfc53844bd897a444a51bceab0551286e2b78e94913f145c28a889e943312c45174a0ba116231a500c405118d27d62538b5087db145c28a8059080e0fb24f9c25f042d1c1e305870689fb481c3f88d1b07ea156416484fc93b7174c3cc467ba1ce0a648d78ab70cf520ce02c883292af14fc81e48c9889210ec6f343ad96ce21dc1d683de90ef2d9c2288b948e8f1a5443b87a08e8317c4903473392ae232415882828c27473451b4191875606422f0c3a10641134e335865f136d11be07884d30e820b3a1afc13900420e2c2de428382720a0c4ed91e1146e2a7c1af90df1d6a42ec1e687470bfe008415181a912f90a0e8e68907027228dc54f8711150a164c75a89f314b241dc42f8859043a20d48d784d30e662a442f0846f0506184a4f9c0f1045a0d6c87784d3059e008463649dba39a2a82458c2c7006a22c24cac27f17260a12406c17f030a20324b0c961088e112c78749619b5611146d440a98152493a4afc0a9163d254e0548cee8d0302a434044fd815213f24a6c0a9189d)) (q (ReplayFast.packedGroup 6 0x269c02d80a2867716242208d291b4e068a11acdb7037a0c447b04177800614e40b086a90ab23db40bb8f8282c33db47c184a3000605847c38235048714e47074235868e3db4001858907ce090c123823484873e24743862d1eda128c0208b55240508d674384a300822c6486286d91e8e13441cf41779d0e128c47b824722222c620b0c1410eba3a1a001c1610006007c7b68f890aa63e0c2518021048e3a1c8fc81b3170635aa001c02112fe000a0b0c02112fe0584001c003097105863ff8e871eda35347aa859d1eee05041c381770ece14c42bd87731dbe05840cc8f4706460eea0bbcf6d1d0e3d542178f89070e1d9c3f982351eee090c7c18773004205043e3801f1a923b7c0bb81990c860c8c07f4243870e129c3b688250ece1dcc010855723f22c5c0a981b3069a2e0c3e3819912c108d6110859d09a22d147c141a39d0e3db41c3876f0486068c11a42439f0a3d543958e87028234a4142875d173606145a18afd1eee3b7c26b80e507dd08d67438f6d070e1db441282351f121d9c38a82430676127c2518f8306de18e47bb88a103f22d946b58bf909ea02e42688433089e0faa19dcf6d1f0a23dc2c988a11866130c1e18f8f153d090e7438f6d070e1d9c3f9888d06de33cc1a58f8309a2137409484a3090e13bc6b581af0f7e22f211acf851eaa3db474385570d2a2c5c253888d1f060dbc4df41a39f0a3d547438f6d070e1db44128557008215840d18f890d2a1d1c253802708c1068e0d185851925068e7c28e871eda0e1c3b787c3028222347bb868b1692127c2518cb71f061b844768b6482ef3a1c7a383471eda091c0bb83871dbe1dbc13b87c31f0a068c2c2888d1eee1a2c34a8b491f12127c38d8cb683473e147438f6d070e1d9c3f98065068e08d4446869503463e2211ac36f0db221747c141a39f0a3a1c7b683870ede1f0c7bb8b49093e128c7c1863916ca35ac5fc84f501722f9c470824482f305dc76f8f47068e049c1238d29030a0a1474383f50af605e47b685572462129c46b8f88831714e45938f7682f305dc76f8347050a15ec1fa8e871a52156c8bd842f1f1241742aa80391b6d05de1a3821d04f63d1c192821d068e049c123827d1d0e00fc2158f89244a05861928f6d070e1d9c3b9879303321a647bb859d1f05044630a8737022104b637c8117026901b605f812d0096004c831806d20b615ec121833b228618c44698dc4825b01b409680bf2286083401682970ff60aa205fc27720c6416c05f880112a102fe10681f720c601b482d80bf128e131424a40bf841a07dc831806d025a09dc0d18d05048e15ec2178cf320b602fc3fa880102c2345402c8dc31f6a111c7e141618fea068c123820d03ee418c036812d07ea09dc2bd842f19e6416c05f8555042a1dac3c6814102c22004600880902ee0d9c2748179066e08b4443823513a20eac1d4823301c6170c0c5874512461d441e94177893e33cc12381f109da0e040bb89150562077c30782e49013418c0d1806d025a0fd410e84c511ea25241e18cb1045a05e449084e910be252a400c12d00da0834025802d0ff7131449b47f5841a07dc831806d048e09dc0d1857b19e6416c08681df021a3ee447b849f092a061a05fcea31a8a3f045cb8fc90a8623dc1dc849f017e125624a80d119f9068e13b824720c615ec73e842f19e6416c7ae8f51034623dc2508f571a4e36ba3f4ce7d1ea22c0c47b47d18af610ba0e6c1cd03f91f260218cb88f8b010401f8c9c8e1700243b345b58a5e149c2da4237846e2d5a2f3c7990ba31c2c2da44d9876a179c26c4039830a1a2c12380390ba10f7e22486c2849f13048cb90cd08a229fc1ef887707ba2cbc00a8529195a43fc24e862509d214143e2824f0c9a11dc23a8958849f11dc12747c588ee11d44ad47bd88ee31da3d5c5bf0881194e23a8469152d16ee00e90fe88a3332c32987ab248e1304008801307ba1144579852507fe13746fc9039087a16ec819465389ae12c432947ab8dba13048b7845115e60f7429283df00220ffc26b84dd002637bc22185bb20550d0e40483428dbb13048b783dd07be114457985250022004c1ff84dd09ae23242ddc45711a516d62dd83f50b690e8e1d18a78809b013443a40bba35a02ea30ec6d904f517be8208df5007640fc8c482190c161dac3c6861d208a1b7409085ef1ca615c4158899486f301141574051854601420f7c19503de1ed41bc43b387660ec452944f984c2152c66743ad875a2d9c43b924707ba210427c80150a5233223c0cd8b1c96112c72f46f79c721e0437b8e368f03111471f47778af210ba3b2c0f513311bde71f8e390892332c6c1442f91ae0fd421746b187e6206a2d9c5890839116e672845a846f16cc20889d480f708dc1a3807b050a01ec1a381390d6119de2538f70874722944bb4237868e01ec09c897f004a0e8c1a3823700f648043d588c4846f0e8c03d9105073608dc1d4831b92120a9c97e861e846f0d1c1d18237027225fc1d482a7052e33f418b82f51912231203dc3f5068e01ec1d483a30eca007c46f82511d8215646f5407b80f60c6c03d85ad068e0fd400f88df04a204e44bf8abb05ee19da18dcbfd247501ee2d68765068e0fd400f88df04a215ec09c897f047e1bdc03d829907520c6c2a0476587ea007c1a388df0c8209421d1c3470746) (q (ReplayFast.packedGroup 6 0xc40c28f55004e1abc031857909ae0fe483585bc80c7000c6948031030a3d5401386af0046090c25885eb196a048458c81eb1311009e0018d29006206040bd802308fe305c7c28e87004e018c39e8f7703f210341638e59141e1d9c38a83f103da47c4070880710161cd41f681250225018e0318f470046135c7c280031a5200c40c28f551d0e009c2a58825137e12c4276868b0d5a48647c440638046135c001849b096226fa018c0031a5200cc01180270e7a3a1c0188f89029e049c7a3814d1f0a26fc03184b118ba3dda0a6c14d0046000c6948033004e1cf40a781271e8e048c0b0896d0c86084458c85030af60cc41818541060243d414f88e882c312bc011414d800634a401980270e7a00c40a781271e8e3e24011814d09ae0556257849a829b3a1c0018d291eee018c7c2855b1eda14e47db4063881a018a018ce87004e1cf40018d290066053c0a681271e8e0c1c28181af06163db47b0920510b5009e3e0876d0046000c6948e87004e3e242598639006215741638f850d521c9c3378015085e01061f489908063000c6948f6d10ae266c0aa8f84804f3a1c3e0876d000634a4019802316ee30ec58c85030d5e32d47b688b911ba14e2011c0031a52009c0188f890996389401984c7093e01047c28c3b0045010601380311f12132c2638e250eee05da018c027000634a40188e87035a3d5402084c91c4a2ddc1238c3b011b2c643578cb48083191c013849f000613147128161137d00c63b787c30c8e009c018804102c2131471240418982009a018c027093e000c6948f8510ae13047b640279f06000c69480311f1218b474380350aaa009c7128129094a01043b3876f0eda1fcc39f88250916054432b84ef03661b342884041804e389474380311f12000c69481ad16ee3d541238c3b16321abc65a8160804f000c6948e87004e3e1416380271f0a00c47c48f83000634a43b787c30f2a20ac7b64027800634a4743803500623e247c1905b1eda12840138f470256010476f8b19158610ac3b383250fe63d5491386af191d01060018f8300623e2482d80271e8e010407b90630d5e15ec279835f09da2e04835808d09c501067b684a11d0e34a47aa850311ee06b429c87670bda1b62013cf8300623e2482d8f6d0942009c02080f7a0b635aa020c13120b63db4743800300960c1428188f70a720104038922f1c6203dc8a186012509009e7c4905b1eda128474380031a522c641828f5504a209ec57d8027143d00c60188f551f06000c743850303163894105905b1eda0c347a383870ece1e4c34c83250fa23b7a105c1a3099e3db20c5c0031a523a1c01a80310a063d540a081850eba43347c28a810ede1cac64b84511eed00c60c58f83000634a41898e250066128c0948f6d0aba433418883e5060e3e146db82351e8e3a1c61d82c7041631642a587670ede0a34397836b10a200c47be906124aa11448d6418b8006062c141cb190fa230ea0c5c18b1c4a133c1418f6c83173e0c09480031a5200cc1528f55030a053c39d873d0e4a1db40c58f85058e3a1a0c5c003219a1ddc0c58d28854b3e0c1418f6d054a43347c242a585063db4743854b23f2481411a42839d0e06be1ea800311ee26fc0aac7770a71000e0aa8e2500061ffc6a68f851d0e00fc0d78023035e3db400181551c4a127c2538f890d5a13b400187ff1d0e0554712803f1a9a3e140d78f6d04321d9c38a84a31f063a9c76f84d109ae3ddc450909c835f012474980030ffe05547128e87244a3e245bb876d104a1d9c3f98d4d1f0a152c7c184c10585000e0018573000648947c48e870aaa05547128f5500923e1454086950eda209458b8e931f05000e0aa8e251eda000c0d1415580c206bc0eb929902a906be7438061008e007c01081af1f123afc7b680431f0a091c1718f830942008a0d7c3131922068c7b64061808e025c262806083470f540d1826b03ae09ac0d783d50346131462682be84d70f546b541af87aa06bc6b541bd854a4c120d7c1af04d60f540d18b9b1a523a1c2ab804b03ae0d5484b41af9a52015c02c8edf1eee0a1411183d503460f540d78d6b2176233a0d1c26b03463892058cf6d014703940d740419eda084474384f300e223743ae8131035e35ac55e88ce80473db42c480411c4a2ad420988a101463e2401181a2814716247b680411c4a2ad45cd88a100ce15240d18d0f060e3a1c7a38219024e1d9c5a087f3046a226c261811709da122426892271f0501067b68ab50b122e6c4508e910b123db40208f890626132c18682831d0e324c15888f718d62282020c5891eda01047aa8695165622847438f550b120864649876d11ba209437e8f8280830c3c1828e871ec23d1c10c862f0eda20944308f86804734a47538f6d094e01042c485530882008c0588e8704321db44129219014502c67b684a700823d8474382190eda2094230805b8db63e1a011c33b0b12110476f8f6d094e010469480670aa63a1c00f821900b61d9c3b7876d1a363d843c9873f104a02c47a38329037a36dc44d812d004639b43df4329a3f22d047c181230c86135c663405b9eda010c10c876f0e7e016c40a80a386063d1a02dcf6d094e1a4402182190eda20943b387930b1e0d1c1028553078a305c1818f47024e18bc3c78c0505e22fa43b18329032a07fc2ed86b110de) (ReplayFast.packedGroup 6 0xdf401881870022011c08c802500ba4784065804b06fa00c400b804f124a0374211845509722e5a06ec011004a01748f0804b008e0464065837d00622494093804f01ba108c60091ad03be418421e84110806357206ec6470022011c08c80dd0096009402e91e101960df4018804f1d32150c2118d3b1f6a016441981df2609049e02582a881bb091c06e40318282011c00880170026057467e8119004a01748f0812701c6012c09b8905125a00c46d18930826f05040238011002e004c0ae8cfd0232009402e91e1024e038c09b8a8b130626f452f8081027904de023805d23c21a2c01782df026e25d41a98a5501021eb423d814c826f0b7c0a080470022005c009815d19fa0464012805d23c2032c09380e3009e012c0178137027616c40a18907150a26e40408167032a062428a874501b603840818751136e2a440df865d0cf606a20a1d1e10196049c09b82df02760ecc8f080e3028625e44da81951b1204f408281070001050e2d582df0d16050c040810706ae1eb43b682131286366c217922b174618d20a1c47b0b120b7c345814306ae1eb40a6c76d042634220a1c47b02ce06243a487d9083904f60b381890e8a1d440ca85150206070209dc0e323b6314446189a3235e02040ca89ff01c2145209bc2df01c60a1462888c3134602040ca8515020613a41fd8892824f4784071812714de29cc4918a5314ee25dc0b3808103121d243ec828514de25dc040847b0b65049e13489f680bb009408c8011002e004c67e8047009e012c0a08127050a16d41d791d10552368c2f980e3050e017449f8ab10dde0e8a02ec04b008e04640278025024e0a1413d806d0026049c14285b5075e09ec15482cb055e1d6c09b805d193104de4b281d303f9049e2de83c318a2213c53040258232004400b801302ba011c027804b0786094409282af06120c5409b80dd23b6413c0128126826f094483e84ed0cfe169484884ba824f213c22a89fc824b0fd4142411980962e82089c56909f103762968baa81972334142827b0af60912058c3f5013901de1fa8eac807b0a741c2403b807a010c01d8dd6807b00f4758406b875e0aa429b85f90aed01768d682a9075e0a7405d402b81e20e340d389ed06ca00ac26982af06be177c1c4895280b7315414a82d6808304bc0f186f9023100e64b1858d12d500c638785dd0e45009e04e8d8700ca09f2011c1e716ed002e3c98773064a09645a6800b04550056038851c800700c4001905b0046349c6b54003805200c400a8003050a0c4c18280268053008c0188029095e2f442988cf3245601ac4734031800634a401184af1c4a00540188f5502f2126c26b8f7700b2061474380391eda14e4571403980060054018828504f615ec1fa8e87004612bc7128f551a5217ac2ad842f1b6e45ec63f803880633894011805d0d9200c47c492051b6900c674380031a5200cc00a8247004611fc60b855516ee1d9c3b487150e2e01047c2827f11ba3ddc018840d00b622c202ece251d0e0054123802300063db402e83870ede1f0c03b8f891672028c29c4077802a0fd41888d1b09710176712800301623e244df807700b902c67b684a7137d029614283f50d5215648bd405ba10a0fc40f68b3d0c5618a434891f10bca0d0a020cae9004500a600a802300060a1413f8313060a2374013cf891e8e18bc01840158046016c5748f6d004e008c24f805b002a00a47c484a71c4a01040258d971b6d01060138f6d0046127c02d801500523e242538e251a3a349c0ec82ae80531aa421780410f45005601180a509b6009c24f805b00c600540918029003a04cc09e80cb1c4a02c42da916d1eda129c7c48eb9123d02960118027093e126c0528123003a04dc09984ed0163000c6948e2500663d1c02d86a90d5e11747c48f5523b63a1c28185011dbd0296013849f0046126c02d800321fe18fc3f88b0b0f321abc574813a80c715e426b922b07f2007487f85290c7e1fc45b6879880b7009c02d8e2500c601dc7c484a708a23db203bc023080a005464880b080c7016c0138e2500bb3e14743854b040a000c61d8d291eee103402c83c70066008c23f8c17058e396445887670ede1da4101814302f61c5439587170e26017406e80ad014a133202dcf85004e127c01180031a523a1c61d803500b63d540d18f6d009e06ec7bb840d024a1a54842405b9f0a3a1c2a58003187634a402d804b009e36dc0908b9b12d2243c03b81590379016e1898f891f0a3a1c2a580031876008c0998027093e34a460b830f060a057c7b08f470a1e0b1c317876d104a00c402d86510db61b5c368806308a22e6a031c2c70ed21c5c50785190ac61594289405b8c9a0f045044031800634a47c28e87058e1da438b876f0e561d9c38a854b006a081461d802308fe305c7bb81f91cb20f1c20685e303da2cf43b1805d0d1a1a442f485c50b92144a013c0271c4a00c4031804f1f0a000c7438c3b00b63d54089812599223e22089c54b0046000c69481ad0d2a1db43b488250e2e48641378f471b423dda02dc0271c4a00c4031804f004612d40998313061e3e240af8f610a1e016c5104063800626fa018c0271c4a416c01880230006018c058853880c73db40018e870a0623da018c003004e389482d8f6d00461abc74380310a7210a2018c7f117a1009e01180031a52))))) (q (q (q (ReplayFast.packedGroup 6 0x45c24180212522157a020c01f000e0d1c01f802104fa3abc9748041008a024409c8101048e0914292856120ae198c8ec82150ed61da43c6871700be030434580bf0b42046205fc0dd017d03063298c8480bf091c0018957018e05346594041803e001c1a380210e3a09f408b803f208e48bc02082d30e0a220c1a3831d0bfe4a42020c3471c3d00fe02280b9031e008408b8091001e1c7413e802d092200fc1b89061027a1dd40b88e96807f3abc01f892905a500fe01f852f0a6e2f2457c80c0807f00b421a87cf0f9605bc2bf4007803e010405c818f022e024409b82731332003c09e82a7007e0c3c003403f8d4a2af429d83e0801f084409640078082063c05c801f026e09cc4cc8021048e04f41538007000607d402f800f1c323c8c78b8f1f007e2fac22281b90ece053c0ac8f1a801f07d4022800f1dca384476b8ee1007e2fac0dc87671dba1fcc222813b24ea3b6a007c1f50ad2050c5f581270ece3d247a689af088a003c9028f44828738ac2228ccb1c41049e2b480b9040a2fac3b387f3024e3e341e586330ec6170421b84ef057a127c25191971ee5049e5f587670ad208142e3844519963dbc1e58be080bf07d41028f911e423b8c7a58f8b1c5248242e386330ece1ce43f98f790276127c8cb911a800f010405c818f003e04dc1398999027a473401081390202091c063814308ea001c02f8faf1c663bb4794855117d60acc6a3405f88ea103c02f816519963c9202fcccb1dd1001e020818f003e02e409b91cd04e62664063814308ea008409c8101048e081403a812702a2152c204840f02ca05841e5812b0c66001c15a8177007e2fac3b387930d320bc4144828b05361d8c0b5805f0aca1e9c19741779996384a003c2e50f121e2c3be8769042e2fac0038e1682cb0acc51e41619e063c5436e8efc82a302e44cc80c708ea05448218f130aa20acc8144151817226640638151070e100c22283d70ece40940acc7f302750546063847502a2332c7264151807e084c3b5878d05ca0acc6658efe824f01040c7801f017204dc1398999028604f401081271e8611146658f36824f01040c7801f017204dc8e682731332031c23a8101048e103c0938ccb1c35049e2a58126829f127c8cb831109f9050e02080b9031e007c09b8273133204f40108101048e050c79f8f3d1c3a15443058126828701040c78021003e02e409b8273133204f40a191cd018e0404123820500ea053c81b8f0d195e40f472e8bc7079604a431985510b8e00fc5f582270ece1dac195877d0fe61ce43b1878d051e40742b582e506e604ec30684190979053e020818f003e02e409b8273133204f415382470a960854020818f003e04dc1398767029e397c0048e14829f1dac3c6854b0082063c00f80b9026e47341398999018e0404123814f171a40e4172859300460c44820414f8ed61e340a6c60b05cd050e7178fa71dd63ea4793803f0e161eea09ec2a316d104ee91382bd09a213bc4fc834a826f024408b8021020202e412380450e3a09f4016812d0922087409186a5026e332c09d8fd11f7238ec7e78f970dee13845f587670fe6489c6f0876f0e7e1e4c01f815302a21a640ff874a82771bdc2708beb0ed61e3409d88d908ea1b642c2922f08ae0b9483e82b108c904ee37b84e117d61dac3c682e70c223ef449d88f6826f091c0018ccb1a821fa2020cb83199601040108118825f09cc8e68c49018d04664ab80bf8b3640d421c90108083162466580bf1706007c08c824701ba32cc02087671621037620784091fee10ec7ff4041819e162445080dd04e6024408b81010a96091c6598ca30c1600245ce820f008241d4093d2ed17d5046600f8b830b12332c05f80dd0232438489a8c33012209cc08b89c7008a033c55e89dd0eea07f484d81ab054e0eac871884c8233007c5c18589199602fc06e8091022e09cc4e385fd09d22c3206ec09111b209f42fe922f21c2411c05a92ce81973c3c79f8a27205d02fe5c18ccb003e02fc06580dd16be007c66580bf019603741238439068a09cc7808569105d03760018fd304e647340638c4900560a8c7f840cb817e40bc05f801f1996032c1398fcc8197007c0488117048e47347bf8611018e0ac44e390071e1608e480c40bf822e332c00f80bf01960d14222898504e647340638c4900560a8c7ee40cb81223f2c801800304e6473438380c7138e3a7a05fc01f0122045c665843b0006182c1a2843f11c62af413986a5025e04d477d90091c963e642b4803f03a101b6158914280bb3bec0cc8ff880a3080c4c1404f8096013c00b8d6a808f3a0468084131d1500c62e785d30be1005e023804b0242005a017c5b5075d005e08c8047009e012c0188051002d0096071806d1ac1005e02580470022004c00b815d0232009401888b500ba0c8c67e804f005e0504157830907420eac83e80bf048e059406384ed0d160d4c3d6876d042622ba05fc0e318a23584154828700da0974457406d93ee1bbc4d1405d80960abc02e8031004a0464023804f06120e8405f8c5108aa16f422e806d067d02fe08c830920fa0044009801702ba011c13d8285017e1174276405d80620464023804f0096014602e83fb10e241f402882ae80bb00c40128119008e012c1578309074241f430e88cc8063012c00880470232009402e91e10196) (ReplayFast.packedGroup 6 0x1b5400682b703b604940a791e103f605743258cb082bb1a2c1e386550ec215b4162874f038e221a0a7c6cd07421962092c4c5095e392c11a8668820b000c1fa8087044e0e8411940c1848e40347588d53014e3f7c15389090aa200d410b876d0f6e0004115900f0db60e4c1b5917f25fa496c3cc85b4814f000c8058d531ff2263c5828eb08003029c1238d931d6246b41588ff9010e053c0008ebd053e09dc7358efa80030f1c6a98059201a3ee475882850456403c0018d53054a1dac3c6876d0f6e1d9c3be827b045e0a7c09282470562021c4bf8001044e00347ef82a712121b6c14a82e1072a02040d985d702a20574060400d85463ccc2e3883d0522400c00681051c9608d441f92310296402424f81b323650416043859e80031df47588d53006a03140018c711d362fd42ec8235040605fc08281c1071a0a8c0ea8f330b8e02ac41e800107da270c4e487eb10e5053e1238ff9000640342a8825d1aa605343b387690ee61c5c175814f1df609d4805425d9ff2000c6a68ea7201603b44c790831df5070680680c518e23f7c36d8395072606541f9874f0381029e758801f1aa600d400182e31f7209746c982b11ff240342a8814d0ece1da43b9871705d6053c77d900b045617cc05382a3059a0c6419082e50262013c5858af10601029e043801f1aa60b8c7dc8eb11b26000c12e900d1ff215440a6803505621d9c3be8059018a0f1c63882a71e660e341d083a90b8e02ac0718291014e0ca484888c28653000463c42f1921a2aac4fe42e580060974158860503910b8e7fc80031d62007c6a9900d0aa205343b48717029e402c84886af0b7a402a09ac323066230147cc40ef8d324022043c13522ca03bc090929d2332047c85d80cf0f620b8c7dc8915050a1ae404342e381de4a748cc87b11aa604d47588101071608ac805827f106248bc7fc40ef826a3ac407780d505b606ae1a3800681df00848e68eb100062f0494c90df0f62031c076922f0356324a043cac70646048c00181351aa63ac4152876f0e56047c077803522ca091c0808d211ff201641158087201e08d42158b8f1f310b6e06a802101221c7402042c7a33242ec48a4135a39a3ac409c8003003e28346a9929d019e034c12f82c71f7242ec8a78bb311f208d40778b8f026a213c4ff84e913be27f41f189ea85af44644e782f512890b1e09c80031d62007c6a9825f035e31044c742a5829a0a7e2a8900c853b08bc87b429b804208ac396428d9e1e110c783428b945a35d453b4089967a0224414846d11010a260a19080809b0134157426f925215f2134c55118bd09663e28e04848b268c16c8904848700bc13d423993e2430211acd53030a392a115c6a9085e16d429885350aea247a113c22b044e09d41d581b5055e0a9c2da839d24b508ae0c8822704ea08b4378822b11960eac38c422b879a089e0c88c3f06da143c45b83ab10f20c8418c81310fda450c0278ac8842342b450b8c9a841f31ec11b8c7d0417129c3d441f985b6429c0b841eda39a2a7a0f5c19503de435c21241e789ba1a9a0efcca90a2d074e23e899483a30744042808311e90746489808112d906fe88890f517ba146c91d41bd81da031a035c2210c3900be75681bd0ae637a413b91af00d600843f281bd09d200ba035c277235e00843f281bd00d613ac017406b89da09dc8d780210fca06f44bf806a837b008434041bb9b920aa45ef80c30baa2e420d7d1cd1409069e001809b229e06f4001809b071a115c22c8625035e06ec1d088cd13ee439c14382a3034e368c462880f0f3e24020ddc3a1037506f6001809b187506ee0018625119a439c001809b187615c4312845908ae06bc4fd828706e2141c28289a90dd6288a0d7c39722a623320d3d311020e03320a4c8230cdd03b645080bb80e62d9c05d889b034e3aec5b340bb85520abc1cc80bb17bd01ce5b388a1003e02440d3871d00e605244ec827d00824a641578d93035e117418585a301d906be96780ed8f9637a2039c8a116ce007c03981a70e3a02440a489d904fa01045e081af023a437c3d980ed0a5e3262020c117157a1a940204073a35a01cc3e541a796ce343c0d341af835e2d9c0498bc1023a1c7430380ed0d0e0bd40dccd1109d906be00f8b66834f2d9c4ec81af235a06ac0d791ad16ce1f940dc81a7055106e63408b66835f2d9c0d787e50d02374a0d7cb67003e01cc3e589d903570d1c6f481a981aa001a0d3cdc11931068e26b85bb245506861fa822301f5058e1878163055d00c601885b483333b342f78002831f0a8c190418b8aa23aca0c4c6c31bf5061e66c8cbf214905e610081778192017a0b8ca1315ce3fac21c8fe282df3e4c33b8e2882d7091c0d041659ce609b41308d0c82c7075c5494161a122450a0acc01115a105461b085e0829f10342e540fb87ea03ea09fc477027d003e007801e807b1b1c01e414d806a27ca0a1c0430e4104ee2948162826f05cc45340998816026209aceb5067901e603c8d1e824f186485f4029813600a208cd1cd140d037632e8667136d0306190804f1d9d02fe02c91fc80bf17741e84041803e001c1a380210e3a017c02080cf0921017e1a380210e3a024408b8135157901060678007068e387c00f8007068e008438e8045012200b401f804115660d04665834700421c7427f834720fa)) (q (ReplayFast.packedGroup 6 0x4f40d7897d20ba16f42dc800103f205c42ab83b909f63f941378798827b017468d80cf01a600b403a81390202023400180010aae0e1c1dc87670ed63f943f9878d027a071c14d857900d60a9c0b88e3109a2175421b826f0246001427784931fe6345c7f6413d92fa0b9a02ec02d00ea000c02e91cd01aa034c09e81ab038e08ac76741ab805a01d4046800104fe01d48a790bb245e2de4063413d805a01d402e813d0986254a09ec02d00ba01d40e38878811b481482e895280bb000c8e6802d13fa017466582a701aa47344fe8139035e00041eb8733027a406c14a879d0bba023481e413d827247344fe800107ae1ccc153850906e2255c046c1c10b79017620981d2805b00b402e90450001017609081d3005b0f5404681d5008a007c08b8b1301aa033c0d5805d041a09cc01686a5007d01761ea87ff03aa06ac067800f0006007c0108101133204f413e834703523b247388d551cf23b2c02e8e528357035400f8021046a38f40d5827c846b0354589820d008238f2112c779062d07561ea8c4a82571a1c36c408d811a0a0c0468139000604ac6a58311044a02940d7412b800634241c3876b0f1a1db43db8a171ae204041c682a705ce0b842ee82b11a720e4a046c1211ae6034c06a8235019e34240218d71011a000c50b81d51ada094c67a83091a6a15bc43f82bd244e1a2c27784d1047210dc36c85b5088204aa129c53d09de453c21942358942129c6b68d1d19e902366b88d730aae010c6a5808d04361db44128d7f1ada08d424f84a70c9e33d211ac5570086086c3b688251afe35b421f8d690852218423085210d1649bc13485b50fb50896115931083ab286450b41d3999600020e4c03707b1071e115838a83831abc43c41bd82ca479a0ccc4eb0e6505fe6658aa882bb13441f8414f8f2a00020a4c2ed1bdd04d614281188257189413f9311035d04960a68002822b0c4c0cc40ef84be000a046cd711a16352a037c24700021ffc0378c3a810f000c12f82471876140c58c8cf5045643d46b98323066220641bb8d3480df02342814057a2fe106a01cd0e30291005664a8fd28013075c02584c51d9d000601c800110e20a5c1fd805700121ddc26b900900de27348d783f706463ac480780030002015c04d8d53001200d412f8555042e1d9c3c98087002a3ee40478e4b046a20fa047c04f171d021e807862d1f3204ac177406f800200e41fd84d7201221c414a82970006015c04d8d53001215e4917906907fa3bec5858c3f003a0564129900d06023ee47588f99064a0bb202bc0390562000400485790006091c1fa80ef1aa6021c7dc822b04ea3ac480790c91df646bc0a680570ece1dcc3f982250646023c26883fd10e24b4400e806f052a1abc26b88cb20120c047cc9227093e12944738e4a811f00e400480871f7209d400091af011d021e0008009068e01ac01c812521ce0a5c14c90470c02000400480ef1aa6000c1a381151d620a7c0a687670fe615e4043897f09a20014807814f1c62048c09a813102663e64804862f091a13bc4704135868e045401c812521ce00040048eb10af2021c4bf86010532001480780ef0269053e00080090af2021c4bf8039024a18048738299000a403c1a381151d6203bc0018017026b392c11a883f11ba4022092c001001200e41a3829d022b0004004803904f603be5b58c568073002401780ef0006021c004800100720d1c08283f5110e000401c83470006021c077810504f62f64004897f046a013c035907d0d0e0c2448441058136088c1de40ef8fce00e675880090b1200041f3808700063ee411590c90072091c1fa827904ea354c77d814d0ece1dcc3578361018e221c4448081082e223c3ec885920ee1a7433891be80733ee401c8eb10006002411590c90002026c6a9814d0ed61e341118baf1df6403c8068087187e03bc48789e1018e041c15986211bae3ccc1d382a3142a1b6c7ef40ef8c0a020417340399d62000c004822b2192000404d8d5304463bec5d7858907ce279420b8c3f0fa61f84835803880131894001898f00110036139876480130024805800d1bae0ac400191e91d610036000808708fa3ac4004900b0006263c0068247201a15141588d53006a0722006c0010006026c0d7826d1aa5002600482af001a000404381d280130024060c2571b910026758900d001a091c80582a31e66030400080030c761d9c5c980091df50306151800d0002021c142827d008a2f641d48eaf066e1e9203dc3a1054d01760048788801b000400182230882263c0d7400180060034000900b0c4a263c0d782611d61000600180870002003402e88cd23c216f202ec07b001a1abc69b805d06b201ea02ec07b1a9a354c357822b2192403c006800100060da4758832304be05343b387730f2601748a181350662392c7cc86410fda12d4077407b801a007c128800d0002450c00d8011170212ec7dc80870182149c03d8d988183094400680012286006c0088b81097643d42bd8fb9010e25fc17b85411b9a01ee03d80d8801b000400180c1037a00bc00640c18fce0d847dc400d8002003406280a79b920aa46e68114801b091c8068eb10aa2000c6a98035042e1db441287670ee61df43b88205014e0fd47fc8001010e31c46eb80c1071a0a8c79985c705823bec13a8fb90456403c08286cd0d9e) (q (ReplayFast.packedGroup 6 0x7c66e80430d1602441ea804f080e45446ef85b50af22d646e48b4f0f2207f205acdf51b3e02447db8d8a809f367c04883d50852372451b87828087013c021822b01ba1ffc35680b5023103766e38043045637c46cf826501220f5401d8549009e085c3b48717245a377c06e8d8b1b8e367c048822b1be209942a483d50076085c3b48717245a377c3b387f30006324c46e86d91bde1344575851f019a13e206ec067005a46da06bc0911b8e08ac6f88d9f04ca1da438b922d1bbe031e03380910006324c02088dd236e2dca021c04f005e013c021801f016b02441ea803b1b3e37c413980031b52033408940439be2371c6cf800b812237d42a980430f4209945d687670eda377c41280d311ba135c6d4800b02aa36f2027c09107aa337401b8d9f016a371c0c282631b16031c6f8915101ae0c540ec8df516561e0c0278d1c81af37c404883d522a233746cf8dc704c600dc5d68ddf17de15845a88d1b01ae1e0c6e481350d4222ec57740d78ea6368418c40d39bea02441ea8def0f0622b2063cdc71b3e08ac6fa81ad0eda2094048855707aa031c6de83192432127c3c1813303b2057c00b8002818f08ac6fa8dc71b3e06b43b688250612373c6cf80911be61b6c43f8461087e37bc24f8de509ea12fa05ac09119ba00dc049822b1bea02d46f98d9f061e0c146e78dbd0db6323205ac093045637d43578d9f19ba02446c580b5010a3eda05ac3d502320e2c13a83f506c23724001837f13322222049cd9f0122337401b83d51be2454463480931b1627144fa8df4812737c408a8df31b3e0c3c6e786db17de147c5bf40918126367c6fa806f1bae15540488def018e416c6c58b77016a1d9c3b687f3104a0b0a048cdf501a60242063cdf5012337c4063809081a72ba46eb40c78b1201bc0a78d8b16ee1d9c3f98dd7016a15543b68825058637bc10286c91bca37cc1e485c5018e465c38140c791ba135c6d4849b0ad2460c6de40b58982375a049ca7f1bad0246015800280f703b401540738db21104357822109ed008e2aa802280e315540c540418082437c0208817019e034c03991af21ce411c8d68e9700e20a6454e87cf0f6101ce02080f1005642ec0108ba9199602ea020c041141a048404982a91a66491c6e44041a39a01ec8a7807b02720104016802b08ea06bc06a80c5130626f451e81ff076a01cc1cc83ab14ee2abc0ca884b0e9e1ebc8bc82b507e6059c0b48a5f016a2a9a039c0cf001e0084079802b1a360e243bc9205062e01cc75383651a0e0a9c4c3846280f704e401686530055010609c802b048e007c016846908ea47348a78a96805700ac8e680c6805701ec01582471d6900ae06b82af00f6035c8e680c701ba03f40169147239a346c09c91af0eca092485d802b012201045bd40dd80f64734063802d027203748d7846f0491037606e807b01ae473406382971a3603c485d8eb51a26078c096831681bb01ec06b8d1b239a031c078913d189242ec08e8eb51a2604bc04980cf148a089206bc07b239a031c06e80d701fb3a9c85d40d7a39a035c03d91cd018e00b4078913d21ce17ec85d811d208a42d475a82db1339035e03d80c701e2035a06ec0f1059e035e151811c80f74734063909101ae473462880c700f6143c0958da280f747345478925027a037464280d700f611e452b40d7a39a04f452a80dd151a19d462880c700f625fc2f98a6f020626d446280d701a2141c544819d150603f48d78837045e067a081d1cd027a29544bc8167018e17cc5378347124a01ec0ca8103151e368c062850b150a457489988428207080c0bb40dda39a31441b291cd02e203745478665044e330a06ed1cd01ba26d409e8a5512f2059c4928203033229bc678807b0d6e0e3c0f5810300bd03768e68c51018e05c4117823112fe0ea406e865b06421f3457740dd8752077417f80dd052e33f492e4199a39a17cc0634171a39a314446d91cd18a20d94121413da39a031c628822d21de0d6c121407b951601ec545813d23922b4a09ec9391516466c53e8287231e1bac4e4412b8256134c335866501f2226c44c412b87560c8400b88748203465c14240ef8db609a2046c20b046d01760d08de8805b00b403a812100060174067802d00ea04e407782a3020230ec61a81af011a2ef471e91cd065a031a080c05d005a01d407782a30006033c82e8e3d065a04ac08080c68257047c8f085b5129d03be077822b0006473409580c720ba017475480d5054e38f414a8981044e27b2095c0ef20ba01740168075020322bc2bc8b3681df473402e8ea9000603540168075187603bc6658bbc81df031c4fe802b0509017601680ef019e034c016807502020174151813d011a00042ab83b902e206640d2820d02562f620d2c29b04fd0666016807500ba0a8c09e808d000204042ab83b902e2000c067901f1d3e23940cc87cb086a149c8e680c70bce03b20ccd14f259505c6438913d21ce407c9658e9e827b000c09c813d20ba16f48e6800102e20f5c0cc4171a39a00b403a80032176031a09ec139035e00b403a805d253a000c06a8ccb0002389c1c3876f0f8604f44b488a9134a07240a38ceb061e06941d082d715ed04f60008139035e000c151802d019e104c0768957207a21c40d392d50bba088c15d8bc709ba1b944f4405d819e00b409c810100ba) (ReplayFast.packedGroup 6 0x268a010c60907bd003e0078121004200b40488041013500860488041027200a4010809b801e332c5cd40918122003c09c81c7187d00b6007914f005a11ac8e68a8281273d4474082631a4902460108093001e459406782c70572024c00782c70122459408f820d158e466404d83330d1206e204dc093001e0b1c0108091041a45942b340938122003c2188c6f0135024604880930137003c8a78139049200b2049c00f04f5024600784f6810f224451e4077801e3af2036c00f0d01013e0078b828087088436c827c807f151c0144031a20a1eaa014ca8b07420f0454540218242003e010801f208a003c06640218052007c01084c1020100a60208d6b001f007c067800f00520084018871d0ef20c72018cccb00820d1c0d486e7005900a6016804100524814018834703521b9a018c029003e4814589811701aa00b4020802105b61c747408abd0d4a00fc5524029a44a312a00ac8450942129c72d400d8c4a08ac0068625076e2e045fe800d0c4a005402182a7005212a4018925a8053151c09c8625001a00a41e0804312fe33840c982fb159e0da2021c00d064200a60068029055d00560008015012900a609c867c801b1894014800d20ba0002006c0290006076c021803b001a189409c83d50aae013c12f814d0ece1fcc0368e5f087e08ac72b8473010e1d6427784f51cb61f5c31688f7090a1c7c3d4406d82720afa027c3d5005200ec006813919ea233c1084029808600a43124043801a381c0a783d5008642440604043801a381c0a78139119e372a006c03b0c4a00340218ecb005300540144043801a35c40a086250272076c76580030eb2097c0218fd30456332c82080010a9e013c915901e808700340018ecb0272076c3ac82a31e7e18942a3822b208220643b380910efa107c591806d019500361c680430546076c09c875917022ff431285471996003412884a9228500366658001087e189411580770aa2000c0a087090a8e003430283470d5e02447a08d732062171c12f814d010e0e9408c876709de13d4386869b0fe640ec42984a30916209c35986de8123189435783471996000409c87590006151c0068fb70b6a10b4108825f080e046480b8b55245640aa03bc1390eb2050438486251cf208242e3822b19963b340008e3d010e13d403b8ec6810f41ac86040778c5a129c1e2822b03c213bc0f487f70f82148c1ec8561115e41ac1fe405d896e17aa021c6250016112c014c8df0001005631280430016017400a802908962cfc72f4029808600ec8488086802b0fd41ea803b2122002c00a844b0b16088c720401587ea01741ea8029002a0d1c2c480430076002c08c844b1cbe35c42c5840721622d54072903880bb08ac311800a8087151c31283d5007604e402190a507ae13140e840438aae0f5401d800b214a112c02189610212219a021d09100b900561ea803b2122002c12881a10086112c8588d65002a13d43a688f6808742441ea803b04a2088c005844b0b1500ee09c80b10c4900a684886af07ea01dc12885ad17fa06fa006c5890c49002e0058df5001a08ac312400b8016337432380911b3e155c014803b16a237c4021876f0eda1f0c41281c9080e42c46ef80e516b215e406987910d1616d45a781fc808702446cf8557024900ee0058cdd0c8e00346cf804301220f5425387831b160c3c6e38251016a23746ef40298c8e00346f9860501220f5401d8d9f1b9e03bc04985c50b8e1e0c6f28eab1b59002e323800d005201dc0054093843603bc3b685210df500a60068d4d0c490036021809107aa003400182af1b9200b41548c1b110d002e6e38d9f1be22fb4005400d801a1a2c04d809d005202fc3578092817f0034345809b013a00a466e80911b3e155c6e380bf1bea06b43b6882505f2034a05fcdc70d1600a466e809107aa08ac8a88d9f04c602442ab83d50076010c4f282171b521db412a904e813b026c0068d9f008602441ea8ddf000601ec506822b0d5e37d46e380b5013a337205ac407017d026e158809b1bbe091c0488d9f0aae0f5401d80b50005026e123800d0d1602446cf855707aa00ec0218003042e00ac1fd84e709ae241c3c1822b0d5a035c8a8400d80060ac40488d9f0aae0f5401d800d1bbe026c12380b5842e1d9c3b982eb1b5200ac6ef809107aa101c8b980ec813702441ea802b0b7a03b2006c00d013602441ea802b0b7a4542006c0911b3e155c1ea803b0086091c10b87670fe600ac020887107f6134426b8def001a02d413e915100ca46dc0a98d8a816b37bc04883d5045637d43c182af168a489c6c583091b79003604883d51b92030c00682751331003604883d51b9200ac0069150809f129c2a984071ba22c6a021c04f01ba02446cf855707aa00ec02180b51b8e0d3c10b876b0f1a1d9c3f98b6f045637c40788003050a01d40328041005635248db859301da10146c582e715c2031c36c8def02fa060c06f810f09a204a48fc8731090e065c1f940f181ba08ac05a8c930501037602180b517da00bc02180b51b8e0d3c1a68cdd030a362c6f98003002e367c15781d9061234740a48dbc816b0abc0278247138a010c06e8cdd1bea0d1c0488d9f07aa37241878d8b016a101c2098ddf16aa03946f740dd809e02441ea80cd84e606ea027cd9f003e013c1158c690006189406681ae809f)))) (q (q (ReplayFast.packedGroup 6 0x2bd40f1404583da11d423c80ee805b074c48482a713c609fa003c3a919960c440168045007e001c123830f17160e841d58e62808b001c022804f005a09fc151817f06b6340a022c30f000e013c016812d0456011429c922907ea48ac272887b03da11d40014045800e00b41fa822b03c209d41878173009e091c151811d025a0e34062803f008a3a347018e811d1e049c68040458456085c3b386af0fe6232c0238e211eea0114914922b09a20152023c8f7093e21ec43e8b64808b085c3b7872b0ece1dcc38a8f731e3238847b48edb1a4a22cc2e383c700b22c9c84e82eb10ce02640b680ab0302039a003c3ab0742001a009c1d10001001e0238007008a004c665802d054604b41c680c507320d6c02e80a104fd01761b2835b176e0174873827508022664108802b03ba022a023c007008a332c01682a3025a03141cc836506b6011c13f809700c502860158d0316cd018e90e8062812f439c4ca806396ce00aa023cbb701c6162413a804721ce04a40cc812101d2018c015870d108e033a023c097025206e40cc812101d24af402340978eca43dc015821103a2022e2c58001080e3a7a003c399000d011e2728132800f0364016800706b6011a02ec3b301c604ac03181b9033207e40948169147a033c35b80df03d5011e60987be800f03640238311068e001c665830f02860814016824703c2085c3b383a119960784016836501660e34062834706060d6c07183b3176e01740dc819903f204a4074812100c61c3435b886f1096046c26a81670bb6126431788d10ec501762ef805d0e0a1c04322813b091e1442031c1b90332017c0fc405d81ea26dc13a855e808f0364665812d012e1efc01584df115d00b66658047187e011c02e802d003e1abc006802b0b6a22bc013825f079e084407d90b480bb0284023c0470546018c438802d00ba009c00683a10269018e66580ed008d017600f802d037a332c6558445211d011e015802d803e0174016804702fe0e844fe404780ba011c016830f1996007c15181c70116431482783230622018c09b408b83ea05cc10b87670ee60c440318d251c423dc476d838308a6096a031c8f714b621ec21f80e51c463edc7c0402d9996007c050853901420174023822b18fe0c3c0b982170ede1cac3b38793003e0a8c096806302d6296c35781a1005a022c6928fb71a61022e4e0808a805b0e841d5802c82d708ac63f8173042e1dbc3e187670ee6266c3578175064604dc28e88b281430a8c09686af245605d44389229060623ba031c22b1c56388421f88f71c4621ec05c816e80ab3dbc43d9054808f007c1878e03008e41747408d010d5608ac74784a71d1a0e3402a4047803e0c3c7018ccb1a023a040238063094e0282031ce811d1a0e3418880551d1d0176031805d01430c44747405d861e018c701801f1a023a34151812d071a017405081c31d02011c093c4a700ab01540c540a1888202cc0b583350f7d01760318e8d003e0c3c70182a31cee04b405081c901723a1402e905d024d017602e843f1d01072600f8063025a0a8c73b830f1c06028474681c31d02049c394816f87c223942e68740824f3a041e286471a02049c7338e8d0a9a171c1048e031d1218b40b7879b0ebe087c602818b860639ea0b7ce811a021f0c35581c88143162474685c7068e08748a1851d23b609c41588e7b06461dec60287b90f361e5c3fc877f107a0a441478e850c2e02841ed81e909ea3a22031cccb025a0c3c00f83110546062c8698a5b10f6127c63f826702de018c14487670f26049c29c81a0824f049c43284a715b5068618191db0646000c2228e211eea3edc6028f44831704b400f8c7f0316093414487670f2606846718429195638847ba851d23b62f347a241a1825a007c0c58003038e14e42088c3f21ee21c40d08864831734bc07ecd25088a000a013c18b08d211dc83580fc801f003c013420b801e33020ffc00f05e104160078104809b003c02641fd801e21d20fdc00f048907e6007828a8387003c0e14061801e01820e8c00f1281026e00781d0800b026c0024163801e058a0f1c09b0da50096007802483bb003c3de41db801e093a0eac09b0aed056e007815a8397026c0e541d3801e092a0e3c00f0525038e00780e28383003c3f141bb801e2cc205ec09b017901a600780688373003c0fd41ad801e35820d5c00f0cf906a60078d86834f003c59941a5801e2e620cfc09b0dfd06760078d4881d7003c0754199801e08ca0cbc00f0e85062e0078bc28307026c179417d801e0bf20bbc09b0d0905c6007892a82ab026c5774153801e233a0a7c00f22ad0536007898c8293003c424413d801e255209cc00f118504d600788cc81d3003c0744133801e32c2097c00f111d04b600787588257003c4454129801e221a092c00f113504860078888823f003c3f2411d801e318208bc00f236d036600780d8822b003c47d4097801e025a089c00f1219043e00789228213003c4814103801e2472080c00f122d03f6007891081e7003c49340f1801e23fa077c00f12690376007892481af003c49e40d5801e23ca069c00f1265033e007892c8197003c48d40c7801e23f2060c00f120902fe0078918816b003c47840b1801e24ba04ec00f1261026e007897e81230eb424b8876808319342c0402d823228243268473028e) (ReplayFast.packedGroup 6 0x48ac7bd408f9d1a34bc77289e503ea08ac63f406da08a01b46b540758ede1f0c3b387151c56215c6bb84a31f1a1014057815d1ef500de7158f731d1a155c01b8075042e3edc768822b1f29011e04880470a8e2e045fe808f1b6902160898085016902468358d63008f151c00f8046811b084404c824d1339011e312808d0d5e16d45fe8091170212a4153925b012e08ac0c98547008d0246003808c811f12a4002408d999609442a38bfd170212a403485be8097075c025830f03f901f60ec80a880e702b4266405d8562394a02dc573001d01060ed8b9a80130eac02083650011010600486650369002600f84eb00b60f74004866509d226ec6238e49004a1ba42c186bb0d7a01045cd807300f9016e0048529188e19942c1899f0cc2491a004c0250cca1abc02d855b064200246b5405b804a2b6416486a308361afc2dc8b0b2156010600180bd030600ea01ec025029900ee0e8803d005100e60468000806333ac02e8e28800b0014312805a800b00ec01c8909055e053c01c83c100820014115802500720a9c01882ae808300942da403b800a00e401282a7231e23140eb822b0b6a00c66df925a801b00942de400580720abc665803b001a00c416c803905ba06bc1df800517962824015810500821b0201dc00d00620b6416e803b035d0106006803105b200e416e81af000a01045e5802504a208fc2618cb68083003401882d905ba06bc0029201220a00e4442831a800b0094006803105b2046401c82dd035e0efc0208ce1000a27ac0c88a090e1a1624015884712cd001644a869f038a15ec002404180720a9c48480250b6a0a82018c039078200940188039026a08ac75683b70b6a094487a91430d3e430a018c03900620f040894031888200e44848bab06f2451411d9210801b003401c8031077e0402018c02500b6010401c83c1054e24241578031045616d482e82a1011e007c43281a702b6064c73a408f84560abc48490f51d8219040a74031a20a110430f803114222c541cd812c801b00e41e0805b20d628d4059800c80b700e41e08134808300e41e089de8073023c01c83a113bd00e61d0804100b600e41d581c080b7023c1d083a9134501061d0808f073227da01cc3a1032a1adc0488025011e04641c68967008205f4055802502321c3402d86730071024604783a10225023e1d0814907520e641d5808f012226b40e08a2d20d628d407080b1016711c401540b1840200ac064912b01061d52048c101011f0eac1cc83a9004a0b640e081fb021e02c438686b7032a023c0b8867305b2052483580f3037606dc05b408f875207ec1cc82d9021e06541d581c10d6e0094058838d016e0104272813c80831c34020405b8d6e0ed43d782c5056e45e201cc4e514050096059802523c204d2012c05b004a0ea405991e10a1e06b400f86ad0d5e00e401584230d81016e8f080b300b6268c09c808f0166009400f86af0072108c2758733028e034a047c025002e0c3c0fe82ae80b700940b180250d5e00e41ae801f00b62e1c059845b094e39d4399405b8d5e1ab42134039807202cc61f80248073114400f84e909d602440154025804a016c32e86670a2e208a012c05b004a1c0401c88eb011e161c0aa408f807246bc38082d503e6253201cc4eb0be603bc02d8025011e030433386370e0200e466280e681df009402d86c502aa1614073ca7f00f503068738299052a016c31b808f0d96199c0a284fb08cd023e0128bd280b700942d1805b06320c8400b813115e230dc14a87ee80b702cc0128bc500b6478409c8cc3035a168c5df838d07320ea44fb89a3032a023c169828701ce45e2047c0f91145016e05991e10272009466181ad0b462efc07a844105a20b5402d828701b607dc07c89f710260ec435b808f071a0ea44d180e303de13a44f7408f8632023c1904025804a030418482a7004a0304184830d01660a5c14a808f02b22c2c38c40c1818203bc151822b064103be012927923c20094060801f20ba00ac43884e9016613ac399849b041d037e00a8000818302cc8f0822b06420eac0d6838d24ba0df401282e902720aa414380df018229dc35b83750f6a1d5c4de81950dda13ac0f640c181660b7c060810f17aa0654073c7b509d61d5c376873281bf47844d191e1016627dc0ca86b702720ba41ba87b50eae1bb44028732804b0094115831c804b08ac06f802506320ea408e801709d6057a06fc66507560c62012c02f05520a1c462837d0282478405980df09ee009206fc2a9052e231400b85a923b602cc40287ec81a7308401540b7816a0b644b740b3a3c20d22055c74f2255022e04581870892356204ccca7088a10ec77c4097812e2e8404b86af07ea075c02584c5113a473404c86788143264c50a807f01ad02661fa87ed02c1025e82d80970b5a0fd475682510c421c042fb81be812f13141fa8ead20b6094411584ed012e026402581d71d9d02662bd85b507ea025c84882ad047e09048d592e4812f15ec184907d23b6363461c81cd0fd9022e0c384472149018e4ce8e3c80bb37f40014055859626da016c66d0cca13b4287802c809f1f240a18258807b04fc23580d2805b001c153803d025a199432f866b0456001c05b823d0dc61ad40bb8689053200b4003804787820da201ec66d060e197c33580070d262b9401e81f1033e)) (q (ReplayFast.packedGroup 6 0x2b40268a410a1a26b40bc803d004a28fc2108a25002e14ca012ca33004a25bc3a2810100a201840394025946604040568479009a021c02887dd0ffa13ac30983d723ca00942838a3b095612040394061840602048e94051946601345208005006e021c0288a3f028202b4387806100c6191c1b28321071a0e64905803c80c3018430983d7009a04040568479010e014451f814110da1ee43ef844d018a00942838a3b238e00f4278807389d228e2031c0610c26013452080ad010e1c3c8eb8a3b0a0e26b40a3896e80a3018430980ad009a290438781010c9a28cc2c9847b010e01442d386f30dea20ea030c4eb147e04040a0896f015a28cc2108a25000a00dc299803d009a2904056810102f214344d6405190d620d443488550b2611ec34b403d945a006600291d9006d0016123801f23c20064123801f000a02440268a430b2e463c0284019848e001400c807900461774026806080330134123801f07860d6400c8073020628ac4b9842100810066123809700fa001400c80ab00c600f44ae4019848e007c1e18359012e01f41a3804d010a0064326818d028e020a00cc07d0c26023c1238018811f0134042808f0f0a1394054407d8d16166403e4097848e463c00f40858e221c34039408393560424101904a80ff005c190407d948616540144079811e01fc0554061820601fc4b94037809a27a40738019800a041200bc037002e00648e883a103ae07f200cc06102c6007c00c828480df008c02680290bba0102028c0cb13622944041803c807f4734028801100de00fa028c02b01d646b48738601208e259414b88d2807b11e403e40259ace040200fc01f007a009440180dc804b00f40418084803f014400f802500f2000a03ec5dd0221007e00f80d3016201446b7807988ea01be23c80dc80a301bc07484eb0112028c028803d0052020c0268079012e0324069870d20e6139403e406f8052028c01e847707ae01ba01ec9fd0226039c23d803d0d16034c05881ff003e35ba01ec099007a000a04cc11301ce11ec4fe408d80163fc40038fd280c702bc02680f10bba02d48f080c701aa11d42c9903d23b202c2026c3ab0a1e0394046804d00c502361d586e90d7a14141b882aa80c70eac07286e90d76142c282850f1b92047424e806304160c7c190808d223a369c1ad800101fa084400a809a811b018c0f0831f064244741988da706b60264046821101ce009c10340e58a161414287865f01ee03946e4811d093a03e207ec00101fa4b9a07ccdc900c6143c09686e3035608ac07c803b109a000497380ed01fb3fd472a40e58756143c02640d98002263c7b880458c22011206bc22b01d90286214853f094603944cb4093804235aa020c9930082024c547802906c62e9c06b820300520d841b18359142a2b5453485952095024e1e18a8e808302848ec8a8e803700840118011000600a430484451ee100460018041012608ac00180190d5e036c46f85390022068c43d847501d1004627292290022006c28680d91ad5024e46f853901ea008c11581e100321aac00180fd0822024c7108f7516ee1d9c3b687f3104a043a07ac4e500d603d2087c2c31ede135c46a41058bba008a07cc4c301f204140874099994e0264651410f864e00ac5b24105864e03e46e483270cca1b8c08280ed105a143c09683ff039603e422f84dd0d6904162ac85d081f7137441c40f98a0a03de1b89252808f011c4de4013808e004a07ac0471009021e02380868053011c01440f3808e09ba077c04703f103ae02381d081d3011c0f640e7808e06ba028c04700a1038602381b881b7011c46540d3808e06c2068c04701d5033e02381988193011c5e740c3808e1e1a01ec0470079030602380e8817f011c09940bd808e04ba05bc047025102ce02381208163011c2de40af808e0452056c047147902ae02389708153011c52440a3808e033a04bc047155902460238a4c811f011c05f4089808e260a03ec047154d01e60238aae80e7011c5274021804601cc46f8ccb00f2151422890451b2a33b40018db319aa306401081db011101e646f83df000501d60078075004601cc6658db880eb011c5878285035e000c022c609004500ce0238044803301d400c905b006501d607b8019a0b6005c00681ab1b920abc154830f04f6030c0ec84c511ca01f43f682cb00310036023800c8077011c01d40378f2a00da039c449000500de6b5803382a62d92011c0230f2a35ac0d5802380da34bc02c8f73011e008c7c88e8d00b208ac7ca8f731f6e38aa011c0591ee60f140118e2b00da34bc0198c23039e320c04b80371d1a05946b58fb711ee024403a80c51f2a127c25181b30a1e034409186ad0c363e34352926f01b601e40a5852b1efe2d8c0bd818100e5025e71580591ee63a340368d2f16a220c42518f7b01463e3202cc06d1d1a237c0de81f51f2238ac697803304321d9c3b7876900061c543958717242e11447bd402380b201b469780231f2210540014023808e01b46978f5b1d1a098c04b8e2b0456156c7ca917b0d16008c5748f8c812f01640368d2f1ee6023e208800280b338ac0368d2f1eb606147468263011e01647c8828515023adc3b68f7b0f5a413c1918350812301b46978f731ad6047403a405980da34bc1318e2b030a08ac7ca91fd0336129402980591f1a) (q (ReplayFast.packedGroup 6 0x74003831f05d2013401680351aa20c02005c00902a2001446f818f001600ac017827b003a2374022803f01ea009a005c8df0001002600288df00750016004828506c2001401580230042332c00680a280130024002802b244a002c18889c5033a0a9c4bd80ec80170024912803c80134114002802b0012049403380ec8013033403b827d00ca047c154827d000a000c3ad855f06420e6418e80250c7a0122002c015002200040d280308007007c00b800300560064014800900821c3c00788df00360d942c4868b045600e4009831d0732274c25386270d6618b4314800b0d1e001426c84af0065003e001802b001e0d9403a400f800600ac00d8365050a01dc135400386ca000c01788df09d201ac00e400380060a1403b82ae80070e64142804700ca045c007819d09d200dc02180d680030004001404980960bd4024404784fa007a006c047021a042c006400580b60012026c2b100a1012e02a80048003000437340498562278a023c001199901164388004807f00040ab403b8002025201ad1af000900c60008e82805b17cc0024027856202fa011c001177900860008c34803b0004457401b80023a0200cc0011c05004e0008e8e801b0004669400b9d12000600f80170002012400680a50639000600b80190002012411580131af2002c6b8840f00290066009801900620072009c017002608ac00d801480270064006831f000e004c13a82a90732262c6e440138026005200dc00b0002104c208903c8027003418f80070016006420985b68017000401180190092356401a824704261dac3c6800d0016012c003831f0456009a005c019009200046ac802306ca376c083800b045609d40f08f0110ce004c2da837f1721002e0008023003201246ac8035048e084c3b5878d004d000600b80490002006c00580310042285c22280b9005a00641b28247009200ec47b849f0946186c1f08d6c807708ac07680f30986079c4694021888a33d2000c01b048e012400c804f112e1da438b8001004208ac6ab8be51a9e00fc4ca40218062002a00dc01b0016012400c8021006208ac13f84450a7e000c72e80b900f601a4050858501e603ec4694031801a00c2010c0210037002c006801b045600c6003831e8037091c0248019009e225c3b5878d00363dc4013c019048e012403d800101b2265408681e48037091c0248019009e225c3b5878d0032091c024801b00f600044ca810d00b90076024804c8017007422584450015007600c801d00320d846d88049000233fc30780a28043104c00a401d8892000200cc0171996237c024801d003233ec02c8361118a13049888027008d006600e80191996012446f8cdf1a5a0d849888d6f0216028a00ccccb003a01241b080210c16231402380a300321304013c0e9028e022200cc01919e90076665804906b60d941b0801d00b20abc01884c1004e23146d1803f00ad00c600e8059006200ec022810711be012413f835b06ca0d8426088c51b46015c0518231045e411c30883fd1c5901161b0859100160114051403b86220e3401d86c906b60d941b083471bfe37e42608451094a02344628da300ae46b4068403b820e091c01a82130ed61e34154839924aa0ac41704031803a016446f83611b1e041c01880a2803b00ec024801d11be0d840c481071b4602742ee80a280770d8401d860b0146041c086800a8077012400e402791be40f2006c00d003d007646f801a801b003466582af001a237c0248390801b0034123801e801b007c013835b00a617cc347800d055e017c13a91af060e07841b283050092036c1808123003a43dc08e81b30076000c06f800100562d043d4405f803e014c2f9804900a60a14183855f04fe0c140068909054e2c54431805480b7077c33f81d50d05014e00f8015004e0d941b0835b05d201240298049132a03b2029c5890022014605b80b30182027c4eb80bc807308ac03f4027803e0124142822b00fe003600b830b004e001c0068015805601ba006c049002a091c587800d0021005602880530072005400640398092004200ac3a100a2009c0298227054601840f082e900920e641d4805b00be005446e803880bf0124008804f042e1db441280c5023a017c024822d10e203fc11b86272512036a030c05b0001017e06780e101de2f543da875701c2038c425405b874211d423b80a280a701242af828501da088c82789cb05ee0512028c04904f6007a013c3030092009c1238b0f001a35aa013c02700a201240268d9d03c20f5c008841100161e0408385ae804f009c028c02b0125009e0008049004e00fc1bd8602809b022c852404980a2012402687ff003e09cc017811f0352324490d805300e2149c10a87670ee6332c1548b91075e418401d82b112ae002c114828c80af02dc06080b301c2033c95e80be80a3013400f802f023e01b4139802b0176019c0928de91b9a2e42026c05b005e00f603b82af075201340178077116a00f41e180511b3a038c0cb8ab1127e0e8c02f80c280a3007c017917100ee029a01ec4e9003e010c03b807b012500de18e85a315ae1fba012c2a9162a157c18e85f50c7a051419c8056803f473400f40198c923342002c019009a0404056805108f2009451f80050c2648544b78a330b2602041eb841d095a1ff43ea400592de28cc00280370202) (ReplayFast.packedGroup 1 0x3e005c002822b0006001406d88df0b120544004800b04f209d41ad80010056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34104 : (runProg 6 (evenMask 217) (s34104,get4 s34104 0) p34104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h76 h82 h86 h88 h90 h100 h102 h108 h110 h112 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u104 := (R u112 (R u110 (R u108 Z2491 108) 110) 112)
  have u128 := (R u112 (R u110 (R u108 Z2492 108) 110) 112)
  have u80 := (R u112 (R u110 (R u108 Z2493 108) 110) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34104 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7740,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z5261 u32 32),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z6338,Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R Z7037 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z159,Z4022,Z159,Z159⟩,⟨(R Z1020 u82 82),Z5700,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2084,(R Z6563 u118 118),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,Z4751,Z353,Z353⟩,⟨Z1287,Z5879,Z1287,Z1287⟩,⟨(R Z2347 u111 111),(R (R Z6750 u82 82) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3254 127),(R Z7360 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z576,(R (R Z5007 u32 32) u76 76),Z576,Z576⟩,⟨Z1483,(R Z6102 u82 82),Z1483,Z1483⟩,⟨(R u113 Z2634 113),(R Z6887 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7545 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3771,(R Z7781 u104 104),(R u65 Z27 65)⟩,⟨Z934,Z5297,Z934,Z934⟩,⟨(R u38 Z1873 38),(R Z6391 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128),(R Z7085 u88 88),(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z194,(R Z4116 u76 76),Z194,Z194⟩,⟨Z1075,(R Z5736 u32 32),Z1075,Z1075⟩,⟨Z2144,Z6618,Z2144,Z2144⟩,⟨(R u108 Z3100 108),(R (R Z7236 u82 82) u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4831,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5963 u82 82),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u49 Z2518 49),(R Z6794 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z7408 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z646 79),(R Z5049 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6147,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2671,(R Z6911 u82 82),Z2671,Z2671⟩,⟨Z3574,Z7609,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R (R Z7832 u104 104) u118 118),(R u1 Z44 1)⟩,⟨Z966,(R Z5463 u32 32),Z966,Z966⟩,⟨(R u38 Z1931 38),Z6446,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2956 113),Z7117,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4522 u32 32),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1148,(R Z5772 u100 100),Z1148,Z1148⟩,⟨(R u110 (R u108 Z2173 108) 110),(R Z6666 u118 118),(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R u127 Z3154 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,Z4880,Z459,Z459⟩,⟨Z1390,Z6006,Z1390,Z1390⟩,⟨(R u113 Z2540 113),Z6826,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z7473 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z693 u46 46),(R Z5147 u32 32),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6202 u82 82),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2700,Z6972,Z2700,Z2700⟩,⟨Z3637,Z7651,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z983,(R Z5606 u32 32),Z983,Z983⟩,⟨(R (R Z2025 u104 104) u111 111),Z6510,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u90 Z3001 90),(R Z7157 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4564 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5825,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u108 Z2225 108),(R Z6729 u118 118),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3201 u46 46),(R Z7314 u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z512,(R Z4913 u76 76),Z512,Z512⟩,⟨(R u90 Z1431 90),Z6058,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2594,Z6850,Z2594,Z2594⟩,⟨Z3464,(R (R Z7515 u88 88) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z727 15),(R Z5212 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6254,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2806,Z7006,Z2806,Z2806⟩,⟨Z3680,Z7694,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R Z7748 u104 104),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5267 u32 32),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1824,(R Z6354 u88 88),Z1824,Z1824⟩,⟨Z2871,(R Z7047 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z164,(R Z4072 u76 76),Z164,Z164⟩,⟨Z1037,(R (R Z5712 u32 32) u100 100),Z1037,Z1037⟩,⟨Z2107,(R Z6574 u104 104),Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z366,Z4762,Z366,Z366⟩,⟨(R u90 Z1320 90),(R Z5899 u88 88),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u110 Z2380 110),(R (R Z6757 u82 82) u104 104),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3261 127),Z7374,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5014 u76 76) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1497,(R Z6114 u88 88),Z1497,Z1497⟩,⟨Z2647,Z6893,Z2647,Z2647⟩,⟨Z3545,(R (R Z7551 u88 88) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R Z7796 u118 118),(R u65 Z31 65)⟩,⟨Z940,Z5440,Z940,Z940⟩,⟨(R u38 Z1881 38),(R Z6398 u88 88),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u49 Z2914 49),(R Z7092 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4214 u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5741 u32 32),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6626,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u108 Z3111 108),(R (R Z7241 u82 82) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4852 u32 32),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R Z5974 u88 88),Z1355,Z1355⟩,⟨(R u113 Z2527 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,Z7420,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z657 79),Z5070,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6163 u118 118),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2680,(R Z6925 u104 104),Z2680,Z2680⟩,⟨Z3579,(R (R Z7616 u104 104) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z5496,Z971,Z971⟩,⟨(R u38 Z1940 38),Z6458,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2968,Z7128,Z2968,Z2968⟩⟩,⟨⟨(R u38 Z262 38),(R Z4528 u32 32),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1155,(R Z5778 u100 100),Z1155,Z1155⟩,⟨(R u108 Z2177 108),(R Z6703 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3166 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z474,Z4886,Z474,Z474⟩,⟨Z1402,(R Z6022 u118 118),Z1402,Z1402⟩,⟨(R u49 Z2544 49),Z6830,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3436,(R Z7495 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R Z697 u46 46),(R Z5154 u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6211 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2717 49),(R Z6980 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3644,Z7659,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z987,(R Z5616 u100 100),Z987,Z987⟩,⟨(R u38 Z2031 38),Z6534,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u90 Z3007 90),(R Z7176 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z318 15),Z4668,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,Z5830,Z1235,Z1235⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6735,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R (R Z3225 u118 118) u128 128),Z7322,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4927 u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1445 u76 76),Z6067,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2598 49),(R Z6856 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R Z7522 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z734 15),Z5221,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1770,Z6270,Z1770,Z1770⟩,⟨(R u63 Z2820 63),Z7013,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3686,(R Z7705 u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R Z7766 u118 118),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5272 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1831,(R Z6366 u88 88),Z1831,Z1831⟩,⟨Z2878,(R Z7054 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z173,(R (R Z4084 u76 76) u100 100),Z173,Z173⟩,⟨(R Z1046 u22 22),(R Z5725 u32 32),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,Z6591,Z2121,Z2121⟩,⟨Z3082,(R Z7219 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z376,Z4776,Z376,Z376⟩,⟨(R u90 Z1327 90),Z5931,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u110 (R Z2399 u102 102) 110),(R Z6765 u88 88),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u63 Z3269 63),(R Z7382 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5019 u76 76) u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),Z6130,(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨Z2657,Z6900,Z2657,Z2657⟩,⟨Z3550,(R (R Z7564 u88 88) u118 118),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R Z7802 u104 104),(R u1 Z36 1)⟩,⟨Z950,Z5451,Z950,Z950⟩,⟨(R Z1918 u102 102),Z6411,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2927 49),Z7101,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z218,(R Z4426 u32 32),Z218,Z218⟩,⟨Z1129,(R Z5752 u32 32),Z1129,Z1129⟩,⟨(R u108 Z2164 108),(R Z6642 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3119 u128 128),(R (R Z7250 u82 82) u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4858 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5986,Z1369,Z1369⟩,⟨(R u113 Z2531 113),(R Z6805 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z7427 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z669,Z5100,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6178 u82 82) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2688,(R Z6949 u88 88),Z2688,Z2688⟩,⟨Z3591,Z7631,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3858,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z975,Z5508,Z975,Z975⟩,⟨Z1978,Z6470,Z1978,Z1978⟩,⟨(R Z2987 u26 26),(R Z7138 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4543 u32 32),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1177 u88 88),(R Z5786 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨Z3184,(R (R Z7290 u82 82) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R Z484 u26 26),Z4892,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6031,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u49 Z2548 49),Z6840,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R Z7502 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u110 Z706 110),Z5167,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6226 u82 82) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6990 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,(R Z7670 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R Z5655 u32 32),Z992,Z992⟩,⟨Z2037,(R Z6541 u104 104),Z2037,Z2037⟩,⟨(R u63 Z3023 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4740 u32 32) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1260 u26 26),Z5845,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2318 u46 46),Z6739,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3236 63),Z7333,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4963 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R Z6075 u104 104),Z1464,Z1464⟩,⟨(R u49 Z2610 49),(R (R Z6867 u104 104) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7528 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z747 79),Z5242,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,(R Z6294 u88 88),Z1789,Z1789⟩,⟨(R u127 Z2834 127),(R Z7019 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3696,(R (R Z7716 u104 104) u118 118),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7774 u118 118),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),Z5287,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1840 u44 44),(R (R Z6374 u88 88) u104 104),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2884,(R Z7068 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R Z190 u100 100),(R Z4096 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 Z1053 86),(R Z5730 u32 32),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2131,(R Z6602 u104 104),Z2131,Z2131⟩,⟨(R Z3094 u44 44),(R Z7228 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4810,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5955,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u49 Z2509 49),(R Z6772 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R Z7401 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z630 15),(R Z5031 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6139,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2667,(R Z6906 u82 82),Z2667,Z2667⟩,⟨Z3559,(R Z7590 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R (R Z7821 u104 104) u118 118),(R u1 Z40 1)⟩,⟨Z961,(R Z5458 u32 32),Z961,Z961⟩,⟨(R u38 Z1925 38),(R Z6423 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2946 113),(R Z7111 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4472 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1135,(R Z5765 u100 100),Z1135,Z1135⟩,⟨(R u110 Z2168 110),(R Z6650 u104 104),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u63 Z3140 63),(R Z7256 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4865 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,Z5995,Z1382,Z1382⟩,⟨(R u113 Z2535 113),Z6817,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z7452,Z3412,Z3412⟩⟩,⟨⟨Z682,(R Z5141 u32 32),Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6190 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2696 u100 100),(R Z6956 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3613,(R Z7645 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,(R Z5601 u32 32),Z979,Z979⟩,⟨Z2016,Z6494,Z2016,Z2016⟩,⟨(R Z2991 u26 26),(R Z7150 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4550 u32 32),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1188,Z5818,Z1188,Z1188⟩,⟨(R u108 Z2218 108),Z6721,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3192,(R Z7308 u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u90 Z502 90),Z4901,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1421 90),Z6042,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2569 113),(R Z6846 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R Z7509 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u110 Z716 110),Z5184,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1736,(R Z6238 u88 88),Z1736,Z1736⟩,⟨(R u38 Z2756 38),Z6998,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3656,(R Z7685 u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z147,Z3885,Z147,Z147⟩,⟨Z1016,(R Z5661 u32 32),Z1016,Z1016⟩,⟨(R u38 Z2046 38),Z6547,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3037 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4746 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1267 90),Z5861,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u110 Z2328 110),Z6745,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3241 63),Z7354,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5002 u32 32) u76 76) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1471,(R Z6094 u118 118),Z1471,Z1471⟩,⟨(R u113 Z2623 113),(R Z6881 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R Z7536 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z752 79),(R Z5248 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),Z6314,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2846 127),(R Z7025 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3704,(R Z7734 u104 104),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R Z7741 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z5262 u32 32),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1819,(R Z6342 u118 118),Z1819,Z1819⟩,⟨Z2855,(R (R Z7039 u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z160,(R Z4062 u76 76),Z160,Z160⟩,⟨(R Z1021 u88 88),(R (R Z5709 u32 32) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2086,Z6566,Z2086,Z2086⟩,⟨(R u127 Z3057 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z356,Z4753,Z356,Z356⟩,⟨(R u90 Z1315 90),Z5883,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 (R u110 Z2375 110) 112),(R Z6752 u82 82),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨(R u127 Z3256 127),Z7364,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z577,(R (R Z5009 u32 32) u76 76),Z577,Z577⟩,⟨Z1490,Z6106,Z1490,Z1490⟩,⟨(R u113 Z2635 113),Z6889,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R (R Z7546 u88 88) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3773,Z7784,(R u65 Z28 65)⟩,⟨Z935,Z5311,Z935,Z935⟩,⟨(R u38 Z1874 38),(R (R Z6393 u88 88) u118 118),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),(R Z7087 u88 88),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4146 u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1110 86),(R Z5737 u32 32),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2145,Z6619,Z2145,Z2145⟩,⟨(R u108 Z3105 108),(R Z7237 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z406,(R Z4838 u32 32),Z406,Z406⟩,⟨Z1341,Z5966,Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R Z6795 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3347,(R (R Z7409 u88 88) u118 118),Z3347,Z3347⟩⟩,⟨⟨(R u79 Z647 79),(R Z5062 u32 32),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),Z6158,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2672,(R Z6914 u82 82),Z2672,Z2672⟩,⟨Z3575,Z7611,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R Z7840 u118 118),(R u1 Z45 1)⟩,⟨Z967,(R Z5471 u100 100),Z967,Z967⟩,⟨(R u38 Z1934 38),Z6450,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2958 113),Z7118,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4524 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1151,(R Z5774 u100 100),Z1151,Z1151⟩,⟨(R u110 (R u108 Z2174 108) 110),(R Z6667 u118 118),(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R u127 Z3162 127),(R Z7269 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z463,Z4882,Z463,Z463⟩,⟨Z1392,Z6007,Z1392,Z1392⟩,⟨Z2541,(R Z6827 u118 118),Z2541,Z2541⟩,⟨Z3432,(R Z7486 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R Z694 u46 46),(R Z5149 u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z6206 u82 82) u104 104),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2701 49),Z6973,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3639,(R Z7653 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,(R Z5607 u32 32),Z984,Z984⟩,⟨(R (R Z2027 u104 104) u111 111),Z6522,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3002,(R Z7170 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z314 15),(R Z4578 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5826,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R Z2241 u111 111),Z6730,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u110 Z3209 110),(R Z7317 u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4922 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1433 90),Z6062,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2595 49),Z6853,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R Z7516 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),Z5215,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1762 u100 100),Z6262,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2811 63),Z7008,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3682,(R Z7695 u118 118),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R Z7751 u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5269 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1825,(R Z6358 u88 88),Z1825,Z1825⟩,⟨Z2872,(R Z7050 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z165,(R (R Z4078 u32 32) u76 76),Z165,Z165⟩,⟨Z1038,(R (R Z5714 u32 32) u100 100),Z1038,Z1038⟩,⟨Z2108,(R Z6575 u104 104),Z2108,Z2108⟩,⟨Z3071,(R (R Z7212 u82 82) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z369,Z4763,Z369,Z369⟩,⟨(R u90 Z1321 90),Z5903,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u112 (R u110 Z2386 110) 112),(R Z6761 u82 82),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7375 u118 118),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5015 u76 76) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1499,Z6118,Z1499,Z1499⟩,⟨Z2652,(R Z6894 u104 104),Z2652,Z2652⟩,⟨Z3546,(R Z7554 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R Z7797 u104 104),(R u65 Z32 65)⟩,⟨Z941,Z5442,Z941,Z941⟩,⟨Z1897,Z6402,Z1897,Z1897⟩,⟨(R u49 Z2917 49),(R (R Z7093 u88 88) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4326 u32 32),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5742 u32 32),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6630 u104 104),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3112,(R (R Z7246 u82 82) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z426 1),(R Z4853 u32 32),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,Z5978,Z1356,Z1356⟩,⟨(R u113 Z2528 113),(R Z6800 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z7422,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),Z5089,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6166,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2682,(R Z6930 u118 118),Z2682,Z2682⟩,⟨Z3582,(R Z7617 u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z972,Z5501,Z972,Z972⟩,⟨(R u38 Z1943 38),Z6459,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2971,(R Z7130 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R Z268 u22 22),(R Z4530 u32 32),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1167,(R Z5780 u100 100),Z1167,Z1167⟩,⟨(R u108 Z2178 108),Z6706,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3175,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z480 u26 26),Z4887,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1403,(R Z6023 u118 118),Z1403,Z1403⟩,⟨(R u49 Z2545 49),(R Z6832 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R Z7498 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z702,(R Z5155 u100 100),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6222 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6981,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3645,(R Z7660 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,Z5644,Z988,Z988⟩,⟨(R u38 Z2033 38),Z6535,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u90 Z3009 90),(R Z7177 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4698,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1248,Z5831,Z1248,Z1248⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6736,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u63 Z3233 63),(R Z7325 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4929 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨(R u49 Z2607 49),(R Z6861 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3491,(R Z7523 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z737 15),(R Z5236 u32 32),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1786,Z6282,Z1786,Z1786⟩,⟨(R u63 Z2824 63),(R Z7014 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3688,(R Z7710 u118 118),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z7767,(R u65 Z20 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5274 u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1834,(R Z6367 u88 88),Z1834,Z1834⟩,⟨Z2880,Z7058,Z2880,Z2880⟩⟩,⟨⟨Z179,(R Z4090 u76 76),Z179,Z179⟩,⟨(R Z1048 u22 22),(R Z5726 u32 32),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2122,(R Z6594 u118 118),Z2122,Z2122⟩,⟨Z3084,(R (R Z7220 u82 82) u104 104),Z3084,Z3084⟩⟩,⟨⟨Z377,Z4777,Z377,Z377⟩,⟨(R u90 Z1330 90),Z5943,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6767,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z7385,Z3317,Z3317⟩⟩,⟨⟨Z618,(R (R Z5020 u76 76) u100 100),Z618,Z618⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z6131,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨Z2664,(R Z6901 u82 82),Z2664,Z2664⟩,⟨Z3553,(R Z7565 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R Z7806 u118 118),(R u1 Z37 1)⟩,⟨Z951,(R (R Z5454 u32 32) u100 100),Z951,Z951⟩,⟨(R Z1919 u102 102),Z6414,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),Z7104,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4428 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R Z5761 u100 100),Z1130,Z1130⟩,⟨(R u108 Z2165 108),(R Z6643 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3125 63),(R Z7251 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4860 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,Z5990,Z1371,Z1371⟩,⟨(R u113 Z2532 113),Z6810,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,(R Z7446 u104 104),Z3393,Z3393⟩⟩,⟨⟨Z671,(R Z5116 u32 32),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2691,(R Z6950 u88 88),Z2691,Z2691⟩,⟨Z3593,(R Z7632 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z976,(R Z5587 u32 32),Z976,Z976⟩,⟨Z2001,Z6482,Z2001,Z2001⟩,⟨(R Z2988 u26 26),Z7142,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4544 u32 32),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1179 u88 88),(R Z5787 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6714 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3186,(R Z7291 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R Z485 u26 26),Z4893,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z6034 u82 82),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u49 Z2549 49),(R Z6841 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,(R Z7503 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u110 Z707 110),Z5169,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6227 u82 82) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6992,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3652,(R (R Z7671 u104 104) u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1004,(R Z5656 u32 32),Z1004,Z1004⟩,⟨Z2040,(R Z6542 u104 104),Z2040,Z2040⟩,⟨(R u63 Z3024 63),(R Z7185 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4741 u76 76) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1262 90),Z5850,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2319 u46 46),Z6740,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3237 63),(R Z7336 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4965 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,Z6078,Z1465,Z1465⟩,⟨Z2619,(R Z6868 u104 104),Z2619,Z2619⟩,⟨Z3498,(R (R Z7529 u88 88) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z748 79),Z5244,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,Z6298,Z1791,Z1791⟩,⟨(R u127 Z2837 127),(R (R Z7020 u104 104) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,(R Z7717 u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7776 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z5289,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1843 u44 44),(R (R Z6375 u88 88) u104 104),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2885,Z7072,Z2885,Z2885⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4098 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R Z5731 u32 32),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2133,(R Z6603 u104 104),Z2133,Z2133⟩,⟨(R Z3095 u44 44),(R Z7229 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4811,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u90 Z1337 90),Z5958,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u49 Z2511 49),Z6776,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z7402 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z633 15),(R Z5037 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u90 Z1532 90),(R Z6142 u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2668,(R Z6907 u82 82),Z2668,Z2668⟩,⟨Z3560,Z7596,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R Z7822 u104 104),(R u1 Z41 1)⟩,⟨Z963,(R Z5459 u32 32),Z963,Z963⟩,⟨(R u38 Z1927 38),Z6426,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2947 113),Z7112,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4514 u32 32) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1136,(R Z5768 u100 100),Z1136,Z1136⟩,⟨(R u110 Z2169 110),(R Z6651 u104 104),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3151 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4866 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1387,Z5998,Z1387,Z1387⟩,⟨(R u113 Z2536 113),Z6819,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3413,(R Z7454 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z683,(R Z5142 u32 32),Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2697 u100 100),(R (R Z6957 u88 88) u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3620,Z7646,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R Z5602 u32 32),Z980,Z980⟩,⟨Z2019,Z6495,Z2019,Z2019⟩,⟨Z2992,(R Z7152 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z300,(R Z4551 u32 32),Z300,Z300⟩,⟨Z1189,Z5820,Z1189,Z1189⟩,⟨(R u108 Z2219 108),Z6722,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3195,(R Z7310 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z504 90),Z4902,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1422 90),(R Z6046 u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2570 113),Z6847,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R (R Z7510 u88 88) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u110 Z717 110),Z5209,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1758,Z6242,Z1758,Z1758⟩,⟨(R u38 Z2761 38),(R Z6999 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3661,Z7688,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z149,Z3886,Z149,Z149⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5662 u32 32),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2049,Z6558,Z2049,Z2049⟩,⟨(R u127 Z3045 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4748 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1268 90),Z5866,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u110 Z2329 110),(R Z6746 u118 118),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3242 63),(R Z7355 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z567,(R (R Z5004 u32 32) u76 76),Z567,Z567⟩,⟨Z1478,(R Z6095 u118 118),Z1478,Z1478⟩,⟨(R u113 Z2624 113),Z6882,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3514,(R (R Z7537 u88 88) u118 118),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z754 79),Z5255,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),Z6318,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2847 127),(R Z7034 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3706,Z7735,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7745,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5265 u32 32),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1821,Z6346,Z1821,Z1821⟩,⟨Z2859,(R Z7043 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z161,(R Z4064 u76 76),Z161,Z161⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5710 u32 32) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2104,Z6567,Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z359,(R Z4757 u32 32),Z359,Z359⟩,⟨(R u90 Z1317 90),Z5891,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 (R u110 Z2377 110) 112),(R Z6754 u82 82),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R u127 Z3257 127),Z7367,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,(R (R Z5010 u32 32) u76 76),Z579,Z579⟩,⟨Z1495,Z6107,Z1495,Z1495⟩,⟨(R u113 Z2636 113),Z6890,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3540,(R (R Z7549 u88 88) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7794 u118 118),(R u65 Z29 65)⟩,⟨Z938,(R Z5432 u32 32),Z938,Z938⟩,⟨(R u38 Z1879 38),(R (R Z6394 u88 88) u118 118),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u118 118) u128 128),(R (R Z7088 u88 88) u104 104),(R (R (R (R Z2911 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4148 u32 32),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5738 u32 32),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2146,(R Z6622 u118 118),Z2146,Z2146⟩,⟨Z3106,(R Z7239 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4849 u32 32) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1343,Z5967,Z1343,Z1343⟩,⟨(R u113 Z2525 113),(R Z6796 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z7413,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z648 79),(R Z5063 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1539 90),Z6159,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2673,(R (R Z6915 u82 82) u118 118),Z2673,Z2673⟩,⟨Z3577,(R Z7612 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R Z7852 u118 118),(R u65 Z62 65)⟩,⟨Z969,Z5486,Z969,Z969⟩,⟨(R u38 Z1936 38),Z6454,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2961,(R Z7121 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z247,(R Z4526 u32 32),Z247,Z247⟩,⟨Z1153,(R Z5776 u100 100),Z1153,Z1153⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6670,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R u127 Z3164 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z470,Z4883,Z470,Z470⟩,⟨Z1393,Z6018,Z1393,Z1393⟩,⟨(R u49 Z2542 49),Z6828,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,(R Z7491 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z695 u46 46),(R Z5151 u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6207 u82 82) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6974,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7657,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R Z5612 u100 100),Z985,Z985⟩,⟨(R (R Z2028 u104 104) u111 111),Z6523,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u90 Z3004 90),(R Z7172 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4584 u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1205 u22 22),Z5827,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6731 u82 82),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u110 Z3213 110),(R (R Z7318 u88 88) u118 118),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4924 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1435 90),Z6063,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2596 49),(R Z6854 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R Z7519 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z730 15),Z5219,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1763 u102 102),(R Z6266 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2814 63),(R Z7009 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3683,(R Z7698 u104 104),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R (R Z7752 u104 104) u118 118),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5270 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1828,(R Z6362 u88 88),Z1828,Z1828⟩,⟨Z2874,(R (R Z7051 u82 82) u118 118),Z2874,Z2874⟩⟩,⟨⟨Z166,(R (R Z4080 u32 32) u76 76),Z166,Z166⟩,⟨(R Z1044 u22 22),(R (R Z5715 u32 32) u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2109,Z6578,Z2109,Z2109⟩,⟨Z3073,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3073,Z3073⟩⟩,⟨⟨Z372,(R Z4773 u32 32),Z372,Z372⟩,⟨(R u90 Z1324 90),Z5907,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u112 (R u110 Z2387 110) 112),(R (R Z6762 u82 82) u118 118),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,⟨(R u63 Z3265 63),(R Z7380 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5016 u76 76) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1500,Z6122,Z1500,Z1500⟩,⟨Z2655,Z6898,Z2655,Z2655⟩,⟨Z3547,(R (R Z7555 u88 88) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7800 u104 104),(R u65 Z34 65)⟩,⟨Z948,(R Z5443 u32 32),Z948,Z948⟩,⟨Z1911,Z6406,Z1911,Z1911⟩,⟨(R u49 Z2920 49),(R Z7094 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4327 u32 32),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5750 u32 32),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6631 u104 104),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u108 Z3113 108),(R Z7248 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4856 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,Z5979,Z1364,Z1364⟩,⟨(R u113 Z2529 113),(R Z6803 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3366,Z7424,Z3366,Z3366⟩⟩,⟨⟨(R u79 Z659 79),(R Z5091 u32 32),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),(R Z6170 u82 82),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2684,(R Z6939 u104 104),Z2684,Z2684⟩,⟨Z3585,Z7622,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,Z5506,Z973,Z973⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6466 u104 104),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2977,Z7134,Z2977,Z2977⟩⟩,⟨⟨Z275,(R Z4532 u32 32),Z275,Z275⟩,⟨Z1168,(R Z5781 u100 100),Z1168,Z1168⟩,⟨(R u110 Z2180 110),(R Z6710 u118 118),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3177,(R (R Z7277 u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z482 u26 26),Z4888,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1404,Z6026,Z1404,Z1404⟩,⟨(R u49 Z2546 49),Z6836,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R (R Z7499 u88 88) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z703,Z5165,Z703,Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6223 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z6982,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3647,(R Z7665 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,Z5645,Z989,Z989⟩,⟨(R u38 Z2034 38),Z6538,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u90 Z3010 90),(R Z7178 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4701,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1256 u26 26),Z5840,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6737,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3234 63),Z7329,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4930 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z6071,Z1452,Z1452⟩,⟨(R u49 Z2608 49),(R Z6863 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3493,(R (R Z7524 u88 88) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z738 15),(R Z5237 u100 100),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1787,(R Z6286 u118 118),Z1787,Z1787⟩,⟨(R u63 Z2826 63),Z7015,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3690,(R Z7712 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7768 u118 118),(R u65 Z21 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5276 u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1837,(R Z6370 u88 88),Z1837,Z1837⟩,⟨Z2882,(R Z7061 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R Z188 u76 76),(R Z4092 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1051 86),(R Z5727 u32 32),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2125,(R Z6595 u118 118),Z2125,Z2125⟩,⟨Z3086,(R (R Z7225 u82 82) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z379,Z4781,Z379,Z379⟩,⟨(R u90 Z1333 90),(R Z5947 u118 118),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6769,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7386 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z621 15),(R Z5029 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),Z6134,(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨Z2665,(R (R Z6903 u82 82) u88 88),Z2665,Z2665⟩,⟨Z3555,(R (R Z7566 u88 88) u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R Z7815 u118 118),(R u1 Z38 1)⟩,⟨Z952,(R Z5456 u32 32),Z952,Z952⟩,⟨(R Z1920 u102 102),Z6418,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),Z7106,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4444,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1132,(R Z5762 u100 100),Z1132,Z1132⟩,⟨(R u108 Z2166 108),(R (R Z6646 u104 104) u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3127 63),(R Z7254 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4861 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5991,Z1375,Z1375⟩,⟨(R u113 Z2533 113),(R Z6811 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7447,Z3395,Z3395⟩⟩,⟨⟨Z676,(R (R Z5138 u32 32) u100 100),Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6183 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2694 u100 100),(R Z6951 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3595,Z7643,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z977,(R (R Z5598 u32 32) u100 100),Z977,Z977⟩,⟨Z2002,(R Z6486 u118 118),Z2002,Z2002⟩,⟨(R Z2989 u26 26),(R Z7143 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4546 u32 32),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1180 u88 88),(R Z5788 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6717 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3188,(R (R Z7292 u82 82) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u90 Z491 90),Z4895,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1418 u26 26),(R Z6035 u82 82),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2550 49),Z6842,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R (R Z7505 u88 88) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z714,Z5170,Z714,Z714⟩,⟨Z1712,(R Z6230 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2745 113),Z6993,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3653,Z7675,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1005,(R Z5657 u32 32),Z1005,Z1005⟩,⟨(R u38 Z2042 38),(R Z6543 u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z3025 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4744 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1264 90),Z5854,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u110 Z2326 110),(R Z6741 u104 104),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3238 63),Z7340,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4980 u32 32) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1469,Z6079,Z1469,Z1469⟩,⟨(R u113 Z2621 113),Z6871,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,(R Z7530 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z749 79),Z5245,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z6302,Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R Z7021 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3699,(R Z7730 u118 118),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R Z7779 u104 104),(R u65 Z25 65)⟩,⟨Z917,Z5293,Z917,Z917⟩,⟨(R Z1844 u44 44),(R Z6378 u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),(R Z7075 u104 104),(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4100 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R Z5733 u32 32),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2134,Z6606,Z2134,Z2134⟩,⟨(R Z3096 u44 44),(R (R Z7231 u82 82) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4812,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5959,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2514 49),Z6778,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R (R Z7404 u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z634 15),(R Z5044 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1533 90),(R Z6143 u104 104),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2669,(R Z6908 u82 82),Z2669,Z2669⟩,⟨Z3561,Z7597,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R (R Z7830 u104 104) u118 118),(R u1 Z42 1)⟩,⟨Z964,(R Z5461 u32 32),Z964,Z964⟩,⟨(R u38 Z1928 38),Z6438,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2953 113),Z7115,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4515 u32 32) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,(R Z5769 u100 100),Z1141,Z1141⟩,⟨Z2171,Z6662,Z2171,Z2171⟩,⟨(R u127 Z3152 127),(R Z7262 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4867 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z6002 u104 104),Z1388,Z1388⟩,⟨(R u113 Z2537 113),Z6820,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z7471 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z688,(R Z5145 u32 32),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6195 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2698 u100 100),(R Z6964 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3632,Z7649,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z981,(R Z5603 u32 32),Z981,Z981⟩,⟨Z2022,(R Z6506 u104 104),Z2022,Z2022⟩,⟨(R u90 Z2995 90),(R Z7155 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4552 u32 32),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1192,Z5821,Z1192,Z1192⟩,⟨(R u108 Z2223 108),(R Z6724 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3198 u46 46),(R Z7311 u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4906 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1424 90),Z6050,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2575 113),Z6848,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3462,(R Z7511 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R Z718 u80 80),Z5210,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6246,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u38 Z2767 38),Z7000,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3672,Z7689,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z150,(R Z4006 u32 32),Z150,Z150⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5669 u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2055 u48 48),Z6559,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u127 Z3049 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4749 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1271 90),Z5867,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u110 Z2330 110),Z6747,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3247 63),Z7356,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z568,(R (R Z5005 u32 32) u76 76),Z568,Z568⟩,⟨Z1479,Z6098,Z1479,Z1479⟩,⟨(R u113 Z2632 113),(R Z6883 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R (R Z7539 u88 88) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z5258 u32 32) u100 100),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1814 u100 100),(R Z6322 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),Z7035,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3708,Z7738,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,(R Z7746 u118 118),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5266 u32 32),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,(R Z6350 u88 88),Z1822,Z1822⟩,⟨Z2860,(R (R Z7046 u82 82) u104 104),Z2860,Z2860⟩⟩,⟨⟨Z162,(R Z4070 u76 76),Z162,Z162⟩,⟨Z1023,(R (R Z5711 u32 32) u100 100),Z1023,Z1023⟩,⟨Z2105,Z6570,Z2105,Z2105⟩,⟨(R u127 Z3062 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z365,Z4760,Z365,Z365⟩,⟨(R u90 Z1318 90),Z5895,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z6755 u82 82),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨(R u127 Z3259 127),(R Z7370 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z586,(R (R Z5011 u32 32) u76 76),Z586,Z586⟩,⟨Z1496,Z6110,Z1496,Z1496⟩,⟨Z2645,Z6892,Z2645,Z2645⟩,⟨Z3543,(R (R (R Z7550 u88 88) u104 104) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z7795,(R u65 Z30 65)⟩,⟨Z939,Z5436,Z939,Z939⟩,⟨(R u38 Z1880 38),(R (R Z6395 u88 88) u118 118),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2912,(R Z7089 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z206 1),Z4184,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5740 u32 32),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2156,(R Z6623 u118 118),Z2156,Z2156⟩,⟨(R u108 Z3107 108),(R Z7240 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4851 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1345,Z5970,Z1345,Z1345⟩,⟨(R u113 Z2526 113),(R Z6797 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,(R Z7416 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z656 79),Z5065,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1541 86),(R Z6162 u118 118),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2678,(R Z6916 u82 82),Z2678,Z2678⟩,⟨Z3578,(R Z7615 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3845,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,Z5493,Z970,Z970⟩,⟨(R u38 Z1937 38),Z6455,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2965,(R Z7126 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u38 Z256 38),(R Z4527 u32 32),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1154,(R Z5777 u100 100),Z1154,Z1154⟩,⟨(R u108 Z2176 108),(R Z6702 u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3165 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z472,Z4884,Z472,Z472⟩,⟨Z1394,Z6019,Z1394,Z1394⟩,⟨(R u49 Z2543 49),Z6829,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R (R Z7494 u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z696 u46 46),(R Z5152 u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6210 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6975 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,(R Z7658 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,(R Z5614 u100 100),Z986,Z986⟩,⟨(R Z2029 u111 111),(R Z6526 u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u90 Z3006 90),(R (R Z7174 u82 82) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z317 15),Z4644,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5829,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u108 Z2271 108),(R Z6734 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u110 Z3222 110),(R Z7319 u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4926 u32 32) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1438,Z6066,Z1438,Z1438⟩,⟨(R u49 Z2597 49),Z6855,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R (R Z7520 u88 88) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z732 15),Z5220,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z6267 u104 104),Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z7010,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3684,Z7702,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7753 u104 104),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5271 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1830,(R Z6363 u88 88),Z1830,Z1830⟩,⟨Z2875,(R Z7052 u82 82),Z2875,Z2875⟩⟩,⟨⟨Z167,(R (R Z4082 u76 76) u100 100),Z167,Z167⟩,⟨(R Z1045 u22 22),(R (R Z5716 u32 32) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2112,Z6590,Z2112,Z2112⟩,⟨Z3075,(R (R Z7214 u82 82) u88 88),Z3075,Z3075⟩⟩,⟨⟨Z375,(R Z4774 u100 100),Z375,Z375⟩,⟨(R u90 Z1326 90),Z5915,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z6763 u82 82),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨(R u63 Z3266 63),(R (R Z7381 u104 104) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5018 u76 76) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,Z6126,Z1510,Z1510⟩,⟨Z2656,(R Z6899 u118 118),Z2656,Z2656⟩,⟨Z3548,(R Z7556 u88 88),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R (R Z7801 u104 104) u118 118),Z35⟩,⟨Z949,Z5447,Z949,Z949⟩,⟨Z1912,Z6410,Z1912,Z1912⟩,⟨(R u49 Z2921 49),(R Z7100 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4328 u32 32),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5751 u32 32),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u110 (R u108 Z2163 108) 110),(R Z6641 u104 104),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R u108 Z3117 108),(R Z7249 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4857 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z5982,Z1366,Z1366⟩,⟨(R u113 Z2530 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,Z7426,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z660 79),Z5095,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,(R Z6174 u82 82),Z1553,Z1553⟩,⟨Z2686,(R Z6947 u88 88),Z2686,Z2686⟩,⟨Z3589,(R Z7630 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,Z5507,Z974,Z974⟩,⟨Z1977,(R Z6467 u104 104),Z1977,Z1977⟩,⟨Z2986,Z7136,Z2986,Z2986⟩⟩,⟨⟨(R u86 Z276 86),(R Z4536 u32 32),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1176 u88 88),(R Z5782 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2182,(R Z6711 u118 118),Z2182,Z2182⟩,⟨Z3182,(R Z7282 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z483 u26 26),Z4889,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1414,Z6030,Z1414,Z1414⟩,⟨(R u49 Z2547 49),Z6839,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R Z7500 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u110 Z704 110),Z5166,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6225 u82 82) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6985 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,(R Z7667 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,(R (R Z5653 u32 32) u100 100),Z990,Z990⟩,⟨Z2036,Z6539,Z2036,Z2036⟩,⟨Z3012,(R Z7180 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z331 79),Z4703,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1259 u26 26),Z5844,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,Z6738,Z2295,Z2295⟩,⟨(R u63 Z3235 63),Z7331,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4955 u32 32) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1454,(R Z6073 u104 104),Z1454,Z1454⟩,⟨(R u49 Z2609 49),(R Z6866 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,(R Z7525 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z741 15),Z5241,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1788,Z6290,Z1788,Z1788⟩,⟨Z2829,(R Z7016 u104 104),Z2829,Z2829⟩,⟨Z3691,(R Z7715 u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7769 u104 104),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),Z5285,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1839 u44 44),(R (R Z6373 u88 88) u104 104),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2883,(R Z7066 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4094 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),(R Z5729 u32 32),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2130,Z6598,Z2130,Z2130⟩,⟨(R Z3092 u44 44),(R Z7226 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z380,(R Z4802 u32 32),Z380,Z380⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5954,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6770,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7398 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),(R Z5030 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1528 86),Z6138,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2666,(R Z6905 u82 82),Z2666,Z2666⟩,⟨Z3557,(R Z7571 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R Z7820 u104 104),(R u1 Z39 1)⟩,⟨Z960,(R Z5457 u32 32),Z960,Z960⟩,⟨(R Z1922 u102 102),(R Z6422 u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),Z7108,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4468,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,(R Z5763 u100 100),Z1133,Z1133⟩,⟨(R u110 Z2167 110),(R (R Z6647 u104 104) u118 118),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u63 Z3128 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4863 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5994,Z1381,Z1381⟩,⟨(R u113 Z2534 113),Z6812,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,Z7450,Z3399,Z3399⟩⟩,⟨⟨Z677,(R Z5140 u32 32),Z677,Z677⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6186 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2695,(R (R Z6952 u88 88) u104 104),Z2695,Z2695⟩,⟨Z3602,Z7644,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R Z5600 u32 32),Z978,Z978⟩,⟨Z2015,Z6490,Z2015,Z2015⟩,⟨(R Z2990 u26 26),(R Z7145 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4548 u32 32),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1181,Z5817,Z1181,Z1181⟩,⟨(R u108 Z2217 108),Z6719,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3190,(R Z7307 u88 88),Z3190,Z3190⟩⟩,⟨⟨(R u90 Z495 90),Z4896,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1420 u26 26) u32 32),Z6038,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u49 Z2551 49),Z6845,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R Z7506 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u110 Z715 110),Z5180,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u38 Z1723 38),Z6234,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2750 u118 118),(R Z6994 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3654,Z7677,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z146,Z3883,Z146,Z146⟩,⟨Z1006,(R Z5660 u32 32),Z1006,Z1006⟩,⟨(R u38 Z2043 38),Z6546,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3036 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4745 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1265 90),Z5855,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u110 Z2327 110),Z6742,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3239 63),(R Z7341 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4991 u32 32) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z6091,Z1470,Z1470⟩,⟨(R u113 Z2622 113),Z6873,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,(R (R Z7532 u88 88) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z751 79),(R Z5247 u32 32),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z6310,Z1809,Z1809⟩,⟨(R u127 Z2841 127),Z7024,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3703,Z7733,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R (R Z7780 u104 104) u118 118),(R u65 Z26 65)⟩,⟨Z926,Z5295,Z926,Z926⟩,⟨Z1871,(R Z6390 u88 88),Z1871,Z1871⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R Z7083 u88 88),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4104 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1064,(R Z5735 u32 32),Z1064,Z1064⟩,⟨Z2136,Z6607,Z2136,Z2136⟩,⟨(R Z3097 u44 44),(R Z7235 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4827 u32 32),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5962 u82 82),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u49 Z2515 49),Z6792,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z7405 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z645 79),(R Z5048 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1535 86),Z6146,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2670,(R (R Z6910 u82 82) u104 104),Z2670,Z2670⟩,⟨Z3572,Z7604,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R Z7831 u104 104),(R u1 Z43 1)⟩,⟨Z965,(R Z5462 u32 32),Z965,Z965⟩,⟨(R u38 Z1930 38),(R Z6442 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2955 113),(R Z7116 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4516 u32 32) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,(R Z5771 u100 100),Z1142,Z1142⟩,⟨Z2172,Z6663,Z2172,Z2172⟩,⟨(R u127 Z3153 127),(R (R Z7263 u82 82) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,Z4876,Z455,Z455⟩,⟨Z1389,(R Z6003 u104 104),Z1389,Z1389⟩,⟨(R u113 Z2538 113),(R Z6822 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R (R Z7472 u104 104) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z692,(R Z5146 u32 32),Z692,Z692⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6198 u82 82),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2699 u100 100),Z6970,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3633,(R Z7650 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z113,Z3866,Z113,Z113⟩,⟨Z982,(R Z5605 u32 32),Z982,Z982⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6507 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u90 Z2998 90),(R (R Z7156 u104 104) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4562 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1201,Z5823,Z1201,Z1201⟩,⟨(R u108 Z2224 108),Z6728,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3200 u46 46),(R (R Z7313 u88 88) u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4910 u32 32) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1425,Z6054,Z1425,Z1425⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6849 u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3463,(R Z7512 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z726 15),(R Z5211 u32 32),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6250,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2775 u22 22),(R Z7002 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3677,(R Z7690 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z158,(R Z4008 u32 32),Z158,Z158⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5670 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2083,(R Z6562 u118 118),Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,(R Z4750 u76 76),Z349,Z349⟩,⟨Z1277,Z5875,Z1277,Z1277⟩,⟨(R u110 Z2331 110),(R Z6748 u82 82),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3253 127),Z7359,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z573,(R (R Z5006 u32 32) u76 76),Z573,Z573⟩,⟨Z1482,Z6099,Z1482,Z1482⟩,⟨(R u113 Z2633 113),(R Z6884 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R (R Z7544 u88 88) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z759 15),(R Z5260 u32 32),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1815 u100 100),Z6326,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2850 127),(R Z7036 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3713,(R Z7739 u118 118),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34104 ok34104)
