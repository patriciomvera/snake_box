import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s22834 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 107215269134380) (lf 155653) (lf 155653)) (node (lf 7046733833) (lf 1008911876090232876) (lf 7046733833) (lf 7046733833)) (node (lf 5704818709) (lf 122609640030288) (lf 5704818709) (lf 5704818709)) (node (lf 17249018101) (lf 1062964968028782640) (lf 17249018101) (lf 17249018101))) (node (node (lf 24740957921293) (lf 1080981571400237142) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443187379) (lf 8265069186607118663734) (lf 16443187379) (lf 16443187379)) (node (lf 794719) (lf 1062924286098538504) (lf 794719) (lf 794719)) (lf 17249050849)) (node (node (lf 10537345173) (lf 8265096187314162008080) (lf 10537345173) (lf 10537345173)) (node (lf 1532061) (lf 105014501302310) (lf 1532061) (lf 1532061)) (node (lf 8121098345) (lf 945837291111579668) (lf 8121098345) (lf 8121098345)) (lf 3522881)) (node (node (lf 1826971) (lf 963856087935975452) (lf 1826971) (lf 1826971)) (node (lf 5436432453) (lf 1098983323445657636) (lf 5436432453) (lf 5436432453)) (node (lf 140753663541484) (lf 9003074047650059616292) (lf 140753663541484) (lf 140753663541484)) (lf 102265520676922))) (node (node (node (lf 7158066364012550996100) (lf 113262784528430) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 1135024762163740716) (lf 59926672416811) (lf 59926672416811)) (node (lf 16577650899) (lf 6272523563778688778248) (lf 16577650899) (lf 16577650899)) (node (lf 16846250203) (lf 1062950674377605176) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154239495) (lf 8264825971336519286800) (lf 3154239495) (lf 3154239495)) (node (lf 31339772796967) (lf 9150539929242110165056) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 6789149493632830849036) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 1253401) (lf 8264843990133075312664) (lf 1253401) (lf 1253401)) (node (lf 11806208975238511067168) (lf 909832137216704520) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906726059) (lf 1098959680724140052) (lf 15906726059) (lf 15906726059)) (lf 3178833)) (node (node (lf 10805813393) (lf 9150404801462079504412) (lf 10805813393) (lf 10805813393)) (node (lf 565261) (lf 860288695306485802) (lf 565261) (lf 565261)) (node (lf 16309182643) (lf 7453367402570055188518) (lf 16309182643) (lf 16309182643)) (lf 963877532305375248))) (node (node (node (lf 7231862348606289805445) (lf 1008913531129298998) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91277957943849737030778894) (lf 954868679756480558) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1843353) (lf 738665108900970504) (lf 1843353) (lf 1843353)) (lf 1056879)) (node (node (lf 82209907429036952849055752) (lf 927820693310373904) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35737953558553) (lf 9150539936938691559502) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258181) (lf 1098955282677366796) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 1269787) (lf 927825091356901400) (lf 1269787) (lf 1269787)) (node (lf 15369674949) (lf 1044912086343999500) (lf 15369674949) (lf 15369674949)) (node (lf 131957302051044) (lf 8560054952304818077732) (lf 131957302051044) (lf 131957302051044)) (lf 3539297)) (node (node (lf 1400995) (lf 9298140883638609985564) (lf 1400995) (lf 1400995)) (node (lf 7583965263) (lf 105015306485810) (lf 7583965263) (lf 7583965263)) (node (lf 16712114389) (lf 1098971775351783466) (lf 16712114389) (lf 16712114389)) (lf 963859940656201752))) (node (node (node (lf 10268778629) (lf 1135014321366990912) (lf 10268778629) (lf 10268778629)) (node (lf 4362477585) (lf 1135023662652096558) (lf 4362477585) (lf 4362477585)) (node (lf 6510305309) (lf 909801896485978120) (lf 6510305309) (lf 6510305309)) (lf 1958111)) (node (node (lf 12013707411) (lf 1134986279256440848) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 9298167936022699835476) (lf 16711688377) (lf 16711688377)) (node (lf 16443547813) (lf 738671705970737172) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 10805813389) (lf 8265069170114444247064) (lf 10805813389) (lf 10805813389)) (node (lf 1908935) (lf 1062972117538930708) (lf 1908935) (lf 1908935)) (node (lf 62129856946281) (lf 8560118002699601379364) (lf 62129856946281) (lf 62129856946281)) (lf 3424633)) (node (node (lf 1035927981061849222) (lf 954863182198259756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605092925651) (lf 1044942878508122180) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781943) (lf 1098979471933243440) (lf 16577781943) (lf 16577781943)) (lf 878307490923020316)))) (node (node (node (node (lf 1138821) (lf 117658683621420) (lf 1138821) (lf 1138821)) (node (lf 7046897673) (lf 954876376337989676) (lf 7046897673) (lf 7046897673)) (node (lf 16443416787) (lf 129757338239056) (lf 16443416787) (lf 16443416787)) (node (lf 141303956185273) (lf 1099008059235991600) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86321394720907) (lf 1117012567442522202) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443138213) (lf 8265123229802647207990) (lf 16443138213) (lf 16443138213)) (node (lf 1843423) (lf 6789068428839538032652) (lf 1843423) (lf 1843423)) (lf 17249018049)) (node (node (lf 1237015) (lf 8855401004873196158992) (lf 1237015) (lf 1237015)) (node (lf 16980123805) (lf 630578720997998600) (lf 16980123805) (lf 16980123805)) (node (lf 16175145189) (lf 7231952420594004721684) (lf 16175145189) (lf 16175145189)) (lf 3260741)) (node (node (lf 8191210140627507527822) (lf 1116978477548273692) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614469) (lf 860285396503117862) (lf 614469) (lf 614469)) (node (lf 7986913395) (lf 828753594659766310) (lf 7986913395) (lf 7986913395)) (lf 734172510832263184))) (node (node (node (lf 2483200005) (lf 123156241842222) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1135030259721961516) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761493) (lf 630578719991365640) (lf 1761493) (lf 1761493)) (node (lf 68727732084845) (lf 9003074058645175894072) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731956871) (lf 7084252365015470014480) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 8855401031261475225664) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990887) (lf 765688905688498188) (lf 1990887) (lf 1990887)) (lf 3375385)) (node (node (lf 10330428896601853558792) (lf 837753097467297816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526433) (lf 1044909887320743944) (lf 12953526433) (lf 12953526433)) (node (lf 16846250155) (lf 9003074038853966594068) (lf 16846250155) (lf 16846250155)) (lf 3293523)) (node (node (lf 12953329817) (lf 8265006121918684200988) (lf 12953329817) (lf 12953329817)) (node (lf 44535523139655) (lf 105015306240048) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681444) (lf 891803991053746214) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1008913528579162128))) (node (node (node (lf 10134560903) (lf 1135014320695902262) (lf 10134560903) (lf 10134560903)) (node (lf 4362477615) (lf 1080969471201902638) (lf 4362477615) (lf 4362477615)) (node (lf 6107586635) (lf 8707601867903835865096) (lf 6107586635) (lf 6107586635)) (lf 974959)) (node (node (lf 79724123619464) (lf 1080943082922672144) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524279136281) (lf 9298122896727891165262) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 8560117989505461846028) (lf 7315693605) (lf 7315693605)) (lf 3391789)) (node (node (lf 10537361547) (lf 1080947480969199640) (lf 10537361547) (lf 10537361547)) (node (lf 56630687948871) (lf 1098955282677751820) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 828752495148138532) (lf 1957999) (lf 1957999)) (lf 3342691)) (node (node (lf 10773348923200854310916) (lf 100059182383148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7584096337) (lf 909832140437930040) (lf 7584096337) (lf 7584096337)) (node (lf 9298276040563618513108) (lf 1044928579018293290) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1080971123154092056))) (node (node (node (lf 2885804043) (lf 1008919579315667022) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 1008926169741606958) (lf 1466419) (lf 1466419)) (node (lf 8389353501) (lf 1098953083654111240) (lf 8389353501) (lf 8389353501)) (lf 8658067577)) (node (node (lf 14161240211) (lf 7822284257551779889168) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 8855419057754612645974) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 8707601874500905631764) (lf 7047274567) (lf 7047274567)) (lf 3359035)) (node (node (lf 270351) (lf 9298113859841822457880) (lf 270351) (lf 270351)) (node (lf 1613961) (lf 90166329212964) (lf 1613961) (lf 1613961)) (node (lf 62129722499121) (lf 882795692287361060) (lf 62129722499121) (lf 62129722499121)) (lf 3539321)) (node (node (lf 7046750245) (lf 1116992771199516716) (lf 7046750245) (lf 7046750245)) (node (lf 8043744303020015894674) (lf 1098986069003329604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440393833) (lf 1044942872669356080) (lf 66528440393833) (lf 66528440393833)) (lf 981891931620196380)))) (node (node (node (node (lf 1138823) (lf 131948911886371) (lf 1138823) (lf 1138823)) (node (lf 32438613270539) (lf 1135020364117164076) (lf 32438613270539) (lf 32438613270539)) (node (lf 16443416773) (lf 1062964968028889170) (lf 16443416773) (lf 16443416773)) (node (lf 8389615707) (lf 882806687403638840) (lf 8389615707) (lf 8389615707))) (node (node (lf 79174300680324) (lf 1117015865977405536) (lf 79174300680324) (lf 79174300680324)) (node (lf 2007225) (lf 8855392020763685584954) (lf 2007225) (lf 2007225)) (node (lf 1843297) (lf 6789140486433576091660) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 10268893331) (lf 8855446040869469945872) (lf 10268893331) (lf 10268893331)) (node (lf 532543) (lf 860278797419986952) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 8707691946493453205524) (lf 1925227) (lf 1925227)) (lf 3211591)) (node (node (lf 6509830173) (lf 864776894657445916) (lf 6509830173) (lf 6509830173)) (node (lf 614413) (lf 105014501179430) (lf 614413) (lf 614413)) (node (lf 16577896691) (lf 945847186716229670) (lf 16577896691) (lf 16577896691)) (lf 89619861717008))) (node (node (node (lf 11074084997) (lf 131954482479150) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 954863182198259758) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1761433) (lf 6124985639985762959368) (lf 1761433) (lf 1761433)) (node (lf 139105067245805) (lf 9002956971651933814852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1187857) (lf 8264843985735028801552) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 9150593972437638709312) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925315) (lf 8707628891700623392780) (lf 1925315) (lf 1925315)) (lf 3490073)) (node (node (lf 10268893321) (lf 963853888912719896) (lf 10268893321) (lf 10268893321)) (node (lf 614467) (lf 860277698176778252) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 7231871364596804927524) (lf 8389533805) (lf 8389533805)) (lf 3359067)) (node (node (lf 15101075617) (lf 8043735265026314502172) (lf 15101075617) (lf 15101075617)) (node (lf 113813078204559) (lf 111063492804656) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 8707908129171172032550) (lf 139104933028083) (lf 139104933028083)) (lf 89620398571544))) (node (node (node (lf 11208417415) (lf 954868679756505152) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446959) (lf 981897974504865838) (lf 62126769446959) (lf 62126769446959)) (node (lf 1126021967331868874) (lf 747672310303211528) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2105591)) (node (node (lf 1204243) (lf 864770297587679248) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 9298167932724164952142) (lf 8120639513) (lf 8120639513)) (node (lf 15906709733) (lf 8707745985290935238668) (lf 15906709733) (lf 15906709733)) (lf 3457327)) (node (node (lf 12550627467) (lf 9150404799263056248856) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 860278798225293332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110620845065368920025317422) (lf 945846087204601892) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3482023)) (node (node (lf 3691372583) (lf 116553870065708) (lf 3691372583) (lf 3691372583)) (node (lf 12396716473473078771728) (lf 1062954527768805432) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986667575) (lf 1044932977064558640) (lf 7986667575) (lf 7986667575)) (lf 107212853051420))) (node (node (node (lf 11476770955) (lf 981901280086278228) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 1135030259721961518) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1024097) (lf 8707691939896383438856) (lf 1024097) (lf 1024097)) (lf 8658034801)) (node (node (lf 15944596496389) (lf 8855301925681393827856) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104751532957909018) (lf 9150593984532266614870) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638257831) (lf 7748380189865518874644) (lf 15638257831) (lf 15638257831)) (lf 3506491)) (node (node (lf 86441664369572614215221262) (lf 8265123213309972791320) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 882795693293994020) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991998988336) (lf 9002893903664964468772) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3416479)) (node (node (lf 3825524745) (lf 1008908577555300396) (lf 3825524745) (lf 3825524745)) (node (lf 1744981) (lf 111057050402890) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 1044943972181000240) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1116999920441557020)))) (node (node (node (node (lf 1335435) (lf 138549404860460) (lf 1335435) (lf 1335435)) (node (lf 128654337392778) (lf 1135023662652096556) (lf 128654337392778) (lf 128654337392778)) (node (lf 65426781003847) (lf 1099005860212703327) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 8707755016679445807160) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 5756068777307456864272) (lf 3154255887) (lf 3154255887)) (node (lf 2007189) (lf 8265069192104676802624) (lf 2007189) (lf 2007189)) (node (lf 942183) (lf 8560027917512914272268) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 12282159251) (lf 702645107706527768) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 860288693024784392) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 7748542319452104507412) (lf 7181262891) (lf 7181262891)) (lf 3195211)) (node (node (lf 4362346513) (lf 1080949679992455196) (lf 4362346513) (lf 4362346513)) (node (lf 893009) (lf 1062954526560845862) (lf 893009) (lf 893009)) (node (lf 16577880275) (lf 7231952430489609371686) (lf 16577880275) (lf 16577880275)) (lf 837759150552727568))) (node (node (node (lf 13221601413) (lf 864791194952532022) (lf 13221601413) (lf 13221601413)) (node (lf 26941189316623) (lf 954865381221548078) (lf 26941189316623) (lf 26941189316623)) (node (lf 2040021) (lf 8559955857719852957704) (lf 2040021) (lf 2040021)) (node (lf 16980549869) (lf 1099008059235991632) (lf 16980549869) (lf 16980549869))) (node (node (lf 82208726765350394861289480) (lf 79167924568080) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9076653869361651826838) (lf 9298276011418640646208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 909804095509233676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927)) (node (node (lf 101715631349897) (lf 1134990677302935576) (lf 101715631349897) (lf 101715631349897)) (node (lf 1663171) (lf 882782499154460684) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 8707610890496253411364) (lf 139104396091627) (lf 139104396091627)) (lf 3440993)) (node (node (lf 352291) (lf 8265105201110486532124) (lf 352291) (lf 352291)) (node (lf 999912930287337614) (lf 6375997488) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662549) (lf 909820588183650346) (lf 16443662549) (lf 16443662549)) (lf 878301993096364056))) (node (node (node (lf 1677860873) (lf 981891934036115520) (lf 1677860873) (lf 1677860873)) (node (lf 7583703085) (lf 963886874261880878) (lf 7583703085) (lf 7583703085)) (node (lf 9224371956382669815962) (lf 8707628889501600137224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056431)) (node (node (lf 5570207763) (lf 981863889644142608) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719513) (lf 9150548947436481200212) (lf 106115288719513) (lf 106115288719513)) (node (lf 16443613413) (lf 1062926485121794060) (lf 16443613413) (lf 16443613413)) (lf 3277107)) (node (node (lf 1946329101) (lf 8855301930079440338968) (lf 1946329101) (lf 1946329101)) (node (lf 14430036103) (lf 1004413777510744084) (lf 14430036103) (lf 14430036103)) (node (lf 16040943823) (lf 8707664933691781955620) (lf 16040943823) (lf 16040943823)) (lf 3309941)) (node (node (lf 100066766635142) (lf 136347495284780) (lf 100066766635142) (lf 100066766635142)) (node (lf 102157552558725185994768402) (lf 1004413780731969604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 101160438923312) (lf 16712130743) (lf 16712130743)) (lf 878301993364799516))) (node (node (node (lf 11476885643) (lf 1135023667417153620) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 7822257256844736544822) (lf 102816619585683) (lf 102816619585683)) (node (lf 696349) (lf 9002893888271801679880) (lf 696349) (lf 696349)) (lf 8657969217)) (node (node (lf 10182981044251920580612) (lf 8265069165716397735952) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16845856939) (lf 8855446081551400173658) (lf 16845856939) (lf 16845856939)) (node (lf 16577781927) (lf 9002776801278559600660) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 1564833) (lf 819740897712635932) (lf 1564833) (lf 1564833)) (node (lf 1053962173398212802) (lf 122606553006116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 141303419347177) (lf 1044925280483409956) (lf 141303419347177) (lf 141303419347177)) (lf 3441023)) (node (node (lf 3288637449) (lf 927847081589604396) (lf 3288637449) (lf 3288637449)) (node (lf 64327135158341) (lf 1044957722653294666) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 115454224498736) (lf 136905775554745) (lf 136905775554745)) (lf 100066497314860))))) (node (node (node (node (node (lf 286739) (lf 113260637044780) (lf 286739) (lf 286739)) (node (lf 3825606665) (lf 1080969471201902636) (lf 3825606665) (lf 3825606665)) (node (lf 7852433429) (lf 127550328922192) (lf 7852433429) (lf 7852433429)) (node (lf 16712114409) (lf 1098993765584617520) (lf 16712114409) (lf 16712114409))) (node (node (lf 1946296333) (lf 1135024766928781398) (lf 1946296333) (lf 1946296333)) (node (lf 1466533) (lf 9150539923744552026166) (lf 1466533) (lf 1466533)) (node (lf 778331) (lf 9002956938666584981512) (lf 778331) (lf 778331)) (lf 17249050817)) (node (node (lf 10268876933) (lf 8855391997673941401616) (lf 10268876933) (lf 10268876933)) (node (lf 2072763) (lf 105015709261880) (lf 2072763) (lf 2072763)) (node (lf 136905372803303) (lf 1044916484390125588) (lf 136905372803303) (lf 136905372803303)) (lf 3547567)) (node (node (lf 1237135) (lf 981870486713892892) (lf 1237135) (lf 1237135)) (node (lf 663627) (lf 1098968476817285156) (lf 663627) (lf 663627)) (node (lf 140753663541480) (lf 765703199339659302) (lf 140753663541480) (lf 140753663541480)) (lf 119857706909763))) (node (node (node (lf 1409359877) (lf 116559171977262) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1008926169741606956) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134423) (lf 630578717843881992) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 8707809059874974351416) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723143) (lf 9150269686876188377104) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855654) (lf 9298113881832055013440) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876163) (lf 747674509326467084) (lf 1876163) (lf 1876163)) (lf 3277077)) (node (node (lf 31337759285257) (lf 9150287705672744402968) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 1004413776705437704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 9002956945263654748180) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 12953329821) (lf 7822284264148849655836) (lf 12953329821) (lf 12953329821)) (node (lf 7315431437) (lf 882798991828877354) (lf 7315431437) (lf 7315431437)) (node (lf 9224480056519836713138) (lf 7748515307749944885286) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 981874338628845584))) (node (node (node (lf 1006706695) (lf 1080971125167358006) (lf 1006706695) (lf 1006706695)) (node (lf 3288719405) (lf 963875879145439278) (lf 3288719405) (lf 3288719405)) (node (lf 2039961) (lf 6789140484234552836104) (lf 2039961) (lf 2039961)) (lf 1056863)) (node (node (lf 79724190736521) (lf 954842291477250064) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 8043744299713359953998) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258149) (lf 7231952416195958210572) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 3959660571) (lf 954846689523777560) (lf 3959660571) (lf 3959660571)) (node (lf 14295801989) (lf 1044957718492545036) (lf 14295801989) (lf 14295801989)) (node (lf 138554573168874) (lf 8707628904894762926116) (lf 138554573168874) (lf 138554573168874)) (lf 3162467)) (node (node (lf 1466531) (lf 8855446047466539712540) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 97862910869554) (lf 5436465169) (lf 5436465169)) (node (lf 139104664461525) (lf 828755795293700138) (lf 139104664461525) (lf 139104664461525)) (lf 963877532842246168))) (node (node (node (lf 10268844169) (lf 954876383787122766) (lf 10268844169) (lf 10268844169)) (node (lf 7583834161) (lf 1008923970718318638) (lf 7583834161) (lf 7583834161)) (node (lf 745557) (lf 74772159791112) (lf 745557) (lf 745557)) (lf 1958079)) (node (node (lf 12013723795) (lf 7822239221555506102288) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 9150666041026793046100) (lf 16711622809) (lf 16711622809)) (node (lf 15369543845) (lf 7231862348601457147924) (lf 15369543845) (lf 15369543845)) (lf 3473719)) (node (node (lf 10537312397) (lf 7896161310237346398232) (lf 10537312397) (lf 10537312397)) (node (lf 1630345) (lf 1098959680724262932) (lf 1630345) (lf 1630345)) (node (lf 62129722695761) (lf 8707691955289546227748) (lf 62129722695761) (lf 62129722695761)) (lf 3449251)) (node (node (lf 3288653861) (lf 963870381587218476) (lf 3288653861) (lf 3288653861)) (node (lf 133605361361107) (lf 1044942872669577284) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577650871) (lf 909834881834975280) (lf 16577650871) (lf 16577650871)) (lf 927848736091652124)))) (node (node (node (node (lf 1204357) (lf 119857706909740) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1008919572671741996) (lf 1400875) (lf 1400875)) (node (lf 14295916693) (lf 134148203995216) (lf 14295916693) (lf 14295916693)) (node (lf 17249018041) (lf 8707691962986127622194) (lf 17249018041) (lf 17249018041))) (node (node (lf 86321394720901) (lf 1135026965952036954) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443138197) (lf 7822284280641524072506) (lf 16443138197) (lf 16443138197)) (node (lf 1827035) (lf 6125057699778824273932) (lf 1827035) (lf 1827035)) (lf 17248952545)) (node (node (lf 3691192343) (lf 9298122862643030704144) (lf 3691192343) (lf 3691192343)) (node (lf 2072733) (lf 666607518017028104) (lf 2072733) (lf 2072733)) (node (lf 16712016101) (lf 7453313349478921994260) (lf 16712016101) (lf 16712016101)) (lf 3293509)) (node (node (lf 2214830105) (lf 1134992876326191132) (lf 2214830105) (lf 2214830105)) (node (lf 7315480645) (lf 860288695038050342) (lf 7315480645) (lf 7315480645)) (node (lf 7852679251) (lf 882796790993518630) (lf 7852679251) (lf 7852679251)) (lf 878287698908119056))) (node (node (node (lf 4630683653) (lf 123151745310766) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 1117024657037197356) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843415) (lf 8559919828922833928200) (lf 1843415) (lf 1843415)) (node (lf 70926889558125) (lf 909834882237677636) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892722831) (lf 7822122127965194256400) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 9298122889031309770816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 6789167508031340363788) (lf 1892547) (lf 1892547)) (lf 3408153)) (node (node (lf 10330428900450345598984) (lf 864774695634173976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1153027620231119008) (lf 1062924286098661384) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 6272640672762163413028) (lf 15772246187) (lf 15772246187)) (lf 3359063)) (node (node (lf 15100813465) (lf 9150449837458353291292) (lf 15100813465) (lf 15100813465)) (node (lf 61028331806791) (lf 105015708942384) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724918087124272316500) (lf 8560199068592405823526) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1080971122617221136))) (node (node (node (lf 11208302727) (lf 864793393975787578) (lf 11208302727) (lf 11208302727)) (node (lf 3288719377) (lf 1116998268757737518) (lf 3288719377) (lf 3288719377)) (node (lf 104576584825607806998102042) (lf 747672308155727880) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 974943)) (node (node (lf 87970662170764) (lf 1116971880478507024) (lf 87970662170764) (lf 87970662170764)) (node (lf 4362543129) (lf 8265123242996786741326) (lf 4362543129) (lf 4362543129)) (node (lf 7852564549) (lf 8707691942095406694412) (lf 7852564549) (lf 7852564549)) (lf 3457325)) (node (node (lf 14698127515) (lf 1116976278525034520) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504854511682) (lf 860277698713649172) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211023) (lf 882795691481890852) (lf 7584211023) (lf 7584211023)) (lf 3211631)) (node (node (lf 15369281669) (lf 102258474074156) (lf 15369281669) (lf 15369281669)) (node (lf 6510223377) (lf 105015709139000) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 1062942977796210730) (lf 2023543) (lf 2023543)) (lf 1116999920173121560))) (node (node (node (lf 5033517067) (lf 1080977173353726030) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 1135026961187029038) (lf 32439284424723) (lf 32439284424723)) (node (lf 794709) (lf 7231952413996934955016) (lf 794709) (lf 794709)) (lf 8658067569)) (node (node (lf 14161436819) (lf 7896071233846752313360) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 9150566962934502342742) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 9002749779680795328532) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 778273) (lf 8043744270026546003992) (lf 778273) (lf 778273)) (node (lf 15637979273) (lf 860285396368900132) (lf 15637979273) (lf 15637979273)) (node (lf 62129454063665) (lf 7748515306650433257508) (lf 62129454063665) (lf 62129454063665)) (lf 3187075)) (node (node (lf 3825606695) (lf 1135007169977434156) (lf 3825606695) (lf 3825606695)) (node (lf 8929188018558074372242) (lf 108858027147334) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440393785) (lf 1062957271447273520) (lf 66528440393785) (lf 66528440393785)) (lf 1008895937198424092)))) (node (node (node (node (lf 1335431) (lf 131948912074796) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 1008922871206674476) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295802005) (lf 1098993765584724050) (lf 14295802005) (lf 14295802005)) (node (lf 8389615675) (lf 7748515317645549535288) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771571798154) (lf 1135030262339436640) (lf 85771571798154) (lf 85771571798154)) (node (lf 16443187349) (lf 8265105217603160948794) (lf 16443187349) (lf 16443187349)) (node (lf 12987084341976450596896) (lf 7231862344203410636812) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3187075)) (node (node (lf 10268893319) (lf 9150593946049359642640) (lf 10268893319) (lf 10268893319)) (node (lf 516155) (lf 860280996443275272) (lf 516155) (lf 516155)) (node (lf 7449976939) (lf 9002839851673342902292) (lf 7449976939) (lf 7449976939)) (lf 3227975)) (node (node (lf 2214797329) (lf 927827290380156956) (lf 2214797329) (lf 2214797329)) (node (lf 663621) (lf 91265841102886) (lf 663621) (lf 663621)) (node (lf 16846332147) (lf 1044926379994775590) (lf 16846332147) (lf 16846332147)) (lf 107212047761424))) (node (node (node (lf 13221568645) (lf 138549404860462) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786292748) (lf 1008906378532012078) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16711868569) (lf 666607514862911496) (lf 16711868569) (lf 16711868569)) (node (lf 16980599021) (lf 8707908145663846449220) (lf 16980599021) (lf 16980599021))) (node (node (lf 44531361882121) (lf 8855139796094808195088) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 9298167925027583557696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925283) (lf 9002776796880513089548) (lf 1925283) (lf 1925283)) (lf 3375389)) (node (node (lf 12416393367) (lf 1008889885857513496) (lf 12416393367) (lf 12416393367)) (node (lf 680003) (lf 738667311078342668) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 7453232293481722200100) (lf 68727060930605) (lf 68727060930605)) (lf 3490139)) (node (node (lf 1335331) (lf 8265096193911231774748) (lf 1335331) (lf 1335331)) (node (lf 131405532717199) (lf 122609103093808) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114419) (lf 801734195516145706) (lf 16712114419) (lf 16712114419)) (lf 107212584615960))) (node (node (node (lf 13356032135) (lf 954870336271843392) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688721) (lf 1008919572671741998) (lf 62125695688721) (lf 62125695688721)) (node (lf 999919527894007962) (lf 8560036922513145774088) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105583)) (node (node (lf 1543675923) (lf 927820693310390288) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 8043744303011894837332) (lf 12953526455) (lf 12953526455)) (node (lf 16443580645) (lf 9002893890470824935436) (lf 16443580645) (lf 16443580645)) (lf 3506479)) (node (node (lf 14698111115) (lf 7084387477402337886232) (lf 14698111115) (lf 14698111115)) (node (lf 14430101703) (lf 105013292957716) (lf 14430101703) (lf 14430101703)) (node (lf 16175194347) (lf 1044925280483147812) (lf 16175194347) (lf 16175194347)) (lf 3506545)) (node (node (lf 6912598055) (lf 117653515911212) (lf 6912598055) (lf 6912598055)) (node (lf 1728595) (lf 1062950674377728056) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 1062947375842476080) (lf 16712130803) (lf 16712130803)) (lf 89620667023388))) (node (node (node (lf 13624254603) (lf 1008922875703066708) (lf 13624254603) (lf 13624254603)) (node (lf 12550856883) (lf 1117024657037197358) (lf 12550856883) (lf 12550856883)) (node (lf 794653) (lf 7453367386077380771848) (lf 794653) (lf 794653)) (lf 8658034785)) (node (node (lf 46731190542357) (lf 9150449830861283524624) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 9298167937122211463254) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040911047) (lf 9002758786880050085908) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 1319067) (lf 9150593950447406153752) (lf 1319067) (lf 1319067)) (node (lf 6107553867) (lf 891802892548751396) (lf 6107553867) (lf 6107553867)) (node (lf 111225898279995991730552880) (lf 909817290051633188) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3359103)) (node (node (lf 7046897703) (lf 1080966172666970156) (lf 7046897703) (lf 7046897703)) (node (lf 5704933445) (lf 122609103142986) (lf 5704933445) (lf 5704933445)) (node (lf 13872496543863466164280) (lf 111056043720752) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1135014318951071772)))) (node (node (node (node (lf 1597579) (lf 105564055535662) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 1008923970718318636) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248672278) (lf 1099008059235991647) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 909828285167910968) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 684626311150501904) (lf 5301739535) (lf 5301739535)) (node (lf 16443023509) (lf 7896161332227578953792) (lf 16443023509) (lf 16443023509)) (node (lf 106994141370981130044981282) (lf 8707601870102859120652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 12282159239) (lf 7084252369413516525592) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 882810539452432392) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 9002920916466635718676) (lf 16040960235) (lf 16040960235)) (lf 3244363)) (node (node (lf 6509830161) (lf 1116978477548290076) (lf 6509830161) (lf 6509830161)) (node (lf 663565) (lf 1098983323579875366) (lf 663565) (lf 663565)) (node (lf 16577880243) (lf 828753596270444582) (lf 16577880243) (lf 16577880243)) (lf 864780748316999696))) (node (node (node (lf 11074183301) (lf 878307492667850806) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 1008908577555300398) (lf 61026049777679) (lf 61026049777679)) (node (lf 1745049) (lf 9002677715489687502856) (lf 1745049) (lf 1745049)) (node (lf 1153060609606975724) (lf 9003074085033454960744) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 82209907429028706310520840) (lf 819734300642869264) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9076653868811560468630) (lf 7896161339924160348238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 76971183046668) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 10805780617) (lf 819738698689396760) (lf 10805780617) (lf 10805780617)) (node (lf 1728707) (lf 76972189941772) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 765702099828031524) (lf 139104396091621) (lf 139104396091621)) (lf 3473761)) (node (node (lf 417827) (lf 8855401011470265925660) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 127556167467056) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028069) (lf 93463857463338) (lf 139104933028069) (lf 139104933028069)) (lf 837759151089598488))) (node (node (node (lf 9739988966106397196292) (lf 1008913531800387648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416605713) (lf 1008922871206674478) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510305365) (lf 801715503818473480) (lf 6510305365) (lf 6510305365)) (lf 2056383)) (node (node (lf 5570453523) (lf 1008885487811018768) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 8265123246295321624660) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906676933) (lf 9002956940865608237068) (lf 15906676933) (lf 15906676933)) (lf 3309875)) (node (node (lf 10477894764999764770828) (lf 9150449835259330035736) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127008023109831) (lf 105013293219860) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 7305739405685070168100) (lf 16040911055) (lf 16040911055)) (lf 3342709)) (node (node (lf 126456052375714) (lf 138546786975788) (lf 126456052375714) (lf 126456052375714)) (node (lf 102158438020455122562727954) (lf 107758515519556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 945857082320945200) (lf 16577880279) (lf 16577880279)) (lf 837759151358033948))) (node (node (node (lf 13624369291) (lf 981902379597906006) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 7822284278442500816950) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389304349) (lf 909801896888844296) (lf 8389304349) (lf 8389304349)) (lf 8657838145)) (node (node (lf 10182981046450943836164) (lf 8855364976076177129488) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 9150593986731289870426) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 828743699055116308) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 1269911) (lf 864776894657429532) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 945860936114782244) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153054011731837160) (lf 1062939679261327396) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3506559)) (node (node (lf 7046832165) (lf 954868679756480556) (lf 7046832165) (lf 7046832165)) (node (lf 46734814781461) (lf 1062960569982378058) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130793) (lf 127550328799280) (lf 16712130793) (lf 16712130793)) (lf 107214597963820))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113262784528428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897713) (lf 1116998268757737516) (lf 7046897713) (lf 7046897713)) (node (lf 64327135043605) (lf 127558314950736) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114361) (lf 1062977062656868400) (lf 16712114361) (lf 16712114361))) (node (node (lf 3020038157) (lf 1008926174237950042) (lf 3020038157) (lf 3020038157)) (node (lf 1466517) (lf 8043744286519220420662) (lf 1466517) (lf 1466517)) (node (lf 778327) (lf 8707908112678497615880) (lf 778327) (lf 778327)) (lf 17249018097)) (node (node (lf 14295474325) (lf 9150539902853831098384) (lf 14295474325) (lf 14295474325)) (node (lf 1581213) (lf 107764958093380) (lf 1581213) (lf 1581213)) (node (lf 16175145191) (lf 1062930883168043028) (lf 16175145191) (lf 16175145191)) (lf 3178821)) (node (node (lf 1564823) (lf 1008892084880769052) (lf 1564823) (lf 1564823)) (node (lf 7315529803) (lf 860280998456541222) (lf 7315529803) (lf 7315529803)) (node (lf 140753663525096) (lf 8707628905994274553894) (lf 140753663525096) (lf 140753663525096)) (lf 138549404860483))) (node (node (node (lf 4630585349) (lf 119857706909742) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 1080987063388209196) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577650887) (lf 6789032397843495747592) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 9002956965054864048184) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301985295) (lf 702640709660016656) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 8043744292016778559552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 8560036924712169029644) (lf 1876131) (lf 1876131)) (lf 3293461)) (node (node (lf 84626873552489231146975240) (lf 83565971079192) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705503264) (lf 74773166686216) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040943787) (lf 8707908119275567382548) (lf 16040943787) (lf 16040943787)) (lf 3195219)) (node (node (lf 15100813469) (lf 7896071240443822080028) (lf 15100813469) (lf 15100813469)) (node (lf 892941) (lf 93464864358442) (lf 892941) (lf 892941)) (node (lf 2007157) (lf 8560172046994641551398) (lf 2007157) (lf 2007157)) (lf 981891930814890000))) (node (node (node (lf 2617319431) (lf 1116999922186387510) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622125) (lf 981890277923356718) (lf 35737416622125) (lf 35737416622125)) (node (lf 1117015867253227672) (lf 738665111048454152) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1007735)) (node (node (lf 88520417976457) (lf 963849490866208784) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825655833) (lf 8265105228598277226574) (lf 3825655833) (lf 3825655833)) (node (lf 7852630117) (lf 7453313345080875483148) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 6107389979) (lf 963853888912736280) (lf 6107389979) (lf 6107389979)) (node (lf 1026937276495052932) (lf 1062926485121916940) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 138554371817700) (lf 9002776810074652622884) (lf 138554371817700) (lf 138554371817700)) (lf 3260771)) (node (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 1062954527366152242) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 8707691958588081111082) (lf 16980549861) (lf 16980549861)) (lf 981891931351760920))) (node (node (node (lf 684626317392527492) (lf 963883583041880142) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7583703057) (lf 1080981565829988398) (lf 7583703057) (lf 7583703057)) (node (lf 1024091) (lf 1044909887320358920) (lf 1024091) (lf 1024091)) (lf 9445859000902036996286)) (node (node (lf 14161207443) (lf 8264961079325340647440) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184537) (lf 9298239993616737894484) (lf 136902151184537) (lf 136902151184537)) (node (lf 9003074085041038983332) (lf 7748371182666264117268) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506487)) (node (node (lf 720662262378037388) (lf 8265096191712208519192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15637995657) (lf 860278799299035172) (lf 15637995657) (lf 15637995657)) (node (lf 62129722695729) (lf 9002839860469435924516) (lf 62129722695729) (lf 62129722695729)) (lf 3473785)) (node (node (lf 3825524773) (lf 1008906378532012076) (lf 3825524773) (lf 3825524773)) (node (lf 133605361377491) (lf 1062957271447494724) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 107757508788272) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 954870333855924252)))) (node (node (node (node (lf 1335429) (lf 123156241842220) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 1080977167783411756) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704470319301) (lf 134155384815696) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712016057) (lf 8707908135768241799218) (lf 16712016057) (lf 16712016057))) (node (node (lf 702640716170477700) (lf 1080987066810892384) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515685) (lf 9150449853951027707962) (lf 1515685) (lf 1515685)) (node (lf 1827031) (lf 6272631652368769122316) (lf 1827031) (lf 1827031)) (lf 17248952513)) (node (node (lf 5838675991) (lf 8265123208911926280208) (lf 5838675991) (lf 5838675991)) (node (lf 138551351525532) (lf 860277697908342792) (lf 138551351525532) (lf 138551351525532)) (node (lf 16712081641) (lf 828743700665794580) (lf 16712081641) (lf 16712081641)) (lf 3342661)) (node (node (lf 2214830097) (lf 819740897712652316) (lf 2214830097) (lf 2214830097)) (node (lf 5033730061) (lf 882810541465698342) (lf 5033730061) (lf 5033730061)) (node (lf 7852679219) (lf 891803990382477350) (lf 7852679219) (lf 7852679219)) (lf 89619861700624))) (node (node (node (lf 4630814725) (lf 123158389325870) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 1135039055815114796) (lf 59926672416781) (lf 59926672416781)) (node (lf 16711950551) (lf 8707493781512778776584) (lf 16711950551) (lf 16711950551)) (node (lf 8389566573) (lf 8707773037675025088580) (lf 8389566573) (lf 8389566573))) (node (node (lf 13892706443) (lf 7895909104260166680592) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 8265123235300205346880) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892515) (lf 765688907835981836) (lf 1892515) (lf 1892515)) (lf 3424537)) (node (node (lf 10330428900450345582600) (lf 927825091356885016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 565315) (lf 1098953083654496264) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 747687701318516772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599)) (node (node (lf 12953329809) (lf 7896134290838605381660) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 107764957872176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936101522781798484) (lf 1044926379995037734) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1134996725959720976))) (node (node (node (lf 11208351879) (lf 1008913531397734458) (lf 11208351879) (lf 11208351879)) (node (lf 7583703087) (lf 1135012667535654958) (lf 7583703087) (lf 7583703087)) (node (lf 138003407855819) (lf 6789149491433807593480) (lf 138003407855819) (lf 138003407855819)) (lf 115457138689183988937637950)) (node (node (lf 87970662170760) (lf 1134986279256424464) (lf 87970662170760) (lf 87970662170760)) (node (lf 8120705081) (lf 8855446074954330406990) (lf 8120705081) (lf 8120705081)) (node (lf 7852564517) (lf 7453367388276404027404) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 12550627475) (lf 1134990677302951960) (lf 12550627475) (lf 12550627475)) (node (lf 12027664488512300269574) (lf 738671709124853780) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210991) (lf 909817289648767012) (lf 7584210991) (lf 7584210991)) (lf 3285391)) (node (node (lf 125355399856260) (lf 105557411610668) (lf 125355399856260) (lf 125355399856260)) (node (lf 7583965201) (lf 101161445752888) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 828760191729549360) (lf 8121147479) (lf 8121147479)) (lf 1135014318682636312))) (node (node (node (lf 9597722763) (lf 1135020368882270286) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 1080987063388209198) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389402709) (lf 828737103596027912) (lf 8389402709) (lf 8389402709)) (lf 8658067553)) (node (node (lf 7748434236364146507923) (lf 8043645186436697161744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 9298140915524447191126) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040927463) (lf 747678905225494548) (lf 16040927463) (lf 16040927463)) (lf 3440955)) (node (node (lf 188431) (lf 8265105198911463276568) (lf 188431) (lf 188431)) (node (lf 1908873) (lf 860288694903832612) (lf 1908873) (lf 1908873)) (node (lf 111225898279995991999184976) (lf 8560172045895129923620) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3219847)) (node (node (lf 3288653833) (lf 864793387331960876) (lf 3288653833) (lf 3288653833)) (node (lf 8929206032956583854226) (lf 1062958370959122502) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077753) (lf 1098986069003108400) (lf 66528306077753) (lf 66528306077753)) (lf 1008913529384468508)))) (node (node (node (node (lf 1597575) (lf 136350381572140) (lf 1597575) (lf 1597575)) (node (lf 102266058326154) (lf 1080980466318344236) (lf 102266058326154) (lf 102266058326154)) (node (lf 1098995421161226388) (lf 1062977062656868447) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255135803) (lf 8707746009480191049784) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771370446980) (lf 1135030264486920288) (lf 85771370446980) (lf 85771370446980)) (node (lf 1351829) (lf 7822347334334842257472) (lf 1351829) (lf 1351829)) (node (lf 140752589668512) (lf 7453223273088327909388) (lf 140752589668512) (lf 140752589668512)) (lf 3219847)) (node (node (lf 12282175639) (lf 9298167898639304491024) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 105012487651336) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 7748515297854340235284) (lf 7315742763) (lf 7315742763)) (lf 3260743)) (node (node (lf 4362346521) (lf 954848888547033116) (lf 4362346521) (lf 4362346521)) (node (lf 7315529797) (lf 945860936248999974) (lf 7315529797) (lf 7315529797)) (node (lf 16443662547) (lf 1062940778772693030) (lf 16443662547) (lf 16443662547)) (lf 819744752043212816))) (node (node (node (lf 10000375941) (lf 138551552344110) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 1135007169977434158) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1843413) (lf 7231790284410349322248) (lf 1843413) (lf 1843413)) (node (lf 141304224719085) (lf 9003056050843736145988) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 44533509398541) (lf 9150287701274697891856) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651925158) (lf 9150666030031676768320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 828739301008605196) (lf 1990851) (lf 1990851)) (lf 3391773)) (node (node (lf 10268876937) (lf 1080947480969183256) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 860278797688422412) (lf 1614019) (lf 1614019)) (node (lf 7584194605) (lf 747687703466000420) (lf 7584194605) (lf 7584194605)) (lf 3318163)) (node (node (lf 303139) (lf 8855392004271011168284) (lf 303139) (lf 303139)) (node (lf 131405532684431) (lf 5369225264) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664576213) (lf 828755793683021866) (lf 139104664576213) (lf 139104664576213)) (lf 89620398587928))) (node (node (node (lf 7305658333200028598407) (lf 963875884313002048) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477613) (lf 1080977167783411758) (lf 4362477613) (lf 4362477613)) (node (lf 1126021967331868826) (lf 8707610875103090622472) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105535)) (node (node (lf 1812111379) (lf 954842291477266448) (lf 1812111379) (lf 1812111379)) (node (lf 12416639129) (lf 8265105231896812109908) (lf 12416639129) (lf 12416639129)) (node (lf 15638241477) (lf 909804095912099852) (lf 15638241477) (lf 15638241477)) (lf 3522863)) (node (node (lf 14698373275) (lf 7822284261949826400280) (lf 14698373275) (lf 14698373275)) (node (lf 15503843527) (lf 122605479002132) (lf 15503843527) (lf 15503843527)) (node (lf 16175194343) (lf 1062939679261065252) (lf 16175194343) (lf 16175194343)) (lf 3178869)) (node (node (lf 3691307015) (lf 123151745138732) (lf 3691307015) (lf 3691307015)) (node (lf 50033618231379) (lf 891820484734795844) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 882806686598234160) (lf 16712130791) (lf 16712130791)) (lf 107212853067804))) (node (node (node (lf 11476787339) (lf 1008922877850550356) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 1135039055815114798) (lf 12282388627) (lf 12282388627)) (node (lf 8389402653) (lf 882780299124572168) (lf 8389402653) (lf 8389402653)) (lf 8658034753)) (node (node (lf 10182728842672787832836) (lf 9298023783451228373008) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824107) (lf 9298239994716249522262) (lf 12550824107) (lf 12550824107)) (node (lf 16040911015) (lf 765693303735009300) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 1319063) (lf 9150666008041444212760) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 909832139095752740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225898279994892218925104) (lf 8560199067492894195748) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3383707)) (node (node (lf 7046750217) (lf 1116994970222805036) (lf 7046750217) (lf 7046750217)) (node (lf 7852433491) (lf 1044946177043005514) (lf 7852433491) (lf 7852433491)) (node (lf 13872528070710259417144) (lf 1044946171204288560) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 10939121708)))) (node (node (node (node (lf 1335443) (lf 107215269134382) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1080981565829988396) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248573974) (lf 6051162634893771505672) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 8707773031077955321912) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239499) (lf 684626311284719632) (lf 3154239499) (lf 3154239499)) (node (lf 1098979476094877844) (lf 8265096213702441074752) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1892581) (lf 9002749775282748817420) (lf 1892581) (lf 1892581)) (lf 3326217)) (node (node (lf 14429905047) (lf 7822122132363240767512) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 882780300131205128) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 1044916484390387732) (lf 16846266603) (lf 16846266603)) (lf 3359055)) (node (node (lf 6510092321) (lf 1134992876326207516) (lf 6510092321) (lf 6510092321)) (node (lf 7315529741) (lf 105014769352746) (lf 7315529741) (lf 7315529741)) (node (lf 16846315731) (lf 8560118003799113007142) (lf 16846315731) (lf 16846315731)) (lf 878307490117713936))) (node (node (node (lf 13221666949) (lf 963877534855512118) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 1135009369000722478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16711852185) (lf 6125057697579801018376) (lf 16711852185) (lf 16711852185)) (lf 1056891)) (node (node (lf 82209907429036952849072140) (lf 837748699420786704) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515577) (lf 8265096221399022469198) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 1044912086343614476) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 12416393353) (lf 837753097467314200) (lf 12416393353) (lf 12416393353)) (node (lf 1613893) (lf 122604942393356) (lf 1613893) (lf 1613893)) (node (lf 1135039063399416036) (lf 6789167521225479897124) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490145)) (node (node (lf 1351843) (lf 9150548916650155622428) (lf 1351843) (lf 1351843)) (node (lf 1071978770998018190) (lf 129755190755376) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980582645) (lf 1044928579018031146) (lf 16980582645) (lf 16980582645)) (lf 878307490654584856))) (node (node (node (lf 9731907719) (lf 1116999922857476160) (lf 9731907719) (lf 9731907719)) (node (lf 62126769446957) (lf 1080980466318344238) (lf 62126769446957) (lf 62126769446957)) (node (lf 794715) (lf 828737101985349640) (lf 794715) (lf 794715)) (lf 2023663)) (node (node (lf 10134659219) (lf 1080943082922688528) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 8855446078252865290324) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906676901) (lf 6125057704176870785044) (lf 15906676901) (lf 15906676901)) (lf 3326259)) (node (node (lf 86322065875085) (lf 9298023787849274884120) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 81370236452884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080995317913796814) (lf 7453313358275015016484) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3252619)) (node (node (lf 126455045701766) (lf 864791188308672556) (lf 126455045701766) (lf 126455045701766)) (node (lf 102158438020456222074355730) (lf 122608700489796) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 1044936275599491120) (lf 16577880247) (lf 16577880247)) (lf 878304192388087836))) (node (node (node (lf 13624500363) (lf 1008923975214694486) (lf 13624500363) (lf 13624500363)) (node (lf 1515699) (lf 9150449851752004452406) (lf 1515699) (lf 1515699)) (node (lf 1024029) (lf 8707773004689676255240) (lf 1024029) (lf 1024029)) (lf 17249050873)) (node (node (lf 10182981046451145187332) (lf 9150512881256066826256) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581243) (lf 9298167939321234718810) (lf 1581243) (lf 1581243)) (node (lf 1908841) (lf 882786895388868628) (lf 1908841) (lf 1908841)) (lf 3473729)) (node (node (lf 1269903) (lf 927827290380140572) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 1062954526426628132) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731837160) (lf 8707908128071660404772) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539327)) (node (node (lf 3825508361) (lf 963875879145439276) (lf 3825508361) (lf 3825508361)) (node (lf 64327135158293) (lf 1062972121162809418) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456441) (lf 129749620490288) (lf 136905775456441) (lf 136905775456441)) (lf 102265520603180))))) (node (node (node (node (node (lf 1106053) (lf 116561319460908) (lf 1106053) (lf 1106053)) (node (lf 7046832137) (lf 1135012667535654956) (lf 7046832137) (lf 7046832137)) (node (lf 14295916741) (lf 129749620613200) (lf 14295916741) (lf 14295916741)) (node (lf 17249018089) (lf 1099005860212703280) (lf 17249018089) (lf 17249018089))) (node (node (lf 3020136461) (lf 1008926176385433690) (lf 3020136461) (lf 3020136461)) (node (lf 2007219) (lf 9298122883533751631926) (lf 2007219) (lf 2007219)) (node (lf 778319) (lf 666609713886167052) (lf 778319) (lf 778319)) (lf 17249018081)) (node (node (lf 7822122132367603810436) (lf 8265105194513416765456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2072769) (lf 129755190755423) (lf 2072769) (lf 2072769)) (node (lf 136905372803301) (lf 1098959680723877908) (lf 136905372803301) (lf 136905372803301)) (lf 3195205)) (node (node (lf 1564815) (lf 1080949679992438812) (lf 1564815) (lf 1564815)) (node (lf 5436432397) (lf 105014500917286) (lf 5436432397) (lf 5436432397)) (node (lf 1990771) (lf 801731996492890150) (lf 1990771) (lf 1990771)) (lf 878285499884830736))) (node (node (node (lf 1409392645) (lf 119859854393390) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 1117015860944044076) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 7453115184498247565320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 8707908139066776682552) (lf 2072701) (lf 2072701))) (node (node (lf 9731956875) (lf 702640709794234384) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 8265105220901695832128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 8707610877302113878028) (lf 1925351) (lf 1925351)) (lf 3326229)) (node (node (lf 10330428900450345598996) (lf 819738698689380376) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 96718788228421268019740704) (lf 122604673957896) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250187) (lf 9003056024455457079316) (lf 16846250187) (lf 16846250187)) (lf 3277139)) (node (node (lf 10805780625) (lf 8043645193033766928412) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 945849386612178986) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 9002893904764476096550) (lf 68727597867093) (lf 68727597867093)) (lf 1008895936393117712))) (node (node (node (lf 4764803079) (lf 1135007172595253302) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365777) (lf 1008911876090232878) (lf 26941189365777) (lf 26941189365777)) (node (lf 1794139) (lf 8560027915313891016712) (lf 1794139) (lf 1794139)) (lf 1007727)) (node (node (lf 720655664502898824) (lf 1008885487811002384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639543) (lf 9150548944137946316878) (lf 8120639543) (lf 8120639543)) (node (lf 7315693637) (lf 828739302619283468) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 10537361555) (lf 1008889885857529880) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 1062972117002059788) (lf 1630279) (lf 1630279)) (node (lf 138554573168868) (lf 801730896981262372) (lf 138554573168868) (lf 138554573168868)) (lf 3309923)) (node (node (lf 6778363941) (lf 9298167905236374257692) (lf 6778363941) (lf 6778363941)) (node (lf 53331750412305) (lf 891813887665029176) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549845) (lf 9002839863767970807850) (lf 16980549845) (lf 16980549845)) (lf 1008913529116033048))) (node (node (node (lf 1138699) (lf 1008919577168183374) (lf 1138699) (lf 1138699)) (node (lf 62126769446929) (lf 1135024762163740718) (lf 62126769446929) (lf 62126769446929)) (node (lf 745501) (lf 1062924286098276360) (lf 745501) (lf 745501)) (lf 2105473)) (node (node (lf 12013756563) (lf 7600923328666862616592) (lf 12013756563) (lf 12013756563)) (node (lf 1116998273120780440) (lf 8265123247394833252438) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7449944167) (lf 8560027921910960783380) (lf 7449944167) (lf 7449944167)) (lf 3522871)) (node (node (lf 270359) (lf 8855392002071987912728) (lf 270359) (lf 270359)) (node (lf 1908933) (lf 105014366699556) (lf 1908933) (lf 1908933)) (node (lf 70926084186161) (lf 7453367401470543560740) (lf 70926084186161) (lf 70926084186161)) (lf 3506553)) (node (node (lf 2617548809) (lf 1080963973643681836) (lf 2617548809) (lf 2617548809)) (node (lf 8929206034056162730178) (lf 1062972120760156228) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 945863679390810160) (lf 2039929) (lf 2039929)) (lf 963877533110681628)))) (node (node (node (node (lf 1597573) (lf 123158389325868) (lf 1597573) (lf 1597573)) (node (lf 58827026571307) (lf 1117005965339246636) (lf 58827026571307) (lf 58827026571307)) (node (lf 117112149942421) (lf 1044950569250971730) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854497302812360888) (lf 7453367412465659838520) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 702640716170477700) (lf 1080987068958376032) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515669) (lf 9298023806540972556346) (lf 1515669) (lf 1515669)) (node (lf 1827023) (lf 738667307924226060) (lf 1827023) (lf 1827023)) (lf 17248821441)) (node (node (lf 5838921751) (lf 9298140877041540218896) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 738665112055087112) (lf 1564735) (lf 1564735)) (node (lf 1117024664621465828) (lf 7748461254658811691028) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162439)) (node (node (lf 4362346525) (lf 837755296490569756) (lf 4362346525) (lf 4362346525)) (node (lf 893003) (lf 909832139229970470) (lf 893003) (lf 893003)) (node (lf 7718199347) (lf 91264834207782) (lf 7718199347) (lf 7718199347)) (lf 107212047745040))) (node (node (node (lf 9463472261) (lf 131952334995502) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 1135043453861691436) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040023) (lf 6051198663690790535176) (lf 2040023) (lf 2040023)) (node (lf 14020102025499227619436) (lf 1062957271447371844) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13892706439) (lf 8043483056850111528976) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669463) (lf 8855446067257749012544) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990891) (lf 8560054939110678544396) (lf 1990891) (lf 1990891)) (lf 3473689)) (node (node (lf 101715094462601) (lf 954846689523761176) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 1004384090159480844) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 6789149506826970382372) (lf 1941613) (lf 1941613)) (lf 3490135)) (node (node (lf 15100813457) (lf 8265069172313467502620) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 107758515421232) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250566740) (lf 9002956955159259398182) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 878287699444989976))) (node (node (node (lf 13355835527) (lf 927848738507571264) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622097) (lf 954876376337989678) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003407855771) (lf 7231871349203642138632) (lf 138003407855771) (lf 138003407855771)) (lf 2105595)) (node (node (lf 87970662154376) (lf 837748699420803088) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524816023577) (lf 9150593980134220103758) (lf 66524816023577) (lf 66524816023577)) (node (lf 6778560549) (lf 882782498147827724) (lf 6778560549) (lf 6778560549)) (lf 3440943)) (node (node (lf 14698111123) (lf 7084369463003828371480) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 1004392886789505044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 90165322580004) (lf 7449731119) (lf 7449731119)) (lf 3457393)) (node (node (lf 1368103) (lf 113254932529196) (lf 1368103) (lf 1368103)) (node (lf 62128917192721) (lf 122607895183416) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 97861903990832) (lf 8121147447) (lf 8121147447)) (lf 89620667007004))) (node (node (node (lf 10403029131) (lf 963886879429279828) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 1117015860944044078) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510256157) (lf 8560117987306438590472) (lf 6510256157) (lf 6510256157)) (lf 8658067521)) (node (node (lf 1220629) (lf 8265006115321614434320) (lf 1220629) (lf 1220629)) (node (lf 67623924883483) (lf 8855446079352376918102) (lf 67623924883483) (lf 67623924883483)) (node (lf 16577798375) (lf 7231871355800711905300) (lf 16577798375) (lf 16577798375)) (lf 3473723)) (node (node (lf 778263) (lf 9298122867041077215256) (lf 778263) (lf 778263)) (node (lf 127556637982856) (lf 882810541331480612) (lf 127556637982856) (lf 127556637982856)) (node (lf 111225344864161882050265136) (lf 8707745998485074772004) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3391869)) (node (node (lf 7046832167) (lf 927843783054671916) (lf 7046832167) (lf 7046832167)) (node (lf 8929206034056095482002) (lf 1098987168514957382) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 108857020432432) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1080971123422527516)))) (node (node (node (node (lf 1204363) (lf 136352529055788) (lf 1204363) (lf 1204363)) (node (lf 128655344099490) (lf 1117009263874179116) (lf 128655344099490) (lf 128655344099490)) (node (lf 1761367) (lf 1062977070374420584) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 9002893914660080746552) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771571798148) (lf 1135043458626453624) (lf 85771571798148) (lf 85771571798148)) (node (lf 2007205) (lf 7896134310629814681664) (lf 2007205) (lf 2007205)) (node (lf 942181) (lf 738667310071709708) (lf 942181) (lf 942181)) (lf 3285391)) (node (node (lf 14429659287) (lf 9150666003643397701648) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 74773166424072) (lf 516143) (lf 516143)) (node (lf 8255266859) (lf 9002893894868871446548) (lf 8255266859) (lf 8255266859)) (lf 3162443)) (node (node (lf 6509830169) (lf 1008892084880785436) (lf 6509830169) (lf 6509830169)) (node (lf 5436383245) (lf 1044940128051331110) (lf 5436383245) (lf 5436383245)) (node (lf 16443662515) (lf 1098969576328527910) (lf 16443662515) (lf 16443662515)) (lf 878301992559493136))) (node (node (node (lf 11074117765) (lf 837769597188259894) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349415) (lf 864793387331960878) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711950549) (lf 7748299118475156291592) (lf 16711950549) (lf 16711950549)) (node (lf 17249050861) (lf 9003074065242245660740) (lf 17249050861) (lf 17249050861))) (node (node (lf 44533509398537) (lf 9297861653864642740240) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925142) (lf 9298239982621621616704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 882782497342357516) (lf 1990819) (lf 1990819)) (lf 3359007)) (node (node (lf 12416393365) (lf 1116976278525018136) (lf 12416393365) (lf 12416393365)) (node (lf 1630403) (lf 105012756086796) (lf 1630403) (lf 1630403)) (node (lf 8389500973) (lf 8560036937906308562980) (lf 8389500973) (lf 8389500973)) (lf 3375457)) (node (node (lf 319523) (lf 9298113862040845713436) (lf 319523) (lf 319523)) (node (lf 1071978770998051014) (lf 12818448432) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549875) (lf 882798990016774186) (lf 16980549875) (lf 16980549875)) (lf 107212584632344))) (node (node (node (lf 1122313) (lf 963877535526600768) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 1135020364117164078) (lf 3288702993) (lf 3288702993)) (node (lf 1126021967331803290) (lf 765686706665242632) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2056439)) (node (node (lf 3422724115) (lf 963849490866225168) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 8855401042256591503444) (lf 16711622839) (lf 16711622839)) (node (lf 15638241445) (lf 8707773006888699510796) (lf 15638241445) (lf 15638241445)) (lf 3162419)) (node (node (lf 1286173) (lf 8265006119719660945432) (lf 1286173) (lf 1286173)) (node (lf 13893165191) (lf 882786897200971796) (lf 13893165191) (lf 13893165191)) (node (lf 16175194319) (lf 1098968476816900132) (lf 16175194319) (lf 16175194319)) (lf 3277173)) (node (node (lf 6912663591) (lf 131948911902764) (lf 6912663591) (lf 6912663591)) (node (lf 102158438020456222141603906) (lf 909834883244310596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 909828284765110320) (lf 16712130775) (lf 16712130775)) (lf 819744752848519196))) (node (node (node (lf 13624270987) (lf 1080980471888609364) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 1135043453861691438) (lf 16308953267) (lf 16308953267)) (node (lf 1024085) (lf 7748515291257270468616) (lf 1024085) (lf 1024085)) (lf 8657969249)) (node (node (lf 10182981046451145187346) (lf 7822347307946563190800) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16845856947) (lf 9298276023513268551766) (lf 16845856947) (lf 16845856947)) (node (lf 16577781959) (lf 8707628896098669903892) (lf 16577781959) (lf 16577781959)) (lf 3375425)) (node (node (lf 1319055) (lf 85764994334748) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 90166329475108) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107241) (lf 8707773020082839044132) (lf 132507192107241) (lf 132507192107241)) (lf 3408255)) (node (node (lf 3825606693) (lf 1135009369000722476) (lf 3825606693) (lf 3825606693)) (node (lf 5704933397) (lf 1044946171204460618) (lf 5704933397) (lf 5704933397)) (node (lf 13872528070710125199416) (lf 1062960569982206000) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 13086605356)))) (node (node (node (node (lf 1597587) (lf 113260637044782) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1117010363385823276) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134471) (lf 6124949611188743929864) (lf 14430134471) (lf 14430134471)) (node (lf 16846315707) (lf 1044936275599687736) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723147) (lf 7084234350616960499728) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 8855392024062220468288) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 747674507178983436) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 7896026202252887867526) (lf 7895909108658213191704) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581121) (lf 891787499385962504) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 1062930883168305172) (lf 15906726091) (lf 15906726091)) (lf 3457359)) (node (node (lf 10805813401) (lf 7084369465202851627036) (lf 10805813401) (lf 10805813401)) (node (lf 892997) (lf 860285396771553322) (lf 892997) (lf 892997)) (node (lf 16846315699) (lf 8707691956389057855526) (lf 16846315699) (lf 16846315699)) (lf 954870333050617872))) (node (node (node (lf 13221798021) (lf 981884785264377910) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 927847081589604398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 2040033) (lf 6272631650169745866760) (lf 2040033) (lf 2040033)) (lf 1056887)) (node (node (lf 82209907429036952849072136) (lf 864770297587662864) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4362543159) (lf 8855392031758801862734) (lf 4362543159) (lf 4362543159)) (node (lf 7852597349) (lf 1062926485121531916) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 6789122479188201341064) (lf 864774695634190360) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11953940565910645915652) (lf 945832893937762316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399416036) (lf 765702101975515172) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3514795)) (node (node (lf 1368227) (lf 8265123215508996046876) (lf 1368227) (lf 1368227)) (node (lf 6510223439) (lf 134153237332016) (lf 6510223439) (lf 6510223439)) (node (lf 16712114405) (lf 1062942977795948586) (lf 16712114405) (lf 16712114405)) (lf 927848735823216664))) (node (node (node (lf 9731907717) (lf 1135012667535679552) (lf 9731907717) (lf 9731907717)) (node (lf 62125695672337) (lf 1117009263874179118) (lf 62125695672337) (lf 62125695672337)) (node (lf 8389402715) (lf 882780298319101960) (lf 8389402715) (lf 8389402715)) (lf 2023615)) (node (node (lf 10403094675) (lf 1116971880478523408) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 9150593983432754987092) (lf 12953526425) (lf 12953526425)) (node (lf 16443547845) (lf 6272631656766815633428) (lf 16443547845) (lf 16443547845)) (lf 3359031)) (node (node (lf 10537361549) (lf 7896134288639582126104) (lf 10537361549) (lf 10537361549)) (node (lf 1630405) (lf 1062930883168428052) (lf 1630405) (lf 1630405)) (node (lf 1974385) (lf 828752496758816804) (lf 1974385) (lf 1974385)) (lf 3375481)) (node (node (lf 1035927981061849222) (lf 927841584031383596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410953392339) (lf 945863680263340100) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781975) (lf 1062950674377408560) (lf 16577781975) (lf 16577781975)) (lf 864780749122306076))) (node (node (node (lf 1155085) (lf 1008923977362178134) (lf 1155085) (lf 1155085)) (node (lf 12416606373) (lf 9298023804341949300790) (lf 12416606373) (lf 12416606373)) (node (lf 1826911) (lf 1044909887320621064) (lf 1826911) (lf 1826911)) (lf 17249050865)) (node (node (lf 10268876947) (lf 7896161305839299887120) (lf 10268876947) (lf 10268876947)) (node (lf 16980123835) (lf 9298240000213807661152) (lf 16980123835) (lf 16980123835)) (node (lf 8121032807) (lf 81369229557780) (lf 8121032807) (lf 8121032807)) (lf 3506497)) (node (node (lf 1564827) (lf 954848888547016732) (lf 1564827) (lf 1564827)) (node (lf 1053962173196812426) (lf 1062939679261450276) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507124990184) (lf 9003056033251550101540) (lf 132507124990184) (lf 132507124990184)) (lf 89620667195420)) (node (node (lf 7046897701) (lf 981890277923356716) (lf 7046897701) (lf 7046897701)) (node (lf 7852433477) (lf 115455096930384) (lf 7852433477) (lf 7852433477)) (node (lf 16712130745) (lf 134148203872304) (lf 16712130745) (lf 16712130745)) (lf 105564055535660))))))
set_option maxRecDepth 524288 in
private def p22834 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x355a3bcc3f919f91dde6118c67044e315a3bac6ad02551dce0df8e9a8ee33a24743476f8592394a3b6c18d1c891dae12a8cf08ec70c5c748475d929e254236bc3110dad1d460da8e8e8e7f1a342c047358d1639a2399c0291cbd1c0e0158e66864f0c44193423d862e08f21bac33106e90d2e197834a86a30cbc1a842a7862a0a9a11fc317047d0a8e18a82a284830c5c12041c9836a0722138c1bb04e10f5e1888e3c86470c44191432186220c821a6c32f06990d3e197834e86670ccc1eb43dd86660f721ecc33307b10eb624383ac8d731c0c35c47018e061c02379c7030de51b9e38186e68dab1c0c36a41718e7e05c237ac73f0e651a8639f86a08d631cfc35846c78dea1b1a34ec6f50d391b7637a86dc800b1cd400247298e6a1ca23a7c7510e9d1c7e3a8871e8da31d4436846cb8ea21b2a396c7630e591d5e3b8876e8dd71dc437546c98ee21b223a2c7750e891a663ba86988e631dd4398472b8eea1caa38ec7750e391ba63ba86e88dbf1dd436f474d8e9a1d5a38dc75d0e3515463b685508e871dac3a146918ed61a42391c76b0e4519363be864c8e971ddc32647498ef619323a3c7790c991d163b9864c8aa31d2c2a8449b8e8a126a3a1c74309351afe3a4849a8d7b1d1c24d41718d7a05c235dc6bb02e11ae635f81708d6f1ae40b846998d6e05c2002c69900091a46348800485e70c4c179444b8906112a20dc48508351076242841c87b70ccc1ed4eb3866a3aca757c48b1d5d181e2458606865706c419541df837e077a71fc3351c7d256e19a895a9cdb19ec7364e7d867239f2742c5a11d0939ce19c8e7285e30c4c1784e7b867239ea717c48b1c5d08560e082148433070410c42178382085a24ac3391c7d11462458450868b0cd41a2437b86720dea1bcc33906f10ee624783b8876f123c1db43bd891e0ef215ac31d05690ae618e82b885770c7415d43e786760f9a17dc31b05f5076e0df81da83c306fc0f043ef86760fba1f4c33b07d107660df81d8884f123421342b3863a0aca15bc31d056d09ee0e1827a8437070410d435d866e0d721bec33906f90dfe19c837e87db0cec1f644598916116222ac48b08a9114e245845288af122c22b448989121252756c3371d593b2e26e8e7e9cc70c747314eb59d6a0332764c7390d5b1d8c3564ec7841a34ea762c02b067d3b0e07d8ec18d4e0cfa397c73f0e5d1b863b186e09d7f016462e4ebd834e033275dc5ab1d730cfc38587589b4f035c53e4cef99de369a75bc6a50eb13ad602681dc9d67136c1a24eb18a7214ec25c4eaf82a6181a756c05309f60d7219fc32d067d3aae00784a3012d368e255801503b933c612b825911e10fae19d83ea99df33bc67884051b4533be1fe83f919dd35ae0318ce5834e04fa671cce51ad60fdc67144938902124a754c5550aa612e2753c31d022a0aca752c7390ec31d8c3b0494f85a20b1c166894e9d4713c42874e8b89c63a2a6d7c0cf0e0929f6196802b01f21a9c19f43eb8b420faa4a8ca7d12a1369e6798daf07f6369a701cded1a0e0fec70143eb81d60faa4e2c47908d62712750c17302f604fa74fc0310096019253ec2cb058a29f24adc03f068925464a882bf12b53a76007801500c93a6e74c81df8096077a74cc4f909ea1992137c1bb04dd3a5e0cf813e99cb10041f98ce49d2b0cec1f54e93837e13c40ed4e91813208fa195c68f0655335e66b8e9107123342748c38f19af335c1cf8ccc8e171cd43854e8f81b200a41fe8e5f1cba03e2352c7350d493a3616885aa8d4f1c3437a86a69d1700fc04b4e4789f6391a1ddc48901560eea71bc54d062e094c04c823c8daf19bc19146098c2e19f433245fd8bfa182433240cf8ed61b5a064c0cf02ee0322264ce8b099a132471b4e8b9ade13146b84e8983f207b46984e879a96079c6c54e8581d60fba152c31505491a6e34d87069d07135c04b4e6d862239b2740c4d71cff00dc04b4e7d80e60dea366c7750d991ad667081e719d918663b886b48c2f186430b84b8839b353c6c781e718c5025e0de81cc8127024c004809683bb06fc0ee4e7b80e60df2723c1bf1c8d39e66fe838b1be5320618c868905b60caa63acc7519020e2c63d4e7786320caa027c337035a033402780ab06b939d62a6824d0ae539ce039837e9c5f18741f1845499b339cc71783a119b139ce1cf83a5199d39c6268851f0a8139be37f873d8e7e1cf2736c19d064d0bc630a814505e139ae18d86230aa61992734c1b10655399e20280d701f51a6e3b6869a9ccb1cac3ba86a88d2f1a5c3ab85ac9cc7178c08e82b69cc315e42bb86649cbf13340e44e5d8d861a8e3a686a29cb704342e68e59825617d472bc6b10e7e1d9a72ac5570b01394e18a810b0b9e0a9c2fa8e518dbe1dd43af46078c3611522fdc5fb0c0e19922c2c3391ca115fe2bf86530b093946295807d06f9037e06f80dd03111c9e24783ba8e2f0a5467f470f8ed61c5a349c6930e1d045e08b81888e231a5c39346d98d2e1b6234ac6950e2138ce26b84e309ba38ca34fc73b0a8f1d4434f45438a8e127c2a14e4f823604640104e4d822604440104e4b8c36052c22a4e498b0213442c14e4780a6077a192c3110649391604080b89b7f32c4654822f1b7d32c61158229043a32c2721cc8f1aaa089c69d4e418ad615a47134e3f80720d1271ec19d0645) (q (ReplayFast.packedGroup 6 0x1d440918b111f5e3e6c59a4fb386360c7407585a104f53ebe1b58b8d072e2e427d6c51f0a793e6e0138b650b5200a47cd81c90d8a1c2c1b3833f17193e6e1f88405171a2e1626a8e3e8eb70c6c18e85870b1609ec0758b948b532d447cd8b990b520e9459a45a996a23e6c5cc828517120a645cd858d004e2d94266828f17160c6c18e831902c62a341868b850c4e08944ee82c70b521d6c3638367039200b45c64f9b804e2d947cd8fa51f572e1410e8b869f373e6c1428b8905322e6c2c6802716ca13340e486c30e9a3eac2d582991f5a2e6a7d5cf9b05322e6c7d58fad86ce0ffc5c64fab85322e6c1478b8b004e2d9426681c90d861d341428b890b1a0c6c18c85ad0c4e3eac082830c9f570c7418c82c714f53e6e0138f9b16c91b5636a864c804f009c01b8e831f560a545a84fab852e3eac5cb8b9b097e2e6c1468b8b1d162e3401584051f460a0c5c44fab972e0a345c586630caa197c18c8b87052e2e442c18b9b0c1e15ac2f68ab492a70c6c18c8953127e08344954a8d86363e82013c28d17160c6c32a865f06322cd414b8b9b1f5a3ebc0138b970c1e17b45468a4b041a2e147d28b99045a2e1a013cb35052a2d44013829717360a0c5c4828d17163eac7d94fb189963a327d7cfad166a0a545a88027052e2e6c1418b89051a2e2c7d78b971f563e8c2628b991f4a2e1410f8b869f570a5c7d54faf966a0a545a88027052e2e6c1418b89051a2e2c25f8fa3080a3eba7d6c29717360a345c5831d1f5a3edc7d88b970bda3ee615f89e89f633eb47db8b35052a2d44013829717360a0c5c4828d17163ec47d48fa29f6f0a345c5831d063228147dac2c713b93eb659a829516a2009c1418b89052e2e6c1468b8b1f5a3ece7468fb1852e2e6c2658faf9d162e327d6c297051a195432f860f1f572e6c14a8b511f5310147ca4fa7940a0b044f44fa5863632b27d1c58d01ae3e8c13786db019e1a943aa80f9059e16aa7d1c2c305823ada746c58d01ae3e8c13786db019e1a943aa8e8d01f13e8e16282c71d6f03e475b85aa9f4301c410a4f9f89d20d4602383509f3b137c2088f929f3700b47ca4f99973208bc59a4f97899e3e561b38b8c9f2700cc1a24f9183f22e1a7c7c31d1f1b012c0ec4f8b8626184c3a2459f8dbe1bda2cdc59f0b353e263458ed89df30ddc77c4f878ca219742be441d8b9a043420e4f4f8336026c7a784929f0b055431284549f07029c05480209dc73b8c1934f4383623d0a7c0c5d1021e0a9a7bfc20d1e413df608685cd08353dee18280949ef3381464281f91af93dde0fe8d529eeb133c19f4f7385c21a2473b4f719ee208140fb8d7c9ee335540ff8e049edb3db47b88d6103f237727b8c2071edf08046a44f6d98ba31bc0fd8c429ed7124c7b386e70e813da6727802104ea0ada7afc2c91ebd3d9e164810b0b9e0a9a7b2c11d084d3d8e0cb812a9ec317342f849e3821604344f14f5f82163d6a074c0e901ca06224e0c47108e611744e04f5d821204aa4dbc47108e611ac4db4f5b8ce63b260cb8ec89e53001c008809491fb3ca448983bf11f93ca61e583c3159d2b0605785571e51241656083c712093d567aa8a2a9eb3088c5b34f47821e3d1a780c20d1e013d5e0388f529eab289c1e788ca9ea7148410c4ee1833a3b8235dc2570102323a05ec6bb01791a7e0cd869f017d14a6294821a9ea31ac43724f4f875a1c7e38f873a9e9b04340b84f4b8dce19327a4c33b0672114a7a3c5d105493d1609581431e75186630c815a9e871a3c2444f418c9e194c79fc4571e7b05f43934f3b8d5a1ada79cc17d08ad3cde0d28f1e9e6b0db42c14f3380fa0862788c66f1e220c9a798c0391d653cbe0be80cc9e5b1ab437d83269e5739e46f24f05843208542958f049e530d5c1de4f1798fe31140f48c5082933c5c19f4147828e05240104e37821604aa35dc5470d7515c62a680990e6e1cec36685470e9e38dc2b880bc9e4f32dc1c48cb89e4b0dcc2a783ac8b37166c3324571844e15c2791c3a11ceb0e446f147638e761d3c2a387370d9a099404c854d1cea1d8c0fa80be9e43050c30982f29e3f1a2c2444cad8a42085a246c2291959045e24681169e3b1a342c14f1b841a0bca78cc6811dd93b262498ec902553c5e363870c8d3f1a7c2494f15830604fa789c3231e233b4c0954f0f9c9e0ae2786c62508b13c2e08a82b69e13325c656821d1975023e01a808e9e0f02a40664f0582aa115a781c0ab01993c060a2861505e53bfe0f380b89dfb045415c4efb80c63af277cc35509713bde02581dc9deb08946c14ef381560ef42c1836586ca0332778c4f103b93bbe086812a9ddb06942444eeb8296115a774c36301993b5676a85708aeb0d4c1dc456f8aea19042b74ee5831e3b92773cee10e7b1bfc39e84929dcb19e41924ee38d421bfa770c67b06493b7e03980949dbb0e5465b4edb8c36115a31ec63d06493b660d78488846b021c29a82348c3318643554ed7859609841904ed58ea6124a769c6b10dfd1d4e39e87529da3153c11f4ecf8e221c226b4c38d1ad13b360fa8d528eeb04343ba432b86320caa74dc70b0d793a4602c808101813a3e00286bc9d1313442874e69835239da733c1710e91397e2ab83bc9ca700440324e4589963aea71ec74d093533c62688ea292a3155c2bd477d8aae160a3bdcd4b0996) (ReplayFast.packedGroup 6 0x2d560fd8b54968730145cc8b43070e0e745c54b998916123c73e838317f12e5e75285f497172e2c5fc4b918b1a16b25c7c2d11cb50d2e250834a8d2f1a5c3844b01893a2c025c5cb5b182d2e26245848f06f60de4004849f0689028e04f80a30d212e1e3b085f497030a4431d47538ea615ca5bdc4af0a892d9619d8e8496b7122c2478b518a3e0de2589cf231e4d0b960d482e51ced29e61118c588ea31d4419946c58c361142361c5210a89177e2ef84b88b83147c1be41d78432129c0ee41c98bc63d9207dc0170129027607d8b5101f62e3c07d81d7013a0fc40688b5b03920e4c5e041c98522133c01680050392078c5df421186462c842f841c981ae2a34002858d0b82078c0f481e703922eec5c58b1283af2e1c07d409d81f602745c341d5802e024204ec0fb01a202745c741b7836e07540eb8e8e813b02741088405000a078c0f28bbf05222eaa108c00503c62d4a04ec09d151a00140f18b9c813b02745b28ba8813b2e041088b7b099e00b404e821d177d084606b84cf005a0cb400281b706361634361873314f207540eb81d1147208441098e8e8d87163436286c30d4a1d34381847d0b592e065c0821d16a52e0653c800516fb07444e84b5b87262d6a5bdc38916f529e618d831d14f228c410689e096f72dec002829103ca2f225bdc39f16d62f14002831d177a08dc518829105422f425b5c63916d52dd6267802d03912dae26c8b4b8a3e1512598c5f1064e2c8638087688eb309c436e86be8e531c0419346c18cea0c9a07dc0d116de1b045b68b6b0e520c6c18c828f05222d2c5c080d70056163459887590d4a03ec0ab8b2106192cc6265802b06360c642d68627061a055c7614b2197021634265802b0c4e29fe75c85ac8e530a3c1488b4b080a2e02360c00503d62d9a316c26f0d821b6a068cb89050603441438b8081a32e247d9828317222cc45b7862d14fe2d2c18d831d04f603445bd83f90b161ca42d6802b16421c2419f4b2180561a8c38880fb08d20f6a394c02b07f23ae2316cfb316f60fe42c584af0c5a2df43948b210b5a1d5439183db088e39cc2248b74964312bc25086270a8918b6316872996421ca2316c62d0e530a145a5462d895e3ecc5bd83f90b161ca43ac862d0b591ca62c583fb0e520f6c223838b1ce62dd25cac12314f92e465c48b9109960a0c5b74b9197120a1c1418b80971f00140f18b36971b00440484b5196a200125c4c00503ca2e225c5c31d063204f430682e6971300140f1827d17552e1e5d68b6583c600125a8c1e303ca2eaa2d5c5ed0b552c4e58a821d16250c3e16089c8800b001418e8e93061d2cd60b180949643035c06c8b6b1f662dea34dc69b067d2c4616482cf13b92c0625385449573001c04b4a8f8cc619542c14a8b894e14f21abc4d90b9212bc29e430f800a0c3c1ab4a83893a129c2a04a7f86360c74070827a92a7395c093435786ae3e3c1b74911857e2a0a47dc51f1cf51d6e2028da68d831c2c19f430f800a0c74187849d03b50d2e0058344861f001418786c106951d4638887148d8310ec18e831908721d741738bca8cb7121c052817086970c741a5430f863a0c3c1a5c345000e0762187c30f0d820d2c32d817f080e1152360c30f0caa05e4244838306ce0da45908bf50cc6061c32a81790b0603345d880b70ad6103e48883bf11f50d5e18e8e4686970c741bc837b094e00440f0430f8cc6061c18e83bd06aa0d5c0f040a18a3e39ca002c65b02fe00145a880a1171a00f45c8839907360e0c5cc8b35171e136c039851f068a0dfc207845481430e4c5c8409d82920722013c4e906950016002802708062e6a013c00507e210045c684df1f260c3a002c02716ca00140da809d17361b0405087328d8302745cd875b004e2d9426687510052170636286c30d4a1d344a9409d813a0c3e58880271f222d9204ec02716ca00a40028f9d171a133c04e86c50392028612a8b86813b009c5b2875100521a9407d839f173218e40504005804e2d9404e8b9709860c3c36080290ea2072436286a514fe2e6c2e080fb08fa00122e0c6c114fe2e6c2e083f108022e3426f8f9294ff009c5b2809d172e130c18786c100520724361874d0d8a1a943a8875b0806254e07d85ad0c4e0282360cb51051e1b0242fc6e50d62049a428c13705cd1b060138b65013a2e5c0ff8b8a861f009c1878b648b8302745cb802716ca0804588409d804e2d9404e830f861e3eaa2d4c12312a50c3e0138b65151a3e947cc40a182ae0c6c18c830c813b009c5b28f97004e2d942d480290632072436286c117362e240028b9508f20c2c4bd40058d4a1d440138b65005206d4580831b061e0c7418c80f901f6062c04e8aa31516290453d88510b7a050c0858aa1000a3d9a04ec6a5004e2d94014875101f603e40c581b516020c6c187831d063217042e38ab910be2a3c53f8a4d1ece050c08580058dca05c4050809d00092e263138b89172b16a43608b9517353e562ca85c8972b0fc426986030b9216545ca83fb1f292e260138b650b5200a40e486c50d4a1d4423e80fa8eb716343ad8b888ea3036406b8b951f662e22360c02716ca16a401481c90d861d3436286a50d82033c3a8827d1712035c2c6826f1f5216b40138b65005213f42d580f91f3719a43b747518b4a009c5b285a901de2e2c14e8fb3172a))) (q (ReplayFast.packedGroup 6 0x49a67cccf9043a33aa7ebcead06dd04b6285812c9e7724ac49282511269367e2e782c90be915b633b856d092536160558ebc994f050c638cf3b024d315607381888ae304ac72b85f089cb171427242ed8a2e315417681ad1fad0bb662a82ed025a08ac65882290ae2078c6534c5585da31c4115821d03c607e462a849f093a2d5477b8d8498ab31642b88c5498e304b47a18653025a145c7ea82ed03c607ec6388a2505be0b84169893514563ebc4f34c71825a0c1c126812d02cf0c144bb89db08ea2752096cd9f18e104a6096816702513f3e0a186131ccd3f2612c8fce8a2f20447ee85169f1f1dac7e48f8f119134961108d3c85db0bb46928fe69fd308140f58d369fcf194c2858fd51021390633a8f128acb390471085651c3d256616889589fc73f8c63781ef18993f8e10381ed1b3938e610181eb1879326e1808094845b08b464d4d259a4a0db471c4fd7893e12747eb80ca9e2706547894fcb80e602427e3c02f1f8138e6692828d1c7134961768d25093e12742ae80ab019a06b4285c2590a1535de0aa82fa9adf3f2c6bb83891add3efe1df84fe80a7014c0ee4d59987a07bc6234d4380a23f1a692c81105d9326e6a1821f1935204612c88109a3f0c140494c8d844230fa116c22d044232322cfc675032a167a68ecd7b044234fa46ec195170d204e32c86530c75204612b824311b9159e557824514d9142e12a824314910ca6194856b0ad23492194cd1f0aca3472176c2ed0ace0ca42854773860e1d6623a8a2c8a17194c2858fd50a2f1d64464450b8a160db4329850b140609844648d591456145c33a8063126a065419186fb0d5a015c32c86610cba35840f78d2f0ee620441438fbe8a17194c4098a031cee3f540d488c9126a01646218f270a2e142c515432985da3f8c1944e678b9e042c7334fe386da38e61488fbe8653159c7f183290eb238e44644fe58ce6065c2494fe38ace280c2b388129fc30efc7064fdf84ca230a7eec24d04ca22e27ecc10b1d913f467c5875e9f8f0aac0f04fc180de057c04a4e298dc23e022b3c2ed0ca6159c6cf83071faa38a27aec92513aa3d7c4e44e9f850e0ada714cfc71d3e0db47148f710ad215946bc4e9f8a62358c1018c488b3f3d9c2cf83229d1b0b0c4934e299ac615946b04d598ca619742df850b0c1d159e1768291051e09f46cf82e105a60b7c2b3862d849a24922b3ce2906da135427e84bb0c5a15a412689d9188a09344e485671d1918b627e8d6f1b0233a46ac8c490c5a00ac202858d1c8a19c4746c1ed0edd38e624f849d1fb118b66b78d8119d2356401584050b1a035c3164e299c5238e46be4e3b8ebe1da436f8701054e059c1914e398ad235e2714c5651f810bb61768e29051a0c1c182832b1c6728b44c38475144938a61768c70970f0c8c5c386fa9c1b06547e842ed85da0a346cf86531faa0c1c2988fc69c1709944654d9f84c609344e64c719406204e12489d690233d7415b47598496275a2f4c435142913fe0ce8fd085db0bb427f4517859a0b445018e69126913fe26b828d09c238ec71984bb1c4e0a541418d251c1a00ac2028e8c85db38e4146865318e23f5450184d709c219743078a2b0cea0c44408881309c612ec2a481ef040a367c27f829505062f4c70a8e290ae234447058dc50b1a17a406b851705da1d62638cc710cb21984329865d1b3e0a0c3b98f0b1d3d31c6102820718e13f6e0c180c69fb303347ebc0ab0ab93f4633d873d07ad38e626b84e10ca61974146860f1fa23f542708e389fab06b473b4e398ad638e41318a049fa3135c270865d0ca6183c7e84e399c4217b471c4fd39cee05840494fd184ca14044654fcf84ca22927e6c5cf0be93f2e1cf838f1acd3f261328263117d3f1e13288cc9f8b280c2988a068adb1cec3a7856c9b3f07bc1028d9e9f8706840664fc18ad635ea7dfc36909c93ef601780909f7700ac202858d1c8917a62c68405005639142f48f4b17113ede2c680d704e115c624f849d0ae12f4606b8bd09f1f0984501457183ba004410c425f84be15c2748c18d1d2116ae25f85aa9e9f0f1c7a747739f1e1dca7c8c24b1f213ece2608ec48cb70c5c32d4f25814a3c9276bc1931dad3ebe339876e9f571a3473b473586321cd2399c1b50e650f5e33d83d69f5300c47414f998156397a725c48b1c9537266e482371b5936a60b9817d019513ae27484eb1b513e5e12482430ffd3e46121878c9eef00340078ea89ecb00e476f4f279eda07dc1028c469e4713b42778664854b173c1524ee582961152761c65d0cb2168c7544ebb9eda3a9610182091eed3a3e0d080a903113a1600281e703c62c5260bc48f015606223e1c195024d1f063e087c309713016240848515e12fe62ac84b897eb097477242e58d120b925f3c2c3058225ca1f4c6731ec10d2e1a583e897a316341374bc98e561d7a5e0c4e117812f161858092978300c404b4bbd8e0a0cfa5d8c58b098200ac1fd8eba971300ac19f8705019e035c1378f6714f92d8625784a10a892d560388218969f10447984b2f96862cbc5aa8b4e96b300e42088344965f0a545d88b890916123c5978b611cfa0e3c5ac4bb197120a547658b2e97132ec45ad83a517622d845c483a117cd2e262098b8892b7138c4ad4bb187220e6c5f94b9b8d5204aa5ccc3c701361a7a5c5c03d1d65) (q (ReplayFast.packedGroup 6 0x6fc0e182b4a07b14945aa503b849a25da81cc24d13b540de0908491088940d6329902ca067349c2b58d2089db13b42875031849a2752817c51b0a8140b61698fd4a05709344ec500f849a27425fcc55b17f140362af8516886f10dc5124fdf833a3f7a7f7c30b14593f7e33d82c309263d1439c4fa78cd2169c2f84f61801e006c04a4f4787c63b927a2c7610c7e16947b04e5b80ae396a1f0c6590cba0f842dc85a29e4f16cc3074f258ffe200425c4b1196223e9a790c1c30676168425c4e2988de0c144c44e0b85fa27c26e5c7b10f6612e2401c803100a12e26bdc80d101e12e268ec277056d18fe2e8810f0cb2197439686e10c7d328e10385f48bef042c0cb85f68c7f106c7a383d304d2168a2fbcca3092517ce2fb863f0be5328e764873903da38a2533c78f0f1a12e252bc5cd0be929367058a2a947b3c9c1018f6c928f3f7c50a44bb848612ea38fc24913a103c60788d1c85db40741238a46809f1c7c02782ed0aae251a510c14b02c9251e806900f093a14246e480630862136c75e836f01520d724a0c2570486237a415c06301911d263298ff88e3f194c7fc804e8de7092c461409f88e211ac50c404f85da3724379809f009e0bb429d824312991bce04f804f05da24e429d8dc88daf01d410c4619940227e44ff819720261c7c792409f813e013c1768dc90a76141e283824304aa2932283c9db0492281a04fc2ed1946141c04f804f0aae194c7ea82bd035a12742848dc90856137429d862f04860c5c5088a21090e0294658810d060a0bf44c58f4513ed141e04f804f05da155c2848dc90a763fbc1218a29077e2842136c45902f6109a04fc2ed0a12027a078c22b04d9027e02782ed013e10d4078409f9946013c176857f0a76276c078857f0a7629843298fd5057a10ac533810d060a0bf44ce809f147903c62ab857f0a76295c0788a7089770954520426d9b9608746bd404f85da328c7c4804e813f050c04380f30c31013e04f804f04da0a96121894684db0bb428482ed013e013c121855701e22502109c0070022068404a409f813e013c23881b7848609545234125859e1b5a04fc2ed0a0e027a078c3bf1fdd027e65182ed009e11c412186531faa0af42ab84bb0a9229bc529882b0cd2121c18282d305fa265c5198a3b0316050c18a810b0b9e184c7c587470e92193435486e102e21bcc7b382a5013e3c840f6826d04d6084c09280f1036d3f462e78fd11f9924fe12a8243127d3ad612a82431495013e75a804f205a40ac21f9028a05b10fc49b502b9d6a10fc3298ca31faa0af41768eb5093a06bc317804f0aae27645078317014a121c2848dc90856137450f8cb1021a0c1417e898913ea3d160c58f449fdf15fc26e849d13be3bdc7f740c796aa086403a80c6a053281412489d8a04f27541248a00a04b07ec0f18c52a04719b47644eb585da372426d84dd0a12155c24e8eb5201227bc4ef404f85da328c7c4804ea04307447a5c6131e95013e1768557009e3f3c4f78e0d203f09244ea49ef849227ba7e7c24912493ad61768557093a14246e484dd09b6402475a8a0113f23d7e1df89de9d6b0bb46518dc9009e194c7ea8eb505c2289a75ac2ed0aae3ad41df82e1141d3ad624e82ed0a12136c80484dd13bf3d7c4ef404f809e0bb46e4c5090afd013e02784711401277e6bc81e31b5918be77b8eb4809f013c2388932809f0bb429784d109ba136c65186531faa12748048557093e1524317804f00ae277a4f7c9cf077e27524efc2bd0cd20c1417e82d3042e37247e78a0b139e277c4f78481032e0c5c2e78d458c2635143a34fcf8cd2121c1df89d5130a27c44f28317014a062c7e74f5d8286399a6e4cf5d1b923d7e0fd81ef1a69013e1b78429009d18be15e8cb11ebe169c236862f025203cc18289849ebf284c50483bf1ebe0b4c4f04cb1840e07b40fc8d3698b3087462c422d996208b2473c3bf11cd4076477824511b5406e46083bf118d40664a985f0a02f0bd410b501587960f0c50550138ce6124a651cca320234034807d00f04aa090c468500f917e092445c500d84ae098412589cc99f303cc2d38cf89a7b047415d45078a0e34f2651c2ed0a12328c2bf4d3d8b7e34f2673c1f919cd328e17685090aae127426c84dd09b614ec8048d3d060a328c12b824311c211f44534ca3812640047fd90031ffe19a4168818b1946230445c8487014a0c5c23a900506560b4c17e88bb117a042c805cd4502861ada651c24b139e0f0c0418ca303c6325a804cef700a60dba803cd2703f633aa802c8c704962752801c89b04962492800c8cb049627627ffc8a51ffb092c4bb4ffb919a092c4ed4d8580c636124a4c24312913fe616f8e688c5b09643164d4582161ab43b0812b040e3f3269ec6530cba0b8430742ed825a3fdc1764c9d85b6183a3abcd45043e3272355c8b3130d191612c8e0a8c5f19a435586b10eae1d9c31786450be1245e12b8916995734f4648821d195534f6114821f1a7922ce459824713313fde18385429e970c542e88f4b1f013fd61df8ec8982f068460b4e659cca04aa7f9ca2d08ea261a2b6c3c5032e15b27f8c2c31f993fbe26e84d11fcf3f9c10381fb18893fb613482a49c1b0b447064feb88ae11440a78e949fcf35e40fc8c7e90bf217c7c04f6b8ce6065c7b54fdd8cee124a30cc18b0c32) (ReplayFast.packedGroup 6 0x23b40b98e2e904f0514122824708e6203e18588a88e5f1cbc46f825b14951cbe123824511e51b960a28243060a1c7c19581450dca0bf4148828f051a19343978cf9086a203a38fc14504860c1c38f480f84ae23523a4c74919bd1f561be84508e930884674471f8ca615243a48fd5057a1c7c18282fd05a626344ce8997131e0c542e786690902065c6a2471f8ca61d247ea82bd09da013c2a4871f0aae40d417e829104fa1f54414882d14e2294c5198a3b1d523b0c3348487062a173c225861307a6296c3a383e10e5a3df453147d588de11d441a883314c23aa476183e308c229aa3a4c4ed028a013c329865d0e920af41648e7702ea068c407898d11661f543e99048901f194c73b817502e6013c38f880f146611d451a480f8aa6198c32c86610ca6197481f82b705723a647908d1d1d520ce422c882708c220b23a4c1450e920c1437247498e9205142a4818b0a2e155c17e880f11b629c45298a33147619a4309848701360c547ae480f84ae11d447047498a2e0c140a2804f0ca6197417e82d30c9a39dc81f8175056e34741418f771d52006c0468caa8e5f095c470471f94da11d453a46e7860a2652372c257114d1aae18589908c9b149410b46458a4a3cca31fc72f0dfd18564a985f48093012408f444b8cd2062c07985a7089517de115821d19ed13b612c814486231ef4164883a85e3404c2e68b9685df3a741b742419f921aaa11cc645122d051611c8443062205143298239087e40cc8134145847210e43a482390a1a0c442aa85570ca605147e7892d12563f540d6828d0c5e3d7a0a2c7490472143418885550aa6013c329865d028a3f54307871f0c2a16c42368506828b0c4440781970e9208e424085550aae154c0278549057a276c38f86150b6610bc17889e30bee0c5c2768301049227e44ee89ed014a174431f81d10d6e1b3c7c08241028a1b9437382ef13fe1cbc326841b0cda0f4c725850689db065c12484ed13ba03cc0e8885e8bef1d242488557139a272433d89ef0bed276e1708238926324c47c049d383a23e02498cf511ec5203e3a482390a1a15542a9804f0ca619744078fd50c1e046c2cb8614901f0b5c11c46158c2a3c92188c749062208e4329865d0a1a3c9c11c82e120211d7e62881f91a691d2628b812d0472194c81942f193fa09244e94239847210ec17846f39ca23f32178c2f1088208e2178c2f10de6409a07fc0ff027d1bce178846b0e3d185630a89310971185612487f685e31d2411cc23905e2403449a8f8920060bc611c843505e240a41828239201a0bc4515832b057a285c4ec8557141e029424383171312062c07982d305fa27a430a89f485e308e421a823905e21d7c7c486f28ebf1d7c808480386da03223afc30505e11bce8068a1508ee3fba30cc4a9095e1572178c239086a0bc2276c92f12f50bc6178823909da3e2480844eda01a261c23c8a148623013c2a9855514ce410418842f185e210d411c42f1860e08e4178855506560b4c148828f051a076c7c484ec8c2b042c65344ed9ffe1bcc7fd80f30b4e27aa225c10b0b9e4062188c5550aa6013c533900f1d510bc6183900d04720cac50a804f09da261c0798a2d0b4e0a44147828d200d08e63af82391f9e24aa11cc75f20521d7c11c902684d30dcc0a2861505e2112c1e982691d8508e64ed830b032e276c3af804f0c322c4440782390aae287c188847312f225f408583bf1fbe404c4fd8980862315542ab8553100508e61888197090240344eb898713ce042c18183d70b3e27cc37b823902861a62407c47312f51866806804f1262186440785571c15383673f809700620322705c9ef1c19200e7df8802943f155c167846b1fc22822407d00d143d186632c865d139a280c4008ea90b6e09dc2d1880f0aae27e41f183bf0c3133ce1df89f8943f11cc4c349db8ebe276c81349fb9fda1ce24edc75f08e2141a498cf970fe9046e15b82b502360772497c24912ed24a623a897a902f281c23689fa8e3f1c7c4fd480f93f611bc4bd47b388ea25fa3afc3070ebe24dc49986730902013c3d9900d126a1ec475489250ca6411c7ea82bd0a9224e48278927101e0bf413e83e112524084498480f926611b4497475f8ebe203c1838a2e901f1d7c82789e9144e12040278817201a28ac40a8ea913b2194c8238fd5057a15243368e29142e0bf413e83e113ea408450f475fa08e403402789db144a413c18389e50aae282c243880f101a3aa44ea86531faa0af42a48a290cd21d7c17e827d07c227c48108a1a93ef060c066475f8cd227942e7854914263e9c3af8f8b1c1527ae67581e319e5276e32990471faa0af48068481032e19cc8278ff30aae0c1418382fd08e227ac4c589db142227dc18a810b014a402a7f9c307060a3fca827c653205a411a826c18301953fb63708fed07c1411e80890472009412e18384751199412668e8ea8a08f0c147ff8475060e3fea820c24b0fed403e12587f48de71bcc4e8500da082403480786531faa0b7c316503989621572807d041201e194c806903385c23f52807c55f201e04b2818c6590ca616d431d502b81e64062807d02b060a0c1c8188653201a3f542af804f051e0a44276903b207240cc21a900ea067169c0799032a0630c141839031207611d481c50458a3614fa821c5c7102541062af812ca07f)))) (q (q (ReplayFast.packedGroup 6 0x13cc2178a42948f198c3308e8f1e51290e173875d133928ee75e80a90b6d28de15d81c304ee3ac2519c0d907f629f250fc813143e311c61e81f31885287e50f81ff03ca314a50fca1f18dd204e409820903e207f469b4813902634bc0fa8d60902708040f38d9c8b8b28cc2e286590ca6204c01c83450b8e18ea4facc7507020e5463e4813902616f4519865d125a0c1c143829913e9204e5198812871735541c58d4c946b13d40ee4a338b8a40ba50fc1e91899283e0128e448ef71dec26684cf1bd927ee4fd840507f638924fdce1707fa384a4fbc9f7186a30dc1fc8c3a93ef27dc20283fb190527de63c83fd18ed27d638e8d6b056e1d744f9cdd91323377c1ca8dd48b8b264432986590b8a18ea4f5c9f318ca27ac62049f393e63b3469649f38402079c6c949ef98ca07fc62049ed9c060ff42028de69323134426d8ecb093a15741b79009075e264207dc00b01f526464c889eb188207d469649eb840207a462549db98ce31041128c56933b362462e81e71a91266e6258c4103ca31724c9cdfd044a36ea4c8cdf5071237a24c6c99113262634622499383e207f469a49919b36357c0f38c6c931f0b9c13e8d3c8ab31564739876a92a7254c78b498d83ca31424a9c95303ea080469a49539af2079c6d6494d9842089460e494b985a29e46244821838620824a4c02b080a3912022c047008a3632453c5a1114d131e26384c8928b354c6de82251c0924f61c283951bc5236e6db82251a951bd646d86f492772c44495492d8cb2194c5c047538cee1d4a490cb111d1a24da37ac72f0de91f2e006801901290c4618887ca907719e419344eb997a17b4660431190760b3c18842a38b9e0a8a198cdf3071237920dccdbb1bfe37ec6f981b90a3212fc2d684eb066238f248bcde9070237d23bcc7791a011cf639e8e6c921319dc76a48f1833a23b633d8ee691c3194c32e88df8b7a183a46ec6750bce173c5f38b3087df115c1f748db8e5e06540c78920904f053c22b47cb904e1f2a1c6c38d1c35236666b8391074a0e8471648d788c2243a469c6d10dc523461e18acc919f066c80948b3879223c2410c82100410bc633982f0914f03ac1f6425382e61222127c24f114e235a127c8b304a6093c55448b39486099c53248a791d60944484485f823e1aaa42ece7702ea0ae2422c56b1f5d09b632c865d04d920ee18882c30f71209e42e82c1108914f626c853c9043198c33080e318a91ace19b86b2901f102422a47d589b60dba279c4f306b91ed62428f4a8d670ce4359876b81560ee23a3c675170d1cc633a88dc8e5f06740c8819712351c7e0ba8fda8abb12742ae471d82ea27da37ac957031626a22aec49f0ab91b961c58e1a8d6712ac81c45238a460df2355c6630cc217ce037806d0311049609e8e76818f031c09286531ff24042063c14504aa049422080c687c3316462440c7824a031c32983e10259031e092843b0ca60f84027882b1cfe05140d380630aa6031c32c86630cc219746c28555019a02a42f98e6101e206dc12183bf147d17ce2bf8f310b6f0dbc218835c87c30b7c7ea407980f20622152c243148503fe72680ff0041057614182fa82b7057404a4125828a04940ad862d1291056e0ad8f89028a04942f9815b054a05141f0893f060e090c4a6846d12850f863298145127e3f5415e82fd060e0b4c13e8145009e090c3da87b71d520f842db45f38486252a2dbc481028a013c2a4867304861ed43db894d128a24f449d8ea90b9a0c4c3098f450e8d04960a282430249159e2a9854489db154c1818216889700d404a8017020d0eb60b98f2e86e30b24225412589da0514027812514e60dc44cc902f075a0c242db8f190acd16de1848a49059e20c4417846b14ba40c45fc8fe114a90eb609284ed06e226640a28a75060a11dc52e8471086a159a1b8c4ed024a013c23e8a7506e240bc8214371824a13b423c8a5c84d311d45364125824a0c1c1b8812504d20dc423e8a7686e3056c0928f890e3d04960ad812506e20eb47c48a6e875b11cc185899a86e304940ad8371075a0c2c7c48996875b0eb41b8804f0b6e0b3c2ab86591fc2117440f8993104229447a38ea88b6f0eb42ab82cf1fc211ac52743ad8d560dc6027847306e23e24414882d1d52154c2ab865908ce29a41f18eaf0fa90dc67c4847914b504960a281251d690c8e0ba904c824b141c2a9804f0a8a0c8c0ad847106e2065416781250df61d841d684350cb2265c414882d1d523d1c2328a68875b05142bf84fd0be6169c25d43719f12291a191c47d0a0d0bb623e8a7082b7056c121814482b7056c0a282571139056e0ad90110dca25040a24269860a266a0adc145009e19642a483070ed6155c397880f0646096c51f815b05da19cc7a7837106e6291477584731321056e2ab8a3f0136064c1e180850d56206c40e8ea9060628dc18985b70aae28fc24386590a92050c37a8a4101e6056c35986e90e3a1cc434c8269075a0434522837114860f9422846f58ca612240b984671c5e2912191c80f028a0c1c397876b0aae013c46988d1059e0c8c7f0901c86470b3c33a81950f221e4c754855711a6194c2db8303119e0c8c37f86f70dea1ba413488d90616229c24481731c5e11e446a480f828a0c1c3b58247048a209c477880f009e1e6c3ce8ea90ca611e447484670912) (q (ReplayFast.packedGroup 6 0x2ebe1c98baf17c6134460cc39917c92ebe1c9839917ca13745b881fb175d304e01a8c4697df10d45734be9890612142408ad308562b6a5c1c3f9067e3b3c5b1c483090a162c1994b4980e60082596cb2d07262fa2596c36706d22cb460c8c5916c62d246098bef0e2a1c4463a83f112b608045c14b499692136c1cc8c1a96930e6c5a4803914d901b603680730e4d009e2438485004d31d6241848501b20f625f7c48506d20d7c5968f9f17dd31be023834c98b30e4c5f48399183631462098b8a988f058c76f4c3f863a17643324b8f832601645c74c3d8bae183a61bc68b0aae12240bb83bc809f013c72447578eae08a410e8cb283ab002c0ea4529801a006404842f985f214a22cec59d0b32199261ac5db0cca16742134c2d8b26164433243258332096c19245d5814a3b422e9c5d50ba612e25cbc2cb172d30860cc8ee3017d307e133883a97cf155c5d8c68b0b052e5e02c82611ec63b4c7364b87821a173433a83270df61ab439687610f863df41fe85f097031a247ea4b7d9da620ea598c67716612dd612b8e908c7719f431d46498c9215ca598c19b079e124a588c2cf1cd92bfe2ab867f03423bca153c1d1054d161e3468557015639242c08b4b0e4d0e2e1c5858703fe07cc6964acd83c607dc6ce46d583320c9211fc487062e153c36a823e822b045409f40f59cba03d2554cde5080233fa545c49d15150e2e6ee838b1a9129be1b083bc94a31964327857c8e7b067439e40fd8cb2193c2c040f781fa000407b49df89a2129c28e85fd0a1d245e57c8aff08d2270a112c22d0449131e29784c690bf18747a348218c363baa27dc4fb00a51d4e3a98fdc8b0f364c0f28d528abb18e414e438b83d236220acc15907160e541ce8cc28717331c1d18e1082b3388470a8397199503761c580dd0aba018c183865d1042161c0ac875d050e0ad20acc38b02b20da406e855d10bd23861c28e0e90bf031c4f9458790420e2c0ac836d06d203742ae805f00c60c1c313865d0616031c4f9875d056a0ae4142832310be3b7c2c3485f9bfe37ec2f68aa88b0f245c49e8e090bda277a0acc38b06d20564529855501ba15740638063060e197418585870eba0fba2c3d03f056a0ae413b8eb11ec20c8a0acc38b01ba05642aec36d11c113b61d08393198d056606e83070716018c02e81590646031c32e84ed0eba28d415c44ed87160da406e83ef9baa0e4c6ec4159a05e0e2c1b1805f06163b7c3b5855c806300c435940dd82b203741c581b986da15fa0acc38b00c6037452983070cba05642de8f8914a105661c5836900be1acc06e830706163e240dc85e7087210bc16b83ef02b2051425d846b036d0fbe02f805d00c6031404a80fb10bd06e606e8f8904fa0c2c1c5836306d213b402f857700c6294c18386270cb219740638a6f05ce263c1f882bb02f604641918edf07de161c0dc89e187260e0c6f142259c8608946df8223197d24b65be89e081bb037449649df9a0a37ac2d78e0881cb277c0724aa99bfe37942d78cfe94f3353c0a48de494ef13442a04a5582563b4c1904a53809628d2525c6590cba109c0bd845493db0e2466a477988ce11cc56d40dd860e03740d7865309111b1e64b8381192903761c5813d0cba208406e85bd14a116be265802b080a3ae42d7466193da1de470140dd949610e42f3838b01ba017c1b486b3025a0562326ccbd03d2327a0acc77b0c4e0c0c185828f0c9a294c30c8159005a0cfc38687090d8e1d345ba85af0cc1292e410838b01ba0c8c09e8a7690430e2c02e8a348d67137404b46ab87360e846f2415982b233f2330cdc1044633020accdb7196e088c0ac897e8c33186468383ff19f9186620184011bd913d6124826314b903966a78dfb03d2363a06ec38b018a194c244838b01860314183836900ba13d41b68ecb027a19842f385bd085e0b5c30c811f01ba038c072812d149518661c580c50d56030c3308439085e16f42f3830706d201741b184f506da3b2c01786b3025a2084185828f1dbe1dac30c8a55149729e45548e071a0637446a98de9005216345254aa983d2352c6ab8ce11762354253ccd931b2e33b46c58bb11b2119861c580c3018a0c1c1b4836309ea04f432e82e714a229dc0bd8119023a1114185838b005e196476f876b0c320fbe14783ef082913d601786630cc213d46a18fc1031129de53b82e692e70b344b94a778cba0f5613e82ba802f3fac2e080171d2a3aba1b9c0f306e60f5468c4a7389ea076a528c5c7050229ba4f5ca5113d529be1738d3d088929b6203834494d731746ee81f51b11299e61581f3183d089672182251b7d25367bc822f98ce08046aa4227929a089c1178c3e94cb3abc2e04a558cc619840748e9494a7323c1d08d4a87170e2c0644a4b87fe3912523c4db205d0e2e1c58a4b0e3a0eb42ab80c70a1a10e42bf8f31085e0dbc52384f294a332c48128d5894970e2c183812c82932dd4267802d029129262658d7e946f18341b745c59a12344c1fc8d0e871728dc2e2857f06ce0e2a51dc2cd1f6927d60fe8c4a871728ec2e28a371b9239fc2ab85531cf6290c1c58e7913ea24f40f38d9494873a1c62f4a3b8e3a0eb45238a34946f17142aa865d1d960c1c1d6871d148e28ec51a83351e6228dc21c843b148528ee38e83070aee155c2aa865d20120dbc19b8a371476) (ReplayFast.packedGroup 6 0x12042178afa86af12042418357076a10ac1a980ab121a10c41f8803d0b4a192c241816b02de190c24089710bde2a241648571203202dc07988dd0efa26fa2f7c5a50392229c73182bd00b215c22bdc5a509be134c1b7843100ae25c416885708aeb1364269857a876b0d5c1da8423084215d22efc327164217ba2bac3b506ae108c32b817d08a9108e0c3818308fe19941a98427089a0eda1dac65d06ae060c1da8427007a165419d83b3015610ac2ab84810bbe2a6a1abc357085615d41ad848106a60ee472f83bd084622341e680dd0f4d108e19c803d08461c642ca8bf90a32176e26f870e8847186c0bd842308a90d5e2ba83f1007a10bc1a98e5f077a0d5c38784df0b92165452543e58e4e0f942ef8557208a176a387c393183115d62ba896f07e200f42d2864b090605ac0b7864309020ce42158431085e0d4c4af888515f625c41de88a717f2137c269836f00ae1c3c2b84a6989a617221adc55b06b60ef24b7c03d0b4a192c241816b02de190c240859512bf10ac218842f06a625c457d8e5f077a072457c8a89059240642f880f30ed226fc38080c710761df61828aac8a330ce426c85188bbf00f426c84df07ca176e5fd838117c90f961c2839517ad0ec62868582829f053c010426d82fa0ec422c403d807a2cb42438483090a12042ed895f04da0f945738acb14d2177c20f83b70aae2be4218842f12e22bec2d38a9315fa0c1c55645df8bb6257c243848309020f94565848515ce177c1db83b90cba18560c1842687cb176c01e8b2d0c2a0f943be83b7077219640be845887cb18542ed8a97076e176c30a8a970ed60cec4af8b0f0902155c4b783e515372fe444683cd0f4d25be242848112de2bba54bc26d007a2cb41b0835f07fe2f8a4b7c48509021dac1e6890692db0edc1dc86591e711c8622884530cb23cf230ac26d12be2cb4243848509022b1430a8ad10b4e10bc567462182aa3c3230ac95f007a176c1368481090e20844d78485158a10c42428481090e2b144b080f3085e2b3c30a83e3859e0c1c54c426d92be176c58783e3090e120c2408429157a21cc56d887506a6188413683e517f10f8e4af85db007a2c3c596848709061214240887f15ce2b1443e8ad50e4219645fc83e30efa11640be83b88e431214240895f15aa10e4578843b12da121c56285db007a1c9c0bb872084a71a04129495f886a176c4af838307262f5a4afc5db007a2c3c71f836716820e1c5fb425384a63b6a310c3b70e4e107c1ad817d08b2187630e862109711ca62ab87268bb71ca4215803d0bb6257c1c98be292bf176c394803d161e0e6c5a084290929176e3948b0f165a11fc1c98399073625bc1b38b0517ca147c050895f00e61704050851f160a0ce423f848117be0fd42ed8c13082925be1b38b3892bf10842268e610a81176e43985da8e532cb424284810e52257c56a840312de0d9c240848515aa0e4c1cd847916ae2ce40b189b892df00f4587839307362f8c24a8b4092bf257c2418481090a1ca4573837710fa0ce401e8b0f087610e44b68af10e4205cc0bb8e2f17f212e44b1c35507791c86168848509021c8402b8f0300b2241a394c441087e10d47a1803d165a1214394868112c6100c4b7847715ed25be24285a712de2b4c55549638c9605ac2428ad915362c244b14729888210fc21a8f43007a192c0b58643090a3b6454b8ad91536258c47f82cf0bea1c843b480b70e512a5e24481a5088210fc01e8b2d090a100c54b89bd88f226f254bc489034a121454b8479123d2a5e168861492bf00f4325848702d612142408ac51e862a5c5768ac70882257c584c2cf0e8d2bb62428481090e10fc5624ad3859e1856325816b02de190c30a4a938c9605ac32182cf04a217d4590883a94c702ac1de477d86be0d8c1b08b2917c6303c01284cb17051c86325816b02de190c72c47198cba0ebc213470f857a0dd61648e63151100f61cc803c807f120c242848117de2b4a01ec375007e00f228cc51f097100fe5878b2d007e0fc44ad8b8b1f26100c585820116990f460fd8201162d00fe5968b0f09061214240803f068a0d7c1b48435080e10a421c8ae715e20e6c7c285ed15260f445b187250d2a009c58f8bc704020a345b943d1890a12045318b3f1eae2e9c1068a1a807f00e4019803f07362c24599403d86ea2c3c596803d07a21c9434a802717d900f61f88403068a00f45af43d1961e2cb45b18c11080e0d1401c83bb87362d121bac39317ca0dd41cd8b3886eb13f458783bb0e3215042a2867f06ea1df42438483090239ec4108aca86eb157c2438481012602c41e887210e1e3d5c5d1806b17ae3b7c0178037163a08045b8406b890e120c035851906e91c6628f838317ad177e2438483090a1204573835315950eee5878b2d090e120c24285df0a22129c28e851b0a3e14845eb8ba300d60dd438c8695004e2f541dd8f191dd610d45f4842b087e2bb42d38aea8777024c79483bb165710ac1ae45df8a82151478c8f890125176e2a085450aae19fc30d86650bb6177a587cbaf09c630545958b0f16fe08045b44b7f975e30542718b2b161e0da458b4b0f8ac6121c240836903f62c3c05b8c1b07a12c7e1af8b1e9657136c2718b7f06d208045954bed86be2fb260dc7210d26009c1af8b72961308045844c15975e135426d83991829))) (q (q (ReplayFast.packedGroup 6 0xd565d6800503de2f8219ec31f124109b619e839319b108460ca81991141069615f81d11b1105be1e48a0a82d700d459a415381b20ff405bc58b07b500f65988e6f183d00760ba8e76802f3aa42c1400b890e002c00e8483016e12142158ac2801702dc21a816b016e007401e800b034a3c64776814b11ba193c22b85c9093e39ec14c8164801702dc00e803d02a61a0430d848902e611542ca800b0e1e10ac00b400b8b2a137c1a2800b08563a520a9c0b7003a121c242815282d702dc00e842d15d9054e2158ac9135a11ec55d40b7803a121c2408485158a10bc2428481090e007456280b7135e2c3c01e864b02d605bc3218acf02a62af413685a50b2e10c44b082112055054e00e8487090212142148ac4829f054c0a74281805e2d22136c4850902121c56285a50c9605ac0b78643085210bc2188abd0b922b3c4b080f307c64062108c2bd0592398c54040b784222c3c01e8b59007a121c240801d09062b2c587888d11ba052c4348867016d084601e801d090e120c2408acb11ba052c587886910ce1c3c05bc0b7094e18e42a240b78c3a146422b403f8d0a19fc2e4401d807a007405b803f06aa194c327848104221044204826d08aa3b94387833906ee05f426c863505020d6c25c889308fa1faa140c481016e12144dc847d15e5084601e801d0c020d54108867f0b921364269857e842300f400e86010421094e1298444842300fc00e803d1e82084438784d90c6a3eb2108c01d007e3d041aa803d09be12541cc85c90c6a0eea05bc03f06aa007401e86870d161a047a083770a7a1c3c20884df0b9100fe00e803f0d1e02dc1ab842b09ed00fe00e8357016e120c240848515ce0af4329865106a610a4218803f12e2229c1ba40b786ae179c1aa801d0ca600f42d2864b090605ac0b78643090a12041088ae706a610a421883bd12e202ac2f88571121a15ec3b480b70b921c041938683155908461ab8485003a1a2c241842b15d21a3c55283af0d02179c1aa803d0b4a10d410885c9050213645e943af807a1694325816b0c86158c2b485de86af00741ab8483090a1204573868715d50d5e215801d007a120c240860115f50d5600e86530ca200f42d285970b2a0d541ab86870d1e094c108c6510c96120c0b58643090a2a945758211090a120c55282bd09ca0b0c7858a8486af12041aa8483003a1944329803d0b2a12141298ae686ab0d5c00e864f0ca600f42ca8ee508aa0d540be83bd090a12041a98ad508f226e21abc01d0c9e194c01e859504da11540be83bd09421a2c3408fad06be1c3a1aac5b9007909b61db826d0e4d094e1a9803f8c2a0ef200ec483007e12041aa8253003a10a456d435584a60d54390841f12d90d56129835502fa0ecc2118657084211521aac25306aa19641a983bc86ab11fc01e825306ae0d6c1bb8339075e0d542ed84b886ab00fc00e848106a90ebe23f803d04a60d5c1ad803f003a120428c835586aa21ca1abc59508aa05ec0bf871918590d56129847f07be11540bd817f0e32199421283bc84a700fc00e803d090612142408ae710fe21f456a825315e616d430d85c317f23cfc1bb84b912c61204242803f003a2b5401e825315e6120c573861b02fa203a129c03f090a12041298aef0c4e007456a848315ce00f41e6890701560d54390840d07c90d5601f801d0902121456a825306ae2bbc29883550c4e21f443f848315ce00f423f8377075e14f43878b0709be30b425c43578902121457783cd120e02ac313848315ce00f43b583bd06ee196429e870f081a11f477289b886ab1204242855b079a241c1aa8a6284a7189c00e803f0902121456a887d10fe120c573803d0aae15d423e89b910be052c12784a7007a155c2ba85450a0a2542127c61d09720ddc22b41ab96f6172201fc42b003a00fc76c801d0356121421a88fe835712240b98f49003a05e40bb803d08fe12141e6843510de2b5c2ab8c370aea30b477c8726803b00f424283570efa1e9c2c98f19003a3d0c2448ed9134a06ac456891f079a0b3c4dd85570aea093a00ec3570efa1e9c2c983f1007a1694129865909123d0c0b981ab0b223d2422a85951d2a00745fc84df09a613822c8c64b090605ac0b78643090a1394815896a89ef1104272425384a60d5c3be87a70b260fc401e847f09123d0c0b9817702f206ac39383bd185a0ce41aa835f06c21384272861b06ee115425c801d1d2913962418485154a0b3c4b544e1807a1384272425384a6164c01e84e109a6137c272c4d909c9094e3d38f43049f164c3d38357007a120c23f8485049e2a9442b885504a617bc1bb84890b2212e40bb84f70779093e325877d0c8600f42d283570f4e17c43b4870102d6121419384891db205dc1de83610b06093a2c9c77d0bce0d5c1f8803d08fe121458785c90b26164423b890b0cca0c6418e8aab150e0b0c442490b890a11dc1ab87a70aae2bd41e68ed9121522161488b028f4f1df42f3835707e200f4241848509022b9c44287a7137223742e484df09b21c3a46ec5930b2a3b923d3c48509021e9a442c35707e2120c240848515ce186c01e8639110a1c3c26f8495111b0e641dd48859fd61654390477d86ae1df4602803d090a12042de847715e51e9e23d8af28efb0d5c242843f1dda26f22f7c61b0cca0ed60bc848886af0ed41ab842b0906) (ReplayFast.packedGroup 6 0x3fd23cec1270306368c2d2476b8f7e1dac74e87668ed7049c2868da30afe16941918ecb071513a609382470d12368c00e85a48037049c21f84e9024e0cd419b801b0a1a110c177401b824e110c00d87c70f0e1f2459883cf033619dc3b187b689d3006c15e812709d21efc3dc82bf0f3913a6093843f09d2049c2ec82bd09560dcc3df87bd0d0a14343b547bf8886049a3dec01b0f8e1efc3e4819d078a098c47644e9857a13a4123479d9702091a3b5c60f050e046a3b3c127066a0cdc40e401b80360af40938b810596091a3a2c42f024d1b1633e88de8d6302041068ca88d070a0c1ad401b82420af4093801b001e0b2c1628e9d1d56091c6d186891cee27ac0ba81a30a1a169404685170f2e1f643fd86bb0c43137c24a4227844e252a2e3c43f024d16962ec82b889d32e04093446187820f3443183730f3d0b2606e8580824f049c164846109d21f94400846510e113a623b8461859211843f9812710f220043ce42c982ae0b24230c6c509d211840938f1908ce118c3f244e9824e21c42308f1908f21fa2230c12708c221c4235888688c31174093846310e9049e09385a50f7a049e2148126862313047d984e91d35049e21a84610622049c362845d10f5118623083118876188418887af024e1b1423387c48623049c08683110d060b3c72043118b9a049c18886ad0d621bec3b387450ed619d40ca8ca3064d0c46093810d0d06171c19a833b059e0c443e1476b8d06049a3a2c2cf0d070c1c123465b8d063f52310c127066a0cec2e3885e828305043c346118a9a1eda2f8ccab0755097e0cd825e86730ce419d87451f16184442645a5886a22421d5cdb51a92088c65a41278876049c1d584350fda169440088868b4b049c21a84470fc11186214887e87d31efc08688648757055c164c4a309620cd419c85451ec22362093c3e908ea049a0a0c3730f7d049e0a083350676049c42f87ae824f050419a833b024e217c3f8412787d219b40a0849109020cd419b83390676049c35486ad0e561ce47f28415020a215c43986211e9211444b687dd02f6195c3f18f8b084e0eac20e87e6824f050419a833706760b240e482d110be065c19a833b0fce0434093831181de1052164c4610592224c1884461832e0cd419d841501de0414093810b0fb10fa60a083350676105408284730fe50506238814110021174445414188e2225c3e685a50fe620d40a0876705a20fa20a0c197066e0ce419d846111163d24228896d028205ec32b886d0cb6109c086888287d319cc19b833b0be20fa42e7876a90af0cdc19d85cd0b9e2212429c3171059213644386211099213e2a6882c9093079c0f18c5a8303060433243dd890a120c1ee47e1912a119444347bd88e2117444b86c511111dae42481c911050e2e2e4838a86e70cdc19c876a848f229c43082470d8a2162123c24708ba216a123c247114e218400f800f066e0ce419d86c510b210d4220842b10a61dac78c87bd020e215c42783730fc1091e43383350672091c58948a788fa1f84400846510b12286299890891270c143ec488d866e0cec085810d1082072443f478b8f1611bc21c879e8f4b11bc22d878b10021e92442c7d903921f9a43ec6710a022e3a362c33906761b12439c87308d211d444348738fda117c3f4486f90de11ec23a887490df1f9423687ec90cf006c007809090bf041420a485584c209243c9481d8a1a0dba407c557076d20060a58f488f3b11dc231888a848f1e74400824710390d6e16d85d9056e05d464042d9893a12a4281835a835306a434682d91ced1fae0cf8a208f4f0b44166895c889b199422683ed8b3a0fb23bec67f16011d462f788d88bbf1174239846b136117262e48fe90bbd07be69581ef1a8118063a881e30c011d4665281fb19151c8628d851d0cc916ee08582c91ec508e611c8a4c828f051c0d081890196022472745b18b6216ec25c47199abe08ac710470f8e1e07bc0fd8d388e1f35f40f18db08d7313d4520824d153d1a1e34280168c97192c125824911d1192e520826111a919263248d3103de35b2324c1fb03c63692321c64303f6078c6d546439aea07bc699461587862a62300c1ef193117be05580a706f9177e2e48d2f03de35822edc57f018e151433f85828b9307ec56644e589ca25522e2c6510cba160a2e1c10d1cca1072279c55709e516e605587288b6b3b0407b45978bc634f22c9c35314c516463a88f9e824b06a4092457b8d1616020b4c4d90a8103062c580d91d6d02ee05d8169018115d633886fb0dfa1d843a786490be915c618a810b0d7115a60028b0d03da2d9a2adc5dd04ee0aea29eca8b1d1114660d68f7289cb0c1c272896889ef1a347ea44e5860a11f448e407994e63a4c2c14075842a01d403c44e184c20b3473644df83ca079c62e449593ea362212fc67716620f3c12f447f93f61712216c129032a3cb2212c39b07323342211c4231ad235ca211c387072e359a1bfc51f06fd10360ca8b86834b09240d243e5896612942a2438d871a330c663838119890e361c68e11070e383a1c6c39707190cf619e893a87c7130452443df859a25621edc97505962ad21ddc535076714dc57243af894e127c2874377863a046462a83758bb20ada1adcea90af90d5e160893486ab2eb4002835503da2c6a1aacbad000a0d547d481e316dd)) (q (ReplayFast.packedGroup 6 0x3c727449b801e3932010c00f0041123600784b8865f0cbc10e848c865f34fc10f8c9682930524188c1bd037e0e2c188828f0e4d0c460de81bf07160a3c67641498e6606f40df89eb0282070c0d981c106c60da424d81d11a5a364c6c38d831b2e36346c5858d065e05241078310893706f40df89eb06d21ccc0e187450936354c6a38d570db2352a3a2c1c3037e364c6c38d971b161b665e88daf1f65126e39881bd0e6606fc4f583690ef60d8c0a081c30366074c0f48dd11c0e37c46f4858d17a20cbc0a486d9041e126a399c1bd037e0a441c54731837e07046de81e91b051c9e67081e91a0512de1838818895b12dc25284b3095a1fe43778dca8aeb14042ba46ef838606fc16a8ea68dab050410688370daa0c0400d87d708d220fa36ac8370606211a367c77f08d21e0a33dc19514a90cc6173875d0be106460c8836d066119e632c8582830305fc0c0433186160f942bf419186620642336c66f0da9137e0f184de807b067401e414d80ae3aea094c14d025115a6742856887c7133c1f14211833a0842335c199183d18467c881408baf3e5c0a045d180e20be22e3c00b16b916960058bb88b3f002c5ed456d80162c922acc00b180514fe0058b928a53002c5e144e980162f3225ac00b174912c60058b768957002c59d44a38016301a219c00b17e110b60058bfe884f002c605441980162faa1f4c3151ccd0dce2ac8a6286770b3c39843398a9615b219bc4790ef10b06160859e866b19d47f84331803212cc1b383611f320df400f42a78c4234b46a481f1188109e64c98d4e84bf0c143ff425d81561c9a12dc0590171091e42581430fbd089e3ed80810f310786336849282ab14a41f28154832306f40df89ea82ab06f40e08226828305544148141031e20cc23b819082831fd40a084b3094a15040f0418f86161f2a0aac7f502aa206c0a0882f04ba06741e488ec82831fd41238791010a050412f818f1975091e1238f891051091e00c84b308e611c422e82470fa505063fa81551036096c3c88f89105205043fa81bd0382097c116830b07c9097e3e585291f1220a400c84b308e21174123c833104a2bfc1be8820831f063c3e585291e6e20a41df881f15fe11c4419418f848e0f9412f882907960efc3c8881f15fe063a12fc3e51e321f4c21a84791045091e3fa81e1837a0704112401d856a0acc328801c82ab055418287d282ab11f418388328037055400d4191886a208a0c7c829028311cc3e9412b8cf60984610412984f20bea093c6cb0ddd043e0158fb0820f295c5e4841c81eb1ccc01480f4803f2784198401b8386070431282fa802b063c0c6879a801f006c083801f048e00540ce803d001e1e3c1b98805078a1eac12887f6820f003c093843f096a128c25884ab1af5007e0078127087e12d425184b1095635ec00781270872201c23783050fa2003e0878da3048e078409384390322015c0a081211d56006c00f8335001e0cec1828813020e180c23f812b1319043e0f0812708721d140c88057028204a40cb81210866005400d8335066e0cec3d58e6d021e0f1437d837306de1ab443183e90c0627ec3e141e1824e097c0c8c1911b46091c0a08129002a1244093874508720a9c1e283cf060a21bc3c58373060e21b20c8c1410252065c219801500361eac736803d078a1bec3a2877503c104a60a08433002a006c093843f032204a417082d7048e21040ca8b7d084d04a60c88127087e1d1443f8485087221d400a884f10a605042af801b094612c419a8337067610b42de853f112a19ac2998e231c32385420c83fb06721aa4094442d8322049c21f843910ea05040908433002a006c00f8335001e0cec23f89fb020e0c14123867908590646093843f087221d40a0888d024210cc00a801b003e0cd4007833b09d20644301847f13f6041c1828247032a2df43e1419189d2015c0c844e9824e097e02b8335066e28da0c8ceab00363db20a0c12702821efc21f87c68283049c22180150c2210cc12f8141078a1eac1238305060e1ebc3e681911141097e00a825f0f6d043e00a801b007a043a230c4cb067d10ce12c8014854f005400d81270cee3f647648109021a20f416d85a483c321941b987a08257118400a410f8f4a1e7a00ac4e90036049c3ce8767021e00541538842802b049c3428015025640cc123412b849209543fb4015802a12ac0f0879710aa006c09382470f260b940e88e9d05c23132087c7670f3a13a400d85d10e8a04ac12385c708661e5c3df87a10f261e1c08781d11261171e2e387a90867049c177c685206504ae3a28127066e0bbc7cc87bf087e10cc420882d03a204aa219c01b033a39b437d86ad0dc210cc41e8eef0f7110ce00d84b5094612c425584270f82274c3db4427803638da177c1270a1a0cd419b87bf05dd04ae00d8127066e0cec43485d50d9e1ab43708f8110fe10cc2eb84270f8e04240ca812a8ba313a42e88842854f1d143df843f054d1d9e05887670f7e3a722e8c127088610fc3a2879d00360a9e440888f0f9217440878f630d5220c436f82a68f57006c39e479d80ae1d9e0938439087e1d9c43b846b111d13a609382d709d11dae37e83208e7b19ec39e44e9866e0cec0e4876b11021efc3e4810d09d2006c0938439087e21dc447867b172e11bc3d587ef06e621ac3ce8fc300ae) (ReplayFast.packedGroup 6 0x33c06b858d0b3a06cc7cd826e8b3b133c6d3416f878205ba2cdc4cb1d890fd620287030d4e11821f9c3f31a460ffc68a43f387e60fd468b452b8ce6367c72b85ba896f18cc2a244ad8bb23272250cd571c0e0804634437b86fa0dec2938454816f02dc390444d816e11321f6c0b707d9051e05b8146892b02dc2fd4075816e01d21bbc0b706ed123e05b8c34891702dc2f94469816e1672224c0b713bd0fe605b8c3e875702dc747438f816e3c8a1b2c0b70b3503a605b80e8864b02dc74c42eb816e17f2174c0b70c1109c605b8e6084d702dc73540df816e037a12fc0b70cc9062605b8188848f0af47528a3d13dd08f603987790b81089e0258ef0801b162c006421389962e52107c4cb0eb5074e01585b4838f183442841b3899a2e420aac2cd122103d61e38a94817f12bc2508540817318e42a140b7817202fc05b80f4817f0e2405b838317b902de1b380b902aa0e0c1c48bdd0172055405b838306d22c9a05bc0bf017205541c88383016e2d3c59e40b7817e02dc6288b2e816f2d0c05f80b902aa0e441c181c703660fc46068c01089203642c580b70e461d5410085ab16f20a345e741c7880e06ce7988b3c81732d6c05c415581ea0da45a181551645069626d854082ab081c5d940f597b20e4c5f940bf817202fc1cc838f17e502fe5fe8383181102e6245848f1cfa02e41cc83a5167902e65a3839b1811023605583650779006e317821303b900662df85b30919005615e84f70eb9004e09180c0801b133c01683f914fd002e0058141048e092c0de8019037e070400680b901ea005400982fd060a1eec3ed808d044e0b7c35d8c9f03ca0eaa00ac0f501720504123824b038606f40df81c11b0634ec6d981e70e6207940e38c571b6a0dac148828f1b6e37043ad8cf4802702e412380850172004c0a0820f01ea002c00a801b034a05540d940138282091c12581c3002606f40df800d1b0e351c0e88849017e1b520d9c0f50172002c0a08247049606f400c81bf038200340d9808d02c60c0467687bb03a21bbc36a41b3991e327c64381e5051e17c20d2c0f50172002c0a08247049606f400c81bf038200340d28301011a323c64f8cc103ca0a442f841a5828206fc42587bb0dde20dc0d281d10522365a0aac0d70282091c12581bd003206cc0df800d0b1a09c436d86dd0d4a05540468157080603da0aacc8f193e071c0e986be80371e043c2801b06021b3a07ac0b9048e0054009800d0242016403281548173002c00a88190ffa14ac18084690f9d002e0a08247049600540de8019037e070400682e90016055c186808d0d6202e402b80590f0612b416f81d10c4234b205cc1c10282091c125800b003200340ab808d0d620054174830d002606fc05c81d11896019416f82e51b120b1c40a40b983820504123824b001600640068157011a1ac400a82e9061a004c0de81bf095a1fe409082d300ca266a005c141048e092c00981bd037e070400680f5001602e41068d831a76315c0e881e500ca36d437782df107102e612f87ce8017091c07a8141049602640cc800b00fe02e42a386a10dfa08f431e40f58282092c0de81c100ae016407a81d103ce3b1c25640f58282070c0de81bf0382360c6c38d2d092a0834148828f064a12b2005c01505d20c7c1868141048e092c0e18013037a06fc0e0800d0016360c6c38d2d189608340328121020212b467681a504d60a4407a8d9680170504123824b002606f40e0800d03a2002c69d8c41041a019409084ac801705040e882470332092c00a81c30026070400681e506421bfc37b86e9096e019462b8c5b041a0bac00544b785d20c7c186814102421bbc08084ad1e021fac41f43259b2e33b413580f4848f091c00a87ad02821e34106879900360c043d184690f11091e3088013037a06fc0e0800d0c4d005630880150282004c0de81bf03820034181830b0f9e1f6c1068d831a7607440f383250fad02fe3778064802b06f400c81bf001a055c18383030c22023400a80bf0286091c3cc87fd044e12dc35d8c9f0a8e07943b540bf8282004c0de81bf038200341818611017e1e343cc820d0c4f360c69d878b03ce0c96377806518ad02fe313830706060c94350801902ae00340468611028206f40df809901061902005c14101321a8418b81c3037e07440f384ad0ff202fc2cb800b1e9a2022320cc8f1dfe327a25bc141013200640ab800d011a18440de81bf0ffa089c35d876d03ce327a192c01902ae00340468611028206f40df86ff064a026425b86bb0102191c64f884b03ca0c8225bc4b70c7b3b5c19082bf09590c9637f86f10c2205043c6879b0f3218f478d423d841a026436986ff047a190419246478282083436986f1047a191c78d44b7896e1ffa3c5c14103a21e523c3c1c3037e1fe475387b08cf7042c33d478380b21ec21d8c685076114ae3fe801b1015086603e852b04311dfe05780208ef301cc01c80911eca136c28f854515fe150219ac675066a0b0c2e78e3a82b701bc0ad46878cba194c307400f801e1a1a0a3c00f028d16c600785b085b3003c16c4281801e0a02127c00f049d1876007861c829f003c0a74017801e005a2e9c00f0ba51dd60078f0e81ff003c07f4767801e2fe23a2c00f1f051cce0078f688e4f003c75846d9801e3aa2304c00f0c11185e00786168973))))) (q (q (q (ReplayFast.packedGroup 6 0x131c17d41298a0e06dc07e843b08da12ea07fc05d1e0d0086778802105ee04a207ec0fd0a160c141838259048629d423e899881fb01d428680fd00e203fc03a8f370af21344182830b127e0b9c75a81b70a8a0c7428e851f016e3bac2e5822a81ff03fc183807501fa15e418c8b0109a21514257807105a602dc2f2842b0aee1474263859304860bb207fc07501fa15e47ab84d100e2175c173827d063a131c7948ef10a0a03fc157821c81ff0aec2ad86570e4e1e2207ec07100ea03f439f860d018d03f607e814100e201d40f780c701fe160413e84f11dee18bc33f83ad03421e220f7c0710c1a01d207fc93f018e15ec2c0827d036e199c328819701fd050603880750ba22a345aa8fa1207a0bac25382f50af61cfc2c081b70cce1944180872f003603fe49f8eb505ce0af403a84fd131e0aec0ad8e5b0e3901c603a836d00ea01c45c084f70cb614f474083af16aa050410183e080e3175c03881a700c63bec05480a701fe09ba0adc255054901c628585d700ea3a040f7803502c6056c142844b012a3ca4038807305323bc42dc82790a1a14142848221043e18cc29c8727048a102c2d14221818e175c03a8e8102820c6c3ae41ef8a1601d4740807f03de06847c481b7044215e42bb84d11eae1434046827908e2141c3198539048a0a1c12f42458a163e240db85d70bba00541df8646845701d427e833b0486117452242218a1607bc0458089034224fc2eb80751d02143428280c700361604046865104f21dd4122801504321c641b086d30d4a08ac11041ef8a16175c03a8e8100fe07bc2bc85771eae1414263821f0e4e15741b28287830e0dac04e421f8a1601d428284d10aee15e42eb8507061a1514311821f05f612bc14344c79f8e0eb2143c50b00ea143475a8505050e09cc00a85e50c82169c3c141ef927e07bc122c0751d020db412241ef8a1603f4038903d0b0215ec33f8f0503dd12de33885f48753132c26784c71b01040e1378ebc81ff040c07f431b85660ad425c86570bba01cc296426980e2326c7d0424587c2050409185f6845b09f414780ec84430ea470e421f8636097c135861e843b09c405b84b683df27041768785048a11f44d441398c4a35da03ac075027215fc28b41418282371410e8d62828308ac692413980ea1d5c09c411f82c2047a09cc543043e01d42a180c71e3a404203ac1390afe159c28581ad1ee617c428580751faa193c195814100be07bc09d8745014e031c1b18a6302720c1417e8215045a025c24f837d104e09643a440758a1607bc19181ad063204e4146822505fa01d20f7c5f10a16017409c81ef060a09a20f7c28d05a608840ec807103dd09a6285832b04b2090c1344221851a0bf4169821503b207be387822b044207ba09cc1390c6e1d5409c8567860e142a09cc1390a86087e34285668273031c09c8637060e087a290c48b012905061218140843f160c28541398272087c27b8542843f17c409c8eb500c6031c28585830ef20c8c3288031043e08642909017056e1ac44a7838c843f3ad410f8e9f06611de62f880311602006c1c54139818e04e478e85428273031c2f8805f00ba018c28585d705ce19e42c1827d0ca21c8c15d81391ded1c8e18e817b03060c8c0a38f570f1117c6391857f0be21de43abc307202117c639187790f02404210fc757043e17b42f8422988d23a5210fc21f043a08a4657478985f60c323c2cab3048a29c23bcc7230afe03243bc808b0d661e122b3c5670b051e163bc830b1602006c4f54783885212ea3c0c68d1e3a159e02785668ef31c8c2bf80c90e461d6c7948ecb16021db60ee89ea8eb719fc3aac0dd0b0519e632786788e47204439180c8895b1a2425647319cfe127408d47238e62142c0d683050e4600e43e580fb0e8a03323a4c9c1122d0bb64e082ed132d1c8e39187319a3e142a391c7030a1600dc0d683190e3a122c7bd472180a20762381c36f09f627aa17bc65705ee0aea377c40712b50f861f0822b19191ba6723836e8dbb3fac1f346db8bba097a36ac18307ab0f5415c46c58bb20b5c36243f98cfa0fe22c9c59311f6115a369cd5f1ab60ea46ae440188020fca367c0ed00411afe13e82fa8d77147430fc61f09190b0e47282c311dd1ac626d86c28d4f065c44f45e199c60fcc11485e10806334a2d8c5b10d0d11fe1f989f7024611fa2f0c3fb080a336a2eec5e10bba12322fbc5f70e9107561e486a6823f0754048811f09151a9e1e5840e8d4b38641158d5a8ccb1484246421f9a82087c64c46479abe08746e146419aca08746e3463d908a3daa313c6330c6e097a305cbc50a8517fe2ff860b04bd061e0bc81870199107e1b7841f088909a653a82691331187603d85c08bb7179405b411d8bc6047424587328ba7195c327860e85d3174c17444a98072024209cc49d094e12a400785da825f04e4097848a827706b40654131826204ec0c4461189160242304c67f0b01038607080208bfb22fc45d82c31195053e0a784548bf705e40c380ca8be7194432e858084f309541218a3e81e303c413c432f9e1201fc1978d4f044636ea227c68d1ff1060622781808b7f187422b45b587563ca22d9ce75196d16ae795859d927a37dc1c08dea82330464076426f82ee3c520d9cfe51cde2c42028c051009a0622014c40500521184384874d0e0a) (q (ReplayFast.packedGroup 6 0xc7c00784350a120db4706899d0492141c4bb847b13a107be0f780cb063e003c25e82490a0e11d44bb44bd83de0c7c00782ef05ce0b046ec84af1f3212ea257ce4706c2097a0f7c1ef05df10fc177446f8d0a01e21ebc5b916963952177c0cb001e143421c842f063e1a142c18557028a152437a82c106421bec37b82ef0dc21b34277846f095d097e2bf825f07150ec60d080ff03b10dae21f84390d0a003c160850d0b0610bc0a2855706d5032e00780cb05830b2c15f892681973e2406581ef058213fc00784bd034210a426789e31e26015c78184ba8583003c04f41ef801e24cc51389e5058207444ea40cb8872003c06581450761032e18081a1063e003c065893313ca19ec02b8f03085e07ba065c19107ae1bdc3668685001e14342c1857f00f2198c2aa855700320a344f580cb095e0a3c1b486188a171cf451344ef930225dc4e98978899f11c449c436b899e275450d89e5141607441b58f80899f39b437b86cd08d612ba25ec6750cde28ba25dc3bf08e22842257c9d1141224b42ea43e5926e03cc4c441e5800a0f940f881e5161911fe51d8fb91409108e2f1844487cb001458c81e716d90f861f08a05059624da1f0c2cd05a224aa1b5c8d30ba900662a9855500321a1a19aca0113aa279451381d106690cee0e781db064b0014192426b894e12bc2f2826a83df2754505854f03dd0bbe5148a1303de11ec180898483df28a450089d5143627944f8866f03a21ed2007c1ef001e097e26e8e0c82f301b41ae40cb8bf205e2050c42306d6324a007c00f05de097a007c0cb03de0cec5b083e504be1a14050801d0b06003c2ab847e82f302dc00c415b87360e0c1c98ccc819707bc19d80a104be1a145b083e50cf217142c18179001e02dc26c84db0c1e36a400e83e1065e03f40d080cb0bde056a1f0c6451625097e050825f07c207bc19d8b01019236140d381ef09360dbc2db80a91dd1126e21d8f30848f091c7b6440d859e10321f0c3e104be028418e80c90b8a0eb438e85b507aa07bc51a801b0efa160a205c68d20590f8612f80a1081607bc1f0868d0b0e2d841f2801d0192005c23fc8fb09b6007a205c2e7002a097c050801d18ba3dbc6ee43e1860e097c05082e70cfe005400e8c5d1bba07d42c18a731b110dae21186c685f732d46ec83971ba9097e17d80c3098e097c1b582fb0186131c12f80a10b061954098436b8cc604c212fc36903de0dac17d855704bd0dae17d805d098e028433c80c3018a00bc0f7801d1e3a160c32a867f03120f941b2801505ce0fba1b2c147061a09cc39143318702375a17dc82b06d20bec1918a530cba0f5417d8553003a0cc409d86d70bde056c197433186c60cc219dc0a10eb50bee1b181ef014217141918f1d0b0619fc41582fb09b62c041988ef707a90cc67cc801506620b9c2c2838c863704f41c542fb96021b0c77b82fa81431434050425f91f6007400f40a1814207bc268801d0a8a147c1b3801e81430c1c185880303de131c31985770af200743e5831b0e3a061c1c7825f04561c9c2cc845501420cec0d385210072007a19dc01d05ce00546ec83831bad0c6e40187cb01f63ca400e836b05ff0a0400f42fb87aa0cc217bc01d196e352c1118db683df07bc2bf427f857209fc15d42ed861a09cc17d42eb803a3bd4696417b82f603f4044808b0972126c17340138046004a0f7c367003a07bc16ccdfd05930e4c6f542a585a20b2c4d541ef83de141400d8802853300744c941ef86ce200c7408299054a0e540f742a5854a0a644018e81003a0e546a542a5853208641b68395070a31cc0f38da08533200c74080f1043200742d54139861a09f409c41ef803a07ba143c31d091a17741b2811a84f325cc4ab42598d0a0b647c3857d0c1e154c00c4257893a2ae210bc217042a127c004809683df07bc6f54255803a276a122cd551b2a079c633424389de17920bccfa502f108ae29c853b0c2e1b6a10fc6330a3a15120f7c01d11b506de33f82c882f300745ce8f59166d056e2d98397070232e203ac4c1097a37aa038c777003b01c4408807506da0074227815a803b00740bc82d302b505e603a801d036e0a340ad84d1060e0a3c1488b7b00ea0d9c282850d02b60c640bc81b70af21344038800b091a02dc2f284210852178410f401d845605e403a807103de14344a0801d05a232aa00ec075036e056c0f783670a1a1414268830716f6056c03a8283036e15e474180071de2007414b829506321344038800b091a02dc2f2842108fe105410f422b836e056c03a84d1195a0bfc361422189a215120aec15d0619061679b809282f3056c0388d1e827f06140bc809d051a3ea409f421f84ae090c46a421d86da09ba0dbc07100ea145c28681b683df01c412b8243113906de03880c70a2e1cfc0adc071202105060d18faa825305e40c2813e81fb1afc186407180ea0db406480fd00e20b7c28580750a1a01d409484d10bae03f403882bd09fa3ad40a0815f1e6e06dc2828d85087619cc21888fb0976056c2df85cd0bea1da4380845b07ae090c5224141825201d42bb85790bae03f40388e81028218e407d8f291de20a3c28280631df61c9c0c3874508d200e421d84bb19de27dc0f38ce2828304a47ab807509a2175c038830d04fa141435d8140825301d428680c70c12031c2bd81288283) (ReplayFast.packedGroup 6 0xf5c16e82d306da3e343248601072e03921ebc2dd0646076216ec2dd0747028409642dd851a0e8c16b8f8d0c1a0b721d1c0a1025a0e8a1d8c2c70a850e8e14681d901420b9c18e825f1626147c2a0849d1dee0b721c0c3811bd2381c681810f1ba10e361ef83da870307cc1b8cd871b1633b40878d9685830b044ee82c512550dae7028d5503d236521b2c65d0cb2168c3b343359bc233ec2028dd484bf097c53b42dd81ca0b7419a8397191d0cd61cb864c85bb0b746f443259bd23744703829f1a050c8e0508ff685df37946e78dff053e33fa16ecd8b03d2352a163c0dd0c4d004e1fe8012857300744a24235803a08d214fc02b07e9043e202810e846700741194231803a08c213fc6811db100b60168f7484f314ec29c800f00161232138c1cf064903061fe80c084bf146c22441b9a07e1cca050c00f048a3ef41b4836d001e09140508f1d0aae148c5898145803a0512050c00f048a0db4050868504f2160a050c0a1001e09c2050c00f048a06e42e080a106da155c2c1867f16023bdc17385c506c61b5472f40a186d20db40dc8031001e091412f8f1d0aae148c050425f801e091412f82798aae148c138d0111625097e0dc836d0b0619fc5808685001e09141b1825f0b820962134c2610e79097e2e2800f1582397c0c181dd20220ae43ae82fa81430e3458981f7014109661c68b13003a0f82027c9b7009e11dc4e34257936e013c4d9424985a223ca122c0091ca5090e0178b8d00c908fe11f83950dc908fe70e83811c4105560aa8a7b058e2a82115c68d1cd108765598477153907be3488bbc83cb0fdc2008e3083b3076465f8edd197507660ec8de5074637f20ecc39d072e37aa0e1cc6d03f2357a073c0e707260e6470a419184f20b2c1688ab081ff07ec70f40e79c420e7c70840e189da0e6c66140cb81ce0622063c9ab058e267a04fcfe314d5017e072864307021922027c47908fa2b8201ac0e907d90056238846b1545003e00a80cb0322013c04f80150196017c0f284f7018e048400781b708fe0a7c3c381a710563bec10e871d01fe122c01a80e1056506de07e8d49188607b4697409f8196005404f819189e2063a04fc09f05aa005204fc0cb002a027c740882a813f06440278569019600540d38f03001e20ac38e848b013e1cfc0a281cd028a148c1b3859c813f005422080cb09fa031c00781b70876027c19a41918322113c00a41918196005422081a7009e3c0c06488fb0ad20eb42bc857709a2031c007843b0862064410f8270832315a427e8657048611a45b084590616177c19a417b83b6095c0ec40cb819613ec0278015105615fc24d836e818f031c281817b002a063e0d3862e818f05ec0df804f002a063c12382591d96031a0c7c17b002a0b74237417b8a1a032a02fce811d061c7c02f40fd8c42137c0fc81f71899032e027819113d5031e38f86b300bf00ec672404f80c6005200dc29d060609ea00ac04f0036005406480dd0cfe0c742c185810a0a063c115404f8036037400d867f1e69006e027805f01921c742aa8015003615542a9865d057609fc2ad81c313d61424246405f809e194c00a902d06da032c191805f009e294c32c865d018e097a065c04f14a619741ea8014809f0054205804f0be6032c28280fd0e3a032400a831d075a16d40ee83d4809f032c1b38f890196142400a80cb0af20c742a280b70bc6013c28f83d7001e13f41f0801f0a0e05ec0f7892b140228144fe819705e107be238901e82f705ec6798a0082f7092425d89d481fb0db406540c7809e00541ea8269098e05ec06380fc832315fc76580c88197032c00a831d0afe03241d6871d1d9627ac58085b503b9032e2bf8b01001e2ec478e81911dee032a0c8c5d710320524236880c819715fc78e805f00ba171433c8015063a0f540c18364818f175c0c8404f8d0a14342c185570afe10e4217804f01923b2c79880799fae27aa027c0150a1a1a142c18a5305ae097a00acf89002a01e427e80cb009e003c0f78307001e013c065807909fa00540f7868d060a031c39f83190b0e08fc06488fb075a14240078545043e2d8405b824308ae10a44e08a2712662794514898506e2284a11fc36d00f107be49589dd140a28047d781ed0a5500567c4801483a30f9450b401580f20054065868d1faa3a4c1478305052206b41838587051a0c64007836d01921c740e6848b06ce0db40e88581048a148c49e41d186ce142410f8b6105de09c42148242802b01e40658015009e003c49589dd05ce281427e800f0a1214147068d4903a228040d7836d0c5e26720e8c52b03ce3eba03cc0cb00f2031c027800f17623c742c18a0105ce19fc12f8a07076224a203cc1ef0d1a3f5478e828d00f203947c480cb05fa155c183800f0976289c4f28a29141627544f885cf0cd202940e88613047d0bbe30c8a130f6628620f7c0cb009e003c49589dd05ce281412f81cf1c8e3d9c7cc86e313f21b442ea89cc81971434342858308de097c170843f001e013c500843901ba205a027c00f05820c7c1b582e7019607bc177867f009e38340638581049213f4257836d1f32032447d89d9139224944e786750ede078c36942ef81960c7c1b582e7001e0b040f785090a0a0db470680c9003626720f7c67f00f2097a065c1ef001e0b0406582ef063e0b9c345807904be))) (q (ReplayFast.packedGroup 6 0xec18580108077004400c8101003204a4008819f1d4209bc08b8e97022201c40b28b61160200ec0898115060209ec137800f06de16dc279872902b22dac14e40718022006408080e7003210ec0078011033e045401d8305143e0a5c808861902a900460428311010219fc0dc803b0032003c00580fd0a7614e4038847f08620074589836f0b0613cc2ab80110a45020600c84410076006411581b9001e15fc2e2809f1dfa11fc00e852f143e046c0638081038a17f40bc81850462082c0ae81a3116e117c45741a388ea235a0c2c6cb0dfa05e477088f508ea22a2063c0c7059a0afc4d0415d861a18940ae41798586244a0aec2951d42057207ec03b0afd02161158018807709b407e84d7003208ac007803b20220a5c141808480e3177477e4019803210fc0384159806e05e2038c00f02b2068c03883e1030a09220acc50d0032056419581a30eba0cac26885770d16003c0058505050e147c808801e83470064195800f030a0bfa0acc50d02b201c400c868b001e002c10a415982b201c400c868b001e002c0d182158eba14242f982770b01068e00c868b0b0239542a98e7b047d061600c800f0309047e210844c821f1b642c040718656006608780710d0a003c00580190b05024604980910022047a0adc985114a0f1c4be410f8a1a01c2042c28106e207c46348c5b021e30ca038c0710622003c04283e1049201c4119815a823b318c6a782011bf5021603883110d1a39dc0d180850d1a04720adc57f00e30c44038857709a215e4282815b042a003c005875d050e147c12c4215860e0baa0adc0711d9603f208ec00f1fa501c628483230be60c4407e8097007600240ad807107c21a34183885d023a0a9a038c283052e01c20adc15b056a09cc10a43239cfe03f2188c26d013d0bfe80882fa84db0bfc276826c85ff039c2bc800f0126058473b901107dd0bde45f873d118d0bae2a2807d8a3e01f20bcc091002205e2162c8bf11960b3c44d42339d96287a0c4c3cb0e7902160078189010a08cc18382a701060b444c44085810a021c45a82d1113109261248085031109de15a82770db10a9e2678932850b08443a34249850a0b2c1244285913e0b344514281850207ac1018c4e8503317c0f88d8a83ef07dc1018c4484db375463581ed1b3108fe11f8e1511c23842121cc2519920804648423391360b444654217877a02bc77841f59a9e06de63181fd1bb103f615381b701fa38e20dcc00f0125046e08d818994ce08240f88ca482b71d7417e821680e3007403881f106e1051e012805a825b134c287411b999230940fa8ca0807700ec04b40f59c3e31b41008d5e81df1d9c12e405180a23bc2070c0e109da3842074ccd904da109206fc3cd11a1032e06583cb11cd032e30a88ee80fb056c03e82f6818b0f041e688f6812b23a407a8a9c81130cdc4d9407d874227b2037c087046501961d88ddc80930db4024405d85d63652024c24300ba012403e80c51ee50126121804900bf003c096404986d20122025c1f317550126024807d005e0254039801e8093090c03e804b02ae02240b580491d960a341ed404980fa090c044816b00960e2c03e805d04860314061843905ae055c007804b00fe02742178605009203a40658661064a0bbc185854306d6158c1d98a148093012403f828d013a05840af81888097017403e802f00960194062805f19023e3202fc07d005e012c032800f025a01741b48f8d00be01f4017804b00ca030c06281bf06ee0bfa02fc2d71f1901761b4805d00be3e3403782950715017603e8243018a030c02f831d01be0174037800f01de0c1c7ea8651052a0a1481f811b05022a2c2d583bf01cd03be121800f025a017c0778311048601f406280c300be0c7406f805d05fd01be147805f80fa090c0a3805f00de3e3400e800f025a0c8c183830506561724765811d0aca38ca08ec2d1058a27a2037c05f00fa090c0a380c500ba00bc18e800f025a0c1c1958fd50ca2193c81f81b9023a01bc03984450a86115c0738331052e0efe0fb8d6e866310545b2873105390c8e00e862d1269038e1df8a0c80bf090c0a3828d01c60b9c1828f8d00fa01743e580fb0502017a071c00f05a604b2065c0e30195051e0a3807d005e0c14191809500e616aa191c323028d0ac61838149801e150a0a3c149048601740a3807d05621d746ea8dd9005e3b7c19842b18292090c02e8147056201f407d87cb050216aa1d8c5631bbd0ac61eb807d018a00bc765800f0a42150c16382b10ab90526121805d05ce01f401780c5063a051c00780fb0a421f2c14082af076216aa0a3c07d005e030c0a483d702ae003c1858543028e0f6e1c58bc105060bbc1c08990828f06fc0a38f8c82930b9c18e8147052218640a443d7863a1d745d54243848601f20f2c3f3080607920c0c65f0caa183a01ac18100690e8e33e860e865f26d445583cf13650bde66783911c5504ee10281f71af103fe07f8d5e81cb0ebc53b407d86d201f2050c3871a9901f619782f701ca01f405085171702017409d84a7093e0ebc0ee8e0d0b910cbe0ec82f7864601f61d1807d03b10b7618e86da80fb00c4050812d03b20e8c05080e5162639c42a182f705f601f416e42f78a862c4c17d8e711ea60b7616e83e10d8a0b0216ec2f707260cba072c28d01c904ee3a8813a81cb) (q (ReplayFast.packedGroup 6 0x404205dc00f06ce0082052c00f0149022604481cc80ab02ec4c280550882246205dc491042202ec4c380551232041c227897a820f015448c8025114a066c083898b03c21d04380892f0cd9041e05d898700aa24640ad8107035225ea083c15b00aa246401288a504d20b34083898882b7015448c8025114a25e4183897b057e09a205dc0bb02b6262402a8919004a22940cd8fdd0e821c04270830712f502ee4c5815b1312015448c8025114a066c7ee873b0e9e157c12085310175056e02a8248820f015448c815b07f210f430d897f08b6260a02ac107131601542388984832f05b434f410780aa261408388a5032e0c1c4bd82cb04d1065e02a8210820f01544c2800f130e19dc0cb821109261d04380830712f6098c165832680ab041c45280550856260421a897f087e2624206822a820f10fc4c48977085626040ad800f130e153433881b30a020b440838a57068e1d94531874f12fa0f042b941b3801e40ec4c3415b83b6056c221898882b7076c0fb80250882056c0d9898483b724640ed823103ea24640ed81451e8625ec215840d130107de21881f683eb26242218989123210fc0edc985043e26140a281db130e155c10e897c83b7076c45283cf0365076e0cb81450a92003c0fa8987131214040ed875283ef26041d38557046626140ed8987043e17340fb88a5004a24647f287390ec2140416884b6843f26240fac21f03e90926221891884672604119843f131108ce2208919028a08ac2068231886a25fa115cf4312f507de4be89770aae261c338819b0ec6233a0d9c145045624640d981f712f508ae21d846b12fd087e248846b1309087600788a50ce601645cc421183b626120fbc30708e2262a0fac43912fd076e1e483cb130e003c45241698a3e05a20e9c025009203220c7c025009203320b5c16b04a20c3a0b5c025001e0d5c4f3415f803e23ec08b4147801e008209bc2ad03b504566478c23040232f2074c53701d1040e0d78f0281df150428f80ee81d314d455b40b1870a3532045c50b140901e623980e880c70dbc222841f06b21b3a022c01d004a003c79d402580c6061c4158063004a05ac0b18102804b003c03c816b1056097c7408133026e0d8421d8b8500c6055c09080b102be0eac77882df052209f402f81d30c32045402280250ee101e603180c91d7a05ac04584310876051c03c8345093a063c4f54079815601e20a3c0ab015210ec4ad81471c190226044875e82d7018c0b541a78cc20fac14e416b888607d40d380cd019209bc053816a83eb03240d38133030e07d401b852083eb0b7c0fa81a7019a02ac054818702660324007805f0a4200e43818ef10882038c0e641f5834e061c09980c90a4200e40fa801d034e033405580a7001e0ebc072837d0b5507d60d38187075a0b5439089ea83a70ea42644147893a16da03dc07b06f900960a380250d3505be15982b709f218ba0a8cf711bbe389c0fd8d62820b132c34b40e98456288a071c16f01c62892065c49108e6092203ec21100f902de10880b7032623ba056c18301da02b205bc21100fa255a052c0b7014a0084082815704fa40441778399059102de18280a5812600840744015802a087203ec19b0d4d0086010860d0042110c01082d700920dbc1468e47009227aa010c07d00420c1c1858f8f0126045a03ec54300430a44010807d0466404408b407d860e008202ac01d1ff900860ae80208083026405288c080430084218802100820b5416f8121026e3a4c02a8157051a09f480881150ef6290c35a861903a5015601082d5008215e416f830d04d60882020c02105aa0a34118402183ea15dc2bc8505001609f4010827b0b2e0b9c1828221012601f2010c1f506c207d4282827705a60c740fb827d051e0a342bb857909a213f415e82210d86087c28f80b7076e172c15790110042055c1778f3701960a1447e402180160c34176809302fa05440208055004109de2bc82e704422d8413b41f78af207dc110427b89a2073c6a181f7000a12341b0848e84ef0c6416985da83ef073c00280b7055a3a4a0fac28d0e05070e0fa813b83ee070a07fc277027603fa13bcdfb1a9e07fc6ec427386da004208dc11b1382271c23289be84db09b448684651229013e027825684db11c422e890e84b307ec1038c2e81eb03d412c8c7f03fe311212cc20903fa35e2124c9a908ba269a08dc473023508fe29286d683830704332402189720082119c00f178908c61b78e4713d500360068d4e8457119c4c2421592561cf4499420b879622ca0dcc1b903ab0f241e588c88373231c1e68a2483470124123419f826a012208dc47d023504a61db83b90ca604a2057c4fb015d06166198d03040233820bcc0df176d039e07383e31ae212fc6b64165815a0ef20aec13d009105660318048825305dc244400d9bfe37940068df8818b031448183c3157d046e2338afc811307b40f18c44810b177c0428088815f0ee41db80af1469037e0ea80de822f1aac65b8393197504566198c5f18b60a7c63441139fce047203bc0770b81037e06f88f90782103a056c0ad0efd04461de80ad06fd04065328b5081fb162c2c840e787c613342618e34818f18fc20e40898bbe022205dc5010add02162318479137d020604180ba80e330741048c9880770b3449140198a4e39ea008c0190886) (ReplayFast.packedGroup 6 0x23540c48a5a823f10fc01e410989f6018a075c443007b040c46a803d0326066c0c08942807b05ac520803d01d6113c4a1405d86c20d9c02e827281d7050408188d501d6296402c81091dde1aa435786df0a8e047c530830b132a2dd44e8411f8206235452f81210cd22e3c27e80490206235402c816b1482050452f8c6d05a60a345188953039e3d9a084c03d0212296c0758a590282297c08188d500b2170c1a38171149e047c1b3805d06da004401080b6823f00f40b88a4f0aae05ac78e8a40821340dc075c10311aa042439c86ad00b203aa084ca5f0856296c08188d507963f92075c42b14b603ac0a08a5f020623543398f6302da05cc34f40eb824200f40b58a410d1a050452f810311aa10ac52d8f630b760f1c0848a31149e178c2ab835304a6203c08f80eb0576017478e416b8282297c08188d5063e066433a816f14b611044a1864b064e016437d86ad1dde05aa0b8c103078623520b7c16f028213fa0b7c103079623520a0c2bd007a297c0b78943059e290439a8141060e095a0b7ca5f02de0b34520416f889e00f652f817114820b340b881031482297c52e88d5007a296c2808a5d02e2290408188d50cd61bec3b08a5f0ce205ba0c0c44114b505fe23a86e682e700744e84171860a2654183847d14c105be52b816b88562962081c9d102d6296c08180ab0792003c27a88f082d709fc0ac81af027f03240078543003300640664103801e2972061c5b1018502ae0558a5f0a322902055c02509ca2904168800f14ba140433881ad004a01241838a61027e02ac52d832b02060b4c17e8a4f146228e4243854b1fa104fe1838a61001e14c452e40ab801e29742808339149e02ac0c7412f920a2b7a068c0d104890016002812e8263001460b4091800a024208fc005023d01460028050820b001431340f1800a0b1a076c0050a4103460028130819f001439040c3800a0ba2054c005071d029e0028494814700142ff407f860a0152036cce71871018e03180490636018c1b4829700da01fc141808f00c6012409083811bc2375467d820f1b99027e21883ea813b0014308408f811e018a03fc19f00c501b60ae806380fe01b44f5809d040a018a04ec06d13d6314c0f5806280ff01b44f5820300c501b64f5806d00c608240f88d9280db27ac6258c6503e6018e146809e80bf086410e405d8aae085a025c28d052a06f401b874502fa060c14180ed0dde3a041418295006e006405480c30156029c0c1817d004a012c04b805d00be0b044f9405d837a00945c0806280970a0c0c1817702dd00660258019006e02a406180ab014e060c0be8097037a009424e84e309ae0dbc1ae842f052a018a025c2830033003c02e80190dae08fc05382f9000a012a02ec0a7018602a400c81d713d50066061825500320ae4100805d02ee18bc25380f1003a02ac0538d55070a0df46a6405d818627ac00cc00501860954078801d0156029c0bb817d001e014402e801903ce02c46aa405d803a017200cc00500320df4291804b892a0eba022ca5307150016067804b17560a345b38005008a07a45dd404b80962eec022c3670089012e0f98004808b00140688045009601141aa828d00da05cc59b406d80fe028a022c10500fe01b404e828d01a213f418c8045151e3e3a022c00f020a01fc036809d151a007406884fd000a01145d08237179615ac4eb4105863204fc2fd8f8e808b0c640228025003a001418e8105067a05ac0c089cd051208dc5cf413f81a213f454740d1819e0342082c319008a0074002831d054205ac4ee40d182e204141aa8b53005605fc59b80d1013a2a345d48297051a2e745df8fa9027e2eac26584051f4616a458a417f86aa05ce1cb8bb682e304140368171166e0e841aa417180da17ec18c8f8f000a073c1478272820b2eec067c319020d028e036809c80d30cb402381ee808713142c68023020a06a44a4862b0c521c14383829f041e062c0678fb702862f442c680d703761014015832d01460bcc28a8743008605cc27383e88087010c03486908147173c18a810b01ae06ec015832d0dda1bc437586e10ec205c43a58b891b3e028c27385610a2608ec2a841738ae21da46cf4105820a1182097c159025d018e1b7849d03962cac1ae842900c5038e071800f043d00d60bf8034816f1a2c72a407d816e124403e411f823e08a201ac1730069071e268851f1ce2003c2bb800b00420b741b68e930021061e05d860d01c905e626d8b4a82c734840b18d29030e0e5468b416382c633ac68381f903f605e20b1c4dd030e345c0b185410a3e0e2468d418786ce061a0d9ce2f049d061e0c383691875061e68382071a4d058e0c38d1706ce058c2bf418782c634a41ca8d2082c7341c0b18c3b040e080c69380bb1a2505e661d836d1a4d058e683808f83660122017c02f1f9501e603c805480db08ac0c38163038e0c647c78663011e01b40bc422b8caa0ed20e3c6630caa160c00281cf063a0c641b68367038e004210fd015203508761db823f077108461f58df883ef07840e941f5804a068a0f0cecb061607847948159001e2a0c3b6418782b2061a0f0c00f0399076e26585ac81df003c07741cd887203920d2c51f034904de32b865104e204da0d9c0252022113c28b411182222d420d4c4050b35056e2ec83a2825f04bc122410780be)))) (q (q (ReplayFast.packedGroup 6 0x17e6f28df907f6036463182131bb1004e2f3860d00263762026c4b3094a1502020c15901de0d4c3ea402788822b7200bc04d080e0d7c1b383430682005c72f880f0aae05f401381110afd009e560800f0016053c30381b31602294200bc35f080e01341b38041009a0d9c2bf80390822101c017804d06d20d9c21a843b0682017c33f8e8b001e002c00b80630b8a19e40d180270b45017e5a8800f16023a2c035826d01660e4405a404d86be014421a80df00da00e4208840708260d0c1a0800b0372017c112804d077a05f414180ac809b037c005804c80db069452383b680a300e41b480c8809b0a0c1b240418afe19e4228845502fa397c30e403986d200e402084e3012d012e02580cc808301041b382468083010402881af00720d9c1d6818f051e018c0df862f019e1d1424e8a6d00990146028804100da0c2c1d68f651db501b6036805100820d7c1d68073080e013a039c45508a619640398a6306f501b60288041051a0d9c0a5871d027e04c4071811280a301041af8367051a01b402881a106e639f408d830302e200bc03c8fa1023a253412a82b9040202c2028c3730e3a014408d8113027e038a028c03900a101b601c8041035e1c741d6818f086a10ac71f811f094a08b43a24051861603b2026c2a90231010601c80410126058404e404186ce010471f849d1a86018a020c13306ce10a401c80910556018a01acd0d0726342401a8d110732343201acd0d07360e0c644823d1a1500be083813b006a157c28b802f006a041c020865b049a00740b34041804a00bc01a8107003a18b402081cf049a27544ec863d0311010601280350092041c0d6802f028a0074126808f13aa0a3404689cf078a0222017c02f006a157c28b80250c5900be21a804d006a0994083855f003a010411c81810b4e00ba020c121009200d4126810300820144083832b006a0a3c0e9806d1d960ca2028c107065606c4146828f075a014407e404d806a09342af8107063e013421a80ab03010136083832b00820a440b18107051e0caa020c107003a03cc03f4035820e0bf400e803500aa0c14083403582ee055c0498177020e00740c1844f006a01042398932808300740bb8183006a041c020904b118d010602082d100b20134083868d028a160c05d8580809b041c227804901063092020c107027600748004035820e113c0208035003a400a020c32b016e02ec5f34035820e0cac346828d0362113c00e807b117222f40208143086a007445c831703160af4024814511860a3c07980d100da03f40868ef100a23a4c09b84fb118a013401a81c880f7062c083832b057a00741258059139e272c04d8313028601ec085818985a627220c1c1770a2d01ee03d8b9a82f710a450a4177803a003c0bb8a25020e1a3c76c4177820e0074007877282770b94024813b00c605dc0bd82e1048d05de09d82e5009212b416d835b051228f209dc1450c1a04ec3448e7702ee29ba09dc2e10275060600e89468277060417280490d123f541958a3d0276143406f418185ca01247b982e10d0606b4745817b0022145a07ec0fd185e078c618406d84b201b20bfc6b3000e2c040ee4173817601720b7cdfb02d708246314153944a23c450140b5984e31ec05a8c60828309941e7867300b20b440cb8f5a81fb07e40f68cdc81b73bf4024404384e20772000c001008503460008c70817b000405e40a980021ada03dc0010d3101de16c839f07323792035c0631dee0452029c0530a3e003c035837d00f601dc068406b8a3e08845808ac103ba018a029c1790a3e0884580836f001e008402980108013147c007800b0a7601ac0a285570db20de4291807b1cf638bc0048345022d01ae319858306ce071a017c3071199009e154833a8003009c1b080010831009e017802702e612c2017c56d00020d8c20c4027852e03f2000c15301fa167c00084d900d500060a9859f000205640b58389005e10ca000c0fd000210b4204859502a6167c1a3856d06de050430187131f2a1c6c013806b873e128a013c0fd0c6a18c405481c7038210cc03584b48003054c2cf800107f6009c0b780da804f171c07e828b0a51000600087050d26009a000c483090a05bc1ec83330002125c19f416f8e4a1a54013c02702de0db42ac416b82fe167c0a9c0fd1f3a15b4208895b096207f414884e881b7163c06d83dc81fb054c25180fd073e167a07ec181084e05ac255803901fa256c1a284b109aa15641b483d081fb0d9c1b48559090612142b6840706be10b407e84188303109c1f883ff0b3e256c258818106d215b20c0c36702e708042ac416b82a60e94251415382d6054c0b9417f874212aa0a9c42709060d9c1b4835f0ab215b420c80270e2a1c4462885c70402054c25886ef085905ce25583a10b3d05be0a0856c82d705ac0b7854303c216940b5816f084e150c0b88481003a167c13f83ff142505c60f08f3082df182c0b5c5a502d61a2c0a285831d9612c40f1853f03f2089c2b6416b8b4a0074007848120090506243848518dd04fe0128049034204fa08fc34b07cd03ae15186690de500f60b980eb128600f408f82cb1481047e183803d14c20af4195817f14b500f608188d5023e296c1e5811f14b600f40a08a41085e11cc4ca80eb12862964086810311aa0c2453080592045050601e843f0206) (q (ReplayFast.packedGroup 6 0x1400b895b06ce0e6c010400980460da401c8c290722002463d40239d16001401c836906ce008407a80390046009c1b38387001208246ba400989b60022013c00519220e6c6af402386ce00140e2814c8043016c121401f833206744634019805e007a003c019153a001c48080231366017c5094019887e0c14183804e800f001c572802708fa26d2003c0070032259c0108307153d009e013800712cd009e1828027153d001e2208add08e2001c572402780320082003c02708e6001a00cca150052068400c4029804a259c016802905962a7a014c055136a040c1838ae5077600a401e402d936a00b40198f43153d00f617e8a90806700944b3803315ae0c7c4da818b0d720c8437d876108e62b7421f8ae30cea05640338a57068e13f402280c8806726d4215802d88e62b72014c20d1efe049c0374021805200844da890300b20b2c130819906163c44572402992060164165816d021a2b5c014842b15b900864818083004100a61e5812a80430b2c4818261033200b44818261033200f404c825a800f0c2c4da4005800a3d0c014800500423c7c0ba8441087e0b9c345843506ce171433c83d50086001c03440298036001421a802106be002c1b3802f051a0694094800d051e0a44250818508060312002c00d030e006c0108029095200140848044805300a401084db00da00cc004830b00c602bc035406d8042005c03440298042136c00d800900da00a406f406d8036008426d8093005e0a34036806314a60e6c08a406d8b8a3c7408286c30272046a035c02102f200bc26d828d01c61b0c08a80a1004200bc11184db000600241c38db880d33acc010403b8076246a00cc0250092006c00c4067832a031c3604061953a25941678ade80bf2fd437e874f0df21b2437f86a10a6a0f3411a8081040215ba026c30b1345007e0238367003d011e1b3815f00ed007e03b801f02e639c2010c01b0041010621d809e8037006c00780b88037003c2a181f700be0184007804d0082174c05f85430cfa30f400d851f0dba196c0fa829512b6079435c8ecb1625006e007854306160564007854315060134020805f00c2056c06184dd019202fc02380fb003501060078543017e09fc012844500be0104185863301e21084080845101090186158814903ee052413f802501e2018421182e680c3052406e86330145017e0a480dd00be029c32b810480bf003c072405b80e207fc0fe8c2a80ab015423c8a15086a01542398a2480ab016c5158055061628b423b8471086e285202dc05500be287402d8935005e0184512807f140610342f4406188e23fba02dc05b00c200940ea4061888200bc0a9807f088228943ac8307005e054a02fc42b144a11ac0bd405b88822892023c02503c2112a022c03906dd00c61e68002805708bc10381fb1891002e023802b005e00c41b6815906d20d8c0ae8049000604d4221844100c210ec2188045034e048414e80e707d6017c034805b00160b34033812e80d3002c04a806784ea059202fc0e70cc2055402dccfb1baa28cc6ed404780620574024844f05ca049431b853d151601240928651008e077c1c540479dee036a015c04909b2110c21d802a807f13ac65a401980320322016c5470ed500ae31c81aa805302bc031402395ba099c54e40098a3e15142a086370011003601780038056000c00683671bca008c1ff8dff05360a4c0e14023801a0d9c5548002801b37ec0158022800700340018cff052a01a2006c003051e33fa001c02b18c6000c0918dd9051a00ac631800302463764014860d001a0d9c6f28089005a37fc033802b18c637f4000827d1b9d00b627881bf08121654534812d09a600fc13c810e805300ac6318003024637646fd828d0402353a011c0290239000e0158c63004600b4351800301f2035c6e7827d0385000e01686a30056318c0118003051203e406b8dce800700ac63180231bfe017c035870d0d3a1c1434980291bf6135c38581bd06c237bc023805b051a00346ff8de5041e373c2d0802b18c60d846f7804709960cb401686a30e9a008c1e98bb51bb2084c0f880f7000603540698d8f031a13c4246851100da076c72286bd0cd2179c2f58ea300ba01cc1a6809b010602f2039c3d3082e106c1a483eb086a1cac21d873709262582036c047093216241a8834f0836026c39680a880bf00ac146836702de3762016c06d0e1200ac6318d4f005a080402f402d805a3792036c7090056318c01182971bfe01ac1468dd90412017a035c4611bc9019e0a38cf08027304c00f400d80d633fc033801300560034089406b851e019c034cd4f005606da033c7170026019c006c3670019019e01580291bf5004e0158067052633fc146811306ce004a033c02b052e070a02fc3671bf500ae0ae83691bb2067c67f8de506da37ec0158dcf00be37fc2f68fba80bf0db414b80fe80570db407f802b051237fa015cde5033e33fc1b68dfb098200ac6ec85ed00920484060843b08620842014c28d02d63762009c291001b37946fc83fb01b20db463184fd005637fc265858b00be0a346a781b5001a127c26883611bde29e450780690532079c014806704360bd46e7400d9bfe37e41b68c631bca132c009805f051a353c15e858b07f6036427e800d141e29f40f38059011200a47518dcf01d6003c05282a911c5) (ReplayFast.packedGroup 5 0xe00b802b061601140208005001600240708003079a110421f80508007041c00140419e86041c185804a8073005c5024037802e00aa019c56b006d007600680330052005e0208027002e00e400e807680a730cc1048d02802f007400b404180820c2c00e804b808a005e00b81d880830c2c00e8009008a045a018c01f008200c2024c049002e0124185802700ed0126182830b0a0d0046008802f0012045a00dc017003500ae0158054808f00ac0294041805603a201fc02b008d00860158aae802f005c004801e802f00841b38039002e0da408a40378ac6007a00bc95b002e000a018c02b1f89004e01783670026045a010c39d0005007e0108c67033e007a010c021052a007a010c03700ae008200fc031007e007c0ec4031807e0a340188367004100fe0188c671bbe0824702803786ce01da018c04906d237ac682813d06da38140a8807500622f047044031809204841078dd314660104700402d809e016410a402980b600a407140118022019a005cf43000f001c00580110399002e0178007000a10e40058e8b1d9610ec03182fb02fe0c2c183819108e600b2005c0050016091a003c027000e11cc003830b002200bc235804b0005001e185802f0022001c01b80311385001e1858045002202fc02e802f000a021c042861b000e110c2188feb02d239c401f8068800f0c2c022802f00ba021c0028cb500220c1c23c800700c10176017801100b6000a014c02900ba00bc1b3801f00220762034c9c515bd007e017803900350006000801e80cf000430540078002001a02fc00100f9016e00081b880a70004105405180020b12027c00105ed012e000832e808f00047aa40458002024a021c001119900f6000889a806f00044584025800223aa011c8ef0003014401780010037001403b4001803200040fa400f85963afa000c00102b2003c74586e900c5003e0ac8e8101910006000815901921c741858037051a0a0c06e8e6305663a0476f825d1d5a0564022400182b20324017801b007a0a340008297052a0a0c740806302b21c747458023001e0dd4374400f801a0094007838d07c2158c2998d031c0e37a43d385ae80030a340288283003600bc14b8295006a377c19a8159005e37846e68c5d0002375201ec01b02b206b402581d28077289c1668a0080671104024402d854a00ea015c019005300442bf40278a8600460068011000a002c0148027002e256c1234029805200bc02340298022155c40781730b0619fc029401186be001427d83630021009e005836e80472534011828d1bbd008e0118e050412319a011c20504063212010c02b1ef1002600483690072))) (q (q (ReplayFast.packedGroup 3 0x8e00c81c500360074123401b805e006a009c02f052a0074009801b048d004602180591271002e00b80110092002c015402180ca15d40454015802a111c013830b0196008200ac015004e00a400380170b7a27fc30d863a804300a4010401580520054010c01714010056010802908d60054239804c804300e421d803700520084011895710fa10a45534021807200a421d805f006e0084018850105a205041788429004900c621d847308e2246c185895c804300a40188047004100c60238029079a008a014c003004f009c0178030801b00a40064009801200da005c531005e007a004c009079a0032004c0170079) (ReplayFast.packedGroup 2 0x5400b8001000e00ac0178009001e008441d400f802e0054017803b059a00fc47840098886008c146801d0012001c00b802b002a00bc00782cb00ca013a011c01d000e005c015802f004a008c0198029048e0af41718501011500a600b802b000e00cc01782090059009e02980348047008c6a940259882)) (q (ReplayFast.packedGroup 1 0x400e8007000a0a3400f80250882000c00b802b0a620042003c001088200740098017005600bc013843f00160f8421a8ddd0a020742000c023051a) (ReplayFast.packedGroup 0 0x1b00060cac0004003802e0032000c019005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22834 : (runProg 6 (evenMask 217) (s22834,get4 s22834 0) p22834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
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
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h46 h84 h86 h87 h88 h90 h94 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22834 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4272 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z986 20),(R Z5369 u86 86),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u46 Z2154 46),(R Z6632 u104 104),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u108 Z3109 108),(R Z7555 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z261,Z4684,Z261,Z261⟩,⟨(R u90 Z1318 90),Z5628,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6867 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u90 Z497 90),Z4885,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5891,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u20 Z2665 20),(R Z7089 u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3619⟩,⟨⟨(R u79 Z750 79),(R Z5082 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1925 38),Z6230,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7292,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4340 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1080,(R Z5407 u86 86),Z1080,Z1080⟩,⟨(R u108 Z2218 108),Z6716,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3164 127),(R Z7671 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4747,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1343,Z5736,Z1343,Z1343⟩,⟨(R u113 Z2527 113),Z6920,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨Z565,Z4917,Z565,Z565⟩,⟨(R Z1627 u30 30),Z5998,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2733 113),(R Z7157 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3689⟩,⟨⟨(R u79 Z786 79),Z5125,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6302,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u113 Z2958 113),Z7354,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4028⟩⟩,⟨⟨⟨Z87,Z4456,Z87,Z87⟩,⟨Z1155,(R Z5457 u87 87),Z1155,Z1155⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6750 u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u63 Z3234 63)⟩,⟨⟨Z379,(R Z4791 u86 86),Z379,Z379⟩,⟨Z1400,Z5821,Z1400,Z1400⟩,⟨(R u49 Z2544 49),(R Z6958 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3488⟩,⟨⟨Z618,(R Z4958 u87 87),Z618,Z618⟩,⟨(R u100 Z1752 100),Z6091,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7199,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5186,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2033 38),(R Z6422 u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u90 Z3007 90),(R Z7410 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z4098⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4552,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z1199 20),(R Z5493 u87 87),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u46 Z2352 46),(R Z6798 u88 88),(R u46 Z2352 46),(R u46 Z2352 46)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z440 65),(R Z4812 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1433 90),Z5849,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2576 113),(R Z7039 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3575⟩,⟨⟨(R u94 Z711 94),Z5032,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6164,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2860,Z7235,Z2860,Z2860⟩,Z3860⟩,⟨⟨(R Z969 u87 87),(R Z5345 u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2112,Z6558,Z2112,Z2112⟩,⟨(R u127 Z3062 127),(R Z7511 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4290 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z990 20),(R Z5390 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u108 Z2165 108),(R Z6648 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3115,(R Z7566 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z275,Z4704,Z275,Z275⟩,⟨(R u90 Z1323 90),Z5643,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6889,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨Z512,Z4891,Z512,Z512⟩,⟨(R u94 Z1542 94),Z5955,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u100 Z2685 100),Z7108,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3637⟩,⟨⟨(R u79 Z757 79),(R Z5086 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6242,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u49 Z2914 49),(R Z7308 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4354 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z5414 u86 86),Z1088,Z1088⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6724 u104 104),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3182,Z7687,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z331 79),Z4757,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,Z5740,Z1369,Z1369⟩,⟨(R u113 Z2531 113),(R Z6932 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3432⟩,⟨⟨(R Z589 u44 44),(R Z4940 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1644 94),Z6019,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2744 113),Z7172,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3704⟩,⟨⟨(R u79 Z790 79),Z5144,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1978,(R Z6350 u88 88),Z1978,Z1978⟩,⟨(R Z2987 u26 26),(R Z7363 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4468,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1187 20),(R Z5461 u87 87),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u46 Z2300 46),Z6762,(R u46 Z2300 46),(R u46 Z2300 46)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4796 u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1404,Z5827,Z1404,Z1404⟩,⟨(R u49 Z2548 49),Z6979,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3528⟩,⟨⟨(R u79 Z646 79),(R Z4963 u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1782,Z6099,Z1782,Z1782⟩,⟨Z2806,(R Z7203 u88 88),Z2806,Z2806⟩,Z3774⟩,⟨⟨(R Z889 u26 26),(R (R Z5314 u86 86) u87 87),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z2044 38),Z6462,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3012,(R Z7471 u104 104),Z3012,Z3012⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4636,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1235,(R Z5499 u87 87),Z1235,Z1235⟩,⟨(R u46 Z2358 46),(R Z6805 u88 88),(R u46 Z2358 46),(R u46 Z2358 46)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z450 65),Z4852,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z5854,Z1447,Z1447⟩,⟨(R u49 Z2597 49),Z7051,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩,⟨⟨(R u15 Z728 15),Z5041,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6179 u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2875,(R Z7250 u104 104),Z2875,Z2875⟩,Z3864⟩,⟨⟨(R u20 Z974 20),(R Z5350 u86 86),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2131,Z6567,Z2131,Z2131⟩,⟨Z3073,(R Z7528 u88 88),Z3073,Z3073⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4301 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,(R Z5396 u86 86),Z1031,Z1031⟩,⟨(R u108 Z2176 108),Z6667,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3127 63),(R Z7645 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4716,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5690,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2454,Z6905,Z2454,Z2454⟩,Z3317⟩,⟨⟨(R u79 Z539 79),Z4898,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5966,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,Z7116,Z2700,Z2700⟩,Z3644⟩,⟨⟨(R u15 Z762 15),(R Z5091 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z6266 u104 104),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u113 Z2940 113),(R Z7314 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3990 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4360 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),(R Z5436 u87 87),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6732,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3208,Z7758,Z3208,Z3208⟩⟩,⟨⟨Z353,Z4764,Z353,Z353⟩,⟨Z1383,Z5748,Z1383,Z1383⟩,⟨(R u113 Z2535 113),Z6944,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3437⟩,⟨⟨(R u108 Z600 108),(R Z4946 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6034,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),Z7178,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3733⟩,⟨⟨(R u79 Z794 79),Z5173,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2016,(R Z6370 u88 88),Z2016,Z2016⟩,⟨Z2992,Z7395,Z2992,Z2992⟩,(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4527,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1191,(R Z5483 u87 87),Z1191,Z1191⟩,⟨(R Z2342 u110 110),(R Z6772 u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3249 127)⟩,⟨⟨Z406,(R Z4802 u87 87),Z406,Z406⟩,⟨(R u20 Z1414 20),Z5834,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2568 113),Z6999,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3540⟩,⟨⟨(R u79 Z658 79),Z4989,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),Z6106,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2829,(R Z7209 u88 88),Z2829,Z2829⟩,Z3830⟩,⟨⟨(R u20 Z922 20),(R (R Z5320 u86 86) u87 87),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2055 u36 36),Z6486,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3037 63),(R Z7498 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4656,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),(R Z5505 u87 87),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u46 (R u38 Z2362 38) 46),Z6827,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,(R u63 Z3269 63)⟩,⟨⟨Z470,Z4856,Z470,Z470⟩,⟨(R Z1470 u30 30),Z5858,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2624 113),Z7062,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3595⟩,⟨⟨(R u15 Z741 15),Z5047,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z6195,Z1871,Z1871⟩,⟨Z2883,Z7256,Z2883,Z2883⟩,Z3875⟩,⟨⟨(R u20 Z978 20),(R Z5359 u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2136,(R Z6603 u104 104),Z2136,Z2136⟩,⟨(R Z3094 u44 44),(R Z7536 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4310 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z5402 u86 86),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2203,Z6707,Z2203,Z2203⟩,⟨(R u127 Z3152 127),Z7658,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4733,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5728,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2515 49),Z6914,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨(R u79 Z550 79),(R Z4905 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5982,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),Z7146,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩,⟨⟨(R u15 Z766 15),(R Z5099 u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u46 (R u38 Z1938 38) 46),Z6286,(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨(R u113 Z2952 113),Z7333,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4426,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1135,(R Z5447 u87 87),Z1135,Z1135⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6745,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u94 Z3221 94),(R Z7832 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z374,(R (R Z4784 u86 86) u87 87),Z374,Z374⟩,⟨Z1392,Z5752,Z1392,Z1392⟩,⟨(R u113 Z2540 113),(R Z6951 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3463⟩,⟨⟨Z608,(R Z4951 u86 86),Z608,Z608⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6063,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,Z7186,Z2781,Z2781⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5179,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u104 104),(R (R Z6375 u88 88) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3001 90),(R Z7403 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4072⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4536,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1195 20),(R Z5488 u87 87),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2347,Z6791,Z2347,Z2347⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z415 1),(R Z4808 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1426,Z5841,Z1426,Z1426⟩,⟨(R u113 Z2572 113),(R Z7020 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3559⟩,⟨⟨(R u46 Z689 46),Z5009,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u100 Z1800 100),Z6140,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2846 127),Z7225,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3848⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5325 u86 86) u87 87),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2105,Z6540,Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4672,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,Z5591,Z1273,Z1273⟩,⟨(R u46 (R u38 Z2366 38) 46),Z6847,(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z483 u26 26),Z4879,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 Z1482 94),Z5863,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2635 113),Z7081,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3615⟩,⟨⟨(R u79 Z745 79),(R Z5075 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1918 u102 102),(R Z6208 u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2896,(R Z7275 u104 104),Z2896,Z2896⟩,Z3883⟩,⟨⟨(R u20 Z982 20),(R Z5365 u86 86),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2144,Z6620,Z2144,Z2144⟩,⟨Z3101,(R (R Z7546 u88 88) u104 104),Z3101,Z3101⟩,(R Z4262 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4282 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z987 20),(R Z5370 u86 86),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u46 Z2155 46),(R Z6643 u104 104),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u108 Z3111 108),(R Z7556 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u38 Z262 38),Z4692,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5636,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6873,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u90 Z499 90),Z4886,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5907,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2678,(R Z7092 u88 88),Z2678,Z2678⟩,Z3620⟩,⟨⟨(R u79 Z751 79),(R Z5083 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u46 (R u38 Z1926 38) 46),Z6231,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7293 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4342 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5408 u86 86),Z1082,Z1082⟩,⟨(R u108 Z2219 108),(R Z6717 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),Z7676,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4749,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1363,Z5737,Z1363,Z1363⟩,⟨(R u113 Z2528 113),(R Z6925 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3417⟩,⟨⟨Z579,Z4919,Z579,Z579⟩,⟨(R Z1629 u30 30),Z6000,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2738 113),Z7162,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩,⟨⟨(R u79 Z787 79),Z5141,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1943 38),Z6311,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2961,Z7356,Z2961,Z2961⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4460,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1183 20),(R Z5458 u87 87),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6752,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u63 Z3235 63)⟩,⟨⟨Z380,(R Z4792 u86 86),Z380,Z380⟩,⟨Z1401,Z5823,Z1401,Z1401⟩,⟨(R u49 Z2545 49),Z6972,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3493⟩,⟨⟨(R u15 Z621 15),(R Z4959 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1753 100),Z6092,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7200,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5187,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2034 38),(R Z6423 u104 104),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3008,(R Z7427 u104 104),Z3008,Z3008⟩,Z4100⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4624,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z1200 20),(R Z5495 u87 87),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u46 (R u38 Z2353 38) 46),(R (R Z6799 u88 88) u104 104),(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z446 65),Z4831,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1436 90),Z5850,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2577 113),Z7043,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3577⟩,⟨⟨(R u94 Z714 94),Z5036,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6167,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2871,Z7236,Z2871,Z2871⟩,Z3861⟩,⟨⟨(R u20 Z971 20),(R Z5346 u86 86),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2115,Z6559,Z2115,Z2115⟩,⟨(R u127 Z3063 127),(R Z7523 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4294 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5393 u86 86),Z1023,Z1023⟩,⟨(R u108 Z2166 108),(R Z6651 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3116 108),Z7576,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z284,Z4708,Z284,Z284⟩,⟨(R u90 Z1324 90),Z5656,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6901,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z518 15),Z4893,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5959,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u100 Z2687 100),Z7110,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3639⟩,⟨⟨(R u15 Z759 15),(R Z5087 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1930 38),Z6246,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2920 49),(R Z7310 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4355 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,(R Z5415 u86 86),Z1089,Z1089⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6728,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3188,(R Z7741 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z335 79),Z4761,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,Z5742,Z1375,Z1375⟩,⟨(R u113 Z2532 113),Z6934,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3433⟩,⟨⟨(R Z590 u44 44),(R Z4941 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1657 u88 88),Z6023,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),Z7173,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3716⟩,⟨⟨(R u79 Z791 79),Z5146,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1983,(R Z6354 u88 88),Z1983,Z1983⟩,⟨(R Z2989 u26 26),Z7374,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1188 20),(R Z5462 u87 87),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2321,(R Z6765 u88 88),Z2321,Z2321⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4797 u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u20 Z1411 20),Z5828,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2549 49),Z6980,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3531⟩,⟨⟨(R u79 Z648 79),(R Z4964 u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1786 u36 36),Z6102,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2814 63),(R Z7205 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3820⟩,⟨⟨(R u90 Z910 90),(R (R Z5315 u86 86) u87 87),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u38 Z2045 38),(R Z6466 u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3018,(R Z7472 u104 104),Z3018,Z3018⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4640,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1247,(R Z5502 u87 87),Z1247,Z1247⟩,⟨(R u46 (R u38 Z2359 38) 46),Z6819,(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z452 65),Z4853,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,Z5855,Z1464,Z1464⟩,⟨(R u49 Z2598 49),Z7052,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3591⟩,⟨⟨(R u15 Z730 15),Z5042,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1860 100),Z6182,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2878,Z7251,Z2878,Z2878⟩,Z3866⟩,⟨⟨(R u20 Z975 20),(R Z5351 u86 86),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2133,(R Z6575 u104 104),Z2133,Z2133⟩,⟨Z3075,(R Z7529 u88 88),Z3075,Z3075⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4303 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5399 u86 86),Z1032,Z1032⟩,⟨(R u108 Z2177 108),Z6671,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3128 63),Z7646,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4718,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1330 90),Z5694,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2479 u44 44),Z6907,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3318⟩,⟨⟨(R u79 Z543 79),Z4899,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5970,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2701 49),Z7117,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3645⟩,⟨⟨(R u15 Z763 15),(R Z5094 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u46 (R u38 Z1935 38) 46),(R Z6267 u104 104),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨(R u113 Z2943 113),(R Z7317 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3992 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4366 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1100 u30 30),(R Z5439 u87 87),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u108 Z2278 108),(R Z6734 u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u94 Z3212 94),Z7766,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z366,Z4765,Z366,Z366⟩,⟨Z1388,Z5749,Z1388,Z1388⟩,⟨(R u113 Z2536 113),Z6945,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3451⟩,⟨⟨(R u108 Z601 108),(R Z4948 u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6035,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,Z7180,Z2768,Z2768⟩,Z3739⟩,⟨⟨Z811,Z5174,Z811,Z811⟩,⟨Z2019,(R Z6372 u88 88),Z2019,Z2019⟩,⟨(R u90 Z2995 90),(R Z7398 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4528,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R Z5484 u87 87),Z1192,Z1192⟩,⟨(R Z2343 u110 110),Z6776,(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z408 1),(R Z4805 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1421 90),Z5838,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2569 113),Z7000,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3542⟩,⟨⟨(R u79 Z659 79),Z4991,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1796 100),(R Z6114 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2834 127),(R Z7212 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3831⟩,⟨⟨(R u20 Z924 20),(R (R Z5321 u86 86) u87 87),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2083,Z6487,Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z7499 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4130 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4658,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1262 90),(R Z5506 u87 87),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u46 (R u38 Z2363 38) 46),Z6840,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,(R u63 Z3270 63)⟩,⟨⟨Z472,Z4857,Z472,Z472⟩,⟨(R Z1471 u30 30),Z5859,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2632 113),Z7067,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3596⟩,⟨⟨(R u79 Z742 79),Z5052,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1873 38),Z6199,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2884,(R Z7265 u104 104),Z2884,Z2884⟩,Z3880⟩,⟨⟨(R u20 Z979 20),(R Z5360 u86 86),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u46 Z2141 46),(R Z6604 u104 104),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z3095 u44 44),(R (R Z7539 u88 88) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4326 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1075 u87 87),(R Z5404 u86 86),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2212 u44 44),Z6711,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),(R Z7660 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4735 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1334 90),Z5732,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2524 49),Z6915,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨(R u79 Z555 79),Z4910,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5990,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),Z7151,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩,⟨⟨(R u15 Z767 15),(R Z5100 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u46 (R u38 Z1939 38) 46),Z6290,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨(R u113 Z2953 113),(R Z7336 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4428,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R Z5450 u87 87),Z1148,Z1148⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6747,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R Z3224 u110 110),Z7852,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z376,(R Z4786 u86 86),Z376,Z376⟩,⟨Z1393,Z5817,Z1393,Z1393⟩,⟨Z2541,(R (R Z6952 u88 88) u104 104),Z2541,Z2541⟩,Z3464⟩,⟨⟨(R u108 Z609 108),(R Z4953 u87 87),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6075 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2790,(R Z7188 u88 88),Z2790,Z2790⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5180,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6390 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3002,(R (R Z7404 u88 88) u104 104),Z3002,Z3002⟩,Z4074⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4540,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1196,(R Z5490 u87 87),Z1196,Z1196⟩,⟨(R u46 Z2349 46),(R Z6793 u88 88),(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z426 1),(R Z4809 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,Z5843,Z1427,Z1427⟩,⟨(R u113 Z2573 113),Z7026,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3560⟩,⟨⟨(R Z692 u30 30),Z5010,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1808,(R Z6142 u104 104),Z1808,Z1808⟩,⟨(R u127 Z2849 127),Z7229,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3849⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R (R Z5326 u86 86) u87 87),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2108,(R Z6543 u104 104),Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z7506 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4676,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z5601,Z1287,Z1287⟩,⟨(R u46 Z2367 46),(R Z6856 u104 104),(R u46 Z2367 46),(R u46 Z2367 46)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z484 u26 26),Z4880,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1499,Z5864,Z1499,Z1499⟩,⟨(R u113 Z2636 113),(R Z7083 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3616⟩,⟨⟨(R u79 Z747 79),(R Z5077 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),Z6210,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2906 u104 104),(R Z7276 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3885⟩,⟨⟨(R u20 Z983 20),(R Z5366 u86 86),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2145,Z6623,Z2145,Z2145⟩,⟨(R u108 Z3105 108),(R (R Z7549 u88 88) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4264 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4284 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z988 20),(R Z5371 u86 86),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2156,(R Z6644 u104 104),Z2156,Z2156⟩,⟨(R u108 Z3113 108),(R Z7564 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u38 Z263 38),Z4694,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5638,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6881,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u90 Z504 90),Z4887,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5915,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u100 Z2679 100),(R Z7093 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3632⟩,⟨⟨(R u79 Z752 79),(R Z5084 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1927 38),Z6234,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7305,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3971⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4350 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1083,(R Z5412 u86 86),Z1083,Z1083⟩,⟨(R u108 Z2223 108),Z6719,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),Z7677,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4752 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,Z5738,Z1364,Z1364⟩,⟨(R u113 Z2529 113),Z6929,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3418⟩,⟨⟨Z586,(R (R Z4937 u86 86) u87 87),Z586,Z586⟩,⟨(R Z1630 u30 30),(R Z6003 u104 104),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2739 113),Z7170,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3699⟩,⟨⟨(R u79 Z788 79),Z5142,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u46 (R u38 Z1944 38) 46),(R Z6323 u104 104),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨Z2965,Z7359,Z2965,Z2965⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4464,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1184,(R Z5459 u87 87),Z1184,Z1184⟩,⟨(R u108 Z2291 108),(R Z6757 u104 104),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u63 Z3237 63)⟩,⟨⟨Z390,(R Z4793 u86 86),Z390,Z390⟩,⟨(R u20 Z1402 20),Z5824,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2546 49),Z6974,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3495⟩,⟨⟨(R u15 Z634 15),(R Z4960 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1763 u102 102),Z6095,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7201,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3771⟩,⟨⟨Z864,Z5188,Z864,Z864⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨(R u90 Z3009 90),Z7432,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4104⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4628,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1201 20),(R Z5496 u87 87),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u46 (R u38 Z2356 38) 46),(R Z6803 u88 88),(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z447 65),Z4834,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1439,Z5851,Z1439,Z1439⟩,⟨Z2593,Z7047,Z2593,Z2593⟩,Z3578⟩,⟨⟨(R Z719 u110 110),Z5038,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u100 Z1854 100),Z6170,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2872,Z7237,Z2872,Z2872⟩,Z3862⟩,⟨⟨(R u20 Z972 20),(R Z5348 u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2121,Z6563,Z2121,Z2121⟩,⟨Z3068,(R (R Z7524 u88 88) u104 104),Z3068,Z3068⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4298 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R Z5394 u86 86),Z1025,Z1025⟩,⟨Z2170,(R Z6652 u104 104),Z2170,Z2170⟩,⟨(R u108 Z3117 108),Z7630,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z294 u86 86),Z4710,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5661,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6902,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z519 15),Z4894,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5962,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u100 Z2690 100),(R Z7111 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3641⟩,⟨⟨(R u15 Z760 15),(R Z5089 u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1931 38),Z6254,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2921 49),(R Z7311 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4356 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1092,(R Z5416 u86 86),Z1092,Z1092⟩,⟨(R u108 Z2274 108),Z6729,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u46 Z3194 46),Z7746,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u79 Z341 79),Z4762,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,Z5743,Z1376,Z1376⟩,⟨(R u113 Z2533 113),(R Z6939 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3434⟩,⟨⟨(R Z591 u44 44),(R Z4944 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6027,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,(R Z7174 u88 88),Z2750,Z2750⟩,Z3719⟩,⟨⟨(R u79 Z792 79),Z5166,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,(R Z6362 u88 88),Z2001,Z2001⟩,⟨(R Z2990 u26 26),(R Z7380 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1189 20),(R Z5463 u87 87),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2338,Z6767,Z2338,Z2338⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4798 u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u20 Z1412 20),Z5832,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2550 49),Z6993,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3536⟩,⟨⟨(R u79 Z656 79),(R Z4965 u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1787 u36 36),Z6103,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2815 63),(R Z7207 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5316 u86 86) u87 87),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u38 Z2046 38),(R Z6467 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3024 63),(R Z7489 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4648,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,(R Z5503 u87 87),Z1248,Z1248⟩,⟨(R u46 Z2360 46),(R Z6822 u104 104),(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u63 Z3267 63)⟩,⟨⟨Z455,Z4854,Z455,Z455⟩,⟨Z1465,Z5856,Z1465,Z1465⟩,⟨(R u113 Z2621 113),(R Z7054 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3593⟩,⟨⟨(R u15 Z735 15),Z5043,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6186,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2880,Z7254,Z2880,Z2880⟩,Z3868⟩,⟨⟨(R u20 Z976 20),(R Z5352 u86 86),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2134,Z6595,Z2134,Z2134⟩,⟨Z3086,(R Z7530 u88 88),Z3086,Z3086⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4306 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5400 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2187 u110 110),Z6703,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3140 63),Z7650,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4720,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5725,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6909,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3320⟩,⟨⟨(R u79 Z544 79),Z4900,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),Z7131,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩,⟨⟨(R u15 Z764 15),(R Z5095 u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1936 38),Z6270,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2946 113),(R Z7318 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4368 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u30 30),(R Z5442 u87 87),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6738,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3214,Z7767,Z3214,Z3214⟩⟩,⟨⟨Z369,Z4766,Z369,Z369⟩,⟨Z1389,Z5750,Z1389,Z1389⟩,⟨(R u113 Z2537 113),(R Z6947 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3452⟩,⟨⟨(R u108 Z606 108),(R Z4949 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6038,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2769 38),(R Z7181 u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5175,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2022,(R (R Z6373 u88 88) u104 104),Z2022,Z2022⟩,⟨Z2997,(R Z7399 u88 88),Z2997,Z2997⟩,(R Z4062 u87 87)⟩⟩,⟨⟨⟨Z139,Z4530,Z139,Z139⟩,⟨(R u20 Z1193 20),(R Z5485 u87 87),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2344 u110 110),Z6777,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z411 1),(R Z4806 u87 87),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1423 90),Z5839,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2570 113),(R Z7009 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3543⟩,⟨⟨(R u79 Z660 79),Z5005,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1797 100),(R Z6116 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2837 127),(R Z7213 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3842⟩,⟨⟨(R u20 Z925 20),(R (R Z5323 u86 86) u87 87),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2084,Z6535,Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z7502 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4132 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4660,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1264 90),(R Z5507 u87 87),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u46 Z2364 46),(R Z6841 u104 104),(R u46 Z2364 46),(R u46 Z2364 46)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z480 u26 26),Z4858,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 Z1478 94),Z5861,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2633 113),(R Z7068 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R u79 Z743 79),Z5054,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,Z6202,Z1897,Z1897⟩,⟨Z2885,Z7269,Z2885,Z2885⟩,Z3881⟩,⟨⟨(R u20 Z980 20),(R Z5361 u86 86),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u46 Z2142 46),Z6618,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R Z3096 u44 44),(R Z7543 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4254 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4328 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5405 u86 86),Z1077,Z1077⟩,⟨(R Z2214 u44 44),Z6714,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),Z7665,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4736 u87 87),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1338 90),Z5734,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u113 Z2525 113),Z6916,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3359⟩,⟨⟨(R u79 Z557 79),Z4914,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5991,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),(R Z7155 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3680⟩,⟨⟨(R u15 Z768 15),(R Z5101 u87 87),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1940 38),(R Z6294 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2955 113),Z7340,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4448,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1153,(R Z5453 u87 87),Z1153,Z1153⟩,⟨(R u108 Z2284 108),Z6748,(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u63 Z3232 63)⟩,⟨⟨Z377,(R Z4787 u86 86),Z377,Z377⟩,⟨Z1394,Z5819,Z1394,Z1394⟩,⟨(R u49 Z2542 49),(R Z6956 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3465⟩,⟨⟨(R u108 Z611 108),(R Z4954 u87 87),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1712,(R Z6076 u104 104),Z1712,Z1712⟩,⟨(R Z2800 u102 102),Z7190,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5181,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2028 u104 104),(R Z6394 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3004 90),(R Z7408 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4080⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4548,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1197,(R Z5491 u87 87),Z1197,Z1197⟩,⟨(R u46 (R u38 Z2350 38) 46),(R Z6794 u88 88),(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z434 65),(R Z4810 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1430,Z5847,Z1430,Z1430⟩,⟨(R u113 Z2574 113),Z7037,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3561⟩,⟨⟨Z702,Z5011,Z702,Z702⟩,⟨Z1817,(R Z6143 u104 104),Z1817,Z1817⟩,⟨(R Z2855 u87 87),Z7230,(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3854⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5341 u86 86),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2109,(R Z6544 u104 104),Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R Z7509 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4678,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5606,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6861,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z485 u26 26),Z4881,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5865,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2647,(R Z7085 u88 88),Z2647,Z2647⟩,Z3617⟩,⟨⟨(R u79 Z748 79),(R Z5080 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),Z6226,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2907 u88 88),Z7290,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3886⟩,⟨⟨(R u20 Z984 20),(R Z5367 u86 86),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2146,Z6624,Z2146,Z2146⟩,⟨Z3106,(R (R Z7550 u88 88) u104 104),Z3106,Z3106⟩,(R Z4266 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4288 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z989 20),(R Z5372 u86 86),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u108 Z2164 108),(R Z6647 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3114 108),(R Z7565 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u38 Z267 38),Z4696,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5642,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6887 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨Z507,Z4890,Z507,Z507⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5947,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2684,(R Z7094 u88 88),Z2684,Z2684⟩,Z3633⟩,⟨⟨(R u79 Z754 79),(R Z5085 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1928 38),(R Z6238 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2912,(R Z7307 u88 88),Z2912,Z2912⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4352 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1086,(R Z5413 u86 86),Z1086,Z1086⟩,⟨Z2241,Z6723,Z2241,Z2241⟩,⟨Z3177,Z7685,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z328 79),(R Z4753 u87 87),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,Z5739,Z1366,Z1366⟩,⟨(R u113 Z2530 113),Z6930,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3420⟩,⟨⟨(R Z588 u44 44),(R Z4939 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1631,(R Z6004 u104 104),Z1631,Z1631⟩,⟨(R u113 Z2743 113),Z7171,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3703⟩,⟨⟨(R u79 Z789 79),Z5143,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,Z6327,Z1977,Z1977⟩,⟨Z2977,Z7361,Z2977,Z2977⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4466,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1185,(R Z5460 u87 87),Z1185,Z1185⟩,⟨Z2295,Z6761,Z2295,Z2295⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z400 u88 88),(R Z4795 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u20 Z1403 20),Z5826,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2547 49),(R Z6975 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3496⟩,⟨⟨(R u79 Z645 79),(R Z4962 u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z6096,Z1765,Z1765⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7202 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3773⟩,⟨⟨(R u20 Z877 20),Z5189,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2039,Z6459,Z2039,Z2039⟩,⟨(R u90 Z3010 90),Z7433,(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z4108⟩⟩,⟨⟨⟨Z194,Z4634,Z194,Z194⟩,⟨Z1202,(R Z5498 u87 87),Z1202,Z1202⟩,⟨(R u46 (R u38 Z2357 38) 46),(R Z6804 u88 88),(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,Z3264⟩,⟨⟨(R u65 Z449 65),Z4851,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1445 u84 84),Z5853,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2595 49),Z7050,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3579⟩,⟨⟨(R u15 Z727 15),Z5039,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6178 u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2874,Z7249,Z2874,Z2874⟩,Z3863⟩,⟨⟨(R u20 Z973 20),(R Z5349 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2130,Z6564,Z2130,Z2130⟩,⟨Z3071,(R Z7525 u88 88),Z3071,Z3071⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4300 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R Z5395 u86 86),Z1027,Z1027⟩,⟨Z2171,Z6663,Z2171,Z2171⟩,⟨Z3119,Z7644,Z3119,Z3119⟩⟩,⟨⟨(R Z295 u102 102),Z4712,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5662,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6903 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z531 15),Z4897,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1553,Z5963,Z1553,Z1553⟩,⟨(R Z2695 u84 84),Z7112,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3642⟩,⟨⟨(R u15 Z761 15),(R Z5090 u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u46 (R u38 Z1932 38) 46),Z6262,(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u49 Z2932 49),(R (R Z7313 u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4358 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z5417 u86 86),Z1095,Z1095⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6731,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3199 u30 30),(R Z7752 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z344 79),Z4763,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1377,Z5747,Z1377,Z1377⟩,⟨(R u113 Z2534 113),Z6943,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3436⟩,⟨⟨Z599,(R Z4945 u86 86),Z599,Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6032,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,Z7176,Z2753,Z2753⟩,Z3722⟩,⟨⟨(R u79 Z793 79),Z5168,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,(R Z6363 u88 88),Z2015,Z2015⟩,⟨(R Z2991 u26 26),Z7387,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4524,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1190,(R Z5481 u87 87),Z1190,Z1190⟩,⟨Z2340,Z6769,Z2340,Z2340⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4801 u87 87),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1413,Z5833,Z1413,Z1413⟩,⟨(R u49 Z2551 49),(R Z6994 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3539⟩,⟨⟨(R u79 Z657 79),Z4980,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),Z6104,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),(R (R Z7208 u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩,⟨⟨Z917,(R (R Z5319 u86 86) u87 87),Z917,Z917⟩,⟨Z2050,(R Z6468 u104 104),Z2050,Z2050⟩,⟨(R u63 Z3025 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4650,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),(R Z5504 u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u46 Z2361 46),Z6826,(R u46 Z2361 46),(R u46 Z2361 46)⟩,(R u63 Z3268 63)⟩,⟨⟨Z459,Z4855,Z459,Z459⟩,⟨Z1467,Z5857,Z1467,Z1467⟩,⟨(R u113 Z2622 113),Z7058,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3594⟩,⟨⟨(R u15 Z737 15),Z5046,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6194,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2882,Z7255,Z2882,Z2882⟩,Z3874⟩,⟨⟨(R u20 Z977 20),(R Z5355 u86 86),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2135,Z6599,Z2135,Z2135⟩,⟨Z3093,(R (R Z7532 u88 88) u104 104),Z3093,Z3093⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4308 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z5401 u86 86),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2189,Z6704,Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z7651,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4732,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5726,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u49 Z2511 49),(R Z6910 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3324⟩,⟨⟨(R u79 Z545 79),Z4901,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2718 49),Z7136,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3661⟩,⟨⟨(R u15 Z765 15),(R Z5098 u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1937 38),Z6282,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2947 113),(R Z7319 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1130,(R Z5443 u87 87),Z1130,Z1130⟩,⟨(R u108 Z2280 108),Z6742,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u94 Z3218 94),Z7768,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z372,Z4767,Z372,Z372⟩,⟨Z1390,Z5751,Z1390,Z1390⟩,⟨(R u113 Z2538 113),(R Z6949 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3460⟩,⟨⟨(R u108 Z607 108),(R Z4950 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6046 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2773 38),Z7185,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5177,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),(R (R Z6374 u88 88) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u90 Z2998 90),(R Z7401 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4064 u87 87)⟩⟩,⟨⟨⟨Z141,Z4532,Z141,Z141⟩,⟨(R u20 Z1194 20),(R Z5487 u87 87),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2345 u110 110),(R Z6779 u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z414 1),(R Z4807 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1424 90),Z5840,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2571 113),Z7014,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3553⟩,⟨⟨Z671,Z5008,Z671,Z671⟩,⟨(R u100 Z1798 100),Z6131,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2840 127),(R Z7214 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3847⟩,⟨⟨(R u20 Z926 20),(R (R Z5324 u86 86) u87 87),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2104,Z6539,Z2104,Z2104⟩,⟨(R u127 Z3050 127),(R Z7504 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4664,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1265 90),(R Z5508 u87 87),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u46 (R u38 Z2365 38) 46),Z6842,(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z482 u26 26),Z4876,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 Z1480 94),Z5862,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2634 113),Z7080,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3614⟩,⟨⟨(R u79 Z744 79),(R (R Z5073 u86 86) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R Z6207 u104 104),Z1911,Z1911⟩,⟨Z2886,Z7270,Z2886,Z2886⟩,Z3882⟩,⟨⟨(R u20 Z981 20),(R Z5362 u86 86),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u46 Z2143 46),Z6619,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R Z3097 u44 44),(R Z7544 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4256 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4338 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z5406 u86 86),Z1079,Z1079⟩,⟨(R u108 Z2217 108),Z6715,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3163 127),(R Z7670 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4740,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,Z5735,Z1341,Z1341⟩,⟨(R u113 Z2526 113),(R Z6918 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨Z562,Z4915,Z562,Z562⟩,⟨Z1606,Z5995,Z1606,Z1606⟩,⟨(R u113 Z2732 113),(R Z7156 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3684⟩,⟨⟨(R u79 Z785 79),Z5116,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u46 (R u38 Z1941 38) 46),Z6298,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u113 Z2956 113),Z7341,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4450,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,(R Z5456 u87 87),Z1154,Z1154⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6749,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u63 Z3233 63)⟩,⟨⟨Z378,(R Z4788 u86 86),Z378,Z378⟩,⟨(R u20 Z1399 20),Z5820,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2543 49),(R Z6957 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3467⟩,⟨⟨Z612,(R Z4955 u87 87),Z612,Z612⟩,⟨(R Z1736 u36 36),Z6079,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2801 u86 86),(R Z7195 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5183,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2032 38),(R Z6398 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u90 Z3006 90),(R Z7409 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4092⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4551,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1198,(R Z5492 u87 87),Z1198,Z1198⟩,⟨(R u46 Z2351 46),(R Z6796 u88 88),(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z437 65),(R Z4811 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1432 90),Z5848,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2575 113),Z7038,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3572⟩,⟨⟨(R u94 Z705 94),Z5030,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6163,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2859,(R Z7231 u104 104),Z2859,Z2859⟩,Z3858⟩,⟨⟨(R Z967 u84 84),(R Z5344 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2110,Z6547,Z2110,Z2110⟩,⟨(R u127 Z3061 127),(R Z7510 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4146⟩⟩,⟨⟨⟨Z247,Z4680,Z247,Z247⟩,⟨(R u90 Z1316 90),Z5607,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2401,(R Z6866 u104 104),Z2401,Z2401⟩,(R u127 Z3292 127)⟩,⟨⟨(R u90 Z488 90),Z4883,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u94 Z1530 94),Z5870,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u20 Z2656 20),(R (R Z7088 u88 88) u104 104),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3618⟩,⟨⟨(R u79 Z749 79),(R Z5081 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),Z6227,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7291,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3903⟩,⟨⟨(R u20 Z985 20),(R Z5368 u86 86),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u46 Z2153 46),(R Z6631 u104 104),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u108 Z3107 108),(R (R Z7551 u88 88) u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4270 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22834 ok22834)
