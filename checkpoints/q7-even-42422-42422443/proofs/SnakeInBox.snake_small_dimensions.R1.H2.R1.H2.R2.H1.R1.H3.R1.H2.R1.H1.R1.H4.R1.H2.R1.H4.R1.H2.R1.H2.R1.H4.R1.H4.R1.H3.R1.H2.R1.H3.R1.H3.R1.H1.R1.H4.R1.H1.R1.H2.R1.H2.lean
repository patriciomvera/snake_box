import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s25642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886984287633466) (lf 90117) (lf 90117)) (node (lf 11068532865973856059428) (lf 14362001492) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327135158341) (lf 1062930883167813640) (lf 64327135158341) (lf 64327135158341)) (node (lf 141304224719085) (lf 1098976173398360114) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9887652997285959254020) (lf 100065222246416) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8120639543) (lf 105013292875796) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605909) (lf 7231889365801174908940) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227913) (lf 9003074066341757288518) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 10469343260) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 12818251814) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 1062930883168108564) (lf 16040943787) (lf 16040943787)) (lf 3293511)) (node (node (lf 778267) (lf 1135002771931168814) (lf 778267) (lf 778267)) (node (lf 14698504331) (lf 990899676537126980) (lf 14698504331) (lf 14698504331)) (node (lf 138555110105330) (lf 990895278289027108) (lf 138555110105330) (lf 138555110105330)) (lf 819744752043212816))) (node (node (node (lf 1335443) (lf 981894680869027912) (lf 1335443) (lf 1335443)) (node (lf 1974417) (lf 138555109113976) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151126) (lf 97860293378056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056887) (lf 891820483057057848) (lf 1056887) (lf 1056887))) (node (node (lf 13892722831) (lf 138548129792016) (lf 13892722831) (lf 13892722831)) (node (lf 7010609527555859234970) (lf 1004413777510744084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 8707709956493916209164) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 84628054252200188107194376) (lf 119857237147676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11953940559313576148996) (lf 1062972119015325738) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980517101) (lf 7748542319452104507412) (lf 16980517101) (lf 16980517101)) (lf 3244381)) (node (node (lf 1564815) (lf 9150512902146787754038) (lf 1564815) (lf 1564815)) (node (lf 120959836651660) (lf 1004418179181199434) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577781943) (lf 1098997064119549988) (lf 16577781943) (lf 16577781943)) (lf 10939105304))) (node (node (node (lf 13221666949) (lf 14631067738) (lf 13221666949) (lf 13221666949)) (node (lf 3825623077) (lf 108858027065352) (lf 3825623077) (lf 3825623077)) (node (lf 66526426882133) (lf 1062957271447273480) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056415) (lf 1062970465587003448) (lf 2056415) (lf 2056415))) (node (node (lf 3422773267) (lf 927841584031383576) (lf 3422773267) (lf 3422773267)) (node (lf 4362575917) (lf 14965588004) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 801722100888141844) (lf 7852630117) (lf 7852630117)) (lf 3326247)) (node (node (lf 1286173) (lf 900825483422728236) (lf 1286173) (lf 1286173)) (node (lf 8486466157489772093634) (lf 1098983324385181746) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8855513644349823500462) (lf 129749620146212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3482023)) (node (node (lf 319523) (lf 119859250413626) (lf 319523) (lf 319523)) (node (lf 1071978770998051014) (lf 1062972121699680338) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153058410315284696) (lf 1099008059235991590) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 981891931620196380))) (node (node (node (lf 2885787659) (lf 79167790186512) (lf 2885787659) (lf 2885787659)) (node (lf 7852236837) (lf 122604942196748) (lf 7852236837) (lf 7852236837)) (node (lf 51133398278219) (lf 801717702841630732) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050865) (lf 8117477227315245695044) (lf 17249050865) (lf 17249050865))) (node (node (lf 46731190542357) (lf 1117005965339246616) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135012671898730652) (lf 122609103093796) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 2040039) (lf 8117333085738890510356) (lf 2040039) (lf 2040039)) (lf 3375425)) (node (node (lf 103914386137229) (lf 14362001452) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502125765) (lf 1004413780195098684) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577880275) (lf 891810587452260388) (lf 16577880275) (lf 16577880275)) (lf 3441021)) (node (node (lf 129204361715851) (lf 9150512912042392404040) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 1099008066416705644) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926889492573) (lf 8707709972986590625834) (lf 70926889492573) (lf 70926889492573)) (lf 131952334995500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994973108994106) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 16912449620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672078421) (lf 3758391304) (lf 64327672078421) (lf 64327672078421)) (node (lf 141304224522429) (lf 9002902918560800620594) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537246859) (lf 9150449830861283524624) (lf 10537246859) (lf 10537246859)) (node (lf 4362543129) (lf 1004396185324437524) (lf 4362543129) (lf 4362543129)) (node (lf 1567303803656110108) (lf 8707628891700623392780) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3195149) (lf 9003002010946742485066) (lf 3195149) (lf 3195149))) (node (node (lf 14429905047) (lf 102265050841116) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151776) (lf 860285396771553322) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9224444023324234301610) (lf 7453331363877431509012) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244363)) (node (node (lf 1319067) (lf 136351119769646) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 1099000917779185732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 972885277557686308) (lf 2023543) (lf 2023543)) (lf 900809545336029200))) (node (node (node (lf 872488965) (lf 981897981551394894) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 115461539487826) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 108856349229064) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007711) (lf 1062957271447273528) (lf 1007711) (lf 1007711))) (node (node (lf 13892706439) (lf 864776894657298456) (lf 13892706439) (lf 13892706439)) (node (lf 9224227823600260169882) (lf 972882532805312532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 8707745985290935238668) (lf 876647) (lf 876647)) (lf 3522845)) (node (node (lf 3959644171) (lf 9150666010240467468316) (lf 3959644171) (lf 3959644171)) (node (lf 109964384813188) (lf 122607492333618) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584211047) (lf 9002956945263654748180) (lf 7584211047) (lf 7584211047)) (lf 3162467)) (node (node (lf 2214830105) (lf 119858981978166) (lf 2214830105) (lf 2214830105)) (node (lf 129757137633420) (lf 990902975072010314) (lf 129757137633420) (lf 129757137633420)) (node (lf 66528305946681) (lf 93462246801446) (lf 66528305946681) (lf 66528305946681)) (lf 109962102112280))) (node (node (node (lf 2617319431) (lf 1135026963804553306) (lf 2617319431) (lf 2617319431)) (node (lf 4094058517) (lf 118753631862792) (lf 4094058517) (lf 4094058517)) (node (lf 66526426882073) (lf 1062968266563715080) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023615) (lf 8707746011679214305340) (lf 2023615) (lf 2023615))) (node (node (lf 12013707411) (lf 12482723864) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311917) (lf 105015306240036) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564517) (lf 945837291111481364) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 51131384569869) (lf 109956800512044) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 122608700391480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974511) (lf 846770192460890148) (lf 1974511) (lf 1974511)) (lf 3252619)) (node (node (lf 6778363941) (lf 113262583201856) (lf 6778363941) (lf 6778363941)) (node (lf 8781650092016033906830) (lf 990910671653404760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255135803) (lf 9002812842170206535722) (lf 8255135803) (lf 8255135803)) (lf 1134996726765027356))) (node (node (node (lf 10403029131) (lf 79170474541072) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 945832893937762316) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 891789696731217932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248952513) (lf 8707809066472044118084) (lf 17248952513) (lf 17248952513))) (node (node (lf 85771907383428) (lf 136347495596056) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 118753631862820) (lf 516155) (lf 516155)) (node (lf 1974473) (lf 7231925398996240449556) (lf 1974473) (lf 1974473)) (lf 3506497)) (node (node (lf 6936696433977169445004) (lf 16643981356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118760746303684) (lf 1004423675799896124) (lf 118760746303684) (lf 118760746303684)) (node (lf 16309182643) (lf 1062947375842476068) (lf 16309182643) (lf 16309182643)) (lf 3383707)) (node (node (lf 1053944578863022218) (lf 131954818023496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089990970954113218) (lf 76969572139016) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68726792364093) (lf 8707755008982864412714) (lf 68726792364093) (lf 68726792364093)) (lf 107214061338670)))) (node (node (node (node (lf 1335429) (lf 927848738507571264) (lf 1335429) (lf 1335429)) (node (lf 131403384971407) (lf 138552827412566) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 118753161674760) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127525053) (lf 882808885621522488) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537246853) (lf 113259361976336) (lf 10537246853) (lf 10537246853)) (node (lf 1531963) (lf 81370236256276) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 846753699786588172) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 9003002015344788996178) (lf 3457297) (lf 3457297))) (node (node (lf 48929945329673) (lf 9298023790048298139676) (lf 48929945329673) (lf 48929945329673)) (node (lf 680003) (lf 882798991828877354) (lf 680003) (lf 680003)) (node (lf 62129722662957) (lf 8707709960891962720276) (lf 62129722662957) (lf 62129722662957)) (lf 3211601)) (node (node (lf 1826977) (lf 7379562420672666271798) (lf 1826977) (lf 1826977)) (node (lf 15906611403) (lf 1004421477447696454) (lf 15906611403) (lf 15906611403)) (node (lf 7986667575) (lf 972886377069330468) (lf 7986667575) (lf 7986667575)) (lf 9663963152))) (node (node (node (lf 1409392645) (lf 117660831105108) (lf 1409392645) (lf 1409392645)) (node (lf 133602945163411) (lf 105013292728328) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116066455) (lf 120952453529608) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138689183988937637950) (lf 1098987168514752568) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140957193) (lf 1116978477548142616) (lf 1140957193) (lf 1140957193)) (node (lf 35738222026781) (lf 990873288258060308) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 9002956940865608237068) (lf 1892547) (lf 1892547)) (lf 3178789)) (node (node (lf 12550643867) (lf 900819985864507436) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 1004413779524010034) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194347) (lf 8707854076080038838292) (lf 16175194347) (lf 16175194347)) (lf 3178861)) (node (node (lf 4362346521) (lf 105565599039546) (lf 4362346521) (lf 4362346521)) (node (lf 5302214671) (lf 1098989367538040895) (lf 5302214671) (lf 5302214671)) (node (lf 13872528070710259286072) (lf 1098976173398310950) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 136350381572120))) (node (node (node (lf 13355901063) (lf 16644333688) (lf 13355901063) (lf 13355901063)) (node (lf 7852154901) (lf 129749620613128) (lf 7852154901) (lf 7852154901)) (node (lf 66526426767385) (lf 6272559594774731063308) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445859000902036996286) (lf 8707836083671761879100) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013756563) (lf 12885426200) (lf 12013756563) (lf 12013756563)) (node (lf 8389107741) (lf 105015977410596) (lf 8389107741) (lf 8389107741)) (node (lf 1958119) (lf 1098959680723779604) (lf 1958119) (lf 1958119)) (lf 3359031)) (node (node (lf 85837127663781805736230924) (lf 1117002666804314156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 120952655151160) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990771) (lf 945849385739436068) (lf 1990771) (lf 1990771)) (lf 3473785)) (node (node (lf 10847144907794593103878) (lf 1116998268757901376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583899665) (lf 1098997069152944216) (lf 7583899665) (lf 7583899665)) (node (lf 16980598971) (lf 972870983906426922) (lf 16980598971) (lf 16980598971)) (lf 105564055535660))) (node (node (node (lf 11476885643) (lf 702640712344371216) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 1004421473555382284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1062926485121433612) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195139) (lf 9002983993249698086980) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 16107044888) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564859) (lf 122610311200804) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 9002812830075578630164) (lf 7315742795) (lf 7315742795)) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 100067235512366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175256455500754599946) (lf 1099000917242314812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867093) (lf 108856349229092) (lf 68727597867093) (lf 68727597867093)) (lf 3539327)) (node (node (lf 59926403964965) (lf 1135020364117213262) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056095482002) (lf 1062926485121237000) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672121417788) (lf 8707854088174666743850) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 864791194952532022)))) (node (node (node (node (lf 1335431) (lf 1080969474624847936) (lf 1335431) (lf 1335431)) (node (lf 1974447) (lf 138553095848026) (lf 1974447) (lf 1974447)) (node (lf 64327135043605) (lf 846770192460890120) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513899808129212) (lf 972880879511109688) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5301985295) (lf 9298122862643030704144) (lf 5301985295) (lf 5301985295)) (node (lf 103916399648923) (lf 1004406080929234964) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944732) (lf 1098955282677432332) (lf 138553297944732) (lf 138553297944732)) (lf 3408153)) (node (node (lf 84626873552489231146975240) (lf 10469670940) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1728707) (lf 972870984376451114) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 8117450179329202356244) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227987)) (node (node (lf 1826971) (lf 8855301946572114755638) (lf 1826971) (lf 1826971)) (node (lf 14832672909) (lf 1062958370959122502) (lf 14832672909) (lf 14832672909)) (node (lf 16712130743) (lf 990907372917112868) (lf 16712130743) (lf 16712130743)) (lf 1080953530431176720))) (node (node (node (lf 4630683653) (lf 981902379597906006) (lf 4630683653) (lf 4630683653)) (node (lf 1089971177395601554) (lf 6375637000) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061472918) (lf 1062952873400696840) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105567) (lf 990907372917112888) (lf 2105567) (lf 2105567))) (node (node (lf 87970662170764) (lf 360472) (lf 87970662170764) (lf 87970662170764)) (node (lf 8389107771) (lf 1098983322371915796) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 8707854071681992327180) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 12550627467) (lf 864793387331960876) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 1004421476105519154) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943791) (lf 97859890626596) (lf 16040943791) (lf 16040943791)) (lf 3285391)) (node (node (lf 12953329809) (lf 981886979388637242) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 1004421478253002834) (lf 131405532717255) (lf 131405532717255)) (node (lf 17249018101) (lf 129749620293670) (lf 17249018101) (lf 17249018101)) (lf 837759151358033948))) (node (node (node (lf 40133852274697) (lf 1117024659922944112) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825508373) (lf 122604942032908) (lf 3825508373) (lf 3825508373)) (node (lf 16644776150) (lf 8707529812508821061644) (lf 16644776150) (lf 16644776150)) (node (lf 8658034801) (lf 9003074060844199149628) (lf 8658034801) (lf 8658034801))) (node (node (lf 1220629) (lf 109956800512024) (lf 1220629) (lf 1220629)) (node (lf 139100906021021) (lf 107758515421220) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 6567806583544469602324) (lf 16577781959) (lf 16577781959)) (lf 3440955)) (node (node (lf 88521223348365) (lf 119852807913516) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973286981) (lf 134153237332024) (lf 5973286981) (lf 5973286981)) (node (lf 16577896691) (lf 1098971775351734308) (lf 16577896691) (lf 16577896691)) (lf 3219847)) (node (node (lf 58827831894059) (lf 136352327729216) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 1098999268176199772) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250171) (lf 7231970447087142141994) (lf 16846250171) (lf 16846250171)) (lf 117658683621420))) (node (node (node (lf 24740957921293) (lf 9664036880) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974220161174) (lf 1098955282677751820) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675162) (lf 846753699786440716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326211) (lf 9002956972751445442630) (lf 3326211) (lf 3326211))) (node (node (lf 5838675991) (lf 1135039055815114776) (lf 5838675991) (lf 5838675991)) (node (lf 11806208975238779568160) (lf 134153237332004) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846266603) (lf 909808493555810324) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 270351) (lf 109962840309806) (lf 270351) (lf 270351)) (node (lf 14698537163) (lf 945863680263340100) (lf 14698537163) (lf 14698537163)) (node (lf 8389566549) (lf 129749620293668) (lf 8389566549) (lf 8389566549)) (lf 89619861536784)) (node (node (lf 33538124849165) (lf 131955220676686) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972369429) (lf 81367618715656) (lf 48933972369429) (lf 48933972369429)) (node (lf 139105067245789) (lf 882803388063350834) (lf 139105067245789) (lf 139105067245789)) (lf 1080963977066709046))))) (node (node (node (node (node (lf 155653) (lf 981891933633462330) (lf 155653) (lf 155653)) (node (lf 11068532865973856059404) (lf 14630469716) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 46734814781461) (lf 1098959680723648520) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224719069) (lf 7969840214434912895026) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9887652997286160605188) (lf 9150404794865009737744) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35737953558553) (lf 122605478920212) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 7305676342096147333132) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293449) (lf 8117513259410799607882) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 1134992876326191132) (lf 14429642899) (lf 14429642899)) (node (lf 12953559201) (lf 122610311200806) (lf 12953559201) (lf 12953559201)) (node (lf 16846250187) (lf 1098959680723943444) (lf 16846250187) (lf 16846250187)) (lf 3342663)) (node (node (lf 778263) (lf 117659421818926) (lf 778263) (lf 778263)) (node (lf 15772246155) (lf 1004423676336767044) (lf 15772246155) (lf 15772246155)) (node (lf 16645005554) (lf 1062952873400696868) (lf 16645005554) (lf 16645005554)) (lf 837759150552727568))) (node (node (node (lf 1597587) (lf 13423108168) (lf 1597587) (lf 1597587)) (node (lf 16174817425) (lf 9298276037806919712880) (lf 16174817425) (lf 16174817425)) (node (lf 119311441748167) (lf 1098976173398310920) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056863) (lf 945863679390810168) (lf 1056863) (lf 1056863))) (node (node (lf 11745222795) (lf 9150666003643397701648) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150620029098) (lf 945860935041040404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 9002857861673805905932) (lf 1827035) (lf 1827035)) (lf 3440925)) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 1098971775352168490) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 138554573168874) (lf 9002920916466635718676) (lf 138554573168874) (lf 138554573168874)) (lf 3277149)) (node (node (lf 1826959) (lf 12214501430) (lf 1826959) (lf 1826959)) (node (lf 129755929673868) (lf 972888583004946506) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577650871) (lf 1062970465587003428) (lf 16577650871) (lf 16577650871)) (lf 100066497314840))) (node (node (node (lf 107762072780933) (lf 14631329882) (lf 107762072780933) (lf 107762072780933)) (node (lf 3825623061) (lf 111057050353672) (lf 3825623061) (lf 3825623061)) (node (lf 48934106603545) (lf 972886377069330440) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056383) (lf 1098999263142838328) (lf 2056383) (lf 2056383))) (node (node (lf 5570453523) (lf 12214255640) (lf 5570453523) (lf 5570453523)) (node (lf 4362575901) (lf 105014769303588) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 81367618846740) (lf 7315693637) (lf 7315693637)) (lf 3162411)) (node (node (lf 33537050976269) (lf 12885426220) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 1099000916571226162) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 134148203528228) (lf 1974385) (lf 1974385)) (lf 3539313)) (node (node (lf 352291) (lf 131953878499386) (lf 352291) (lf 352291)) (node (lf 999912930287337614) (lf 1098993765584724050) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056315) (lf 801734195918815274) (lf 2056315) (lf 2056315)) (lf 10940022812))) (node (node (node (lf 5033271307) (lf 819734300642705424) (lf 5033271307) (lf 5033271307)) (node (lf 7852236821) (lf 882782499154460684) (lf 7852236821) (lf 7852236821)) (node (lf 67626206978123) (lf 76969572335628) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050817) (lf 9002920942854914785348) (lf 17249050817) (lf 17249050817))) (node (node (lf 5704458261) (lf 1135020364117164056) (lf 5704458261) (lf 5704458261)) (node (lf 138551150198940) (lf 115461539381284) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892553) (lf 8707628896098669903892) (lf 1892553) (lf 1892553)) (lf 3408193)) (node (node (lf 121506572181645) (lf 1117010363385823276) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512069) (lf 1004418178241675324) (lf 13490512069) (lf 13490512069)) (node (lf 16577880243) (lf 909824986230177828) (lf 16577880243) (lf 16577880243)) (lf 3473789)) (node (node (lf 837765199679471754) (lf 13422461000) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410953375891) (lf 666609712007053320) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329366109) (lf 9002857878166480322602) (lf 68727329366109) (lf 68727329366109)) (lf 136350381572140)))) (node (node (node (node (lf 1106053) (lf 1135009371618508858) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 119861129461846) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076821) (lf 103358119837704) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664527069) (lf 9002920932959310135346) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86321394720901) (lf 9298023783451228373008) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120705081) (lf 860285395295158292) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846287716380) (lf 9002776796880513089548) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3244301) (lf 8117540285406610391122) (lf 3244301) (lf 3244301))) (node (node (lf 963870385950048390) (lf 7379562406379015110684) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 105014769418282) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 7748479269057321205780) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 1319063) (lf 138550143057966) (lf 1319063) (lf 1319063)) (node (lf 14832722117) (lf 909835989198389318) (lf 14832722117) (lf 14832722117)) (node (lf 8121147479) (lf 990899676335603748) (lf 8121147479) (lf 8121147479)) (lf 89619862028304))) (node (node (node (lf 1409359877) (lf 13825761358) (lf 1409359877) (lf 1409359877)) (node (lf 7717969971) (lf 118760074371160) (lf 7717969971) (lf 7717969971)) (node (lf 119311441649815) (lf 111055640920072) (lf 119311441649815) (lf 119311441649815)) (node (lf 974959) (lf 1098986069003108408) (lf 974959) (lf 974959))) (node (node (lf 13892968591) (lf 900805692213133336) (lf 13892968591) (lf 13892968591)) (node (lf 1548349) (lf 972858889748545556) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 9002893890470824935436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 6107389979) (lf 9298275991627431346204) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 860290894866645042) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211023) (lf 8117540251321749930004) (lf 7584211023) (lf 7584211023)) (lf 3195235)) (node (node (lf 2214830097) (lf 131953610063926) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 1004423676739420234) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259515448) (lf 846770192460890150) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13086916632))) (node (node (node (lf 4764803079) (lf 1135026965952036954) (lf 4764803079) (lf 4764803079)) (node (lf 7852236851) (lf 122610042732552) (lf 7852236851) (lf 7852236851)) (node (lf 66526426865737) (lf 1098997064119549960) (lf 66526426865737) (lf 66526426865737)) (node (lf 1958111) (lf 9002893916859104002108) (lf 1958111) (lf 1958111))) (node (node (lf 14161191059) (lf 900825483422728216) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311901) (lf 122607492284452) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 972858889278357524) (lf 6778560549) (lf 6778560549)) (lf 3408175)) (node (node (lf 85837127663781805736280084) (lf 963880277192015916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 122609640030264) (lf 1646665) (lf 1646665)) (node (lf 17248952557) (lf 882798990016725028) (lf 17248952557) (lf 17248952557)) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 9150512907644345892928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583948873) (lf 1062968272133914712) (lf 7583948873) (lf 7583948873)) (node (lf 16980599027) (lf 846770192461004842) (lf 16980599027) (lf 16980599027)) (lf 1135014318951071772))) (node (node (node (lf 11476770955) (lf 9663873040) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 1004418175020449804) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 945832893064970252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1157563659344281792) (lf 9002956971651933814852) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 85771907383428) (lf 138546787287064) (lf 85771907383428) (lf 85771907383428)) (node (lf 516151) (lf 122610042732580) (lf 516151) (lf 516151)) (node (lf 2040009) (lf 7748434233061047418900) (lf 2040009) (lf 2040009)) (lf 3522881)) (node (node (lf 8117288054694580748428) (lf 16912449580) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 1062972120223285308) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 1098976173398310948) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408255)) (node (node (lf 8633913991695749628042) (lf 136352864600136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981902380672499858) (lf 846753699786227720) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 114852675792889672658419804) (lf 7969903260431649685546) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 11678277678)))) (node (node (node (node (lf 1597573) (lf 981890282822516800) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260750) (lf 9298239994716249522262) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045637) (lf 129749620129800) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445872513900345131228) (lf 891816085010481208) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 702640716170477700) (lf 9664364560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 94905178124558541550665754) (lf 122605479067668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 882782497342423052) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 9003074072938827055186) (lf 3490065) (lf 3490065))) (node (node (lf 48932092846101) (lf 900805693018800156) (lf 48932092846101) (lf 48932092846101)) (node (lf 1614019) (lf 1004413778987139114) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 9002857866071852417044) (lf 68727060930605) (lf 68727060930605)) (lf 3244369)) (node (node (lf 1269911) (lf 7600923349557583544374) (lf 1269911) (lf 1269911)) (node (lf 14832722061) (lf 990900776048754758) (lf 14832722061) (lf 14832722061)) (node (lf 16712130803) (lf 1062958370958917668) (lf 16712130803) (lf 16712130803)) (lf 10939924496))) (node (node (node (lf 2483134469) (lf 1335380) (lf 2483134469) (lf 2483134469)) (node (lf 133603213598867) (lf 81370235961352) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 129749620293640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105595) (lf 972888576092618808) (lf 2105595) (lf 2105595))) (node (node (lf 10035172900632860393480) (lf 1134992876326060056) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311931) (lf 1004423673115541524) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 8117540246923703418892) (lf 1892515) (lf 1892515)) (lf 3195173)) (node (node (lf 14698127515) (lf 100061195714604) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 1004418177570586674) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194343) (lf 9003001981259928535060) (lf 16175194343) (lf 16175194343)) (lf 3244397)) (node (node (lf 4362346513) (lf 9298023806540972556346) (lf 4362346513) (lf 4362346513)) (node (lf 7449731143) (lf 1098989367538212938) (lf 7449731143) (lf 7449731143)) (node (lf 13872528070710125068344) (lf 103358120001574) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 138549404860440))) (node (node (node (lf 108861718642823) (lf 16644595832) (lf 108861718642823) (lf 108861718642823)) (node (lf 4094107685) (lf 134148203995144) (lf 4094107685) (lf 4094107685)) (node (lf 136903762043081) (lf 666609714423037964) (lf 136903762043081) (lf 136903762043081)) (node (lf 8658067577) (lf 9002983988851651575868) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161240211) (lf 1080969471201902616) (lf 14161240211) (lf 14161240211)) (node (lf 68723570745373) (lf 103360468844580) (lf 68723570745373) (lf 68723570745373)) (node (lf 2023655) (lf 81367618863124) (lf 2023655) (lf 2023655)) (lf 3424567)) (node (node (lf 86322065875085) (lf 1135017065582231596) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973286983) (lf 122610311200824) (lf 5973286983) (lf 5973286983)) (node (lf 7852679251) (lf 972870983906312228) (lf 7852679251) (lf 7852679251)) (lf 3506553)) (node (node (lf 10847144912192639614982) (lf 117660629778496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 184723188547600) (lf 1098997064119607384) (lf 184723188547600) (lf 184723188547600)) (node (lf 16846315739) (lf 990885382684344362) (lf 16846315739) (lf 16846315739)) (lf 109962102112300))) (node (node (node (lf 13624369291) (lf 85771570872336) (lf 13624369291) (lf 13624369291)) (node (lf 135801968418967) (lf 1004423672578670604) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410684874907) (lf 1098955282677268492) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 9003002007648207601732) (lf 3219847) (lf 3219847))) (node (node (lf 10470203524) (lf 16643981336) (lf 10470203524) (lf 10470203524)) (node (lf 1564855) (lf 129755190755364) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 846758097833099284) (lf 7315742763) (lf 7315742763)) (lf 3227973)) (node (node (lf 8117414157133615890572) (lf 102266258800686) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175328513094792527882) (lf 891820484734795844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389599349) (lf 111055640920100) (lf 8389599349) (lf 8389599349)) (lf 89619861889040)) (node (node (lf 33538124898317) (lf 117661569302606) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133264076883) (lf 81366276538376) (lf 51133264076883) (lf 51133264076883)) (node (lf 114852565098911132447113276) (lf 9003001993354556440618) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 107214598209590)))) (node (node (node (node (lf 1204363) (lf 1080971125838446656) (lf 1204363) (lf 1204363)) (node (lf 16174669969) (lf 9150666044325327929434) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 909820588183601160) (lf 1761367) (lf 1761367)) (node (lf 9335178535360133824700) (lf 990895278289027128) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9731956875) (lf 119856431841296) (lf 9731956875) (lf 9731956875)) (node (lf 103916399583387) (lf 882810540257738772) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 7231970430594467725324) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 84628054252200188107210772) (lf 1080949679992766492) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1613893) (lf 990885382885965866) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 9002893894868871446548) (lf 139104396091627) (lf 139104396091627)) (lf 3424599)) (node (node (lf 1237135) (lf 9150449851752004452406) (lf 1237135) (lf 1237135)) (node (lf 15906414733) (lf 1098987168514752575) (lf 15906414733) (lf 15906414733)) (node (lf 16577880279) (lf 1062964968028782628) (lf 16577880279) (lf 16577880279)) (lf 1116982327450206224))) (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (node (lf 1089973376418857106) (lf 12818251784) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 1098981670956531720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105535) (lf 1098993765584617528) (lf 2105535) (lf 2105535))) (node (node (lf 1204243) (lf 11677319192) (lf 1204243) (lf 1204243)) (node (lf 33539064438813) (lf 1098959680724262932) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 9003001976861882023948) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 14698111115) (lf 102260219002924) (lf 14698111115) (lf 14698111115)) (node (lf 118210990497927) (lf 990896933328093234) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911055) (lf 3758407716) (lf 16040911055) (lf 16040911055)) (lf 3408241)) (node (node (lf 105563922071696) (lf 12482936890) (lf 105563922071696) (lf 105563922071696)) (node (lf 113813078204559) (lf 990907379560972370) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956283609) (lf 134148203675686) (lf 141303956283609) (lf 141303956283609)) (lf 864780749122306076))) (node (node (node (lf 9739988966106397196292) (lf 1135039058432458864) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7852204069) (lf 1004396184787566604) (lf 7852204069) (lf 7852204069)) (node (lf 136354006221000) (lf 9002677717688710758412) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658034753) (lf 7969885260326791331908) (lf 8658034753) (lf 8658034753))) (node (node (lf 1677893651) (lf 13422362648) (lf 1677893651) (lf 1677893651)) (node (lf 139101174472861) (lf 122608700391460) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712081639) (lf 765693304271880212) (lf 16712081639) (lf 16712081639)) (lf 3473723)) (node (node (lf 103914654638229) (lf 688172) (lf 103914654638229) (lf 103914654638229)) (node (lf 4899512329) (lf 134148203995192) (lf 4899512329) (lf 4899512329)) (node (lf 16846332147) (lf 97860293378084) (lf 16846332147) (lf 16846332147)) (lf 3375485)) (node (node (lf 90068884532266470469812234) (lf 9150666030031676768320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438002440724053245970) (lf 1098999263142862940) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846119099) (lf 7453331375972059414570) (lf 16846119099) (lf 16846119099)) (lf 119857706909740))) (node (node (node (lf 9887580933094851559428) (lf 1116971880478507024) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135252682399894) (lf 105013292859412) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029609626) (lf 1062926485121449996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 8707836089169320017990) (lf 3350935) (lf 3350935))) (node (node (lf 5838659603) (lf 864776894657429532) (lf 5838659603) (lf 5838659603)) (node (lf 11806492703664705601592) (lf 134148203995172) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726091) (lf 945837291111645204) (lf 15906726091) (lf 15906726091)) (lf 3162439)) (node (node (lf 778273) (lf 113261375242286) (lf 778273) (lf 778273)) (node (lf 15772278987) (lf 1004418178778546244) (lf 15772278987) (lf 15772278987)) (node (lf 112434676557187077582389332) (lf 134148203675684) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 734172510832263184)) (node (node (lf 59927477723173) (lf 136353267253326) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132995625029) (lf 846758097832804360) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067245757) (lf 972875381952938034) (lf 139105067245757) (lf 139105067245757)) (lf 1135007172595253302))))) (node (node (node (node (node (lf 90119) (lf 12483584058) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 16107044948) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 93461307228168) (lf 64327135158293) (lf 64327135158293)) (node (lf 141304224719037) (lf 9002857882564526833714) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86321394720907) (lf 102264245534736) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524816023607) (lf 860280997248581652) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 7969759128750899150860) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326217) (lf 9002956974950468698186) (lf 3326217) (lf 3326217))) (node (node (lf 12282159239) (lf 95667980976156) (lf 12282159239) (lf 12282159239)) (node (lf 17248559293) (lf 134153237332006) (lf 17248559293) (lf 17248559293)) (node (lf 16846250155) (lf 7231970434992514236436) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 778255) (lf 119858445107246) (lf 778255) (lf 778255)) (node (lf 129207314800843) (lf 1062957271447494724) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913441010) (lf 1098981670956531748) (lf 16913441010) (lf 16913441010)) (lf 864780748316999696))) (node (node (node (lf 7158066364012550996100) (lf 13423370312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131954281660560) (lf 12818571320) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415315) (lf 103358120001544) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007735) (lf 972885277557686328) (lf 1007735) (lf 1007735))) (node (node (lf 13892706443) (lf 9298275985030361579536) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029082) (lf 945837291984273428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 7748515293456293724172) (lf 1827031) (lf 1827031)) (lf 3473693)) (node (node (lf 3959660571) (lf 136349911810076) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 1099000916034355242) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 7969939277134040809492) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 8191210140627507527822) (lf 1116992771199762486) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129757137682572) (lf 972888576562495562) (lf 129757137682572) (lf 129757137682572)) (node (lf 9150697582724241866934) (lf 1098999263142838308) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 102265520603160))) (node (node (node (lf 1105927) (lf 1080983768276009050) (lf 1105927) (lf 1105927)) (node (lf 7852204083) (lf 115455096930312) (lf 7852204083) (lf 7852204083)) (node (lf 66526426882121) (lf 990900775847247880) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023663) (lf 1099008059235991608) (lf 2023663) (lf 2023663))) (node (node (lf 10134659219) (lf 1080963973643681816) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 93464864047140) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 846758097832935444) (lf 7315693605) (lf 7315693605)) (lf 3375405)) (node (node (lf 51129237020685) (lf 1116998268757737516) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 105015977410616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657395039200723052) (lf 801734195516096548) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3277173)) (node (node (lf 1400995) (lf 109964048269376) (lf 1400995) (lf 1400995)) (node (lf 1071978770998050958) (lf 1099000918718709842) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389615707) (lf 6936777505910978658346) (lf 8389615707) (lf 8389615707)) (lf 13087506460))) (node (node (node (lf 5033517067) (lf 864770297587499024) (lf 5033517067) (lf 5033517067)) (node (lf 7852040213) (lf 891789698409218060) (lf 7852040213) (lf 7852040213)) (node (lf 51133398212635) (lf 846753699786424332) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018097) (lf 7969939303522319876164) (lf 17249018097) (lf 17249018097))) (node (node (lf 5704491029) (lf 688152) (lf 5704491029) (lf 5704491029)) (node (lf 138551351550108) (lf 122609640030244) (lf 138551351550108) (lf 138551351550108)) (node (lf 16712081609) (lf 9002776801278559600660) (lf 16712081609) (lf 16712081609)) (lf 3440961)) (node (node (lf 121508719730837) (lf 14630469676) (lf 121508719730837) (lf 121508719730837)) (node (lf 14564270279) (lf 972882535489667132) (lf 14564270279) (lf 14564270279)) (node (lf 16846315731) (lf 972875381952888868) (lf 16846315731) (lf 16846315731)) (lf 3539325)) (node (node (lf 1053944579064422562) (lf 117661166649416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605092909203) (lf 76968229961736) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329366077) (lf 8707746001783609655338) (lf 68727329366077) (lf 68727329366077)) (lf 136352529055788)))) (node (node (node (node (lf 1138821) (lf 1135014320964337722) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 131955757547606) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610181) (lf 107756703219720) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664527037) (lf 9002983983354093436978) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 9731940485) (lf 900799095949033488) (lf 9731940485) (lf 9731940485)) (node (lf 8120639513) (lf 1004400583371014164) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 801717703244398604) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3293453) (lf 8707836095766389784658) (lf 3293453) (lf 3293453))) (node (node (lf 31337759301641) (lf 864776895999770652) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 122606955462698) (lf 581699) (lf 581699)) (node (lf 62129722712109) (lf 7969840197942238478356) (lf 62129722712109) (lf 62129722712109)) (lf 3457359)) (node (node (lf 1319055) (lf 9150666020136072118318) (lf 1319055) (lf 1319055)) (node (lf 15906463941) (lf 1004418178912763974) (lf 15906463941) (lf 15906463941)) (node (lf 8121147447) (lf 1062957271447273508) (lf 8121147447) (lf 8121147447)) (lf 107212048072720))) (node (node (node (lf 2483101701) (lf 13826023502) (lf 2483101701) (lf 2483101701)) (node (lf 102816619585683) (lf 120959097626716) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 115454224302088) (lf 135804116164807) (lf 135804116164807)) (node (lf 974943) (lf 972886377069330488) (lf 974943) (lf 974943))) (node (node (lf 7600842263877932630150) (lf 10469212184) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362575931) (lf 1004421474092253204) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 8707754992490189996044) (lf 1925351) (lf 1925351)) (lf 3408159)) (node (node (lf 10537361555) (lf 11677319212) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 1004406082942500914) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584210991) (lf 8707836061681529323540) (lf 7584210991) (lf 7584210991)) (lf 3309923)) (node (node (lf 4362346525) (lf 136351656640566) (lf 4362346525) (lf 4362346525)) (node (lf 5302214727) (lf 1062960575552520266) (lf 5302214727) (lf 5302214727)) (node (lf 113643749955258445950812216) (lf 1062942977795899430) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1335320))) (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (node (lf 3422855189) (lf 120952655151112) (lf 3422855189) (lf 3422855189)) (node (lf 48933972287513) (lf 1098999263142838280) (lf 48933972287513) (lf 48933972287513)) (node (lf 1958079) (lf 9002956967253887303740) (lf 1958079) (lf 1958079))) (node (node (lf 12013723795) (lf 927847081589604376) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 12818251812) (lf 4094009373) (lf 4094009373)) (node (lf 1892455) (lf 990873288056274964) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 85837127663781805736280076) (lf 981894675969933356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4899528773) (lf 118760074313784) (lf 4899528773) (lf 4899528773)) (node (lf 1974509) (lf 891806189405683748) (lf 1974509) (lf 1974509)) (lf 3424633)) (node (node (lf 56628540203047) (lf 9298086860234290741312) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302198289) (lf 1062968266563772504) (lf 5302198289) (lf 5302198289)) (node (lf 16980599019) (lf 882798990016839722) (lf 16980599019) (lf 16980599019)) (lf 100066497314860))) (node (node (node (lf 13624254603) (lf 1116971880478343184) (lf 13624254603) (lf 13624254603)) (node (lf 93694038668630720082395158) (lf 972882532268441612) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 972854491231846412) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 8117540277710028996676) (lf 3162371) (lf 3162371))) (node (node (lf 10470203538) (lf 14362001432) (lf 10470203538) (lf 10470203538)) (node (lf 516143) (lf 120959097602084) (lf 516143) (lf 516143)) (node (lf 136355549855944) (lf 7969795161945964691476) (lf 136355549855944) (lf 136355549855944)) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 1135043453861691436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 50033081278475) (lf 1098983325056270396) (lf 50033081278475) (lf 50033081278475)) (node (lf 2007157) (lf 103358120001572) (lf 2007157) (lf 2007157)) (lf 3473791)) (node (node (lf 33538124898341) (lf 138551887888456) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089988771729391762) (lf 882782497342062600) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 114852675792889672658419772) (lf 9002920928561263624234) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 13087653934)))) (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (node (lf 1581231) (lf 131956025983066) (lf 1581231) (lf 1581231)) (node (lf 51132995510293) (lf 134148203511816) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445872513900345131196) (lf 909830483788398648) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154255887) (lf 1134986279256752144) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550600218) (lf 860290892853379092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 972854491232010252) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178773) (lf 9003002018643323879512) (lf 3178773) (lf 3178773))) (node (node (lf 48930482233353) (lf 109961632350236) (lf 48930482233353) (lf 48930482233353)) (node (lf 1630403) (lf 1004418177033715754) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 7748515297854340235284) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342673)) (node (node (lf 1269903) (lf 864791189650931766) (lf 1269903) (lf 1269903)) (node (lf 15906463885) (lf 1004423676470984774) (lf 15906463885) (lf 15906463885)) (node (lf 16712130791) (lf 972888576092618788) (lf 16712130791) (lf 16712130791)) (lf 9664225296))) (node (node (node (lf 4630618117) (lf 1597524) (lf 4630618117) (lf 4630618117)) (node (lf 837769598262853778) (lf 122605478772744) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191327264458147414166) (lf 134148203675656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105591) (lf 1098989367538040888) (lf 2105591) (lf 2105591))) (node (node (lf 9731956877) (lf 109955994976280) (lf 9731956877) (lf 9731956877)) (node (lf 4094124077) (lf 1062954525352886292) (lf 4094124077) (lf 4094124077)) (node (lf 1990891) (lf 8707836057283482812428) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 12550627475) (lf 12214255660) (lf 12550627475) (lf 12550627475)) (node (lf 127007486189767) (lf 972882534818578482) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194319) (lf 9003074038853966594068) (lf 16175194319) (lf 16175194319)) (lf 3260781)) (node (node (lf 10805813393) (lf 109963645616186) (lf 10805813393) (lf 10805813393)) (node (lf 61028197556295) (lf 1099000918181838922) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130805) (lf 107756703383590) (lf 16712130805) (lf 16712130805)) (lf 89620667007004))) (node (node (node (lf 13745036271623) (lf 16912769148) (lf 13745036271623) (lf 13745036271623)) (node (lf 4094107669) (lf 860268902083624972) (lf 4094107669) (lf 4094107669)) (node (lf 136354006221000) (lf 6936642381429482881036) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658067569) (lf 8707854098070271393852) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161436819) (lf 1116998268757737496) (lf 14161436819) (lf 14161436819)) (node (lf 106115557187741) (lf 122608163455012) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892551) (lf 846758097832951828) (lf 1892551) (lf 1892551)) (lf 3359035)) (node (node (lf 121506572230805) (lf 13825065004) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899528713) (lf 129755190755384) (lf 4899528713) (lf 4899528713)) (node (lf 7852679219) (lf 990885382684229668) (lf 7852679219) (lf 7852679219)) (lf 3539321)) (node (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (node (lf 1513271052682723344) (lf 1099000919121363032) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16846315707) (lf 1062942977796014122) (lf 16846315707) (lf 16846315707)) (lf 10939433004))) (node (node (node (lf 13624500363) (lf 864770297587662864) (lf 13624500363) (lf 13624500363)) (node (lf 104465887019158) (lf 1062954524816015372) (lf 104465887019158) (lf 104465887019158)) (node (lf 9224371956933029675210) (lf 765688905285812236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 9003074065242245660740) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 16912449560) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 129749620613156) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 882786895388934164) (lf 7181262891) (lf 7181262891)) (lf 3260741)) (node (node (lf 270363) (lf 105564793733166) (lf 270363) (lf 270363)) (node (lf 12175328519691862294538) (lf 1004411581708681284) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121131093) (lf 118753161838628) (lf 8121131093) (lf 8121131093)) (lf 10939293740)) (node (node (lf 59927477723179) (lf 9298122896727891165262) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933972369477) (lf 765693303332175880) (lf 48933972369477) (lf 48933972369477)) (node (lf 114852675792886373586534460) (lf 9003074050948594499626) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 1116998271643877440) (lf 1335435) (lf 1335435)) (node (lf 1581201) (lf 136355548954736) (lf 1581201) (lf 1581201)) (node (lf 48934106587207) (lf 972870983906312200) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872510601273245884) (lf 1062952873400696888) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 9731956871) (lf 131951059927056) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393259) (lf 1004410478975811604) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 7969840193544191967244) (lf 778331) (lf 778331)) (lf 3490073)) (node (node (lf 84628054252196339615170568) (lf 1116978477548601372) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11953940565910847266882) (lf 1004423674591936554) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175177963) (lf 7969885233938512265236) (lf 16175177963) (lf 16175177963)) (lf 3391835)) (node (node (lf 1564823) (lf 109963377180726) (lf 1564823) (lf 1564823)) (node (lf 15906611341) (lf 1098987168514957382) (lf 15906611341) (lf 15906611341)) (node (lf 16577880247) (lf 1098993765584617508) (lf 16577880247) (lf 16577880247)) (lf 1134996725959720976))) (node (node (node (lf 10000375941) (lf 14362894422) (lf 10000375941) (lf 10000375941)) (node (lf 8929061901273685835922) (lf 14965735432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 891820483057057800) (lf 1777753) (lf 1777753)) (node (lf 2056439) (lf 1062968266563715128) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 864791188308672536) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860077) (lf 1099000914557960212) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990819) (lf 9003074034455920082956) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 14698373275) (lf 12482723884) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 1004423675128807474) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 103358119854116) (lf 16040911023) (lf 16040911023)) (lf 3441009)) (node (node (lf 1335331) (lf 1135009369000935482) (lf 1335331) (lf 1335331)) (node (lf 131405532717199) (lf 990907373118521426) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114393) (lf 1062952873400696870) (lf 16712114393) (lf 16712114393)) (lf 927831143905607708))) (node (node (node (lf 9740205138888510980100) (lf 1135043456478969976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7852204053) (lf 860285394758287372) (lf 7852204053) (lf 7852204053)) (node (lf 16644776136) (lf 76968364376076) (lf 16644776136) (lf 16644776136)) (node (lf 8657969217) (lf 8117459212916736180292) (lf 8657969217) (lf 8657969217))) (node (node (lf 5704425491) (lf 113255335444504) (lf 5704425491) (lf 5704425491)) (node (lf 105565801365660) (lf 108864469516324) (lf 105565801365660) (lf 105565801365660)) (node (lf 1974503) (lf 6936741465019331723284) (lf 1974503) (lf 1974503)) (lf 3506491)) (node (node (lf 121506840682645) (lf 136347495596076) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166948361) (lf 134155384815672) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443662547) (lf 846774590507466788) (lf 16443662547) (lf 16443662547)) (lf 3391869)) (node (node (lf 90068884532267569981440010) (lf 9298239982621621616704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102158438020455122562727954) (lf 1099000919389798492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298289549712696230074) (lf 7969840210036866383914) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1335340))) (node (node (node (lf 9887652990688889487364) (lf 95667175669776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362543159) (lf 81370236092436) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 765688906225369100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 9002983994349209714758) (lf 3178761) (lf 3178761))) (node (node (lf 5838659591) (lf 900805692213264412) (lf 5838659591) (lf 5838659591)) (node (lf 96718788228421268288241696) (lf 134155384815652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 972858889278521364) (lf 15906726059) (lf 15906726059)) (lf 3211591)) (node (node (lf 221207) (lf 981880382318870574) (lf 221207) (lf 221207)) (node (lf 13893197963) (lf 972885278027612228) (lf 13893197963) (lf 13893197963)) (node (lf 139104933028083) (lf 882808885621522468) (lf 139104933028083) (lf 139104933028083)) (lf 702640711203520528)) (node (node (lf 59926403915789) (lf 138552290541646) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 882786895388639240) (lf 64327672045651) (lf 64327672045651)) (node (lf 139105067180221) (lf 990889780730855474) (lf 139105067180221) (lf 139105067180221)) (lf 864793393975787578))))) (node (node (node (node (node (lf 155659) (lf 13087752250) (lf 155659) (lf 155659)) (node (lf 25841409253391) (lf 16643981396) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076869) (lf 97859890610184) (lf 51133264076869) (lf 51133264076869)) (node (lf 141304224653501) (lf 9002893911361545863218) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 9731940491) (lf 105562780467216) (lf 9731940491) (lf 9731940491)) (node (lf 66524279136281) (lf 765693306889125908) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 8117333081340843999244) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178765) (lf 9002983996548232970314) (lf 3178765) (lf 3178765))) (node (node (lf 14429642887) (lf 100066027552796) (lf 14429642887) (lf 14429642887)) (node (lf 17248559265) (lf 134155384815654) (lf 17248559265) (lf 17248559265)) (node (lf 15772246187) (lf 7305757411287486660628) (lf 15772246187) (lf 15772246187)) (lf 3195211)) (node (node (lf 86441664369572614215221262) (lf 131953073193006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509461643) (lf 1098986069003329604) (lf 129206509461643) (lf 129206509461643)) (node (lf 16913465589) (lf 945863679390810148) (lf 16913465589) (lf 16913465589)) (lf 878307490117713936))) (node (node (node (lf 1089541) (lf 113262784577614) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 107764958093380) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 107756703383560) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007727) (lf 990899676335603768) (lf 1007727) (lf 1007727))) (node (node (lf 11745222791) (lf 85764859985944) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150619963546) (lf 1004418175557320724) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 7969876222341210996748) (lf 1827023) (lf 1827023)) (lf 3490077)) (node (node (lf 6107144219) (lf 138548935098396) (lf 6107144219) (lf 6107144219)) (node (lf 13490495621) (lf 105015306289202) (lf 13490495621) (lf 13490495621)) (node (lf 7584211051) (lf 8117513229723985657876) (lf 7584211051) (lf 7584211051)) (lf 3514795)) (node (node (lf 1318945) (lf 117659958689846) (lf 1318945) (lf 1318945)) (node (lf 1062970471896088716) (lf 1004421477716131914) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2039929) (lf 1099008059235991588) (lf 2039929) (lf 2039929)) (lf 105564055535640))) (node (node (node (lf 1543577607) (lf 1117012565295038554) (lf 1543577607) (lf 1543577607)) (node (lf 4094058533) (lf 122609640030216) (lf 4094058533) (lf 4094058533)) (node (lf 48934106505241) (lf 1062958370958917640) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023647) (lf 8117450201319434911804) (lf 2023647) (lf 2023647))) (node (node (lf 10403094675) (lf 1116992771199516696) (lf 10403094675) (lf 10403094675)) (node (lf 35738221912093) (lf 122606955348004) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564549) (lf 882786895388770324) (lf 7852564549) (lf 7852564549)) (lf 3391789)) (node (node (lf 51131384569877) (lf 1135012667535654956) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466154191170060422) (lf 122608163455032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194349) (lf 93462246801444) (lf 16175194349) (lf 16175194349)) (lf 3309941)) (node (node (lf 1466531) (lf 9298059838636526469184) (lf 1466531) (lf 1466531)) (node (lf 1071978770998018190) (lf 990910678095855704) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615675) (lf 7453286339975785627690) (lf 8389615675) (lf 8389615675)) (lf 1080953531236483100))) (node (node (node (lf 9597722763) (lf 900799095143333904) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 1004413776973873164) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 882782497342259212) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018049) (lf 8117513256112264724548) (lf 17249018049) (lf 17249018049))) (node (node (lf 83418980732527781374738436) (lf 131948912214040) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532543) (lf 118760074313764) (lf 532543) (lf 532543)) (node (lf 2040049) (lf 801722101290909716) (lf 2040049) (lf 2040049)) (lf 3473729)) (node (node (lf 121508719730829) (lf 16107044908) (lf 121508719730829) (lf 121508719730829)) (node (lf 14564270277) (lf 990895278490615868) (lf 14564270277) (lf 14564270277)) (node (lf 16846315699) (lf 990889780730806308) (lf 16846315699) (lf 16846315699)) (lf 3359103)) (node (node (lf 1053937981793255562) (lf 119860189937736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361344659) (lf 765688905285599240) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329235005) (lf 7453376411968333201450) (lf 68727329235005) (lf 68727329235005)) (lf 138549404860460)))) (node (node (node (node (lf 1204357) (lf 927847087293972544) (lf 1204357) (lf 1204357)) (node (lf 16040452239) (lf 136353804124246) (lf 16040452239) (lf 16040452239)) (node (lf 48933972254741) (lf 108856349065224) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664395965) (lf 9003074055346641010738) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537279629) (lf 109960827043856) (lf 10537279629) (lf 10537279629)) (node (lf 66524816023577) (lf 105013293023252) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567320846287667228) (lf 9002812825677532119052) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3326221) (lf 9002984000946279481426) (lf 3326221) (lf 3326221))) (node (node (lf 31337759285257) (lf 105563585773596) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 846770194809847850) (lf 614467) (lf 614467)) (node (lf 68726792478765) (lf 8117414150532183326740) (lf 68726792478765) (lf 68726792478765)) (lf 3178833)) (node (node (lf 1564833) (lf 837769591886659638) (lf 1564833) (lf 1564833)) (node (lf 13624713357) (lf 972886377539240006) (lf 13624713357) (lf 13624713357)) (node (lf 7986896951) (lf 1098986069003108388) (lf 7986896951) (lf 7986896951)) (lf 981874338628845584))) (node (node (node (lf 4630585349) (lf 1135020368882270286) (lf 4630585349) (lf 4630585349)) (node (lf 133603213631667) (lf 76972189384712) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 118753161838600) (lf 118211661586583) (lf 118211661586583)) (node (lf 909407) (lf 1062958370958917688) (lf 909407) (lf 909407))) (node (node (lf 1187857) (lf 1080949679992307736) (lf 1187857) (lf 1187857)) (node (lf 35738222026797) (lf 990896931314827284) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 7969939272735994298380) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 10537361547) (lf 864791188308672556) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 882810542271004722) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 9002983966861419020308) (lf 7449731119) (lf 7449731119)) (lf 3342691)) (node (node (lf 2214797329) (lf 9150666024534118629430) (lf 2214797329) (lf 2214797329)) (node (lf 7449731147) (lf 1062972121162809418) (lf 7449731147) (lf 7449731147)) (node (lf 13872496543863466033208) (lf 97860293378086) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 1597464))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 13355835527) (lf 13355835527)) (node (lf 7852154917) (lf 122610311200776) (lf 7852154917) (lf 7852154917)) (node (lf 66526426865689) (lf 666609713080860684) (lf 66526426865689) (lf 66526426865689)) (node (lf 1827007) (lf 8117540273311982485564) (lf 1827007) (lf 1827007))) (node (node (lf 14161207443) (lf 105558753935384) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 14965735460) (lf 8389107757) (lf 8389107757)) (node (lf 6912794663) (lf 1062930883167944724) (lf 6912794663) (lf 6912794663)) (lf 3522863)) (node (node (lf 85837127663780156267462668) (lf 13422362668) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166964805) (lf 122610042732600) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105585) (lf 909820588183601188) (lf 2105585) (lf 2105585)) (lf 3449251)) (node (node (lf 10846928735012479320070) (lf 12885590080) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7583948817) (lf 1062972122102333528) (lf 7583948817) (lf 7583948817)) (node (lf 16980599003) (lf 909820588183715882) (lf 16980599003) (lf 16980599003)) (lf 102265520603180))) (node (node (node (lf 11476787339) (lf 1134986279256260624) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 972854491702034444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 990868890009763852) (lf 138003542139083) (lf 138003542139083)) (node (lf 3187075) (lf 8707836088069808390212) (lf 3187075) (lf 3187075))) (node (node (lf 10000416900) (lf 14630469656) (lf 10000416900) (lf 10000416900)) (node (lf 1581247) (lf 120952655151140) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 8117369114535909539860) (lf 1925227) (lf 1925227)) (lf 3178821)) (node (node (lf 8117414157133615939724) (lf 819750795330633774) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175328519692063694914) (lf 1098981670956818492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8389566579) (lf 107756703383588) (lf 8389566579) (lf 8389566579)) (lf 3506559)) (node (node (lf 24741897609229) (lf 13825114190) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970752647314) (lf 972854491231649800) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672658288700) (lf 8707836073776157229098) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 837769597188259894)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (node (lf 1433745) (lf 136354072559706) (lf 1433745) (lf 1433745)) (node (lf 64327672045589) (lf 93462246801416) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445872513900345000124) (lf 945859281344233528) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5301739535) (lf 117657408552976) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648939) (lf 846758100181942292) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353181) (lf 1062926485121597452) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 9003074076237361938520) (lf 3375385) (lf 3375385))) (node (node (lf 48932092846089) (lf 113260167282716) (lf 48932092846089) (lf 48932092846089)) (node (lf 1663171) (lf 972882534281707562) (lf 1663171) (lf 1663171)) (node (lf 13429734148749317144620) (lf 7969876226739257507860) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162451)) (node (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 15906611397) (lf 1062958376529264710) (lf 15906611397) (lf 15906611397)) (node (lf 16712130775) (lf 972892974139195428) (lf 16712130775) (lf 16712130775)) (lf 13087408144))) (node (node (node (lf 2483200005) (lf 131954482479188) (lf 2483200005) (lf 2483200005)) (node (lf 1089973376620322978) (lf 12818087944) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571222) (lf 972880879511109640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105583) (lf 972892974139195448) (lf 2105583) (lf 2105583))) (node (node (lf 10805715085) (lf 5637505048) (lf 10805715085) (lf 10805715085)) (node (lf 4094124061) (lf 1062972117538930708) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 9002983962463372509196) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 14698111123) (lf 1116992771199516716) (lf 14698111123) (lf 14698111123)) (node (lf 113812943986823) (lf 972875382422962226) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943823) (lf 93461307244580) (lf 16040943823) (lf 16040943823)) (lf 3342701)) (node (node (lf 12953329821) (lf 113262180548666) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644899552838074382) (lf 972892974609006674) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130777) (lf 118753161838630) (lf 16712130777) (lf 16712130777)) (lf 819744752848519196))) (node (node (node (lf 40133852209157) (lf 16913031292) (lf 40133852209157) (lf 40133852209157)) (node (lf 7852236857) (lf 105012755988492) (lf 7852236857) (lf 7852236857)) (node (lf 14564376776) (lf 7969660049559096819724) (lf 14564376776) (lf 14564376776)) (node (lf 8658067521) (lf 9003002003250161090620) (lf 8658067521) (lf 8658067521))) (node (node (lf 7748434236364146507923) (lf 927851479636181016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472891) (lf 107764957872164) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 1098959680723795988) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 103914386186381) (lf 117653516222508) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933166964745) (lf 129757338239032) (lf 48933166964745) (lf 48933166964745)) (node (lf 7718199347) (lf 1062942977795899428) (lf 7718199347) (lf 7718199347)) (lf 3187075)) (node (node (lf 32438747504683) (lf 131954281152576) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 1062972122370768988) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 1098971775351849002) (lf 16846250203) (lf 16846250203)) (lf 13086916652))) (node (node (node (lf 1155085) (lf 927820693310373904) (lf 1155085) (lf 1155085)) (node (lf 135252682399922) (lf 1062972117002059788) (lf 135252682399922) (lf 135252682399922)) (node (lf 8191345281055680184474) (lf 76969572352012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 9002920943954426413126) (lf 3318163) (lf 3318163))) (node (node (lf 3691192343) (lf 1117024657037197336) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 129757338239012) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 891794094777892884) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 270359) (lf 7600959373956556062766) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 1004413780731969604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389566565) (lf 120952453529636) (lf 8389566565) (lf 8389566565)) (lf 1335363)) (node (node (lf 59926403964941) (lf 119860592590926) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610195) (lf 801722100888010760) (lf 64327403610195) (lf 64327403610195)) (node (lf 139105067245805) (lf 846774590507515954) (lf 139105067245805) (lf 139105067245805)) (lf 13087719478)))) (node (node (node (node (lf 1597579) (lf 1135012670153392192) (lf 1597579) (lf 1597579)) (node (lf 1974465) (lf 138554572243056) (lf 1974465) (lf 1974465)) (node (lf 65426915254355) (lf 1062942977795899400) (lf 65426915254355) (lf 65426915254355)) (node (lf 1056891) (lf 1098981670956531768) (lf 1056891) (lf 1056891))) (node (node (lf 11745239183) (lf 136349106503696) (lf 11745239183) (lf 11745239183)) (node (lf 102816351084699) (lf 891794096455729172) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 8117414146134136815628) (lf 778327) (lf 778327)) (lf 3375389)) (node (node (lf 84628054252200188107210760) (lf 117658213859356) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11953868501719538221060) (lf 1062954526829281322) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16980484331) (lf 9002902902068126203924) (lf 16980484331) (lf 16980484331)) (lf 3490139)) (node (node (lf 1826967) (lf 113261912113206) (lf 1826967) (lf 1826967)) (node (lf 129757137682628) (lf 1099000917913403462) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577781975) (lf 1062968266563715108) (lf 16577781975) (lf 16577781975)) (lf 89620666875928))) (node (node (node (lf 13221601413) (lf 1135024766928781398) (lf 13221601413) (lf 13221601413)) (node (lf 4094107699) (lf 107758515421192) (lf 4094107699) (lf 4094107699)) (node (lf 48934106603593) (lf 972885277557686280) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056431) (lf 1098997064119550008) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 900819985864507416) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860061) (lf 12818104356) (lf 68723570860061) (lf 68723570860061)) (node (lf 1089999768120737954) (lf 765693303332306964) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3309863)) (node (node (lf 8043618171440365453450) (lf 1135009369000722476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 1062954527366152242) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 118753161691172) (lf 16040714415) (lf 16040714415)) (lf 3457393)) (node (node (lf 303139) (lf 117660227125306) (lf 303139) (lf 303139)) (node (lf 131405532684431) (lf 1004423677276291154) (lf 131405532684431) (lf 131405532684431)) (node (lf 17249018073) (lf 1098981670956531750) (lf 17249018073) (lf 17249018073)) (lf 981874339434151964))) (node (node (node (lf 9740205143286557491204) (lf 702640708586242064) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4093943829) (lf 105012756152332) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 765688905285795852) (lf 1794139) (lf 1794139)) (node (lf 17249050873) (lf 9002902928456405270596) (lf 17249050873) (lf 17249050873))) (node (node (lf 1946361877) (lf 13825064984) (lf 1946361877) (lf 1946361877)) (node (lf 138551351550138) (lf 111063492804644) (lf 138551351550138) (lf 138551351550138)) (node (lf 16711999689) (lf 7969759133148945661972) (lf 16711999689) (lf 16711999689)) (lf 3350935)) (node (node (lf 103914654638221) (lf 138546787287084) (lf 103914654638221) (lf 103914654638221)) (node (lf 5973286921) (lf 882808887433527356) (lf 5973286921) (lf 5973286921)) (node (lf 16443662515) (lf 882803388063301668) (lf 16443662515) (lf 16443662515)) (lf 3416479)) (node (node (lf 102816082649227) (lf 113263120072776) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 1099008059235991647) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2072701) (lf 8117414162626811232298) (lf 2072701) (lf 2072701)) (lf 1597484))) (node (node (node (lf 9887652997286160605194) (lf 7084369458605781860368) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3825655833) (lf 122605478903828) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 6936741460621285212172) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 9003002008747719229510) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 85767544471580) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 105015306240038) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 990873288056438804) (lf 16040943819) (lf 16040943819)) (lf 3227975)) (node (node (lf 221199) (lf 11677630510) (lf 221199) (lf 221199)) (node (lf 15772377291) (lf 1004421477313478724) (lf 15772377291) (lf 15772377291)) (node (lf 138555110105330) (lf 972880879511109668) (lf 138555110105330) (lf 138555110105330)) (lf 89619861700624)) (node (node (lf 59927477723149) (lf 9298276019115222040654) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995624981) (lf 972858889278226440) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067049149) (lf 1062947375842525234) (lf 139105067049149) (lf 139105067049149)) (lf 927848738104918074))))))
set_option maxRecDepth 524288 in
private def p25642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e236ac7690da91b463b486d08e731ce43a247238e721c8a390c7490e411c4e3a487128e131d24384468b8e921a2a388c7590e2119b63ab866c8e2f1d5c38b46318eda18c23b3c7710c611cbe3b586308e5b1dbc318472b8ece18c2255c72b09551abe39784aa8d571cb425541878d5e061a33cc6ab030d002633c80088ceb19d400446718ce20022336c66d00110a4e1748292852b0ba414a4469893a11a2210c49f08410ede25083b686e30c3c1b84375861e0dd21b7c30f06dd0f7618883dc9d37103c74d4f67838a3d9a7aec2f11eb903ce25180f29e830bbc7a04f4b8c7e3d2a7a9c1c51ea53d161788f449e7b023c79e4f4f86323d3a790c0a71e413c362b48f0c9dc30c2c7704edf838e3b7a77ec2e91df90cc618683309d5f1254757421385ea084a1e4c4a70791078e0e281e283cf07140f341e5838a079223ac4a308e90e2618b83888787129c1e143c1894e0f021e3c4a7078d09de179827684f70bcc13d43e986320fa2154c2f105510a8e17882a285430bc415041e9838a07a211ac1c7046908e60e3823887e30c641f843eb86320faa1a3c315068d10ee252843a8873129421c4437894a10da13ac2f304e909e61798278847b071c11e4237838e08da11dc1c7047507ae0e281ea86930c541a44345862a0d121a0c31506810d0e18a834287df0c641f74433894a10ca21ac4a508690c2617783089edb14d44cd447d894611f223cc4a308f111de251847688f7128c23d4f4986323d2279bc1c51e6d3b762528edc82e7071c0b9470585e61c127b5c16501d91a6e3a7869a9ed335bc20c8d7a8d5b1ab40c346d38e9e1b4a3a3c6f70e8d3d9e105806f03cd3d9605380a300490c8e18583229ec73d8c1fb8411081a34527b1cf63080a100468b4f639a4a106473243ed86320fb27b0c4051ccd1aa637686a89ebf04ac2e483d908d13d762e882a29e873d0c6c38cc707fe362a299c44f088223b2298c5330a6212fa3a6c74f0e993d6e68d8e7107f239aa7accd331ce6100c7484f578c6a18f430943ed8ad20fb27aac4a50b3e0ce421c4e4d9a2639342018e4a87db03541f64f53862e141c25f4f51807a3b42152c2f105493d3e06583ee9e9b2bc457283f315d53d2e31b84f70c313d2625184a507d13d1e18c80cb07d93d162e882a49e873d0c66483fb19993d0e20a84031b313be63308ef89e83198c1844f3f86320fb2341c7250d05397e72f83ad1cc53cf60da82d9092e3ce2153c2f1054d3cee17885d1054d3ce6098816e9e6f141c03a81e89e6b14f429c84be863f0c2c18f41db838601840ed46c383ee1b0a799c45113c93cc6224844713d53cbe79781170222314a797cc95021e315a796c2f10ab6157c1514f2b89860c92361c4c309e60c2c0e18061006a076c36183248def1c9437b4f298a9e15243284f278c1a1602792c60f0b0d177625684af0bb93c8e072814a9e43190c31f82129e3f198c30c4f1d8a5a0bb404a82088e771d743af873a9e37195c17e4f198616130c1904f1780c23bb278acf050cbe1942789c315094e12941a44f11814202e2787cf0f0992131473a4f0f9b1a13046c74f0d81aa0fc2137c2eb04dd1bc633f86f09e1700bc1904231804a3ac411882789e1312947598025025a0692364c7690d913c1e0c781a101711a863af86a09e0b17342e584be9e0713fc2a04f018b9e125430c43c5894e02ac1e24eff807a18740124efd8b9204ac1494efb85e2176477cc5310ca105ce2b480d5047105c60b8818902e51ca625587290a310cc6267804d06613bde0e5805d1deb1acc33fc7590cfd3bce01e816101d13bc633086129ddf1ccc35a4eed80521cc6058807c8e531cc43ab87289dd713cc0fb85169dd3024c0a9815903493b9e19085191dc71bcc399c7490e651b0e77186c28cef1bdc33b8ee58d6e072a382c5a3021209e2337c7050cde1ac40e54ee38eae1bba194c01f001a0ca2770c4c700721064192454b8a96151c3284edf8ace176c11d4edd8b46042421b4edb8e0a1d5c3434ed98b6a16e43284ed7823e3b562d88ed38d3a1c9c3a940f38b9e11e2076c0f3001e03b2768c06b01253b3e2db85bf0ca13b3627885189d970c4c1b383289d9312fc2a0855b0ca13b1e074801b0c3a02dc049461d818e03140d243c58a7e0f1230dc61b0c661872755c1c71d551b0625383c48cf719ec3604ec58d7e1c0639287009d871d5c38246fb8cde1bea760c4f309e2353a75fc7570d851bf638386738ce61bf275ec31306513aee38287570e611af63ac86bc9d73032407846bb8eae1aea75bc0cb01e11a463a086909d6b06d4045816a9d67040c08380249d63041408080249d5f173c09984789337128c1bc83c491ab1b543b4875a85ff0b9c17f48c780f202ca45ec8c711aa0a3414088bc91ab231c4cd827f11a9231e145827d0512231a756cead05820ab449e4ead93620ad44a14eab8192157c11c4ea98316064c0b74ea5831a06540b74ea188260fec71d41cb837e072a125c24b1d423a946c282411c09092e1258257047e094c6b54ea78c7618cc09882a49d4b091412d8d5c9d43092c7504ea38192009425d823a84973a8c12582611ab53a8e6bd82471c013a866b68df7049e387a74fca170882282a74ec03d01e13a6e1fa84071a4d3a6674c8e9b005200b46274e9b9d322fcc0198be29d3300ac018803717c9) (q (ReplayFast.packedGroup 6 0x91c12f8a8a96b313cc28c4b018dd61d524bec64f12fa2b3257cc65b06012b8e0a082dc95af00f475b49b98aba160a4becac914ae25f453d82f105de08fc5808ad092fb090c56449598cf61be2327cb590c9e295a34ac66d0d29193e82482f105e60bd417782351fc208dc00d84b50abe07ac5618af905be2b8c56b8a7b0806190c178864f0c760bd417782dd02ce3abc5768613072a2b7c23089b912fa075c4ac4af995f229ec1318ad096b341dc835826505e20bcc12c82370abe2d62835c2f105e62afc8358ab8932b0a1c1478994a0f716f42bf507985ea0bbc2a68224a0ef0bc41798fe0a0eb00ec192505d8092017a777c1fd0395145e77785168e6f145c82e8736a0e700b40e550718d1a3bb237ec6fd06e541be0058ebca0db157479f506b84b6099454750698b7a13b2833c0bd017e2b248248ae29da73b4c08d50658096017a831c4b50b0140fe306903ea0c3002c00b80eea0bf018403e505d8d72072a82dc50700ea07aa82cc4f506e5415e22488969deb3bd40e54865894202640c3486390c60a1443250558d621adc35a8ec30d1a1ccc1b9807d079e145a829c5a708b9414608b805e81031adc346808086eb019427a8374a09f059c17882ef209b183c170504b8aba15fa824c2f105e603542b4823c93b70104765499993b60a1c4cc504785e20bd481e504585e20bd47ca4b0182c20b7255fc55f046d2a065408abe95ff01840404a8195022bfc1208b00a087058c74e50418c16161281fc2f105de0b7a81ec06b03c540ee17a82ef044940e62118365206f13541a34b05819603ba540c2f105e608dc7f0855f1502099458250358aba3d3a210c449084140ce1628724a06327a44ef83cf111d40be1f2843a8ac7159c2b1502d8b8e17c2815c18d0d8140a60c9847ca04f023c0da816ea04b0124017805f0de20c7a811c13d0bb611e2810c09b013a009280fc1250b8e0a4a7ccc2d303ae3e62210c0f90b16108280ec6d30db1406e36b872e8d5f1ae43574eff80d6071477f5019890a120c5044f338892113c5004f319e6223cc46d844511d93cc67988f33141d405e4b4894f08a222e20a3c1470292315a80ac5130be9404e084843aa023162c2d640cf81a6033c0d2500f85e204c40d2500d82620a9a805c13306fe11ea08fc059023d40261bd84be9f77079c29b8fbaa00f287444f83cf13f53f6629f80ab078d1d1e3a3857a81ff03fc7ec4f7f855e075c7bf5005878a02ac29f8f370425400e7f0824aa00301040774fff852a0bfc7fec6d70dc53fee0358ff49ff308947fbc1b705b63d027fac4fd03cd3ebe16c8fae9fe7093c6eb4ff182623d127f7c55f0b053fb67eb813d1f020a9a7e4c5c91f913f9e7f3813704693f9e0b98fe7046d3fae28281e89fd317142f846a38d4605427e5cfcb02953f9e2b384789fcb040413a4fe384523bf27f0c0c904693f7e08484389fbb0c6418b84769f93075c78e8fc905293f6e0eb8f1c9fb316441374fd787023f5609d847a9fa70de431986371fa311ec7e7c1950d813f36354814c9f971a9c36e4fc98dae1b2a7e3c6a90bdd3f1601e809288d3049c2344fc3832a11ea7e0c68f0df13efe0da8f109f7b3a9405c4fbb8a0e1b027dcc4d9068d3dbe2e78f6e9f6f0cdc1e14fb5896a160a7c0c1e703c6141c7c04fb385fe053435386e89e13022c7844f97824a3e5a096c12d025e00927cbc2bf1f2d047e07b811e9f6315747a34faf82623cea7d6c6350c7a18627d5c0811f53146434787369f4f166c32845638ac61942297c52f04113e960db8f389f4717641534fa185a632827bcc2cb1ef13e7e32282129f3b075478e4f9b81e605cc7a24f99824a3e5e2e382949f2b13f40f24f938cae3e4617f85f10e8a1b8a7c7c1d705291b9e77b86e71f1b1cfc2a24f8b82663dba7c4c1b5011e3c427c3ceb104f53e162ed847c9f07038408d42338baa04d411982a88d471a8c34d811a9f0304f423d46ad8d421ab2354c6a90ec93dfe09585c905293df664281fd1bdd3dee1bc84769ef3195c17f4f7789aa0f027bac13308f53dce0ca80b89ee3049c24285c508d53dbe1bc847a9ebf3bbc28c4f5b86f20f12795c3791e3704f42ed847a9e2f03840a54f0b8c8a10e277cc1ad1def197417f4ee98b9e11ea3a1c6eb0e853b9e34e86e89d8f1d1439746ab8dee1aaa751c3a907460de424c48c786c610e23b8c33308711dbe06a856904751db636382008ed7002c00b80f08ed300f4763475f807a3ba2118c2f304611d761858ee68eb300b477b47579ec63d6a3a7c1ab118d1d260e38ea28e8312747af47278b9a3be2392c2e71e351c7e1858f2a8ddb0c2c785437783ee3c5a180c2e706010826176820883bb070c0ee432b861e0dda186c30d065509c6175827083a707040e941d1838207420e7c1c1039d0dce187837284db0bac13642fd85ce0bf217dc2e705f50be617382f886430c2c190431d86160c72192c30b06490f6e18883da865b0c34196432f861a0cba1efc31107bd11ae24e846a8dd71bb437546cf8dda1b3a0c3c727030d1a9e39386a68dbf1c9c38f46938e4e1a4a34ec7270d39002636f80088d731b7c35c468f8dbe1a3a342c6df0d091a36392868c8e7f1d0439f470d8e821c32366c7410d991c6e3a7871a8e8b1d7c3ae471d8ebe1c7236bc75f0dad1b1e3af86c68e571da439546798ed2) (ReplayFast.packedGroup 6 0x458623e81930875457e2f786a9029545760708120892b12547ba51379da616b2844c29703c91a7624e869c9237006c00b80ac8ea7037c071891a80ff037c03f469d85d642220a7c14f226d1a662b986530d321a743a287530bda18942d6515b85ae08ea35fc6bf20a9456606f88b0a2af27a42288a1c935f0a3c14189ae921b06d448650f782060fba097c01b025e43da8aac19304f119c633f8670a2a711ec23a81371e7d4546773848ca29f0f2c4e4514d81a206928a5c3cb12a917962f485e51c85452609e813507dd451e084827aa2530b6430c4bd980762f6282ac4cf20a923fe47f89689f9b03448944725835a0b2c392471d8e3a1b8a5fbc0cf07dd2f6633b911482ef00cc5ec905e800300cc5ec800082a3049c7e68fe88233037c08c414f97ee300c1268c228243053c0ba8150823b04840bb811ca28b05f40a5514388fa12628a0cd6f06b6302289fc167073d44f62488612a27744ec1af8359181944ee608835b1b113b5689a8a1c823f163476a811ea2730124890513797ee305283ed07d05f944d6478844f140944ce09e813305c544c6028842b068d44a614c823aa12f19f402e49458016425a49bd129126e09f44a2512f852e43b247fc44912c11c0601e88fe8d7f1afc3808330a25b25441478940a25700ac606429b853607a2894c281051624ba893c0c9047144960259120a247257c2b9895c91ff058407486a38036024a041c0df03521a8a03fc0e311fd0006041800100fd4486017805d0de31bc4376493f82620a9249cc939058a0ab449f493992720ae44a3496d8af215d44b6511f819a08e288ec1b502d1446e10281d0a21b01c40f34231897608c23aec4c30eb9442e2cd910a87bb0fec1ee4b2f80522cba80ac6552029047e0d7811e9fdb176c7f650fb881a4432879c4d121f514ce29990f29ddf00cc7775119806a0c92432c2ed10c944562659114a22f041413d4ef9858e3be252ec03b14b940be2cd902ea03f0afc80f500b8926402a7bcc1ad1ef13dbe2488f6e9f17124c7c54eaf89463aba88ac03b0641444e16f911185ca443e09882a8a21b131c1ae8322a21712f425d8eb3004a0cec21c4fbd836a3ef2884c37d014a0f0a7efc5a31fbd441e26884d30ca144162c6826ea207440c4f35031a1fa40c223cc13308f1440e44d83cd13ed43fe12c825d1829396e2e990fe988701441a14c3f987e0d6c1aa8e5a987f310c1a68c3ea203064c0c5816aa1ff04cc1f0849308f143f687e83cd07a227e287ec8910796227287dc4f7097d43e602781a48493092467682471995092612f82491ac943de077816a923b158c11d490d894e02840d2448d8362046a1eec46107ba12343908718919f127c50748b19162038c48e48a99152039406f88ce915322a4071890ca1eb0f642418d26a1e723cc2218a0ea1e314dc25f50ef8c7e1b02876c06b03d143ae31b863f0c2543a60db8308a1cf2ed484f8b24a1cb09941288acaa1c7157c2c050e182c23d4286fc4fd21a13c9e793860d21bb12d429150db852e0b8a86cc4a509460fac0078ebca1af105c2058bd4a1ab102c1ff8bb8a1a70b6430b50d18c1a148a867c1611f8943361a58ebca197058407650c98192431e01e80eea18b01ac0f34b2da18a09041298b2ca18b2d1c1238b28a187128c253806d0711430601f8ebc94b7296c84f8a66a17f2f845ee85e916e142f614490bb82363b9c17e50b9975e11845e050b78442148a85ac01b001a03aa859c485140542c61ec89eea15f01243ac4b2183fa07bc59050ad8c1a4232855c3ad214142660b284a3213141fe251907ea083157c82050a989fa148a853c03303950f7623083dca14b157c851c0c904752bfe57f8fc10e3d428602684cf065d3c4e25284a307d63d2400b84af1e250fc625a83f0a13f128c253909d80ea141c1c4509b8abe08ea84cc60f0931425e00a8092a12b0a5c16f5093894a128c7865091852e0b72847c0c901dd42362af85848a5f0264297508b8d161a02844c5c920363f8a843c65d05f5421625284a32101420e2ae8f48a103032c1f54f0d86323c3283fc61102ca126283ec6e50e9a16c283bc5db027a0a9a7c8c6570b8a3e427b9c1891ee5415e82b889ea0ab01340e8504f83de307a5fbcbf7049e09445f94bf797ee0994603504d83fa13140e5904980c613c482a501389aa0d127d9c23b1dcb12d40f44bd98d1a3b925e3c2971e6d2eee14b81e8967f173c23a4b3b8b3e12fa597c0b101052abe031807c954711742cb845695370a5c11d4a9580c613c41b941db89e607dc0ed4a8b8ba21852542c5a320252976019802d17d925be4be864f12de2cbc1268a9a92df2a544be864f12de29741268a54931f19e4370496f85e20bbc4b7898f1516105420c8b3b150a2d024c7c96f131e105420983fb080e2ae45518b091551263e4b7898f0806103c20c8aaf17b22eec5e38b098aba16f42c14aaf82ce0bc417782dc931f2abc827898e951f06b47d94a8582ce41324b7d04712de2a14823824d161125be4b78a8f151609945a04a8f92de263e127824d157125be4c78a8b150225bc1348a8e931f41241268b3e92df0bc417982f5131e25bc0eb8932967f0bc41778b3f0c1a0b7a1eec0c307b941ae265803b039541260f88557899600ec33b832487bb155c1ee4a9592fa193c8248b2b049a2a52824c97d0c9e))) (q (q (ReplayFast.packedGroup 6 0xb4c03c814c969f174415445eb8b8a12042f54b4d83660b2417f471b969e2d340d245958b2a164c25f469b89fa43b22d8ce371c7e100471245ad8b1611242d8448d955e3b6c54a442181f2162c32d83010dca1a6c38d874d091a108420285aca00b401411244df89be3c1290ec3331fb1486e2628fa8a433165c21c5215895a12d490a5217887218840448ea8a42b0fbc00b8344a42713ec1c4521189b21942907d10709d925de295852d12ed483675e83a09cfb39c473e8c4a90ff21fc7184f9f9f3e09e21a1c04f0685482e0d982fea41312041ec8e90a40f12cc2765205a0c6148a901c317062612dc291839ea4033ffc1e043e98aba0fa24e3c4af09d9254e4e38941058a254a4e3c2c1059e271a8ffc4ad0a453ffe1a3804f0d8105460d582d300f2054277bc4f90a45136e26d8f048daf0abc0eb865d0a5a1b5c104817902fe3ffa36bc6cb0d921b5c370829502ea3bda8fec4dd1e091d7e047875ea3f713448344f33862a3cca8fcca15143e121449151f793da2714165891495af058c56b49b18a1626c28fac599228d43ee01790fa9ddf131477744958b9e12528e2c5a3228d40be081902ea017175c8054ff185b23fc2337c4c50cdd23fe47f88b89e67135c25f4c8183fa351a18ec5151dc60c72299c5331e66281a63fcc5f2389319663281fd03ee352a632cc8103e2319a62fcc6503fe07d40fd8c5e98cb47a463281f118fd47a60fe91e8853f01c414f80d1027d47ce2688540a3cf06c48f351f18eae3d8c20783f51a5147be79b83a09dcf3b9c17c47218e421bca8eac07308e604fa7becf7d23aa33427bec40108323322487cf7d121d255e4ab91eaa3cf479c8df51ed89e213cc6e749579a8e07dc63148b7929222dc2238956a3d735e464b81ef1ba947a60fb81ff1a912f9e8f48be69efb3df46a981f718d947a60fb81fd1809243e6f78cb503de367a484c909121d479e3a191b2864b104c192505980ca41628f2c3f908163a428f1c41108120fdc69351e1993a35fc0f78ddca3bf01840a2807aa3bb0fd46ce51db99ea340c2008cfaa3b30e64309442f885e11f28ebd1d70832100c71d51d79c5610147114da99b7207c46d451d5880636728e9cd87198e10146c751c793ca110c46d42b18562471a5f3cbe703e22f92460c2851181413e5f8904f18253df60f88f7ca3a3332c0878d74a39f0ee47814e499b1a37940f68e489d2707b47284e699d2639bc73a83f71cd13a4e8e783f5081a3a4a8e7ce9708023a32444c1c7111144962659124910715a44414bfd806e2ff27d4c4f303ee01847d4807c9363130c787490f9362243a8e6cc1703e230228e5cdcd03e235ba8e4c2b1100d46762118456a20b44148ce49b193620aec4a151c7824a2a3a4c9c2871325461e4ec918711a147166508de103de360a2d7c65b0b5e0c025fbc1b50171192e326864b17ed44b689688b4a387349c2008d18a383132c89c5189a312236c472844b11e546fe32e83009e673ccc47251bd89962f628ddc9ab050623c28a7c9d7229e27128dcd18911a124f625e83e910a220ec41987c31082110424183d91d15242649e8909055e24028dbc39d017146d60888cf2a36719742a246e78cba1b9a49ec2c7056224f28d8c087011a3ac20bbc1ef02ed45de7ae91771e8946be0c5819b017144160d881ad115905f6882817d052516be58085ae83a71dbc542404d809a074a78bc4871e2d46168c28f969eab3d5425f514d866610ea808cb012021234e6798df7049a35b2444d14d0049220e06a83ee90ff30d41a88e2a90db163414288d290c721b4431828f050e21fa436c88910da0a0c4414e7d86a239f277acef500bd46268c48451089e278a8d6cc1106aa36428d5c4491305458631f864522c146a6665803318ad469e46d83cb11bd4536326864b019a45328acc03b006e345a136c0f704d941f62af8238935f02841e148b1a2b222c2469c65b20f9027604e8052918b231414288d2933326bc4cc41eb8a0207aa8d2cfdf1e61468e26b83408033006400a800b1d62014a8acd15901ca23a28d0c5750ae623aa8cfc8db051e27aa118d117046118868b58620a33b23440d4890ea337032474e5199898644828cbc06900ce06928cac03f0125464e06882990469464628081e6a31f01c40d2518d804212f41f7518b81ca22b28c4ca07089a27aa8c3c44f139d0bf614782fc8cf319e434b518591aa40b28c1c0150689212e18c90231095460628081e485fb0b1c070848305f945be227828d22dd3b4e76985b0a2ff113c8b74f8383523e0a763c5c51d8d45f62c38e96a2f70f842b54679824e19e280fc4af096a150217ec1a905fa1b94374869b0d4e407a8bcc58104954436151910d054945de09c81e6a2bf121c8af45b392d216cc4ad517583260aa28b9c4f70a4545160e38276a03f451408d4fcba03e0afc0928fcaa2e3134427650f18a7643c268ecd171a3a0d445ff50bb851242ea47dc2d111f542ee0d890baa2df038c2ba9136a177037c16190baa2db10dc2198107068945ae18c83150865258e0e383190ad212fa3f2c7e30fca12fa3efc7dd0fbe12fa453c2511ac911164538445087e2572453c9570896258a03fc07f116e039445346219d6610e22d9c44f117116be2d986210b5d45a62b885eea2cf124423d516585b2185287bc43921ee10ca8b1c06f03cd) (ReplayFast.packedGroup 6 0x60c31188ef217628cc4ea4a7987820f0c3228425833610ea09dc055084a04ec53c836507820f0c31f819508f929e62128055154a0f0402a8425154a2d6c2488a78954b0d9409d4a7982761094444848b093e29e4508857109d6233a53cc31907c2114c87888510ae2215209dc42500aa127c552813b06322f4c5ef8a1110aa29e25efc42500aa2f7c2488b5a97bf467409d4bd3893e1b041e0819508463dbc508413b954a109402a8bc314520c5409d86c1145a065442a85cf08f904ee2128055154a2d4409d849113d904ee02a863f08fa10945528bc314520cfc5a88bd307a21244450885502752f4e02a84250a6a2a945a88491143d2f0e5a8849f09222842552c48b0af2222209dc1370276062418a8aa500492ef6411879307a221325d9c3c1135e14d444b83d114192d6e1e083c30c7e3f0a5a8c47508ee18fc7e744258942122c444842517852ac609e8f84884b222402a848b0922173c23a847b032e127c25089f3084a114c2ba89fa884b127c25089f307c210942e7882d1056126c22e85bf0c2643cc3284889893a22245014a9f893a12844fb80a111360f4402c8bdf1429222625089ef00aa299444483c1062a20cc51648898a6a18fc322805514ca2a7c41989e3106a281487883d107c2224c8b0847d0ad6028419f818902762224552c08d1e212a7e250849d13de20cc5018835066628b48b08a7987c243c2532c49f1401298e2a49170945b0f043608423067a0654513847c945345841e04a278ba6175c25f41558a6a1b0202ac15506f2127c02a84a113e511c68ff84ec80ab298c0aa837906fe015424584a1093620ac4fd85bf13de289c5168471177a10042028b8113b62ac2238c31708e1289e250815506f2298c4fd89ef08a6277c2df882b06fe0c5c245849b08260ff420b8a29144e2de4238c47107c22eca531c15506f20dfc02a8317087a122c250882b15f6414c1b389ef11be29945318287228e267a532c419082e2e02531c62d02f6060c3118ed282ab1274501849d02aa285c2ba848a87a702841e3415587a61274229815513aa139c519c49d13ce28541e8821d1135055602a83d308a6127450189e711de165c0aa8b51050648fa0aac48b08260ff420b8a2916f2108c0aa8b729453276c5198aa506aa108c54f471580823af2389c9e707a2139c50a4055893a127c02a8a0b0942127c1bc89f287a7127424f8a0a82bb13541a0405580aa128424f838b0726298c0ae834b06ca2dcc51f80b100960f4c389832c82bb0e2c02a8393144e2f4c5ad83170942127424d8715108227dc50a89e715f60f4444d815d036a28fc22e835516e612641dc833d1e291c5602a838b07262f4c531849d044229e444d4429a2e213b426a83c682bb127450a89e707a23c4444d4155893a1c544f3405597a6057451483930916131c250849d093e23bc0aa835b0dda3dcc4f386ef11362c8c37d8055065a29920aac49d17a6122c0aa84231406488c24e89e7069a29020aacbd316b605745148073071206540c98317091648ec1e3842916460cf40aa4bdf9dae087c14789d482ab127442081970936280c91e841908020554552415d97a60c5c24584a1093a126c0c5818d031e21044fb8bdf24760f1c2148b23067a280c20c8401154a057491e523fa28e26a276bc62d02f6060c3118ed6a47b126478a845ca47719141dc843a97bf2f4c5ef4a2997a628a45efc423091612745018bdf2473279c911c4530aea285a866c2870e0a26a2532ca65016229025efc34d06b62902514cbd316b60c5c24584a1093a126c1c98bdb080228a4534884113ee2bec5ef843b235e2914058889a9eab14d48b84bdf88560eec0d24bdb893a280a5e9c48b094212441bc89ef178715e44fe4bb3a20e12fa5c3c011004203aa5adc37f16b52dbe1ad8a5096b7128424e837b13ed1c4e38986fe9677128424e806509ea0caa591c4a1093a127c505833313ed2bee2cd8b3a8e230d04524842314891c1e38887069577127424989e694f302c451f4a5389e63d7a1b8c4a1093a0dc238ac355147d1c3e033806d0d8119ce02e86850e290dc60318370891b07f4246448b89162aec57d825916b5122e2458b87008243342458b8716de2ecc5e1870f09420f4c3398bdf09162e1c1cd8a53016229e2339c48b170e2dbc5d980410942127424f84f106de1c1c3398bd316463af25e9c48b173a2e1a5e1c4a1093a3b0c1b7837109e2018c5ef839b14f12e7602090cc96df122c5c3838b17b6122c5c380410626128424f8b6f07020dfc1bc882b13de27cc7598b9d17a60fcc5e183e11d7a3d3e1898f54973b122c4ed8b8696df2f6c2458b870942127424f8a0b13ee280c1be89db00822f4c1f98bc301963d3c8858ebc96470d8c5298b9d00960cb2245cafb14a648e42658bd9164602bc058848b14f12c8e250911524460f4a245d239099600bc24e83210dea1c8c3808b6f059a07b41678b2309163d440b18bdaa4730d6c1af8b8713b62f4a91bc02900b948d61b1838b135d48ce8c0905b0d8148c62be90f0a45f0bcc2cc8650823f114408f522d8b3e10e27f5c29d1fd548ae2b18236a45315942b08650a44f166c3288565087548961fe8d869b3310046cc405b81b6016a46ac8d505293e5e32985c71f2e23542f752238e261bca910c55b0ab21942808c1b30cb64044180521f8356)) (q (ReplayFast.packedGroup 6 0x23bc2268ba5176e2cdc06183df0e321c2459d837116324314537437f8c8a45ac29b90f706660dfc75e80111e650dfe1dd90f086df0d1402a849b0d820f1c1b78333067a0dfc24e8aa513cd0eee24e8aa510410dfe18b8ebd002240221a2c34513350dbe910855d0ab2067421b434580aa0dbc2ae864522d614dc29d8345097d0dbe322898514550d1631f834503260de421783c2868b004432287711d7a0cb65528822823f12bc259833d145d01561a2832d023e0154199848b093e13ac2ba8a0e80ab01541b783690689047e1968345093e0dfc08f832d00aa127c1dd411f865a047c02a849f063219bc1968345093e0dfa1b7c32d068a047c02a849f06de11f41bf8313093e19be50083e1106628ba23ec49f00aa0cb41a2836f06c60eee5158a0086ff0ccc500436f86de015408f832d06f20d141b183c1078619140cd80a501521dc41968313068a047c24f883b21e20f9c193802486df122c02a811f065a0de41a2849f16a20e641b783bb07ee0dfc52243bb865a0d1402a849f14920dfe1b19235016228ac44b436f94d20fdc537432d868a138c1dd834506c6128402a811f093e27cc415882d06fe0d2c24e8a2708fa0f8425f84ef06de2e3c524832d17490dbe250811f09160d144f7840906de19bc526436f8942015408f8345093e27cc415882d07760dfc4f7848b0812289c23e83e1097e13bc1b1834b093a1c9c5d48b93065b012c19686ff0e120dba393c11f09160d14337c4a1092219bc4fe447d88fa064c1b1843486ff1284416882b093e27cc1a2811f0e4e0f84271837f097d1c9e08f834507760d8c250882d1056127c4f9805508660dfc57d43bb8942047c02a848b13de0eec393840d08120fdc5c0846d16f11c9e5be840108262edc2368bc887771284245834513de0eec444466f89421c9c4f743bb893e12844f9811f0cde20ac416834500aa0da426a83e1077612fa337c4a10916015408f834506d2135424f89f313de20ac4168a2708ea11f40c984370b2e27ec2b8866f13f922264fe87278ae21c4627589fa8cdf124408f43bb86fe124428f839e868b015425083bb13be0d141ebc88906a60d7c520434589aa12841dd89df093e27cc02a848b068a002c1eb916d0b2e27ec25089df13de3af42258bb708022df21ebc345001601541eb8ebd14661c441ad8b7c8777047c02a848b0c5e126c0bd862307760c644f283e10cde208c4f190f1145e10b419e8a27097e0e141e286c112f206540d080a108f61944447872713d22aec7b789ed0ae227ac33389c523ee1b9c905850b0dc214243648f9c8e4f126c393866513da15c44f54a2fa1e20f041e38385033648b425f466f8776047c4f283e1063201543378a2f1d7a0de400890f1078128be5178b7d069a2e3a517c35306b22dca337c11f06f2279419e83bb023e0f8418c80550942127451f8ebd0022009c01f90f1144e12fc36084ef032a11ec1cb8a2f06be2e945378ae90cde2f32517c4a1093a290c5178a3914a219be1b781fd0cdd28fe5198055147d279602a849f13ca2a9424f89e5023e0de4555849f17652aae26a906f068d0eee08f837907752a965198a3f96fa0d6c5244a3386be0d6451f43bb893e0eec08f805509162f0c519847d032a1b043228637140215c42e088ce9467047c24f83bb107620f431f8f77144d27060c9819b21de11f21ddc11f00aa28ac1dd8645130b18fc1dc9029086d0eee08f83bb0336266a1ddc05514560cf421b811f0c7a04ec2cb8f6d09d904ee0ca83bb08f9047e02a84a1093a188c24f813b141627dc76e89a9130a28ac59189e7138228cc55284370142165c44d8a17023e23ba4e0c49d00aa04ec24f8a0b094227dc5158b230c8a18dc2e089c0954b127402a813b093e282c25089f714560cf44c2884110861b0451984370b364022519c49d1086210424f8a0b094227dc19e8f051646126c0ce84311e2a194433084ec945710d4219819b0c8a0f1a4c2c49d0276015424589851431270624e84a11eaa27da08fc287023d261624e849f1416280c2b88a170b2e10cc4778b2313ce11345db8401080a2df438a8aaa866b0cd429d83c68acb1134524413b80aa122c250849d093e282c4fb813b13ce28cc19f833d085a27042b281a10142029444d83d1142a261400783ef093a126c51592290cca285a4c2c49d1082127c5058319093600941f284bf14061c9c2bc8a188acb128424e89f713821b0424f8a0b14660cf419f813b13ce210418c805509160dec1be8963097e15941f28025130a2f4c515c49d1406126c2b8844b143228ac3309228930b12744f38a1507a2226c04682171309270624e849f141628cc216813b094227dc02a86370a6a17048b84985893a261425089f70c523dcc05c89651f7606e415489d50dae2702519c49d0276279c02a88ef14061134444cb8f06aa292209dc055093a12844fb8b23093e282c4208319221204ec759832706d104ee91687710c8a166c80483c080ab122c250849d093e0154444813b141627dc5198423078226bc29a889b142a0f4491c4a3380aa128424e813b13ee127c5058a791646279c51986c10142226c1e88aa514292f4e2738a16954b139c22e4a338276127402a849f141612844fb8a791646279c29a8a1507a2226c5198f89124128ce24e813b00aa127c50584a113ee29e45918535087a) (ReplayFast.packedGroup 6 0x1c121bfc4911fad0616250811f13be06141bf8aa4830b047c0c2830d9d7a0b460059012830b128408f818513be0f5c1bf8185823e128409d8917093e27cc02a856d0c5a05ec0c18623030a15742ac8a85086627bc4cf88df08a627ec1438344830b047c09d8055030a0b44250849f13e627bc7ef899f122e15b4316817b0306188c46f830d030227ec1a2c0e1089e44da186c4a1093e27cc7ef899f11be060448b9219020627bc0708a91008203aa168c49f09420a144f94185823e128409d8917093e27cc02a856d0c5a05ec0c1862306d210f422989ef13f6237c0709137050e47144cf4181850e1c4209dc11f094212744fb849300aa047c250849d13ee127c4f9882b105a04ec0c2866f201612fc2cf8133093627bc0c089df1d7a010475a816b112240c40c7853105a2237c328844d00b2173c83d8a48830320ac41681850cde402c25f859f064e0ce41868621242e0e040c083a4861b19bc142c4530b050616805866f071e00fc04484951d663af42bf84531e9d04ee09d8055023e128424e89f7105a20ac24f89f309360ea40c289b70bb60bc4337900b097e167c0c085850c02194479a8fec830b127c250811f13e620ac02a849d13ee19bc416900b097e167c28581330c52126c0c0816f031e06dc4e4818513fa18042e785210ca227e44aa8f350dae25ea0c2c0550ada18a40bd862305660d142f641818cde18342c2413b80aa047c250849d028218a40c0817b030a01dc0478955112204ec285839f050a13140f881fb061a26dc79b829516362c4458786dd02c21a4c54380b3082a0d6c376872109110c3624f84a113e620b4415808901223acc24e89f7201619bc24d85db20460f8c4f7830d084a10be16c8584884b2d9c5af8415152d0a1624f84a113e620ac24e89f7105a402c04480911d66126c14285db20460f8c4f7830d15de2b6420a8a7c861b0bc404880890ebe05847b2916320190a1625089550282127479b8aef15b22b140fa8ad302c229f420a803909121c8438f413b823e04ec25089550122022424e89f7201604cc416882b093e27cc57a83951eea11dc78d83e3136e07a40128ac51e42075c4bd413b80aa047c250849d13ee19bc416882b201612fc09d8395092a161209dc11f170a2dbc266849f094227cc4ef911506721bbc5cc86fb0619047e08f8285027618ec31b863300aa126c7e986031db215fa1c2c92307a221ca1b8c8db060323c41e8886a85a31994330857e850b127424f8a0b05a20a144d4870511063b72168c11f05a20c041b89052850b127408f82d10602169c09d8055050a2754331857e86e3127424f8a0b0c6e18d4199837111de220c866430185a2047c24e83851432198c18089d4870b0e1416884250eaa1bac24e817b085e40cc4ea442f823e12743348a150a2625921c2c2d1084a1d4439f811f0c5e12740bd8623070a151450a43858cc219a450c838513a9109602a856d0c5a188c2d543858eaa1bac819430180aa15b4316817b0c460c02168c11f0c7618dc3198055093a126c76c8a16827704ec02a855d023e18dc31a849d093e282c1b8833313ce0b4421b819b11de1b041c2849d0aca280a1c2c49d00b22a9444d838f235d0b4609d849d023e18d431b80550aba127c50582d106e104ee02a855d023e18dc3198379078204ec36042d18b760b421b8c425078d0b46199845c823f0154168842f023e156c2ae855906e229e41998bdb138204ec21b86c10a6a47ea1b8c2d1093a0de4501411f885e0b442458371023e20cc87883791459047e217848b06e20b4424d8833023d0dc618c8317062a28a208fd0f1023e28bc51384bf070a1b040d083710ca1122e1688bda885f0b44532432d866628aa168c2d10b4e0cb402a842f0916175a337c55b0aba11e22ebc49f093a282c1bc904b16a1122e23f82d10b4e0154217832d093e284424e8a0b0ada15fc2ae83791eb6124c5588983123e26fc15f8f9703ae2582217c49d093e0cb450580550922127424f8a0b0b9e0de48a9855d16a10b46196849f05a223b21a2c7650dd60bfa168c32d119e127424f8a0b00aa0b4448f80e3085e28447578fb1068910be2ef849f065a015446782d1123e127450585850ab63e2a1b7c63d1f150b4624f80e1028215b4314818102f6188c076834514220b442174345893e20ec41e849d1416126c2e79231245e269c13f8a90865b0d140cd80a1065a0dbc24e889b142e1c4c2cb84530ee10dbe24e832d0916279c199862d093a05ec0c1862311de0dbc29dca8511061c12245c32d068a112c24e8a9f11dd0c061808b010b550dc631e842d02750cb61b88345032a3dbc0d0849b00aa48842bf837106f20f0419e8333062a0d140d0849b00aa48842cb86510bae122c2de832d097d0dc61a2819b00aa19141df84390b7a19141a2819b077e10ec02a855d032a3dbc2bf434586e20d141998379078511f62de845c885f121c7e38f1686e30dc421786c108fa0f0a245cebd002212fa23ec537093a2104799442f86e2127418b83450666210487883c6877714ec19e83c6868b0d141bfc45d0b7a01521b8c34500aa18b424e817b0306188c2ae83710b7a015424d837f1eaa48821bfc2ef05e622f4512437188a60ccc4778a17150a0dbe4d4828722fd0d1602a849d093e0d141b785370a7e0dfc2a8855f0aba28ac19983b913ce)))) (q (q (ReplayFast.packedGroup 6 0x6c48df422390a60c5418c87f282f7210c0bd88530a4204ac1488313062e0e7c1d1847f1566125c03b82230cb62b645474223862e0c4c290839f092e0e8c00f8013102e088c049417b909e210c51982e910a60c5418c849d0b9220e441a8ac50e5a18c436f86cd0fda1a5c3fb8a85107a0f640bd4697893a28cc562885310721cac34b88351036293c3d7828701ee3e0a0bdc17b149f1f144168a4f079e1e5a3f6c4bb096e12c45128a4d0fda1e5c78e81d70fbd1fce2c5858d0fe52ba616a832a947f15cc5524839862a0c642c5858d147d127e24f849d10711c9614787249577025c04a8aba95cf456c7a04ae387f2399a555c3f31a29206e40d8aab10792b668e487c4907720ec20683f51c752b4e17382ed0f0e1fb2562c52b0a5a2aee4168a250fd92ace24b87c4955720d422187ae90372aac21e881b10a52aae3d7844f10692aa62cc85c0954b35ec6eb81ef1931052e0d68127029517be2e286570bdd2a8e0d58fca953f01e45474a9783fa35fa548c821194d2a2e0fe8c948e17166413b432b82620a82004c0090e160caa543cdfb049e38fa39bc02d098a1cda53ec161012529ce26186ec8de31bc402f4a6f8c7a18cc2e04a6d88c20dd2534c27f009b133c0264a659a5e100c7474a538c7a1852528c1e71f5d293e516801f0626125c04785ba945b12445164a4d862a0c5c4d74a49887a47c229ac315062e14d2522c457154610ea521c2cd1e451e1e10b878694830c5418c80f701f228fe3fb8a85107928e6289902c9467214c32c884e8f0f08543c34a2f9b4a359c1228d76945b0c5c18c8b3e94531f1424388349037165c8b5478784321e1a408c0e50af2457a3c3c787144a20441e7881a944b14fc18a831701560f22507ce8b1cda100474a49f982663f724f2c315062e149429583c9104d14d629a83c090630c5418c80f701f21fce3f98a851061277e10c81e693833ff477e49bf9b1e38ac12c8d1a93530acc81649a789ee13e43284677899619da4cdcd2f1996093c676498584b6094c72949838ea60394457497b892203ca47bcd891b2e100c66548cf8aba0fba1c3c0a5070d22262be84be8cef00ec33b832290ef198c545483b9c460fdc71548339a36102468c48218a2e32bc2008cb68ee3165c21b43e5862a0ce4081843707ca12fa1c3c3870d811d963b7870482ab02840aa473b892e0ea22a2c73b0a8911b623688828ebf0ccc1e940ff857208a47f1901d01fd1d5608b90648ea30124828474b80ea141c0f3473f9cae106472341d383a61c12398c1e3014a48ca38cc4b50b09020638c8bcb15ce1cc45b2808114da411c58b81f1098a1cfc17882ef05ba0b7c0b085df155200dc3a0cf5f0395020638c8bcb15ce1d0401981fd0e962c5c030808115ce1c647778bca8e971c645e58ae703fa00cc262873f0e821cc45b282f105ea0bbc82d8ba305be018c2ef8faa8e332b9c3988b65207e1c645e847418e622d9417882ef15c51cfe17882f509e613c458b905b17451cc63988aa904be2b9a398cae705e20bcc7f0824716691c9e20991188e43294c0e5471985e20bcc132824f15523f8459a4713845237da388c4a51f4d1c262b1823c8dff10c41a446eb8c3a03ba368c299047919e64cc88f68ceb195c0938485151d19be2e88f1e8cd329fc8728afc82fb0ae40be462f8cce43a2316c1e300de463a314d1d723b5188e27084be8baf31c40f68c8880f73f0403d45bb8742484c1d4456583fe318a28bc3f5081a32c2245ce251c6e100c67e4489895a13b2234c1c5042511566328de51b1a07bc65441db83b63afc3588eee885f131428b8eee884b06c40d9886a8387070c030866c817b16f422a40bb95e202f45c183d701762e521ebc4a5094e0d8c0ae40bb817602f45c1838f17560eb41eb84a712a902f62128a4e8177293c53980bb17ba132405e8bab213e2c74061c0b102ed02f605d8bdd099229cc031803307ae072c35b868d0e6102ee2448a730c8206642348bab213e2c7403084251706420c5df8311091602ec05e80c3085e2aca234ca7307ae0c3c03184251706122c05e8468885f2cf402090a50abe03c421782a6891700cc1eb81bf0cea1a2c398446994e6068c0c884a71566010475e836301722e5405883ad10ed10961eb84cb08d22f621ebc42507ae29ca212c425091512260248b02884b15947fd8205149e10942448b83099600ec58180490dda1bbc37c86bb0d0a073c02f827f16a515962b28bab149e10942448b83099600ec18581bf163a07b40f7806516d229cc37686ef0df21a1458180492242017c33680af01b61c045594565a13e2c740f881ef17ae0e545394425891210945c1446986961294253835102ba2e521ebc3d703fa07bc0fc846917ad1226244848b97ae07ec5b481fd14e6122c8658ab2891709645a9448987ae0e6c53981ef03f211a658e8b6909fa1534868442586b6293a1f1c04906b644821ebcbdd04b62d4a1c0c4fd017f153429140bd817e02f459e9093177d0d16265835d17b105f614082290b1a171c329857302fa1d2c2d5417d8da21b540be41858bda189c2a2418389021d020c0cff102623ce4864816c82f7120c234413b8b2e10ca08dc6790235047e17a853d0ca1015608f8055094204ec0c288df0942245c27584a113de27ec24f89f30ada18b40bd81830c460d140c0899f1fde) (q (ReplayFast.packedGroup 6 0x9ac32b81c7038a0a8415185c302620ebc163801d0022024c1658c5f0dc61d143e185f10f671214420472d85722052195c2c7056612e40e290b718fd0b1e13582b30572071c0e282c905a61cb419587ba84d70acc15c81c7038a207c13582af058e202c19587c884d70acc3cb82b9103e071c0e287b303ae202c1d782a10fc604c442481230ff61f2424e81ad04fa09ac37482f88f670ae440f81c7038a36ac6e28dcb04d21fec3f4885d051e1eca389c7ef0fd22022135c79705da071c0e2827d1bee36cc6e5826b040e061a2f7d20b0f250b2e32b920b1ef21dea159c2b90fa21f9c15982cb0f6a3de43718745038e092c3f5856d0e1617bc3e687db0e260ebc3e742cb85961f3c15c87e705661f440e387eb0e261c2c3e6471384fa1c4a165c1c7038a0caa159c7d1038e071415982cb054204c43da47eb897a071c8bc42b385661f422a2c6550a891fa60e3870a8fc7071c0e282a3054218f48aa47d78f2e07140eb82bd1b550ae610e82b886131f8c0be87ce85731e5c0e384b9038a1f5c42a82b9043e1fe41848ae90fde148c3e68513057a075c6f0430990aa0ae43eb821f0f6e007425c81c50022148c04987cd05a631fa15cc21f097a071c010801d09720714008824b0b02199c874830901d20624150852301260ae463f88d304fe1e823ebc1c704ee09d43e5c63503160c222a2c5451fd11f163dc80790f050ade15b87cf059a1ee215bc2b5056e1ed215cc7c505720b3c3e747c58fce0ad440547c18042004407747978fd6086442682170f2d1ebe5a782dc8f57195c5a647978f261fac234878d879e20aa3a1d1b30e86421a3c3c1c7038a443a159c2b30f9d19d63c387c710b619d442247878cba1e1c3e48849024e2a3a3c3c5130f6a19d43ed4757836646fa396c7d1103e0af43fe472580223af2378c19b042511a6055853f08d11ab611080928bdf12142f745f58caa144c2f645f3838e339c1278cc28bb7195451c43af827a0eba29ac5390425136e2fa861f0be512ee00984db1e510a9615282a10a0a4312111c13104460a9a25bc9ed122a12144f34403882a100c71c44b19ec61d5c5248a64893f30fc1ac849e89430d7c1a98c44893f0d7c1a98c3c88cf10341fb8e66876b102420383f31cd50ece241848714310ebe0e381c50bb60aa2170c1ad03561e12009c2e100250c8e7b981688633131c19143139aea38f40f88dd08027209400983d106261e5a009c01309ce213a18bd1cd18650c560f3890e86270c5418b83cb135e20b217ecbe7209d0ba631f861685c313ac009417b8b3209ea011c0950d5a487a00fc2d521d1004e3d7801310a6206c41a8ad3148228b442182e10f2e06bc55d801f051a008a00fc2e90f0e05ec4038013003e12dc52887c485d30b843cb87af035e29044298839106a196c147917e8047127401142e1802628b442187af02f6201c41a8853103612ec25b84b11e7a1f14170865b05fa1f7a170c01302f6201c40b866305ae06e4184421b8aea0a2c808411b805e1bc2011c0e10235004e41a801305c20ba2009c2e1076612ec2bf80230626004c18c83af076a0fec10d43b58046004c18c8e91082a03ac69443af8046004c18c8413080210640758d2685c30ed442b849f13f20b8425d857f10a60c4c18a831706322b4c421839f090248242858e91107a0ebc25043b590a60ed417084bb0afe206c18a83170632119c7478e79075a1164250ca791059119e24983b305c212ec2bf8853080614d41898315062e0eb45cd8d1f02c60e8c2858843075f0ebc233885700aa194c2f5875b10721caa1d9c3b30942124c42983b5097615fc18983191cd60c5c18a8e5f0a6b210c1ec882d062a0c5c18c8a79107912861d982e1097615fc1898315062e0c644fc849f1ce6397c7358461105214d490143b385c212ec2bf885306260c5418b831905d20ecc25087250ae21f2c42584831cce39741ec83ad0fda20fa392c313063239cc73584610f82121c42544a1897615fc0bd8853062620344018571090239ca1d9c4bb0afe05ec4298313062a0c5c18c8ab116b620343ff85711cbd0ba60bd831706321264558880685c312ec2bf885306260c5c17083b51cc50b8625d857f062e0c64174849f1d0a0fec1708493097615fc18b849f05d20c6474283fb05c2100c6918163062a39dc5d8881b1d0e0c4c1d1850b00aa214c18a83170632116453c88570ca620e4421882d07663b1c2f5449f90a60ed62b8885685d3008c009831706320ba4200841901d63482174c4bb0afe008c009831706323a1420180eb1a450b8618983170632398474184011d110afe31e8616844718cc874421b81d63d620bdc17b04361f120c1c17511a905ee0c189f902f5060e249817b8446214c0bd817d0fed05ee41a831506322a1424f88530446194c2e384bb02f615fc17483170ae220f441c884303060f6436f8e851cf21cb41da8ac5105a14d4427422382f6215a10dc17b10ae050451482e10f560b8411182bf10a6194c2e3812505d21f5c3f987e9144a1e1c4138725153e1284370878d0e56027c4f2821b106d1fce41881a9024a3e6436e86a710ca487c4138a4d0f190b8615f8853028212ec0bd857f0522008c1898013063215c40758e4d05c2007c25b831300260c5c10f8523043a024c1d147ed94f220ba338c67100bd05ee516817a8d2f) (ReplayFast.packedGroup 6 0x1e842c7857304b6091412e8d451982075c07a858b06de318403c87b68b1f03a414687a10fe61e5c1d781d70b160a0414687a28b17071c0e2827704ea18f48ba87a48b130b5c3d2449d8fe6090c1208cd101ea31ca1d7c1c7038a37241208d58861303e485e40f5801200740088a7c81d303a42ba83af0fa903a63f983af00ae1e5c10281c71c0235ec1268d03044a008400880e90b4e00240e382db06121f9c38282750f421f642c5865301ea06bc2249136875f1fcc00481c7003a071400883af1c0235ec552824d0126058468143af8f2e1fcc0048205044a04540eb8305003a12e4008857304da0dbc0498c63070e1f1416b852286df002400f82db101509b63f981150012071c00e801103de093c1328c8d14fa17ca08ac1c7038a370c7f98d4680af0024155879705da071c0e287990a5a015c3cd8659022a1e3c24e826d0f0209dc13a85890c7a064c15487830b9204ac3bf901b1f1d09b608a878f0f32015c3cd86590f2e14b43f980090556081400e81c500220a042c6869d0f0608943bf82d505ae024c51f879c822b015c3cd83af0f061e340e38779022a0a343c087fb06de09da02bc7e90f02015c1d78783022b08a43cb81c7038a1de413f8dc303ae1dfa02bc4eb0ef21e3c3fb81150fd21e043b987f300120aac3c485bf04da1e0c7f1901d00ad09b63cb8205003e089202bc0f704fe1e5c0e381bd038a08a47008c211b8636bc6ad826f00ae075c0ec81cd0992072c2c786ae822b12743f487810fe60024155879705da071c0e28a6f0f0e1e0c1148fe302561b6436e86d30ef209fc07b826d1842370c6fd8207022a061a3fbc7f70ff71dec3f9802100221de407480df0be6340a3fbc7e90f0209fc3bc430980120b6c16a83088feb34ac74d8d188fe71fd43f984eb17791fd627387f3897a160a3f7c4bd097212cc0e2879310a2208c3ef881503660a2c2d7835f062d1fb60e38cd119e20904681478d8f1a21343c9882b079a13a441147eb96b23aec1ba47e380b21e823edc5c510221f522c8c7cf075e1f6a2c5c4bd097212cc2c585910fca1fa43e643098fce0c243e6478d8f1a1e4a2e9c5d307ce11e2221c95b1172110c4b047d780a243e20a8c48502a104f609e8f9a825b04b40b547c9815200923e3c60f0aba45247a247c388663f7c2cd82388f7f31241ad8e6e8f7b038c144844301f2454417c47bb810e02e23dcc04116091ece26b92108027004c44446238026188a3cfc013144d1dde0098afa8e5b004c784412d802604b2393c01323f9137e00984de8b2b004c2ca46ff80263e1a36fc01324611b6e00991b08033004c00c46d1802643c2366c01321e51ab600990208ceb004c77f45f180263cd2298c0130a6117be0098f148bc3004c78245db80263b222e1c0131d6114560098eb2804b004c01244bf802612fa287c1f103fa31d2235cc5d03ee34da233cdad03de31ea1c3c1c512ad0cae6d48d3a863f00d418f42cb8812119a0dcc4bd03710b1e26c86fe8573034436842b78b9e459a159c4c70e4d09ae0358fea84d314dc1c34231802608143cb8f6483731674118418388224792060c4c30a2900260608009038a09ac0e3879703721f740eb8dc51b56060c24b85211f5a372c13b82690fe9060e0c180c1011e03041598ea517ee060a159c0c1092e0022158c52d0e850ab60958fc884d7071c0e280091eba1f7413582af100909ae40a821d04d50a5605086c084d706e41568815043e060a0dcc1c7038a00247ae8804830700240608ff7025105fe40e87e90fe1030606087dc82eb06e47a040c18182071c0e280091eba1e5c0aac1d7100904a63cb8205044903060e381c500123d7415b81c51a92071c6e282411b9500263cb81c7003a071400882b9056609ac163832b001203040498c5f102a201432b82cb03ae171c3718dc51a921d1412785ec81830cac1598797100a075c11082c704d60acc25c81c50a463784289884c801312e405f82b9102a1e5c159818303ae07141638c7f011e378413581550bc2143c03b81c71b8a171c3eb85ef0dd21b8434986c90daa14bc7bf829502fe05d40608129038a35240de88410eee1e4c41580b306f200b402480091bb5060e195880482ab0cac4028155058e0acc3cb84b9038a075c6ef8183017e37820c1c1c5058e1e5c15981d71a92071c6e28c5f02c6093466e415586560b1c13582b305721e5c00e81c5002205543dd87b903ae171c36b87c703061ab462f41838b8e195c4d481831f2505560aa832b058e09ac15982b90f2e11ac3fe81d7024a3e6436e86db0daa1a9c366875b243e176c3c28819056217c2235c32b04d60acc3cb8f790dc21b547cc8804856302847b6415585720acc13582c706560ac43cb87bb0f7e1ee42e281d71efe04ac36b86dd0db61b543e386df0d9a1b84235852f05960dac0aa87bc85630cac163826b05660ae43cb81c50b86204c400865703ae461415881fd1a91170e19582c704d60acc15c87970b8a049c2e187fd03ae3e6436e86db0daa1a9c36f86cd0eb6487c23585db0f0a0dac40c81550be314bc40745c3824e0b1c13582b3038a195c0d68a8f23d23e42195c1c7038a0a8409883af04d60cac3d987c28657071c0e282a102620cac03b85f10e5a09ac32b81230546170c1d782c7151e1e7c11086748f3f3e4c0d8879e86570cac2f8c2b30e5a))) (q (q (ReplayFast.packedGroup 6 0x18e432384b50e32428c2e08279140e05f44d1417989460f5c501817f02c20af484281db05fe28242e284a51402129c4f782ab0cae05e4502851d017d0ede17380970f5606cc4c7417985ce076c24d852b02f229ac57281ef017e13f458a42ff87ae128c50184a713de42140bf8161057a11fc320863905b20b6c4dd89cf0b9215bc3098521140a1b5c1e7897f042e224a0bcc461083a107c39586310dc21c3417f8179076d15be30681da87af0f5c842817f02c20af423f858907e60ff41fd858f13b615bc5c4458f94e22f543068bcf03fa3d322c4d08502fe058415e8a6b0b122ee42048bc50c1a2f040fe8ae48b13421423f89db16f6104c5e2856f8c1a0ea21ebd08507ae15bc5a58589178a10242098bb913b62dea2c4d0850b0a2b942af8241166512ce2098b7a87af42140bf84810af212cc16a83d7210a16245e283f307f62f544ed8b888b13421423f8587214a16f47a6824116660fcc59c44b3894612044ea84b3051223ba259c4810af242141ebc3d70346067c0c8819916962d741f985bd0e350af62c4895b0966120423f86410c7206440cc84a702d60244047887912aa25ac15e83cf12ce14843099083154e102c20a8bb91d962dea2c4c17f033e191c842858905b60af44a18b4b04fa09ec49a458992b612cc240896a8967128c4b2430983620c221ebc4a509463a7c2c3845917a90af625284a312c225941ec895a82ff12cc23f8191033205b4842816f204e18e42c48b6307ae05fc4ad82bd14110f5e2518965059e28620bfc4a7090227f44b588a1079a27b42c78ba1075a2e341eb839b16f6101c1b2817e87af11fc1eb839e8b1f427c1ca8b1503ea2f022c4c4a50946129c2c489f7216227ca2c4c4b3033211fc813856f032205bc044816d09461624501889308c204741e689e30b220e542c785e30bce2daa2c8c95b0c722d8415ec2bd059226ec00f89ce8b1315bc25184a709020fcc1fe83fb1136440c1e78a150b1e16241d6859107362dfc1b28b748b2311fc1cf83d713b62e422c7c47f0946129c1ca838909ca418c85f458996c22ddc2f4839b175d15be25284a3142228641ec8a088967066423f9027032205b4842816f0c8218e430c85210736185c2b785890b1e2dfc1fd84b28b1f11fc32086390c2e15de25285768b1342142528bb90aef16f422c456f89660fcc2038b7a8967129c1c3ca0511260b861e789ee83b7076c170909f16422bdc0fb8ac685c342e40fe81d884db2d845988161049a2a820edca7714b229ac0f8846114b50766570846115c906f65e2824f166505fe5d384611771057e25284a3210a424c1f4866882ab0994570414f978a0994572414d829a2af453f824f151905368728b43049a2bf2094ccbd03de37d2091c51f0b2904761e78a04822b113c4fd410382be3b4207ac7c3020610d202bc0b10239008610486271f1d004602b8011043e008407887a705161ec2078c0210fd21642010c28d04fe0a240bf401180ae087c02b802100120aac3cb80110efe1f4404a81b305f21ba434980b309d21f8c3e94011802203c400482d900ae153427384e910aa1fbc2b9885081e31e5c0aa87f3022900863c98021038a1f7405883168043153402b401180ae1fcc00482ab038e071410f82dd05ca17443308b4f02461484309847f00221dec3bf878505c20be437486a714861e2a008c01d038a004404987f302521ed407a87f3038e008400880f10162053a094c4b9097a12cc09480790fbd04a60d5800900ae087c17287f305ba1744330801d038a071c5a785210c2611fc091801101260aac0a686a10dc60be43e880f584da2a92074cc631932093c646405781d2015c3f98009038e04a418281db003e0b6c0de8e011af6163c12680f50fd906f602b81c7037a03d42f9825104ca356a0dec4b90a461fcc02b811501d21e5c0e381bd070e1f343e787750fce08a40ec856f0aee356c6468daf1bfe07343578eee83b7002407480570fe60074008809303b60b5c2c785890f9e1f14136c26d18c5163e0e381c51c022a943e682290f9d076e00e801101261fcc02b8115001212e429182e30522163c6bd8e4503b632622c7c00905c60a4425c8523003a004404980570b1e0e1e13683868b1304543cb81c703ae1f341148b871c02356c1d7c26519cd0a062e7913c81d3099c02b80e90fe61e5c25e81c7097212cc0e287e90fca045413b827503ae18f40c982a90e25015e07480570f1a00241558797097a071c00e84b909660714008828104ce1c2c13b827510b218f40c982a90e261f94156869d108e3e2c049428181d2002400e84b90022162413f82890fe21f341d7871305aa0b5c049852305010ebe2c4827f0f9a1fe43f980090f2e071c0e281d70d3a0ebc380824504ba33622c4c7f30b121e5c0e381c50f421e8c11481d7075e096c6a2469d80ae1fcc00482ab0f2e075c1408f1d075e142c365825b0ed916463d3827d0f4516262c4858f8f2e015c00482ab040a08943f087cf0b220b5416b87b50fce06ac09386550fb5162e2cb85c08b131e5c1028009044a0c142c4801f0f4916263cb8205044a002400e84b90022024c14085890a450a060e381c50502096c1228c61093b35140fb8d6885031fcc1d7828103de0dbe0fb8da685031fcc0e3849d191d03a602b80090f2e071c0e280e905160a0414687a7060a) (ReplayFast.packedGroup 6 0x128c2528f0d1696011c05d89db20fe410c5a48b5701fa29820a7c0bd01fe2d74567826515260534594819f0c8e0a5c13d8fe081ff02f40a68b29029e157c02380bb0b0a183c07f414f817a053459480470176068c0cf84a503220664064904120862d5c5678fef14c207f42de84430e35053605e814d048e2b3a0a6c14d049a02f4567414d817a053454980471ed602ea0a6c0bd168d03f620086c2817b011c05d814d01fa02f457e82571ed62b5205ec14d017a096c583414d8c8e067c13d80bd029a2a0c12c8ac0817b011c05d80bd01fe03f4307814f04b209048468a8c829f02f407f8047017603f43078a7f04864234565412b83ee2bfa07ec0fd15fa097453f40fd84b2096c55e40bd8c8e067c13d81c1008e02ec2519085029a03f409580bd13b6053c12d8253178a2d0c5cf8b8916e20c440648fe1099e132c0b2907f04720a5c24c8be10aa22c942ef84f303e21ca20a7c14d01fa011c05d908515ca2bf45658adb04ae03247f0840115aa410c148829720fe296456386c315ed04ae323819f04f6053431c812b0b8202ca0a6c04701763aac84c8b2d159608fc56a412b97aa096c575411d83e22d6207fc0ff023a2a4c1298a98823b096412f8b4681ff2b3c53f825515a903f6122824115f903ee26a834881f309fc4cb40e787e20e2206ec41d066102f625284a706ca0572059c4a50a65011e05980470346067c0c88199017a16f406e80ed01cd02f60d1819f094a06440cc80bd01f20374299828d0e3503e62bb80b2817b02f450340e781ce292c556810f0e35039e0738a93022e28d2073c111022628f206ec8e5017b02cc02384a501ba0ffc1f980e701f20d9c05e40f981da2ab2073c0dd07f60ffc02380ed153903760599083008e03745bd841501cd03760599083008e0374073c0ed154d0376059804701ce420c86a8a4701ba29ac1c7803f17423af41d68361171903760d1819100ee051405880b910e503062de8fee8167030423f86410c72129425184a70c2602cc909838d00360fac06e80f9178a0fec5c440f987fa12ca06ec6390c8211fc06086130a4202cc2538395034606444f7811d0172224a060c0470182037450440c189460ecc0608481124d030625183b3124102ce02384a3018202cc07c80fb0766148450a40fb8946248207cc4810906249c290892281cf03e424184a3094e27da059c0c10946129c073848313ee0f3c1e5889b13ce02cc1d680fb07fa0fcc1fd8b9f17aa0d845c440b3976a02cc209839b16ed039e0608047094a128c07c83cb123e248448a83d901f60eb45da8ba1210a039a07dc0fb0812104c073908517722e341b08b7a81f72f147898b9e81f3129c48b40e7882e0bfa060c0470182246406e8a090a4228144ad84a31406119407c89cf035a039a07cc4a713de0f3c10e889281cf129c4f784a51402126c1738ef90dd20ec40c380f911c903760238919094642ca060c047176a03045338919028a03b455040c195c209941278aa123362cc2059c1a3032202e2023c047016603045da8155029903060598047029a11fc0cc819102f205ac15e839501ce11fc0cc819102f205ac059839501ba2bdc57e85e30181039e13290e703e22f82059c047029a11fc0cc819102f205ac84180b307fe10545d0838f16f502ce23f8199032205e40b5817f008e0aac05983950c1a1614570855f04d902ce05980c1808e053423f8199032205e40b5808f02fe050425184a7112627bc5018a09091e0b6439189bb0e6a172409583cf01f62b8457b90c3071e13bc0608ada816711fc0cc819102f205ac0bf8047057a0aac2ef871921862b845d781f1162644bc1364047808e039c0a684a314061184059815f029d039e0a683ff01ba420c57240dd829a0c2486b40b3808e0dac84181d8808f053425180e7008e120407188ee808f0534073847f033206440bc816b011e01dc0bf80470166038c47a40b385b6038c468409791420b6c44340478556128c25380fd0366011c4fb89fd05b2096412689b713820be2023c40b094a128c25383cf008e282c8818a150436139450b4047879a025c187849b08ca0db40d982e7006e06fc12c80dd01c60be43748693030e02cc023867081fb038c43540e78946280c073814d08fe06640c8817902d6023c0bf846308ca03ee15588931412096412682d905b626ec4e7829303663ff417c40e7829a00dc0df830f08fe06640c8817902d6023c0488089057a05fc0a084a50936128c253889313de280c500825908c20db423280ff139e0edc07c80fd01f61a5407340ff894a28042518a0305aa26ec07f89a303723d245a5414d88fe06640c8817902d60af425183d7029a2a9c53f83e9213e0e5454481f1156d0fa65508461140505360bc84a50946424c1f4814c87af11fc0cc819102f205ac04884a50946107c55383e9157a0bfe1eb82fe883f0fcc1fd8aad1d962a72184c17907ae105c1ff8415178a0c245c443d7957a0ff42098aa7153a0c261b390d885ff102455641db801a006c07741bd842608920bcc3d705fe28240de89cf0cae03640bf8179094a2804155830911c906f61eb817f05aa26ec0b090850946280c15e81db05fe067c32380bf096a13ec38c90a303b206f413c8461134608a4598417987ae05fc0bc89cf05aa10f42518a0302c20af484281db05fe02fc4dd8a09033e)) (q (ReplayFast.packedGroup 6 0x234422389d2905b145421b47839eb21e0c7b084a4905722e44b4828f12851dee3bd8198858b0b1447d8946846708cc0e382a89053157406b4827810a022c012482592b622e4226894e8c3318fc30c40b9836a023c05c42c5858a0b0c48147a58c7a1e923d7c7af05c9208e1f3827a86a70d641a98e20903f055c33447bd83621ef240ec48112c907ce63781f31aa9206e0fc81ed190d0c7e70c8d7503f2325203dc03500f60c7a40ccc911ada07bc6e548179bbe327c0f78d80902b478440a8c8503da31b240ac1f303f2354a3b4cf730ed10f9e36d91ae87b30f6491684be81e70f9c07948139b9a324c0f78d6e90230bc40c848039006304a407c16105c91fe63fc8d408ffb1ff40f881fb1b55200e4018c1e901b372c6b681f11c39119e2338d409017202c60281f51815202e0f881fb183120260d18e9c8baf31fc2eb81f303f2355a2c7cc6d0b1e3272403c4af0afd20161ad91c0900707b461c48019d2637ba3ffcd3f1b2213d46ca46fd811a0092023c0b70cd2011c16344f589ea1bf23fecd3703ea34f218ec4c30826178c18e46fd80ca0eb437e90aa8ff737540f68e1c8ff336b40f68dbc8f471e8c73d835f188d1e8e1a987a28fef46b41af8353181d079628281e48fe707dc0fe8ac28e0f14140cc43d5875a2a5438383d48b1339442c48d9e8fe307f463b47ef97d230240fe8c328fdb07e464b47e783f607f464847e583fa38a23f1cc1103fa2fba3f0d1eb0fc207dc64047e198c607c463e47df9c7a2a2c6ba47dd89a616923edc1e503c612b48c147d985820b3416789108faf165c08547d5845a0b7a3e9c17d11851f461b383a08f9f06bc43947cd8762433a3e2c1130ee7045c5fa473589f61b0214dc7730e6901c6038829a8f870a5c11b84b521d91ab613f89ac846712fc11986ac87cb442c1f2902e8f7f22ec8d589888f6f131c26589b11b4d1ed61b685828eeb17ec1db45d5855217543ba47b3896223923d8c7131a651eae27e90a921be165430385c08f4f13b48ff86070bfa0eda3bfc6450c6e17022ecc5d50bb2188a375c6eb186507660ec877e8f4b14243bb47a386aa31223d0c7bf06be0d64620479d8c7a1e723cfc41f0a451cb6042872c8f2714143c9479d8a1216823cdc51f0b4104d609a8191019a0aa23ccc4b90a451c3600a870c8f270a740f2478f86e63cfa3c6c37d0d811d4e3a9898311cd1d963b28edc8f17011c1a34769836a05aa2ffc5ff0ed109466bd8d5b04a2330a3c4c65f06611e1e21e91a481eb05cc07a4785882a12923c1c4a508323d6207cc0f911a11e0627c877f8baa12fa3bdc7110b3e12fa2bbc99b0aee229c6d04779938a016446847758bb212fa36bc6d71802044c62447739e5e2f8c0898bee8edb1e7c8bd40cf819e3cfa3b4c60903311cd67978be88e571cac20a84171c551cae71384191c851ca62098cfe8e37106420b8e6c8e27103c208840b1ce516862d0859d097d140e28181988e1b006c08547098bfa181c0cc46eb86b638a2365c6cb0d5f045c357443180a210c236ecc1706b63732152c06b054a078a36cc6930a451b5e08b810f1a591b2e5fd8113186d1abe0878d0c8d4330948da8e188d3b30740878cde82db06540c6816c8d2b387c1328cf28d27165414946798c020db233ad01f0d9919ce12e8d848ce303240124669816e02d40c846538ca6038c072885e8ca721a406f88708ca3178430943cd879a21e2323c25904ba3682320c999118a19e231cc9cb05062682318c17b04f6134c27643cd929e0f344aa414d8cf6053446b462d898a132469a461d8a2a10d22f9c4fd211117be0198aae8bd3192431d85c08bb7165c8b641c3a0be070c34345c985fe08e22b1c5630b9232b40f78de88b9307c40fe8c828b27140c1c4447b8f3e11ea2c8c76f1e363c322c7c1fb0b1307e465a4577933609941268e0c8adf093412c8dfa8ac731a46c981f71a99152e6aa8c6f03ee368a09cc139026a009228ec5c10b2608e2218c4311f71136e35680b88547444415144cf852e1dba0bfc48702fd12ee2b8848709b512ce2659074846308c410944a982a60642142cfb10aba0a12253cb6d049e2caa252c4a5094e34a42098d14894f0fec1fe8d1a894b470c69944a38ba20b5c30b41ad80e2064208cc1ad0512046224dc49b0946045c0888cc2894730240898bf2893747446084465938e15fa023c0470fad118e02387b288c3011c25d4443808e48aa20fc047134d107602386ea87e7011c76743f1808e18b21f4c0470e11047e023811e87b3011c91343d7808e24721dbc047241d0ec6023919686e7011c914436d808e4882198c047245d0c4602391068613011c79442ff808e158a17cc047201d0af60238674819f011c0674293808e17ba136c0471db1086e023854a83b3011c77d41a5808e176a0d1c0470c39067e02387688333011c3284191808e06920bfc65322d105e62ca85c0800f0d54003407d878a3eea003c3ad009619cc1ea4003800e000c03e415f805602c48ef415589520dca0a7c55f15350536143804c81ff138c25f40fd89d614ca05ec1fd237902ee1ae8676816700b482e4047817a03fc5ae8047168e09845674047817a03fc5ae8acf04ca2a4c3238639029a2ca40cf827b1fc20a4402385c10332068c0c880b30e35011e05e814f161a053459480ff16ba2b3c1328a930192) (ReplayFast.packedGroup 6 0x35ec8de8e2a84bf097c12bca3904ae19cc662425784ae0954668425f8d2a097c6bd8263198528f63c082a694730964129825b1a25274e61a8c27080230b2382c9d30e0928d62528234880b315c65b8405195d0ce619c843287ef0fdc6ce83f919a1251e4a3876e94673f340b54a2d9a563a542028e8a93fb105c4fe4a2995da051453d4a278f920f1a512c2f1046920b685a8eb710591e3601287c90f19031e06381708bbb0d942ee49ff94460f3c4ff4a19889e2762508c5f70c020eda077c8931142120444d40c781de031c0b74a0f805e00e45f94a0b8a06160a504c42307d927f62098d0493f3344c20a8e4a93e706540c6816893cb113c45d49c9879e27224ecc86b11be0f3c47849d590ba15cc80347c9814a1f22174c63705d10fa625283e8857f18d415f47479b2e10046d044a7894e2b4218cc319098e1d1a4e9c9d31db9273e0588a36939b178430b45678ace40324e0c3cf1399210e42189cf13810ed61b98f4685970ed416549c1a44a363a421cda51b32362a23ccedf08f10ed61da884308262702421c3b5108639c2493c63513a90b2e50782cb1ce60fd4748473f8e7e343a490c927090224824eac63d0c8a1dea4e9c88320ee1dba4e8c0d323a9273e20983fb1b39272e762804c922f248c43983cf122d2046408823893830ff473249bd847e094c56449a58bc218523c7c2f10f1e2ac20d6c06f03591a8e00786a2930303241eb486d9302075c4de41b3836621b24c8cc3506ba38aa465c9a50506274243ac6eb228207f443a8c928e4f1c9c778472b985e1cac7124839802e02b4252480b9072232c13f89908bcf2b341238b268bcb179472285e71c81200e4058802809f139c02749bba38a115a43ac35b17d120ee1308e2a8e570d4471647298e5633d43948d028e0f411c38390ec86830a0484e404f90ea13a441d82210022150c2a6804f0432087c26e88bd238a116c4dd849f22761e841a083470016005405487bb1f7613bc487842f0e6e2fba4ddd12d108a243a4dbc45506b60bf2027c54910ea13a4110821f09ba22f48e2845b117a013c24f870fa33e2712027d1c500220d041a3870f0016013c3dd487589d220ec2a6887508ba30bc71287df10f70d6c4c2487589d2153410c8875044220ec22e8c2f1c4a35d41ad91bd062640f43808297123921d62a684e91076117470c8c2f1c4a38f46ba835b03f646f2430c87510f60a3c43049b1936e26c446849b7851a0a244ec49b1851623ca0d5c1ab10d526b6017803b1811255e8e58e28901b35c46a38d3b09ea35ca3f6c7ed12ae2032417c82f138920ee27384e9231116c641d85b0935330d41328bf8934f096c73e49a19abe09146c7499b9336096c1228c069337308c1208c14933337e46b7824f1c5505768e389e2809f0d1c0ae804f06f61b024cbc4f30e6d263e7ff815c930b38948de8d74914f02b40d14889894a08e2218c8a711110f2621883c8918b071446240538676014a3c5c4d50f15260e6a88c6b03ee366a0f0c1e1042525ce2898a0892e30c4425f45a18b4209ea1a0d1c50682310c26c827a91af14fc4b8480191ae20040fd81f11bb9235e46b8d9e92e302ac10947cb88661f2c21a49618b4209da1b7cc7306de35624abc1f503f6351a4a3cf1b1105215e280850504d91eae0e287aa8ff7059485a40c59d3a42d406380c50cd23f123f6c7fb1af115962b288570fda35e248fc327011a010a3f3ca09089e28822b2c8570fce159221fc43f11c90546289865502a1067e05a819e923b15bc67e4911a1ba1612481c06b11f708348c848d79aa607d46bf48c58b7216d446248d5890a226a462c29306da161245fcc310bc630ca453c9851afe095c6d046958d2a35b2444cd751c32098471f4871894a08ea42bcc911ada07f470e47f58da20f023d8ce9b0f62102c55547b19d362b8c3fa45938f621c4a237c3a9074611bc2c945dd9fb216ea2c7c5dd068d16262c488570b1d21967be91d287ef0fdc2088cc890bf083417f485d943e22841e789fc90b7101474648599b2e332c2028da090af07fc54b45d798be175a3cec79d1b1d20d61fb8ca48f3b36241fb8d868bbb1774231475583261d523c2c6450f391e0e11d901f07ad1296066883488931e0c25284170f091116222844890ab107c2fb8522902303440668811046d214e46c80df1225140e80f836c89ff13fc2814851a34e23c2427c2930e1200221eccf0b07b111264a588b508922542426c65f0c2d050e65981431a55212e79f84b090930f1c423c6450c7e15ac36848458e960e8a421c3fb1d1d20ce1e789b68f77168437f459d84ee16742bf4755831605a21abc3570ea910860d88420858b1f64162471b88221c6a33ac5470ce90476262811c8137026c3dd412b806a04aa251c66309450b1e02882c6804706ac011418185b20602210c4410841088e16a8222885f07f4217425f84be098468147b1880e1ec2389c8430e2620ca421ce6d1ce2105c68b4841908233d41fc8e228fff1ffc6a947b1881a1ec2420c3f5081e33ea414c55f105109e613c91450b851e161ff87851cd520fe13a827b038e168237fd1450dfd20f614689d08fa70a2c14488e884fb23cc46487d311e903e607c828904fa230a41cc27d051222fa41bc0130b8120d60688190849309246868d7f049a380a418c98b12e226240be8972905f))))) (q (q (q (ReplayFast.packedGroup 6 0x20744b546618cc22842554d1ff153e13b22a3c64d0c6e19142a3879e954f117c44148f781ea0fb2453c8a711ed0fd64538259048233a41fa8cea854304c42b382a084230f0410883c2954344fc1d14a9f8b7e16dc3cf4a9d841a47ca54dd0af1b692a6661a824f184124be49781fd03f631e2497cdbd03f231ea175c03303de417a08ac11511bd0b9e17582e7125d2a5e86d825e952b095c9028d10814712fc2f880a295271c340d64a918cce2aa2493c92708651ea606481c709b6056c75c478d9a9e306c3d4822106960d7c1aa8deb1bce135427685bd0f1a37b23d4cc1b0442373c3c68ded152216f42758deb022e214412087a9052a371c2af86d0952309047f78dc69517108c81b478d84b6373a380c78d04491a1e38086871c11201605888048e0336c461180491ad600b41aa87011c0e2a2c02e867d0cfe1bec35990ab1c160e341c78e0f1dde323a545ca8b0e02381c4ed8e0d18460d546b5802d1b6202c46478e010ea219f437d90ab071e382a380cc2306aa36c46b58a8b1682470488a91bd01621bbc64786fb0e0242ac7028e0b03f60e5470746879b62308c0248d6b15162d043438e0709960d6c89080b1191e1c04125468795160d8c38a430f8996038c08d405b861e00dc0df80630bde1a1c344866d0cfe016a545cd6b151633c2546c35d0ea12a2e12c8e009513012c1a892368e0305840cf8700950b02c41bb908b246d2a0e3bd8346907b16f44b8857e8fa723943e9883c83d717c40f549a58012197c27089a494ff15f43114a538c6a294a4b8c6030bf20db44b8465b8cb616aa53ec5d1225128ce519817094d729ac3094a778be20892538c1e903c612b428082f5052529ae2e685cb0c450f260cd83c88a2f145c5484a679e7e0b2a0a1c17102862402453ca67081e229a533cd8707f2331a330c6610bee146c2a3867912e129960b990231fcd1f5e19887d694c308d411b801b1dc91f966b787e51925291e8a282770abe12fa4fdcfeb148d27be25c801d071126761d1893f8e961f8241bcc5118b207c462742838cbe048c28f8836835f08848a7822110a20a0c8dd81af1339186631b86188d271a4c2764889805a3bd2410c49702e1035e0ca80d68a2f145c4108caa90b742d44444841811e031241ac1e703c6141449f41478a0a079a0a1c835028e050a41acd0d193a051472747558736476208ac11513dd0cee8ff90a91479027619d809c864706d419144d789ae3c6a2d2c6070bfa147c3bd44d789ae473a2b0c85b1d2d0be63aa83f10eaa0be226cc9fb0a5e262223dc2b723fe11ea04ec515013910b621684d90ac2169240dcead10311e7631b863f0c291d1e40d87470f39189631285aa891721042454821904220d252dc5850bf209b240dc81b0f390d1e231834694b3271c2c14a518442122410b90c48f6f1edc7874a4f86ce4302526cdd31aee07c47204a3d801228f2525c541109d292625a90a2944b088410b84e10cea1b624e4ce27080633fa4dec1ff181524ee00485e1109910ee3bb843a88eb129423a4519898214647718ee091fb0b3447e82c31281242e81b849e859b0b04166890a91133fd43d74855902a42a223ac889203e17221a7c563121e0d3c22a447385fa11541a88562884b11d42fe913281cf084c46b91a281a7034c07343cb8c7a18cc42a40e780e611cc07341af8796267a0d5c425127606bc44340d78336035c3e441a9835206aa4afc74b0bad25760f88c8a92771094468493383e2376207acfdf01e9233644389c913ad172651285c882fb24cc4ae895f02fa24ea033c0670159230646088cc93670ffc71148e790ba15c41c348dd9c56093c6fc48339066270a453c3f5199121a607d83689077237447383cf10d103ae85a88a701d51d26129883a86c3097c851824a861b0d8418646398e9218e22c9c43d0b25179e4de85e68f6310f43d84421851e108249cc9b3127102a60548fb681e704dc07943398b3e0ce20f0c2d51f49028e05181e090ef0b5c43b42118a020842338c1c70ce108ce0ca823280470bb401147a58c8a1e923bac6050ee9011e3248046944f0d6c8cc49219242246250cca271945264e12d8e10890b25ac4b284851201205e8038a19070d1e367ca84a32151029e053832713251c1629f8337866e1e32053ca410e0a029c1d084fb102e3fdc05f40a7814e29064c9803d04bd029e11280a70e0a0d2c5248a410a66264c12f824b243a471400680ed0b76396c8934a49905616cc4c24a4193620c7a513cde303de36124c9c25f211e092a4aac25f1d72092a382c705102f03b412f4705814e1c123c0c25f224e092a382c49723fe004485484310f0214cc12f870520051e063c0900c8e930a3c4c94337866e289a339c96710f20f3c4aa41f38ce607cc40b41df85d245ca0c0c2ef05d2128c33183d6814f097c05390010192092a053c25f014e03b209ec6f104f5029e5208ff7148204f412f8159011200f424b82e9014e060434d40a79f5e092c1128749014e084a09eca411fee290412f84971d520afc125822504f6400c2b3813d03be1772523c8fb033126ce16082b5059e26ca521c4fb0a45290612f824b21ba449c51fd1c508b1159e064856694733a847154567a24e159c11a481b881a477240ac4fd22ee3e52068c239046e034479d4695902a20aa108c21122c519ce40d881684c7) (q (ReplayFast.packedGroup 6 0x150c2a683a520b6139c1778b5514761f844cb8b0a831f020438a824682d705ac83c8af282d7068432683d50d820bd4178905b05e6091c0408a81031e065c38a8a57139e28dc5618a7b1d320e2c3f9804920ce05ac514877d03850f56179824701022a0417882f52062150c31c8ebd14ae273c51b800b0092404c56e835507aa2b7c82d8a85158518e604090310a9a2bca179c24701024302177c2f305de22f20cec6391182238207eca3104b228ea040c24706c6091c1b3819d0c92020421c80fc8d6b132c01a81cb017a1ad4399873702ed179e02480af144d091e12385e68e6f0f4477545e79e0e179a123c077048e25ba1ffc265049e314c8938c8c83eb07d40fd81ed19c507d666781f5197d060e39b8e4880631f241e1402b806200ac01c8bec82d306dc0b440b38166060c20b83ff1d1d1c6e389871b0b26105474a42f993e60be239bc73703f624ca39bcd4b03ea35f2396cbe5137a304a1e4c74b07e207948c083c90331021604281530b8619a2312c21d05b9187e30f86248d87012c556412b8d8604ac551905e87cb12d41f240a3803a028a280c501153907ae0e281ea8df700bc546413585e204d22bbc4bd0aed0af612382bc828f051c7c043c98c8a0f22337c2d70cdd1ace27e8f6680e3088403844a982b2091c25445dd86ce1772356cb8710591a6e0da872c87cb12f41f2467d848e1f322bbc4af0d590f6626a898e818b091c06243b7939642820d6cc63237a324a096c1ad03cd01f61db8311050501c610b8ffb235e04b403e84fd043a42240388f9521523cf442d874b0c0e184482285410f563fec0e283a10f4e0d8c1ec85330aed04b610b84fd025a079a03ec21700f918b634d91ee80fb13f42918f950ba21d2c27e90450c5a3fec2a081c50cfa197c42687d107e616dc1888a4b00fa084233ec62d0e963fec3e8845c8c5b13f40f38611025b04b42a090b504bd04b610b8ffb036a13f40e28ff5208a458c0068015236e10740964541a1be13f40e280bf208a17dc3008311097e157c10b881489ef13ac22c44f1880e4092267c5e10ef5123627b85408903257c1d14357a296259a08cc1b105863b9c08c435183e2375a0a6c16d073a27ca077c38710ba120407789f7079e2852059c183145900060a680b31a6a000468d835118061a1437c8a72829b053469780011a360d746014351829a34bc1ab8c0319ae1d44681414d816634d40008d1b14720d5c78c86ef0df60534691835106ca347c8558cd686a32ae40008d1b147202cc69a835119a202f462d81f119ca01ac47d81fb1a2609ac1f984f10912340c39b90ec86af000468d803b19a10d460008d1b14722aaa0a6c0011a3628e466891bd1a0602cc69a8cd103e2284206ec35120aa256437640b38002346c51c8cd11806340c88a86ef04be090476186870166316c4028cd681670e7469983951a4602cc78d829719ca29b44418d2881671a6c3b78ce514da34a2000cc0300020d8c68f804b06ce34bc1a58d03022e334401683570cfa1bec0598d350c5a222412f824103e21a1c67284cf19ae037469440b3816600020a4c35f11b5000660180011a5e0d7c46d81171a050006601848d071e316c058838b1a660e3469a814d15721acc68f830d07720fcc1be8cd10c5a07f40bb800119ca05247f58d12891b05343598d1f061a0eac2788c031572348c8608c5b005202c466889e119ca12340e284d5061a16dc2df8397083e148c427807d1275278682c8edb05d501f61df83c50be601f4423801515151ace601804b06aa1acc6918aad2182316a359cc03071e316c058838d1a6a0d5402586b2829b340c60184f109da45c426a8d1f19ae012c1aa8aaf1a6a05341c78c5b01621ace91b867f0d663bbc668414d9a3e348c1e090ab075a1c0c0a689e0955f300c27884ed09aa347c1aa804b07360e3462d8aad1a4512362468d34955b018c01480b102aa425a278c4f1009d1cde12082970d0d13c65568c5b0e6e33942a68d350a8608643a58d2309e210bc6684aad89d2430239bc54d1a6a13cc601854319a207c439b4aaba37a334251cc35b1805284612f824119ca2f1c343497d84821a1a059ccd712fa0d9c059497d8696346c4be8d1f14221bbc1a5911519a1284637d90ab1a460e5462d8cd1100a300a4bec3650167300c6978d030696045c6688cd7016619f434286fb0df225f488a8d1a92fb0d2c1c683631a4642ac68f48c781620d7c3ac476d816244e2356c59b0ed9193e0ca818d02d50d0e815812c865f05c448041559d861bec02583ad02aa0cba073c8d70686039a321c51508750ad615a82ac8c77139c2df84e1139a2aa2082c10504e917a6466885d059219ca253c4a71472390a253c4a71c72100471344a79d420ff4711427d84fa0a3435643dd9c36385c7088df707ba385221bc1630c35091e2538f6b00ee17a44be80770bd2193c21b863b0d0e091c5b6463b80ee17a4327824f04c22caa253c5e900ee193c50884370bd201dc32786430c76185c25345e9886e231c4ed85e8918f067432489db01021c544638532927313a438a804e894f0bc41778939094d179e027903a886f10dc2de82f31d56179a21bc08105e63aac0ce8649007a179c582906109d610dc38a890b02b9179e17982ef142222f42f38b449423411c0cb82ef02c21eba2f2c5e51c3e386c2f18e1c903b) (ReplayFast.packedGroup 6 0x1543cd87dc818f0da48c4405580aa17dc3068009018e146c2ca821a818f01542fb865f109a015430680090c1615f40de86df1ff206d40478821204e031c0978133008216ea02ac0550afa0c8c0de864502e2183c2fd865f06220c242758ff9087e0e9c38a8768887f3efc78143d387a615ba191c0550bf6197c426417180aa17ec2be865f02e206f4426417180aa17ec32f884d00aa0b6c2be808f002205c20dec2050f2e17c2097c00d025d05a6106918080ab197c02a8faf0ba205a403588fb109905a602a8ff11f5e17440b48eab03b623ec3c441718a6208920b4c055026244740b4865f0afa29f42e88009087d0156004857d1fee01540de81710bf20c8c21fc5b5061229dc358432380aa0c8c0dec5b500aa3fdc00481db14e2125c30c8ea507521c5405c84e50379015602a8ff70012023c2be865f0b6a10fc1128a7f0be2173427f850880ab1934876402380aa008a0c3c055030d1d9e02a87668e5f0154397484f8c0a17ec0cc484d84da091a420c5d121a520f632f8a6a907321e44a783d112cd20b62e891648d27147c29084d50d25207e2e8869a8e7f1484818471b814e117221bc161086d1c4e7218d77049e37f22c9c2e5058a164c4fe89f88b270b94162873e8387164c389871b038634aa40ac9ed122a121c4f1478d86da12fa221c6010a3e110c25f44b9a1a212e4026848882771dd409d90628a0b00d478c40638a0a0fca030c06100c61e32404cc27237a30222b7cfd904490fd624588a707ea09042b78cec8fe7239406f89188fc7085c4bf4427884e06423edc92f18b91f4630680090cc11d0626287408f9b33dc3618cf887fb38d43618e3081670ff405991e3000107de41b81f703fa32fa1d7cd2d18ae07f4665425184a20ebc000824d0d0d0ebe12783ae899f2a941328cdb03de314a1ffcc9907fe318a1fec0b3145a00041fe8d24800f001c2674085800e021203ec00700f90f2600383c88f6b001c54f47a7800e24323cfc00715251e2e0038aa88cc3001c330463b800e18ea3c1c00712e11df60038a828ef7001c41e4775800e249a39bc00710811c8600389fa8b4b001c2d242f9800e0be20cfc007033d1a4e0038692868f001c1a34717800e2022388c00714151c260038a2488eb001c23a46d9800e292a358c00714b51abe0038a3481d7001c07543b5800e0ed21f4c00707d11a6e00389808b1f001c2c7468d800e21c233cc0070f1519a600388c48c9b001c42b44a5800e1292324c0070f3d18e6003869a8797001c1e540cf800e033a27fc00709fd140e00385028c3f001c38445ff800e207a2f6c0070bfd15060038774899b001c3d34463800e19e2230c0070db1113600386688887001c231421b800e086a21fc00708c1107e0038442883b001c20f440d800e10721f9c00707e50fc600383f087bf001c38843d7800e0f5a1d8c00707610db6003836c8623001c1884309800e0c2217fc00705fd0a4e003829284db001c13641a5800e06920d1c0070345066600381988323001c0c843db82ba0f6c226844714010f6e21f88ec87ab001c0e2858710ae16e4311836d041a43121d9c92120320ecc50141c3882a070a1bbcf3f06e7001c80f837285eb254414688b485e7096c00042f1800e1e0c00d883885df131439042d19292252c87a894c815b001c83080ad0839076631e81d884ab083442a423f8fc631220a5c0df02950846206840f000107fe003885f0be5013600385b90b6a138420f80130f3d00ce7ec874b0421000e0ff8d0500060e3c66a81ff1a0a2fec0248cc5005a3424019834b06c6341c85587030cf61a1411f805e806707fc68290c1000731545fd8cc5009a3444777804d1a2233140fe84c50d6e1a340588eed000a000c1a5875880071adc346804d1a220ddc66e8cc503fa3bb400284c50066412468480b100062cbc358871703fe341446387591a1a0d5468384d51ea6154483781ff1a0a40dc81c841b1a160f6c1ef84830716343a0ffcbfb198a07fc686835d009a34442618cf30d5e3354024811a83ff0c6c02781fe848f001c3da41ff809a34441ad802f1e321be434286ef0d7646f405e81f118aa33740ff83651a0e419411fccf314d233520ffc25f0b7a13b42448cd5099a4314024911a8387104c000404d838634145fd835b009a33520e1c39b18aa07fc1b18d0703862fec1c686c31a1107fe2a6825f17f63354024839b18aa070c662802d01620174340868b05d633742a0888e83872fec2a681c3069600240ff80070b7a198423241c386962fec11f81c306aa341a11fcbfb03ff0d7c68641c3800e153426a84ed00120e5c31d404d800e33142658bfb0092142c004911502361bbc35d854d19e6097c357827f0b7a013454a8d0706ca19820d0c2891281065e0cb81a11b0a07f472c41a183f207fc6d3419798e632f40fd8ca2825b001c096418f84a608fc12a8cc082d7010401e83a881fb187c2f64081810226544724081919623a2003c2f31e0e05ac0c780fd000e0bcc0c78a5502d6096452f400782d6001c2628a810092065c179818f1d32091c040864d034207f40588eef0eb241241c583551d7a1b041688b8a800f41e41798a75150205ac024819705e6063c74c8081048e0bc432681a105ea02c41cb838b156a2eb4360805b207607bc58f87db0a86001c5cb4197a07605ac17982f105ea))) (q (q (ReplayFast.packedGroup 6 0x330c6698049246e1a0434582eb19b601c4447404f805e33d4661854d06be0d5467e8cf7072e1354097830d000213240618cdb00e20e341e28700805f0dd418d802f1a02330c0fd843e805f2fe418d826b18a6117c66d804f00e21acc27e806b11f6071405f8cc3072a00bc360825f2062118c07f445f8636330c1ba81ed087f33cc0178bf886eb330c5fc835b237909ae5fc80b106b6330c8e08cd28257135408ec1d920d100be21f826b19b604ac017811d1a0100be67a802f09960c84377826b19b604ac8de8251099e0e7467f8ec3072a33e41ba8a6d08be220c67d426b83b204ac67a802f087e09ac68090a90c2218b4244c29704a110fe1ad8cf484d733d478c80bd0df2314c35c843e8257076409590df092904ae6698cf50912336c67a802f04d613ac25c8d0103e204aa135cf2704d512566698cf504d612264028c5284d7330c6808cf5007604ac0f88cdb00d623ec135826d07aa1814123443f998633d483581f1087e336a095ccc320d61adc37b835b1e31047666181f100021324128811d0c521ca424a846d19f104760008cc319ea07c401d8251044e12cc37c86f30d1e1ccc08e85e30256314c0008cc319ea10fc2448cda892b15e43148aa70fd5122627981f10076155c2bc8740887f097c1288103852e43b403587c3096a05c411d8fcd0d1a003c080844d020510e60768000885f15e400043ef806a00bc01d8be487af0f5c17789a887af302487f8bf2879b038c07288aa82670d5c4a7412f86ca41a2002c0b1098a429c3ac86b7000a41c2092c3cd235d03c6044812501e2004427581230a4213841498ff90a7e40c2078c1250a3e02240788f890e1103c60448ff701e1049624b808900aa197c1408125011e3e2409789ef074904be044849700aa20f2092c011107902260928497025e0244044808f0022170c09983d71f5a3d5c060827487af024404486fe826700443cd86fe825f049409781330f36071c1eb8010826704bc24b8f570c8a18d4123412f824a125c099827b031604ba099c125026646bc13d4133824a3fdc0ec813305b2125c11291c504f60fbc37f827722023c3402080c10fa611641654133892e04cc754827a87df3abc24a876f1e6e09dc13a86450de10f760ec822482673eb409982be87af46bc13a43cd8bfe040441341259fee22f2010c12503ae00820c2c1d511ad03f632a81850e9a03f42d587630c563e320c2c6550e7a1d840c2438387da47140b941a59be632ec0f78da480c7018c311409f8442028404f81a4869f0bbc666825d1b4906860d088b4868f2fc45f281fb17d5076649c81d88647332c20c8da084330f1c0cd843883b313a4273918909d20c8c2a684e70442013c10f81d917fe33f48608c57075e0d1a0ecc21903b10d1e05888608433013c27483990a9e152410f84dd06461534273822100223af41c5800d043213bc25f89df05fe243c4b0893723da38f210cc2210a860d3c1c18219196a38f4058810f10ce218c1a387a2870731b46ba849b0162219c43183470fed08662178259192907662a78549043e013c10c84e90646153411090c1074a07643a5890f07990d3e5f78c11085e31221a3d1c507b10cc60168bfc864b02043f041d98a9a13741108011074a0dec3a584bf0f1a0bfc393825f0442004416f81d922250c8e27384e908b90c2643988d511410bce1aa86c285df096417942d18b7a47ec24489c70ef5086e263832483d705a41eb801b02e212920aec8830f8d053e771811c82871ff43fc41098b12050a060c3090c1e17ec7f7815d0c0a0cc4060855f038e14c42f8814f1dba0f6c084414f81aa1dbc47b84d707dd04262af85fb0c1a18140608fef02ba0cc40a781eb0436015407680af0bbe042403f8ccb1a5a337c62b91a9243504262af85fb0c1a18140608fef02ba0cc40a781eb0436071c36880551f9a177c86080ed00fe332c6968cdf1a2e4564279844d0eba0424621849e8437071c7e6890f0db60c8a0f5cfef0c0a17ec0ae8331029e1834060821b121e0304306821b1fde18142fd815d0662053c02a82d0829f157c14b814f003607aa168c5df00fe03b46658d2d19be46a4177415d9fde015430785fb0c1a03042af8fcd0c0a3aac88f8abf047205cc5328771052e003c00b83471d7a05741a7821b121e0b421a7c32305a3240403f8d1d05a10c8e226890e82bb3fbc30785fb0c1a157c11c800f1d7a2afc3028017018205cc88f8771068e0a5c7558fcd0f6222dc191815d089a0d3a191c60f0bf618347f780c102e6157c88f8771157e08e40078ebd1d561ec445b8605002e0d1c14b805504360d3c17e888d1226236403c8111106d0a2e1c183a484ab401c14588cc8437086c16b8255052e089446b90310613157c13cc4eb0b0509560b6821b0d4617ec2af8239052e071c1848785071e013a10dc55f02da1a8c11d41718416078a0b6c0551fdd02e6305860d02da3a942fb86010266066410d80b902e206f42af85f70c0204cc0cc860d043609547f8860b02da3a9475480550a7e3e7c10a88bd103619ca0b6c5f70c0204cc0cc821b0c1a182c02a85df02820e54047839b0112024447d8faf02da0c8c7fb8279117a3ab41ee43238abe06f40b8d0e9044905b62fb86010266066410d8395092a023c306860b0aba40d40de816d044a06dc32541338c1a147c00487770ab2) (ReplayFast.packedGroup 6 0x183430385fd21960c4407687c101e23efc10b84eb020e123401585a508b100ae01582098a6600b2083c61f0c0e1074110821723e63e24076409989a6118a023c21d117900ae2cf859708c6011c322875f0b3e165c2d186350bbe1684155821d042e026401587c1000e22f4016899d0b6502660238f73235e16843228363086a041c7ab85a5071a0adc8c6402b844202bc1b4842d09621f8c040802d005e239476a918700560a6c08886970a5a1d0c08a8c350dc2130404c86c91f520822023c6450ebe166c2d1863d0c6a1d541b48737008e0ae42d0c59f0c8a18d4004800714a50ae615c80008a2b145422641078922125c07688830001026e08391af01361bf224cc0c920010f0e1468aa484a3290c052424386060892052c3c10a6e148c1e085370bde18441e181951dd2066c0c68fd9004a004411284a31fee126433e86a30b42022611a800184a2000412d8242804b00441c683c307821fd405286450c6e45cc1938011015200948178033069602241b385c0811314cc22c802d01120bbc3ff45ef80221b3486e81cf03bd008e09380228a973de438e8f7087fb32641fe8c34893b1324074836f048a12722a1c54b0a8607c40fe8c868b2b1d14397454986c644221bec37d07450b0e16182c1120114c62648a868a0314c47da40d980ee0362029c10700a50f962cd83e482e300342ca406f80de05c2097c4d5025d0cc601d833088ef152428044258a0612fa075c76b01d5001e28f800683331f5c0cc409d801602721aac42508ed05561aa81548b87132446e411985120462234c4690e090676431819d079e1902244c48904bd0fbe22487e28487091412e8cc080030004343824304a10c2618484b707a247e2074c0e909920fbc63945ab822200ba087c2fd0fc2043c0fb4347868e1cb40fe81f918710ca61948fea8b2b006c0358230881f19dc016840f005d15be12e825b199d15661e788e28a9f0d2c4854543997207bc6f843ef848a3182044c08901d9009e2758026806326bc0088030804f00a40138ebc80530fbc52e8c0d0052319a091c65f0246066224cc3a10746073c24c40738f92009403986c08a6303b402a871880431b2436a802080b7016c389424d986607ec18b824d1849148639b90e0849b040c610824d0a37432c017407380e60642287c6690b8114262cc86fe887301fc21c40438122010a27fc5bf06ea16dc383432f92da448a0a2c045104d036606c847f028a0cba152ce1f04ca35b20d1c3c100620324423415380123d44035815302b219c401282a50416068a06bc7f5078615742af80d689eb245c07089d889df0dec3fa44e589ca43ea276c00311a609641218d5c8183157c060858489d307f42ab44e78b7a0d9c22e44e58df21a1437d44cb89aa13921e6c4d508c50f1e306856f049309241e386630022085427584e30cea029c28f878c84930f1c7a0818d03163fdc331801109d6138c05383cd0c8a1b342ae855f01da453422c853304910f3636084fb0f190f1e8188f41031a00440e783c7009a19821e3c01105d21a4c1e343c987a2278a18fc0ed005e0f34429431388ba07fe8c4802c83db03b4454802e839f182c308825f037f125c07641b380fe03b401740db8cc60b5c1e440c38006063c017405b899228ba016cc2f00b600b4860802d00b635d471284cb06b6030c6db80db036638f206dc1d91c4a0d6c02d839522721bb405786ef1d8607fc81840c390f63892016c05b005a38cc1c780c30696036c189898481b700b4719874b042e030c71e834b00b635d44c281fb01b500b66db80c31c7a0d2c02d8d75005a38944c281b3a3820c4c0fd80af01b738648708103123900b66db804900b635d40618e3d098a0d2c01683631c5a42ac27a87031ba219ec34286b900d6415402e9073040a02bc0fd903d07ba465416a8e188187016c1cd8db709d60d2c6ba80c300b635d471284cb061615341ca8e331b6e012401681bf130a4704376811b0dde1aec76181ff200e06cc7fd8dd103da019470c866d2196036c01741b3840a08540e788cd058206ca0ffce3307560f1482c84e6818738941a580af2381016e6db81d903fe35d464a88051c4a016c1c68e3d098a0014061834b1ba21d2c10b883880b732546ba88051c4a02c402481ff1c6617bc02d8689005e19fc5ce923683ff35d464a87df03de0c7c2a68dd10f5642a486f81c509fa133430380ff03fe2a1a273cffb1ba10d4e1a9872a8807272420189b286a70d2c81b835289cb0d9489844dd9532302226bc2511de6092a267c4a70992210a01cc03b141d00de01c8037225512b645e802e888712b423143cb8622118a0fbc1f7106e333c0f78ce286db0f2c300836d0885132612d897c897314d411244b3879e27c224ac81d12b5118e0ec84ec88bf338466681f11a6110fe1c3844f200d0eb63c2827686eb17641f942eb8d463b44118426b8a1e119a027c6cf0ecd00be0278c53005e33d4135838f19f109ae0178cf5009e314c01f836b149e430467e836319ee0eb413584eb022909ae4d780a922120f041e18011004a1b440ca819b205e20a43bf8532809f2fe40178cf5009e34041358cf9198613140fe81d9000a030c1a5835f06aa336c67e8cf709aa3d4c08e84ed061a16fc1dc82ff04a109ae0278d01198600a4826404f809e02c40178cf5071a09ac1b187cc84d7)) (q (ReplayFast.packedGroup 6 0x5a408e802d0fda23fa08ec04d003a07640158043024a0402039c01d00360054006878d060e01ca06bc02b023a035c0bb81d9044a3f64015819c82ef013408081d90056010c10a81258a6604bc7f7824312c21e7c38683b1121d035e026810103b200ac021812502ee00fc1c787bb0a6622f410a812f219e0c1406b85030b0105de015804d0202010c0bb81d9044a3f64015811d033905de10a8533062904960ec802b00860da423241018056027e45c808b851a25a2015c1d90202085c01584e10b6a16e43e0850101da027c21281b51f7e022c2064101820213ac1499030820300ac08084eb009a010c1fa8839091611f2015c10109c216d42dc804302ee0714287847707ea0494162821d005505de08080430936013419786d7098a16d425680af043a13040bb829b010e023437f80f889831f1434e44ad8202010c02684eb065e1b5c24d883903e209643b98cde8917122c31780c50bad122e86587e1022e0bf223ec8012196243a197c043065d0fd6008864d0c46157c2ae804309c216e42da850f09d623ec1e4800d03b63af41fa441585fa243c08b87e0858b13842da85b90086143c23b83d51f7d00ae17282c501da00aa149c22509c216d42dc804311ae14fc28741258dbe0a4a080c4eb11b6040410e8300820316d427581010f5a23c420a88db024a0c0220ac57d109e1b448d3412591e2085c45d852d117223443d682ab11ea0b94289874301f2445c09286308203138402685b50b72010c08088b90fda1594481850e8203138427585b5082a18c43858a47032604043268fa32135105620a821d01f11056275837087f7038c8c5432f81b216ac01641f5805a00bc2458111107506fe2c6813a8147028c1ee413b8cb62c0457c412f900243142c4409ba09604ea021c5bd0086026c00881d9025e11f420a81f5096a4424584804d037e05ac19741bf8b7a010c0df858685a33d0c12c824107f6117a021c09b00220764097847d082a07d425a91091612139c2de82d100860cbe321845885a316f416889011172037c197896885a310540ec812f08fa00cc2de809b002207d458484e7009a12b43f6802f1e4a0b443f944ad8abe063c2768f25091a3d0c120825919de0fee67583fb19d11236472843b851a281a0fac4ef01fd000e0fa8002882b10540ec85bd0b0e198c10a87108873401c48b89d901be0cba20ac1d9013616f421e84038ada401c46681ab0b5e0d3614789d885a3100c017428592c222f201bc037198d026e110812f0b7a160c7da8459097a1574817843b0316026a08ed0e30b39036602680d9023a00b4412812b89d616ca08ecc09049a1fba06cc5bd03b2036408e920705a104760268c3306ce04aa06cc04d01b20d9c14240d9986204742de81d9009a30cc09589db149e00bc4038be90fde150406c4285850a0ea2095cc09050a2fa40fe8809069604aa142cc27009a0a141a68c08850b01346138285005a3024126835910110a16613804d186616f423e834b050a30c47928c09101207ec612428587f610546168285005d0d361268556825701346138be9186604ac05e8c0882570d641a6802d025630a2216ca670596032c0e143c99126281427583c8883b166427589bb0b81102e22b802c87d71b943a683ea87ff03b43a9802e87df0ccc1bc8b5a87d7195c2d64361878e00921a8c33301490d0e8188395078902a60548342835306a43e740559fee015432f81d92062125c4209004867703b4329802e865f0a3401743119fb20f7215cc9c7079a1fd2136c28d0059091e19784388373054450b40b986a23912026c1d90172013423285b50b721922026c1d90fa21834004804c817307642759205017203b40ec84eb240a180412381d909d6004c79392050492089405c80110d9a08342af8f2d121213b20c4c40b11c905d63d287850fb9030e1c783c080ff121c03c915c80f712d427d87f480c30d8c1e6404786de07f44ae402b8d961a82009c07b0056004c047808d12a9004e110807b00c200ac0ba8009039e01c42858601017217dc188884d01da14947a586cd0026247c043855f1e5a06e40618909008e22a43a1875280f7018401581cf1f7a03b4030802b02ea073c7de910500e23dcc79d89090442142c001807b0c0217dc42688a90ea61494373407b805601840388f731e7605d40e78fbd1212000c882850b044222a403f8753143207cc37384170a5a1f8a015c061039e01c4306802b00f60b5c1368f73169e06241b3836309d623dc07a80b3054b14cc151c7d300590626030807b00e209b47b98b4f05b20b5c30385fd0622183401582ab039e142c1d0818909f6258a136c07b00c2073c1ca8f1b0c1a0e6c16c82d7005617f415580710a1602dc05a8135031246341f588830f5e014c48f81388313088422483ef09d61f4c0f6802f05621d4a03dc0610056073c03d821d011e0b7203dc7690c4901860c48061043a0b7a030c1890442151c77b84eb0a4609b452190dd0f3201c410e82e5054606d4047838300c20e5c19387a91465018604781b502820d2c03880af0742059448f84db045a011c25691d712b6204c1ff806100f506262a382211dee13ac291826d00e20ae419d900d031206547b991b7043a067c1cd82c50006164c3e982a48573151c110852304da43741b0426d89f212d41368580820f00244e6402b8442) (ReplayFast.packedGroup 6 0x2ca012c0a9206205241cb80ef07360e348b98ef7215220e47e88025061203040f940ef872e45cc054839b071a1c5432786c1206102a60549173071a03bc1b183c081df0e6c1cb90a9070e21743398917004a121c0f980c1029102a68b9832707360e5c1c68011122200943398337015203240a44025871a3bdc1cb80251eea0e6c854917301de1b043278041211e0522077c38710ba03bc2bc81a4804b0e6c1cb80110292063c81883630049063e1cb90dd1dee45cc1c687f50d823f441b183d900c2066c441878b0ee100961c6854d004a0e1c42e891709d6121c80388e71976313473f82f31d11057e22c820882ab2fa460b81ef1811052603e871500fa276c026839700b6092c3dc80410a9a0d2c009836309d600441c681a306aa401c1cd838701de15d428f868707fa1dd412085331b4101f600e8000806b301c00e807d1abe00d41af8d6513b6000201ac035002601f46af839b18c2301c69c804900e2351405792370d020e5c3458d6702be1c54660407d806a301c69c801d0d0e02bc26383e2806b301c03e834b0a9a00d48548d451486358c032801d0d0e05241b383651abe358426381550dde1bb20a4c54d006a01f4275801d0d0e356c6b285a91a7213946af836304a2401a03ecc070a9a00d43c58d651ab6045c0a44035803a01f427d86870a9a177c0088d5b072a0e346308d5f039e00d42638d670436104c37c86f50d0a1ce40c785a70b52359412584cd06ca358460380b1151101f62a6807c831f15ec2a8824b021212fa03ec24b1ac6181c00881f50bc208441cd8c61031e276c03e8c0706961b0c1b18d60831f063c6ad42118c22356c1d080f11ab603140c741f5895e134c26882770c3e1e020c7c001031e18346ae41e787ee21620dfc86505de18a20d7cf69005d03ee07d83231b11069e4cc835d09b90676076802f07f61fca0cccf3108b600b20c4c1d5040505de00e87b682d7005400d81988277032c1bb41399cd2145c0fe8746825f119c135846a824b0b54150411d843a0f22084c4d309a2187c8ff41018472172433290dc814f004c05340fb8422331c2088d8e817f110c05f40d783b2259a063c0b309620e642028859018e07f42b083ae818f12c4059834b0732101406382651d2e001462540c797fe001469640a3805a00bc1fc84111c75027e071842e810f021c04ec01d04bd026e25883c8810f18bc07640738a0e14d2015cd65048a368200ec0430136087400e802d00220424039866303b200ac10a84e304120274212833301450076008810900e6026c331802b03b20854271801d1f6a028c21280870a65007600e809d896a09e4084401d8212026c10a8011009a01cc7fb8043003a00ac07f81e70aba157c076809f025e243c307919505a2123204dc073003a00ac0ec80430136085c04e844308c645c43e8854109aa0f4c0f380c7035e1e1c0978100818f00b43f69016813b027401588bd013601cc04e80f1008600ac8e280c71fde183c7f2827520da064c1f3897b1279031e00480c6813b010c039809b005600b4299804d042e007406b860f001202742d987ed0aca078c04681390a29035e021809b005600b4299804d003a035c19383e50b05035e06c8043005a085c01583a9073e1cdc3a585b3005e293408881888137035c02680fb073e026c1bd802b03b2205c201409b821203ec06b8043009a004400e802b03b203fc2ae80c7005a0364299809b07ca05ac0fa41098056076452c40fb805601840218011003a076408e8109064e03ec201410981ae01cc021804d03b200ac86091890a821c54084411d8056018418840d780e6010c008802b0bf2180c1e580d7064e0474063802c823b00ac030801d008603ee29989b90c39035e039802b002217e430183cb018e00ac00881d9008600b4299809b102d031e13c8fb50abe0a12051c02b008603fc2ae87750a65026e0ec802b0086021c1b4844322e21ddc10c408789aa0ccc23140738056161a00ec02b018e021c0ec801d0146418c03980432212026c2bf80d7042e19ac28140a3809a031c043801d0056028c7f7828505160074035806d075a22f2051c02b0c1e01cc02180a306d20e641cb8087018e03ec7ef88bc81f700ac02185330b120402063c02b1f6a006c039804301f6031c4678087043a00743ba817681f7010c10e8073010e0074015809b20c6035a051c02b03b201348b88443003a003475e84650f060e7c03683a8810f010c016802b010e14cc036806900d601cc00e801b0056010c04d918906d20e6c3d282b7119e10ca043c043005a01cc00e801b001a00ac04385331d7a026c06388cf0eea0ce421a84b50a3e46bc145860f0f96028a063c5cf06fd021e039802b0086031a039c01b001a00ac26a806108c6013403980fb06fa11a404383dc81f701cc015804d00c200542b680fb238a047410b88bd003a006c0068125010e136c0d3813b037e26744b4413b933a24d2092c943010e267208ec02b03b2005407d91c500e615b40ce9007119a06ac09d858d024901ce08e802b03b20874039801501f6471480389d9050e04964d5899f079e220208ec0430056076410e8073102e00b2039c02b09aa01342318061003a09a419984bf0abe2584386807307620df2039c02b09aa085413484630666007425f855f12c21c34039855b043a010c0268303221a)))) (q (q (q (ReplayFast.packedGroup 6 0x140524243800a090a12ac00504a90db600285e88247002409141a38012068a1b5c00909dd0d8600484fe86b3001448d435780120dd21aac005087d0bae00282ea869b001425c434180120db219cc005078d0cde00283dc80cf001403340638012018a197c0050e350cae004883c865300244244323800a20e2178c00505e1001e004800681ff002407f4315800a4652188c0090bb10c36004877c861700243ba430980121692141c00905050c1e0048650835700140d542fb800a2332179c00912c10b9e0028384858700144ec42b7800a2752158c0090eed0a8600286a2852b00242ea428b800a2512126c00510b909060028386846700243dd422580121e6a110c00908c108760048674812f001404b4217800a19ca108c0090c45082600484de840f001480241ff800a415a0f9c0090c4107b600486d083bf001487e41c7800a40c20e2c0051f8906ee0029006836b00147a841b380121782049c0050125067e0028224830f00140dd4177800a1e520b7c0050f2105560028878828b00144424135801212fa099c00510f904b60028890825700144374115800a227a07cc005111d03860028896816f001444a40b5800a2272057c0051101023e0028892811b00144354085800a2292038c00510e5017600288a2808b0014443403f800a2282014c0051131004e002888a8023001444d40098022001610e800913620012004c005043a03e42cc87e9104500160028009002600a402282170442017401f839700e204cc3f0879308ee0fca038cfbf033900fe1108071071a07cc01f40718e4a3dcc8d782ab043a088490683a500823ad4285847b0292220c522830d052a14940f6874307fd017639281ad1ee646bc10b82210ee201741cb838d08f6220c0a4405d805a20940d691af0ee248647b981f30fde1f841af831f036a1e9c249921502590116009831280530014860801389d6004c002800906ce00b41b18533003a432c07a80008027004c01487e103aa13ac00482ab042e001410e806106ce00cc0168221230e3b5432e82fb0dc2045436484d90a5e27943f1402980520012004c00909d600148608005043a3dcc022856500e20e5c40c90270fb23cec4844045844200fe0998fbf03650026002821d0012004c038839b072e3dcc81382b7005a405c8dc82c310310026004845d03fe00260028367005a14cc00485650255002600e8009007e02d4029863912a900a61b3812b0059001610e8085000a088402e801304821e2c2fe81090052023428f8071011e0b7411980450996038405b844d026a0a6426b405d810a0384014805d1ade38ac050c2650a35017607080af00ba30246bd84c7227234ea02ec9ad010a03840028029002602bc88a86f9219602dc05a868500020f5c02e81c7094a051418f408581c200a400280710012097c125803d033e02142b34045814200a400280af02aa38446b6826b008a4494709415580520014009822102aa0e5412084cd021226bc3c585b7042e147c36c4155814200a400280130a1608844f48395135e453c3a1821712ed03860268004814300a400282ab008a088400989e9073a142c026839503be085c14a914f10a225dc8f3404580120e740098241009a18ec22e4029800a01c400982211ee600a4155804504821e2c0e78f3b204e2422022c2ab1ee6004c47e8953036a073c0b74029842e3dcc8d780050026142c110804513d200a43d3914f10a225dc1504045842e01c4022881306b60552022c50b0442259c4a182b1125900a60028013063d00160028029008a38a46b78957042e00740fd903d1c220a5c4cc4045800a00a405080b5015e02dc00e8177041203840c38a270bce011469d8dbb057a06c6132802e830f093460440e1862e179c19540a186960904070835b01420c5a070c2410696255c050c217038a240c81e837514a100a6002822100520d5c45c80a1011e240405b80e112b500a64048029237a35e42f38d3a805302bc6b781771535001610b821d235e0884057801d0f6e00a410882f312ce00141a5824106ae0a2c45c8943125a3efc1d1837905ce24d40d891bf12020dac3a5896501ee1ba436e854b024e061c7d4820718ed0bce3f287ef0bce1fc469d42d181be146a05cc0b91af503860708717005d0b1616a8ea7003d0ade009845c848300b41ac8240843735bc1328e2a835b0f6c20540cfa38a033c1f684b5097a2582002c809035a001410d42a183621b9a108c6eb04210a4e46d89eb051a0662145d1c502f6116a0a7c03b0bc6104c0a742858a2609e60ec89e884d7302c612825b04d509d618586ab0a0909ae00e8c3a84d339141278dfe82530dbc023812884a33fc416c816d0c3509260d883eb15f107e60fd81f919510906016835f184d086e69d876d1add08467148209815e30cc89c8db883eb0edc2b141f3927e0e92042c0850189051e78d814703ca3f520f7c46d0745054e01e8152829f053c38f41a5852e07aa0c7c02d0fc211120bcc341074503be1b383291d7a0fcc006844303d102b60ed80ac81d702c40d640c181e20822054c7d51fc900962a6802501521cfc1cb838d0a3e004415c804d0cbe05e41e28ebd0292003c11289bb094608d2054c02500220e5c28f832706ce0d8c27580ff06c20e1c40b80a9200e23341a6802c815301343318ff7049208541b9830301d6) (ReplayFast.packedGroup 6 0x24008854d033e001c026800f067a06cc29f812306820c24197401180ae002428f8007009a0cf409a8011001e016c2be845c80b7015c00480070a3e0044026833d03660cfc331830d001e108c0e783b9167e0efc7fb813508560ac405a86170ad60c0c2528191027e0034034920c809b015c00481cf000e15347ec8339033e198c0268107028a0eea026c057001215340038fd9033e0ce405a81d31fee147c158861f03da40bc11a80ed00010046004851f0562073c003800f0a9a114c199921d009a067c1a883ef016a029c7fb853b0c3e0c0c02d86af065227442134009800e153400883330011015e02b84f7001d016e2a683bd077e029202bc457001d00d66b990591a8d00965108a1d03720452008c035001d001e2a681c7000e153400787b5000e153486e8585014e00941268217058606ec1468010804b1534120854d000e43742c280a70556003c21e850b049a0adc16181bb013e038c14690cb0d32015c64c4007801e010c02d824b0002432c2a681c700b6092c000808f039e026400380250742028c00d80a08147016c2a681c7039e00941d0824b0002023c28f8099000e042409a85bb01e6028600080250a9a090426783b50276034c1078191019e418408540078a3e15340848135001e02640e780070aee432c0ed85dd043902662a686010c0e028202dc54d038e026402d86010143197c053405b8132073c026805a8133073c28f8607215a15340e38025021203fc275896305fe407c10a8255094e0902047c30302b6061a02dc25f05d2207c30b40358a9a1e2a007c099003a003c2a6824b0002042401a805b039e0e740b290a905c60a540ca80a1058613ac0dd82b70786085a01ac00f003a00041258099219600ac0a4834b01d200d44cc84dd080e02c404740358992266c01a8117048a363c2788d42813315340518099079a45c4007801d038e0864798802a81830f6424f40a38a9a0074537877f0246437400e84e10efe153409a84fb0146199c2c59201038d028e00e854d14de1dfc09190a9001e444c125402b805a14c401540718992069c298400f80e2003c11c84b5095e41f42a680a30efe0882051c071001e08e4257907d046a05cc2a690dd039e128c45e819f08c6029c14b82d901da235c05140bf8a9a437205ac1cf0945028e2a680a30481005e46b8336801f02d40078ebd00e205cc06480cd016a007400b80bf01ea1534060809b0525030624f80bf879a1dc481b40b589d63fbc064807102e6153405a819f117a00b40518533011e3b5490e82e0816b01c42a680a7019205cc18184a5042a0d6419680b38a6602a6016807b8c8e0bbc66540718a9a01c403d8215015202cc8e280b5001e006c11680d50192142437f85870c6a029c181853305e200b40048363096210ec3d940b58a9a01ec054823b016642a411180ed015201c403d854d016608ec05a817b21c6029c7e6827b0c6a42a4111852309f645cc77b91c50a660e0c3c7802d025a0ecc1a740b58a9a42a48ff819304e628f418286488167147c41f818b019a2b9a054c07b0a9a12bc86e855f0ad20a0c0e78ff71dba14cc076802d0166123203dc071003a15348e2819f09d6029c03d80c121ba02d405480bf064e45cc11840bf817e0594299884b054502fe21682a480f70b74172822f0ba2147c1128607023e04d2038c54d00e202fc27e807b218901c600e8070817f007405f8a91072a153415c81c6817f0e541ce839b0a9a067c8e2801d01ce164424f82cb13c501c62a6807109c21dfc1418221070202fc0bd8a9103360d3205fc54d00e2138414190dd0efe04040b99127001e3af404d4071817e13f47b3854d00e102fe2a680d1017e47140cc8f31099a1a5205fc0bf0a9a051a068c0bf0a9a03440a3cff708e1034605f854d033e13348b882130ace053205fc54d138e051c06880bf039e0604007895481a3051c2a6819f08e2073c06881bd057e04f20a3c54d099905162a6818d01563d040cf412d8722450a08cc1bb051e0b0a05ac5f3042a4252004c0090a4502862a6852322e61cd204bc187053e0642038c429038d004600881150a9a02d428582cf0ae603f2008c54d0bbe437404b802f002201c40579127014208a40a282d5067502860a38686812f0234071808e80e3004417b81d9016a021c0388097067501c6043859904ee199c18181a51522177c28987b51c8a35e405087e08023023402282c1002202bc8fa82b4802302340ec80b5008a1a5c37086d50dd21a9c160819f0356061401f865f0232142c14080111fc605142e8882d0c2601c423f814a8233023407b86970dc61b1c37286d3040a0b040bb816f03aa09c41378227045208ac0a28ff100e2046402482010a5214ac29381d1025a1af446b81c90955080616086e683ab18ac373418581ee076405a80450d2e1b8c3a286c70dca1b4c160819f0a26061437341c983aa072410041858a2618ac313852b04de17d4096824f030a0802198c5e504be1fb42b2816303690ad604787bd01c1051e2bc808e80731d2c0a3403780720cc401b4153917623bc15a88c8800b00140a94371800a0dc2012c00500490dbe00284f4815b00140564343800a10e204dc005013501ee00283428013002403d41a9800a06a20bac00902e90ae600482b886a300141a8433b800a0cea02ac00500a90c060028300814b)) (q (ReplayFast.packedGroup 6 0x1c00e832b021200e404391f7102a395201cc10904f20aac172821512f214b403d8039102a001c6d18e410a86019412c845e80f727b40848279096e15144f3407783ae080c01086c480d7038c64d406780ce059c0ab8a4f00ca008c000876f089201ac03d8077000e03c203dcf7b030901de032806702ce293c01180010ede1124035834f03923fdc4b9849480d701940008023036e3fdc0338167149e1dbc224802f00d602c48e2815e80d70724058823714c21abc0be80bf01720c1413282ff1a8e35e4107851310d9019e7fb80650c5e07ba032d0cb018a18bc7fb90c70192161c125402380d60b5416b82a10046199c74e80350622019403382a902c641f428e406787aa023a032c29900f900d601184eb137601ac16a82a100463a7402181df149e05cc012c1bf0161008e035802305aa0a847794023819601ac16b82d500f6001c01a80f107ae041c21e8215039e00dc0118485004a068a011c2d705aa008c45c810d00ed00de07f84588047009409f810d004500d6065806b020e293c017821b006e000416a82d7011e01ec1a5828b0f6e0c8437786f90dea3afc76186b90e4602946bc8d7b1a8e06bc01a84f3072635dc0e785e3063a0de428c848f01be024201acd4706960a446b980351d8201941d581dd040a0c0c1828067033247142718349101902960e5808384ca02e2011c13f051a0294089805d026a008c08f407785aa0aac03b89011172022c0414107819601ac16a82d7000e03ee1eb808f03a203ec017802d017222c408891a081f7000417780f10936041c07d81e707320e3c4a3407b819611748c4807b0625032e03582d70b0d00962898024814b04fc14680ca804b02441468025125502460f6810a80d707c410a8131003e18cc15390c50c6a0b1431780a503e601ac88b822d20c6001412b809083e707c4098801f0c660a9c10a90c5096a0b1489381f1042a04c400f8633054e431431780a520c6097a0f8c0c5013907be2c3825e83db023447a815111dd05b60b68ff083a3161c12340ff86f20ccc0268a7907c203fa052c01d0149063600e8876826f1244003818b1fa60de47b7828109222cfc09b83ef20d9058e00e8a90827b169c2bc844122f904ee17b83368257243c0fb84110251029e1ad83d68147172c2e680fe812300042448fb280db24d413f88b880a73fdc00e80b71f5e125c053800721d63d5c048806d002e0cdc09e80a30462014c11b40a7803a02dc00b8007014e05dc2a18129030a105c20481f713b6243a05bc49701423cda051c0a30001014e25a85d30711012e0c682d30051004e00e83371fb2001c02580c502c6028c0b080b70fda179400289030416014c1b08012816f13ac042404b82560cdc7ec8205000e0d2c1b387b70276016c0ca80b7005e1ca40d7839303f6012c7088aa105c9012e20c830f009638c20cacdb91c520374717413b89d60cdc7ec808482570d9c08cc3371fb213ac042802f02321ca40c24119892e07440c240b78392144c05b410b9166144c09d4109850a27b2083c8eb0a260722042c119032900fe1028336805300fc1e881008027021400980b70052042c2ac812a816f02dc0e44013821227040094029884200a408383cf13e9077e021800083b3113c0e441d587a20452012c1d9004904660ec811880e7076403941d383b20dc20e8c1d906dd073e0ec83428137076404d41c983b228120e3c1d9060106f60ec8242837707641b641b983b20d520d9c1d9064506ae0ec82f0834f076441941a383b247e20cfc1d9138d06660ec8474832b076417d408583b202120c6c1d905cd062e0ec82c2830f0764126418583b209020c0c1d90c6105de0ec821682df07648ab415b83b244d20a7c1d903bd05360ec81c6829707640dd414983b219aa0a3c1d9141905160ec8922827f0764478413b83b222ba09ac1d9131901760ec805c825b07644e1412383b2261a08fc1d9143504760ec8a1c82270764494410b83b223e2084c1d913b9041e0ec8a128203076450f40cb83b2288a05bc4b3016d00c601880cb034503ce019909c819b032c1b189db008200c41bc837b0a92033484040f185de15bc6d340ab803a02aa071c1f918cd0366848829701e20b7a06ac02d0222016a001c8010006044c3f640cd856207ca02dc0d907ae016c6138041211e015a02dc05b000e30ca02dc31b01c6016c5f480d51862130c2858c090fde033445f82b3049e1bcc61082610e6609ac76682971e6e30aa071cc0901e609ac0fd85570636038a079c0f3181203546188521182e053c06640d581e6142c08080d501b2302461a826104d6148418b855681ab040418d80d48203040418d850b020e03640f78056820f2b5c0794101863603644e940f3805e302406c82651869038e06c8c27186a274c20c8413005e2b5c61840d58a16309c60487ef0aad033606c8c3480b72fa460b8c2700b63022055c007019901ce05583c5066a081c03980d3826a08bc17940d183b2081a067c1d913ad00460088454819b197c1048612816b007400389a48163087c08e408593fe0212022c7790089029e003873a814b02d443b40a3800e10da050c00704a1027e00382db0cc63c0204cc0071d45023e54b800080d307641a6405b83e21ad2010c2bb0041015e4cd84dc809b12d41b5401183ee10640944009922a01e407c400780ae) (ReplayFast.packedGroup 6 0xc6030836709d60d8c00e8031000203d4059403180c201ec0db80650082085400e84eb015a01840208ff706ce0d8c884804d019a00c451582330716057c0f0827c80ff06e4016407b80c20d8c19b8fd906ce13ac0c5801b837205dc00d802c80c3074c003806d0366053400f85a700c2298c01980c3082901d608b85aa80db01b422e4073888a20ac0164059893e0d2c86084e1069601640a7837b12c60c2c1ed405980b211fc00383a480b300743bf84a107160f040a7404589d600748e281c700b20a2441780451822096c6254059805a016c223805901c101be2d384eb003e00740d085a7003e2a44498827f116901b62d3801f036501a643f82628033006419b801500cf00940d9401580260d9400a401980ca276c033808700d2067c0098a3f00da00640aa4069810e007451f878080cf276c0328f6b000e0ea2012c005066d00661a580eb00b500567ec8176802700440098025002a293c062801d06ca046200ac3670022004c19b8205000e00743db836507520e8c24880f300e60bf2009c011066e0814003806709d60d941b3801d09c63f6400987b700d201bc0398337041a001c1d180751ea600640a4818708de0f7c00a4073800e04bc22a80dd0ac501be0088365002613ac19b800700321fba034c0070f6e0cdc102806900de09ac3f782fd01b2266a037c19500e601bc12d8dc080e7096c73a406f81ba096c74040699a82304c6c980dd1b19019e008833706ca3f640dd4063800e04a40fb825d0fc1015e003800100ca029202ac2d70169014e47a82bb011a04fc156813711dd013e29682ed0caa171c0278fda80a315c465e401189d6004422c403785a612ec354807e802300ac2298011115a246449281450cb206a48e2890701ee16348b7401188a60044046813f042a22ec02388df066600dc01988ef02a223d402888c905760ab2028c00700460b5c2eb4047827e0f3c046401188a600ac0088a07238a268c143819c80230854015800706ce00740238481060a0c0c0768007000206940084047803a471401580c50542008c044402b842a00ac02380070bae06dc17c81db106a1264240404785aa011c18281b703d6085400e81e303b60002023c215003a0b54182802b036e001c3f0812f014a04a40d5825d075607dc34d8fe104ce011c1a583b706ca158a023c01f0b4e298a015c01d00cd00960038053092e0e7c52783a480370cdc00cc005010a01cc45e40158a2604fc0a3811d0492033a002c019004a007c003801d000a002609487e10b52243a002c019002a001400f85a708861c5410a80250012001c89d849f0f4201a402381fd0102112c11f835b194d0056002801f0b4e110c00e819f004a0024000829703d2003400a801b047a471475e854e8033001400f85a70886007400c852121da0a5c000401980de0022002c025003e001c00e80050b1215942d48196800b007c00480250056082c00e825f0496169c0cf800500a20064893402b800e20041af88028013085400489c5059227b415782cd136a125c0504009938a03e4015801f0b4e1c3c13c87570dc61b1c02a89ed029a235c004818880ab00ac13c801f0b4e1c3c07e8573003d00ae084802b0013015400480a101a2053202ac497001100ae0a689c511ae0f147ad8279021202dc00f865913ce0b3448a8127151e120c4f14025a0a6007e03d802b003e0d7c01240279332170c4d04025803a015c0128063004e425402a909080f7009419b801f00df235c0a7402b804a0cdc031814d078a235c29f80d1178e0a74013801d07e600aa012c09100de0094032807b003d024600e806f004a019403180270cce001c04885b70e4201d43fd83a68123009c333858b0efe01bc00f82150e960302037c715004b00940318303004e199c048801d00020a5c037816907d203bc5484091804a009c00f801d0cce00040488023149e1dfc548841e8123001c08781c6804b00740318027000200940c9817b2325009601380630606199c00081a5003e053c46b80910ad20092048c0630606009c3338001034a007c00384e10122204434681911522008c8988472812308440cd817b02e608e411b809b06b214dc1ab40638122009c00f80070bae0d1c1af80630b11024600e8a4080c7007404385bf066e092c10682ff00c501461058051036901ee00389b680a305642548051057901a60038874808f47140739037002a2eec0824027803e075408e401f93d6009c02a8109000e00740478055003e011c00381091af213844a9880b1b061c2c0c082df212a066c03480d2808f007402a801f13da042400389530072011c0488330808f001c0b090950fc2096c0944039899209a200fc667003e18bc10a81b700aa0424003801d011e058401c80a5230207940f1816b07e100e6317800700aa0424333801f003a023c0b28161042a06dc7f080c9034a1dbc23c81ab04ce47142cc9117025e163c1d581f4804f27ac0038039003a01ec10a8667010e02c40848877008e009c03282a10002107411a4047837a036c0a6402784f2144c00380a50fc2011c3b7825d04b6009c0fb89830e2a154c6328401063102c60038f6b011d029624e87e080f727ac00e800700f602d408491f71c3a360c048c25b1cb101ee4f5807b0e16202c18f407b80f60cda047c0f11af206c4722407ba122235c0a6403993d6))) (q (q (ReplayFast.packedGroup 6 0x10f4004896912d601047fb8900806b13ac011402f8b66022c0164027801206cc2ef8005005e009c4b48573051a161c00a402180420022014c7e711e9009e27581b28047035c1e8894e8027000448a83d102890026033803700b600d41a5803f0052004c00e8017005a00c400a8049004e26b487d86ef0df21aec342905500be008c0044029806e00d4033834b007e005c014802d11fe106c35f8009066605da014c365005100de4d8803589d6019a014c02902ed00ce1028046805f081402640299fb200da004c0091ae1009e0048d6e804b0024631401b801235e200cc0091ab5005e0048d3a802b00246bd400f8012304a006c0091b3d002e06a802e80130024005801d0495002e0068019001e00c4865801d00150036004807c80170024074803900e202f401340098062002c003801d0012006c864825e8017005400e800b0012085400b8033001a20ac02d80bb070616c200ac009010e02d400e84eb0066003401d906b0d6e005412982611322254a00bc43d008600ca005c00b0012007400c800f002e0cdc032801b832e096c2b24017801a00ec00c800f0f6e00cc0e586b7002a094c130899104c5005637b868304d643ec1ae8dbf0ea2387a006c7491326392a005c09d0013005400d801d2196423c006800b00120c0c10a80171fc204940764017802a0e0c00c91c51ed6009416580470876057a004c015211e003400590cb0706007400d8019001e002400b81390649005e49b85b112b5002e14b8a4903d1002600491c5002a423c0058019002e21a2012c0150032003c0cf818f1f9a096c33c8129088a39f417a4009a38a006c00a80190011006e00a80190192169c00e84eb0efe007c00d81730b920c1432f802505ca05941658948804b00540648019003a1dfc00d85c9060a3f8414b817309c213ac01280170bb5009600a8019003a423c00584eb206e01644d38352803713ac00e8a91238a011403781ac802b007400a801b004a001c08182ef005200bc041840e804b00541eb802906ba02a200ac01b007a00a400a8035237a004c00f802b0b4e0a840cf823a802b0cdc00a8025129d00f6053802985de06c44df401b87ae0bbc003802f011e099410d8c9903fa006c1a280a8803707f42748069141218a2004c02500e5000e10a804e8003001c0a080790006004c00080090062006c10a804d108a105200dc0070026007417280288013004c1a58007003a00c42758009003603ea010c2150099006e032880e80131edc12f81b50286200c3f688010306012408b811a80030144010801d0006004c03c81410002006c0558009212203a2004c0170011006e000805100420cdc00e80790036235c1e28bc701d1006e00e80010006004c01884eb00a21824004800702f100260038009029500060108337003a000c00981410516012c32286370c7e14e429e853f0eaa21a42758001007a1ab2000c0010036258c3d9404b828201440108337003a000c009800705d6012c19384eb0002014c3048393092217b417f8369078a0b1c0ba820b012d014e0008007038607241cf8bc7002e0b82028c01d04be0504003807900060074010879d066e004c014804b82e20712014c1970b121f6c1a385650062139403540218052000c0098215008e037c01b80950556007400388770cc601e4271830708fe048434f86a500421a443a781a70e6210540328075015100a600e80070cc601fc00140238a660ccc0dc4005842a00da001c023003e169c0128005000e05340c687310052175c0e9845d00ca000a014c141000e00940a6818d000a1cc400e801f0606015c01482a10192018a014c5a7033e2b9a011c005006e025400f85a7004a01e4003814d005209e44f6810905a6054403b89b513ce008c795807b13c63c940284029800a00dc04a801f02820f44025802900aa014c01085c70eb605fc0e44055804a008c0a0814d00620262029c9b507a204b2027c337008f01342ef8037027e22e402788ad00a6011c02a88c8809f0234003809f092e19bc0a940478026177c003803700a6232416b80230cde21dc248815d008e237c19685330b11013627588b9006e04fc296808d05da23d447986550a2601348e288c30b1a013c4648023010222b40a8818b01fe23ba040c1e10926239447785710b8a16542f5404d827e0134476407b80f23e82026c8f50a26004c003813d11c900de003813b12ea00dc4bf807b009a262c4c48877117605b42278041120901ee49682cf00f625fc09d8975006e04cc09180070a26008c6508079120a00ac3178e5113ca262203dc97f027625d401b813302460aac16a82d7120a262c4968079090e03942bc81210d52405201bc8bb006e262c4968123026601ec1e8897880f7007400880070cc601ec03fc0a30c2901ee0998ff7120a01e4026898900820a3406f87bf05a200bc3b28fe101d101362d3804d125900de4968061026624b40918513131201ec482803712fd01ee2ef892d0056262403d828d235600b203dc765106101862d3804d89d6007a020c0df051a00b400c802e806710c400c825e806300c403084eb06c6010401983152212073a019c06106c60d9c018801d008201ec00084eb09c6001c01985b302ee256c0268963018d00ce14d849b082a07f401986d700fd01ee003818b064e00cc88488e51172024c095404181da) (ReplayFast.packedGroup 3 0xe0018008800f0024011834b000e006c00b800f0a1a14440e081cd006215943f080250fca0c0c18281a504ea155400c40018012008c000800d002a28847fb8924802b0184011400f803a0052006c013001a003c0048023002204fc146815b0059003e006802300c20472006c0090046004c00885130bbe008400680070036045c0074013801200ac01380131fee0402015c009004e004c7fb83d113d9009e0138023003e169c015813f02de09b2015c023003e169c8c480230a26009c006c0070019004e0098022804f0024011802b0025008e0aa8009004e00d40118005005e00ca013c009006a008c0028033004e)) (q (ReplayFast.packedGroup 2 0xb40ec8002800b0024011800f002e0034008800300160194002802d0002004c00380ae802f003c00084eb0229004e0118001238a01840ff400f80da008c00f8001001e00b4046845101f1003e011801f001b0004146808c800300240008023001a004c001828d001e3fdc0ce400f8012004401685a70051) (ReplayFast.packedGroup 0 0x12008c000800f0022001400a805d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25642 : (runProg 6 (evenMask 217) (s25642,get4 s25642 0) p25642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h76 h84 h86 h88 h102 h104 h106 h112 h114 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4494,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1098 u24 24),(R (R (R Z5839 u48 48) u106 106) u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2144,(R Z6746 u68 68),Z2144,Z2144⟩,⟨Z3214,(R Z7577 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4834 u48 48) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1398 26),(R Z6106 u83 83),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2354,Z6936,Z2354,Z2354⟩,⟨Z3353,Z7796,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),(R (R Z6246 u83 83) u92 92),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2739 113),(R Z7116 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩,⟨⟨(R u15 Z734 15),(R Z5493 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1906 102),Z6555,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z7244 u82 82),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5871 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2212,(R (R Z6806 u68 68) u92 92),Z2212,Z2212⟩,⟨(R u63 Z3233 63),(R Z7643 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4900 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1494,Z6140,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6990,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3452⟩,⟨⟨Z591,(R (R Z5183 u48 48) u112 112),Z591,Z591⟩,⟨(R Z1735 u38 38),Z6344,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u102 Z2793 102),Z7146,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3745⟩,⟨⟨(R u79 Z754 79),Z5630,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6608,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z3062 127),(R Z7286 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4694 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1290 26),(R Z5995 u68 68),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2245,(R Z6846 u68 68),Z2245,Z2245⟩,⟨(R u127 Z3255 127),(R Z7683 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4983 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1511 26),(R (R Z6172 u82 82) u83 83),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2546 49),(R Z7040 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3506⟩,⟨⟨Z671,(R Z5363 u86 86),Z671,Z671⟩,⟨Z1812,Z6446,Z1812,Z1812⟩,⟨Z2855,(R (R Z7186 u82 82) u83 83),Z2855,Z2855⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5698 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),Z6668,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3120 u92 92),(R Z7397 u83 83),(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4735 u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1306 26),(R Z6056 u92 92),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2300,(R Z6904 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3292 127),Z7744,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z472,(R Z5034 u76 76),Z472,Z472⟩,⟨(R Z1550 u86 86),(R Z6204 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u116 (R u84 Z2682 84) 116),Z7078,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3614⟩,⟨⟨Z714,(R (R (R Z5404 u48 48) u86 86) u112 112),Z714,Z714⟩,⟨Z1846,Z6504,Z1846,Z1846⟩,⟨(R u113 Z2952 113),(R Z7218 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3876⟩,⟨⟨Z1065,Z5766,Z1065,Z1065⟩,⟨Z2121,Z6712,Z2121,Z2121⟩,⟨Z3191,Z7442,Z3191,Z3191⟩,(R Z4302 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5849 u48 48) u106 106) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2148,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2148,Z2148⟩,⟨Z3219,Z7604,Z3219,Z3219⟩⟩,⟨⟨(R u102 Z282 102),Z4857,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1406 26),Z6112,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6944,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3373,Z7814,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5134 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1655 u92 92),Z6298,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2750,Z7120,Z2750,Z2750⟩,Z3665⟩,⟨⟨(R u79 Z742 79),(R (R Z5504 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z6568,Z1923,Z1923⟩,⟨Z3018,(R Z7252 u82 82),Z3018,Z3018⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1236 26),Z5931,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2223,(R (R Z6820 u68 68) u92 92),Z2223,Z2223⟩,⟨(R u63 Z3239 63),(R Z7650 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4910 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1499,Z6150,Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6999,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3458⟩,⟨⟨(R u15 Z632 15),Z5190,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6404 u92 92),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u63 Z2811 63),Z7162,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3765⟩,⟨⟨(R u15 Z759 15),(R (R Z5643 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6615,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z3087,(R (R Z7295 u83 83) u92 92),Z3087,Z3087⟩,(R Z4082 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4706,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1294 26),(R Z6011 u68 68),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2252,(R Z6876 u68 68),Z2252,Z2252⟩,⟨(R u127 Z3259 127),Z7695,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1515,(R Z6182 u82 82),Z1515,Z1515⟩,⟨(R u49 Z2550 49),(R Z7047 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3536⟩,⟨⟨Z691,(R (R Z5375 u86 86) u106 106),Z691,Z691⟩,⟨Z1817,(R Z6456 u92 92),Z1817,Z1817⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7191 u82 82),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3854⟩,⟨⟨(R u26 Z882 26),(R (R Z5728 u48 48) u112 112),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2029,Z6675,Z2029,Z2029⟩,⟨(R u63 Z3140 63),Z7422,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4744 u76 76) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1343,Z6079,Z1343,Z1343⟩,⟨Z2318,(R Z6908 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3299 127),Z7757,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5040 u76 76) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6215 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u84 Z2692 84) 116),Z7097,(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,Z3618⟩,⟨⟨Z718,(R (R (R Z5413 u48 48) u86 86) u112 112),Z718,Z718⟩,⟨(R (R Z1866 u68 68) u104 104),Z6520,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2958 113),(R Z7225 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩,⟨⟨(R Z1074 u86 86),(R (R Z5783 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2130 u106 106),(R (R Z6719 u68 68) u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3197,Z7459,Z3197,Z3197⟩,(R Z4344 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1171,(R (R Z5859 u48 48) u112 112),Z1171,Z1171⟩,⟨Z2152,(R (R Z6759 u68 68) u82 82),Z2152,Z2152⟩,⟨Z3223,(R Z7633 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4879 u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1447,(R Z6123 u92 92),Z1447,Z1447⟩,⟨(R u102 Z2382 102),(R Z6971 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3395,Z7839,Z3395,Z3395⟩⟩,⟨⟨Z580,Z5147,Z580,Z580⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6311,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2766,Z7126,Z2766,Z2766⟩,Z3690⟩,⟨⟨(R u79 Z746 79),Z5598,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1958 102),Z6584,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3037 63),(R Z7260 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4033 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4652 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1277,(R Z5958 u68 68),Z1277,Z1277⟩,⟨Z2235,(R (R Z6825 u68 68) u92 92),Z2235,Z2235⟩,⟨(R u63 Z3247 63),(R Z7659 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4919 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1503,Z6155,Z1503,Z1503⟩,⟨(R u113 Z2532 113),Z7026,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3488⟩,⟨⟨(R u79 Z647 79),(R Z5342 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,Z6420,Z1789,Z1789⟩,⟨(R u127 Z2834 127),Z7168,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3810⟩,⟨⟨(R u15 Z764 15),(R (R Z5659 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1981 40),Z6625,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R Z3096 u52 52),(R Z7331 u83 83),(R Z3096 u52 52),(R Z3096 u52 52)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4714 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1298 26),(R Z6023 u68 68),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2262,Z6886,Z2262,Z2262⟩,⟨(R u127 Z3263 127),Z7725,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1519 26),(R Z6190 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7052 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3572⟩,⟨⟨Z697,(R Z5380 u86 86),Z697,Z697⟩,⟨Z1822,(R Z6479 u92 92),Z1822,Z1822⟩,⟨Z2912,(R Z7196 u82 82),Z2912,Z2912⟩,Z3862⟩,⟨⟨(R Z940 u20 20),(R Z5736 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2049 40),Z6686,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3154 127),(R Z7429 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4761 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,Z6084,Z1366,Z1366⟩,⟨Z2338,(R Z6915 u82 82),Z2338,Z2338⟩,⟨Z3319,Z7762,Z3319,Z3319⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z5051 u48 48) u76 76) u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),Z7106,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3633⟩,⟨⟨Z722,(R (R Z5439 u48 48) u112 112),Z722,Z722⟩,⟨(R Z1893 u38 38),Z6532,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2977,(R (R Z7229 u82 82) u92 92),Z2977,Z2977⟩,Z3886⟩,⟨⟨Z1083,(R Z5822 u106 106),Z1083,Z1083⟩,⟨Z2135,(R Z6729 u68 68),Z2135,Z2135⟩,⟨Z3201,Z7484,Z3201,Z3201⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4542,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5865 u48 48) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2156,(R Z6782 u68 68),Z2156,Z2156⟩,⟨Z3227,(R Z7638 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z320 15),Z4893,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1479,Z6128,Z1479,Z1479⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6981 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3433⟩,⟨⟨Z586,(R (R (R Z5174 u48 48) u106 106) u112 112),Z586,Z586⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6331,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2778 u38 38),Z7133,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3701⟩,⟨⟨(R u79 Z750 79),Z5605,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1968 102),Z6595,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3051 127),(R Z7279 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4676,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1285 u90 90),(R (R Z5963 u68 68) u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2240,(R Z6837 u68 68),Z2240,Z2240⟩,⟨(R u127 Z3251 127),(R Z7674 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u26 Z1507 26),Z6166,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2536 113),Z7032,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3496⟩,⟨⟨(R u79 Z658 79),(R Z5352 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,Z6432,Z1799,Z1799⟩,⟨(R u127 Z2847 127),(R (R Z7175 u82 82) u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩,⟨⟨(R u79 Z792 79),(R Z5688 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,Z6656,Z2015,Z2015⟩,⟨(R u116 Z3108 116),(R (R Z7341 u83 83) u92 92),(R u116 Z3108 116),(R u116 Z3108 116)⟩,Z4142⟩⟩,⟨⟨⟨Z159,Z4722,Z159,Z159⟩,⟨(R u26 Z1302 26),(R Z6036 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6899,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3269 63),Z7732,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z459,(R (R Z5014 u76 76) u106 106),Z459,Z459⟩,⟨Z1536,(R Z6195 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2634 113),Z7069,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3593⟩,⟨⟨Z708,(R (R Z5398 u86 86) u106 106),Z708,Z708⟩,⟨(R u40 Z1829 40),(R Z6490 u92 92),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2940 113),(R Z7201 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3868⟩,⟨⟨Z1038,(R (R Z5748 u48 48) u112 112),Z1038,Z1038⟩,⟨Z2084,Z6698,Z2084,Z2084⟩,⟨(R u127 Z3165 127),Z7434,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨Z261,(R (R (R Z4795 u48 48) u86 86) u112 112),Z261,Z261⟩,⟨(R Z1390 u92 92),Z6099,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2344,(R Z6921 u83 83),Z2344,Z2344⟩,⟨Z3327,Z7786,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z519 15),(R Z5055 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1627 u24 24),(R Z6230 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2731 113),(R Z7110 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩,⟨⟨(R u15 Z728 15),(R (R Z5469 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1899 102),Z6547,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u26 Z2984 26),(R (R Z7236 u82 82) u92 92),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z3974 u76 76)⟩,⟨⟨Z1093,(R (R Z5832 u48 48) u112 112),Z1093,Z1093⟩,⟨Z2140,(R (R Z6736 u68 68) u92 92),Z2140,Z2140⟩,⟨Z3209,(R Z7568 u92 92),Z3209,Z3209⟩,Z4458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1100 u24 24),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2145,(R Z6747 u68 68),Z2145,Z2145⟩,⟨Z3215,Z7583,Z3215,Z3215⟩⟩,⟨⟨(R Z273 u38 38),Z4836,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1400,(R Z6108 u83 83),Z1400,Z1400⟩,⟨Z2355,Z6937,Z2355,Z2355⟩,⟨Z3357,Z7804,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z551 79),(R Z5087 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1646 88),(R Z6280 u83 83),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2743 113),(R Z7117 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩,⟨⟨(R u15 Z737 15),(R (R Z5495 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1907 102),Z6556,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),(R Z7246 u82 82),(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4574 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1228 88),Z5872,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2217,(R Z6817 u68 68),Z2217,Z2217⟩,⟨(R u63 Z3235 63),(R Z7646 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4901,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1495,Z6146,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6991,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3454⟩,⟨⟨Z618,(R (R Z5187 u48 48) u112 112),Z618,Z618⟩,⟨Z1736,Z6347,Z1736,Z1736⟩,⟨(R (R Z2801 u86 86) u114 114),Z7151,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3746⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6610,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z3063 127),(R Z7288 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4696 u48 48) u112 112),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u26 Z1291 26),(R Z5999 u68 68),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2246,(R Z6851 u68 68),Z2246,Z2246⟩,⟨(R u127 Z3256 127),(R Z7684 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1512 26),(R Z6174 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2547 49),(R (R Z7041 u82 82) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3517⟩,⟨⟨Z688,(R (R (R Z5369 u48 48) u86 86) u112 112),Z688,Z688⟩,⟨Z1813,Z6448,Z1813,Z1813⟩,⟨Z2859,(R (R Z7187 u82 82) u83 83),Z2859,Z2859⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5702 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u104 104),Z6671,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3124,(R Z7411 u92 92),Z3124,Z3124⟩,(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4738 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1307 26),Z6063,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2303,(R (R Z6905 u82 82) u92 92),Z2303,Z2303⟩,⟨(R u127 Z3294 127),Z7747,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z5035 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6210 u82 82),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u116 (R u84 Z2683 84) 116),Z7080,(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,Z3615⟩,⟨⟨Z715,(R Z5406 u86 86),Z715,Z715⟩,⟨(R u116 Z1847 116),Z6512,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2953 113),(R Z7219 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3877⟩,⟨⟨(R Z1070 u86 86),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2122,(R Z6713 u68 68),Z2122,Z2122⟩,⟨Z3194,Z7443,Z3194,Z3194⟩,(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1158 88),(R (R Z5853 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2149,(R (R Z6753 u68 68) u82 82),Z2149,Z2149⟩,⟨Z3220,Z7611,Z3220,Z3220⟩⟩,⟨⟨Z284,Z4858,Z284,Z284⟩,⟨(R u26 Z1407 26),Z6118,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6945,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3375,Z7833,Z3375,Z3375⟩⟩,⟨⟨(R Z562 u76 76),Z5138,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6302 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,Z7122,Z2753,Z2753⟩,Z3670⟩,⟨⟨(R u79 Z743 79),(R (R Z5505 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1955 102),Z6570,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z3024 63),(R Z7253 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4634 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1239 26),Z5935,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2224,(R (R Z6821 u68 68) u92 92),Z2224,Z2224⟩,⟨(R u63 Z3241 63),(R Z7651 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4911 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1500,Z6151,Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z7000,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨(R u15 Z634 15),Z5192,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,Z6406,Z1786,Z1786⟩,⟨(R u63 Z2814 63),Z7163,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3767⟩,⟨⟨(R u15 Z760 15),(R (R Z5647 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,Z6616,Z1977,Z1977⟩,⟨(R Z3093 u52 52),(R Z7296 u83 83),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1295 26),(R Z6012 u68 68),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2256,(R Z6877 u68 68),Z2256,Z2256⟩,⟨(R u127 Z3260 127),Z7696,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5002 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1516,(R Z6184 u82 82),Z1516,Z1516⟩,⟨(R u49 Z2551 49),(R Z7048 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3538⟩,⟨⟨Z694,(R Z5376 u86 86),Z694,Z694⟩,⟨Z1818,(R Z6472 u92 92),Z1818,Z1818⟩,⟨(R u116 Z2896 116),(R Z7192 u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3858⟩,⟨⟨(R Z887 u20 20),Z5730,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z2036 40),Z6682,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3151 127),(R Z7423 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z6080,Z1355,Z1355⟩,⟨Z2319,(R Z6911 u82 82),Z2319,Z2319⟩,⟨(R Z3316 u112 112),Z7758,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5041 u76 76) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6216 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u84 Z2693 84) 116),Z7101,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,Z3619⟩,⟨⟨Z719,(R (R (R Z5414 u48 48) u86 86) u112 112),Z719,Z719⟩,⟨Z1871,Z6528,Z1871,Z1871⟩,⟨Z2961,(R Z7226 u82 82),Z2961,Z2961⟩,Z3882⟩,⟨⟨Z1075,(R (R Z5784 u48 48) u112 112),Z1075,Z1075⟩,⟨(R Z2131 u106 106),(R Z6720 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3198,Z7463,Z3198,Z3198⟩,(R (R Z4354 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4534,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1181 u83 83),Z5861,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2153,(R (R Z6762 u68 68) u82 82),Z2153,Z2153⟩,⟨Z3224,(R Z7634 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1470,(R Z6124 u92 92),Z1470,Z1470⟩,⟨(R u102 Z2383 102),(R Z6972 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3397,Z7842,Z3397,Z3397⟩⟩,⟨⟨Z581,(R Z5150 u106 106),Z581,Z581⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6320,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2768,Z7127,Z2768,Z2768⟩,Z3691⟩,⟨⟨(R u79 Z747 79),Z5600,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1959 102),Z6587,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3045 127),(R Z7263 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1280,(R Z5959 u68 68),Z1280,Z1280⟩,⟨Z2236,(R (R Z6827 u68 68) u92 92),Z2236,Z2236⟩,⟨(R u127 Z3248 127),(R Z7662 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4920 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1504,Z6156,Z1504,Z1504⟩,⟨(R u113 Z2533 113),Z7027,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3489⟩,⟨⟨(R u79 Z648 79),(R (R Z5345 u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,Z6428,Z1796,Z1796⟩,⟨(R u127 Z2837 127),Z7169,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3813⟩,⟨⟨(R u15 Z766 15),Z5662,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1983 40),Z6627,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z3097 u52 52),(R (R Z7332 u83 83) u92 92),(R Z3097 u52 52),(R Z3097 u52 52)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z4716 u48 48) u112 112),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u26 Z1299 26),(R Z6027 u68 68),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2276,(R Z6889 u92 92),Z2276,Z2276⟩,⟨(R u63 Z3265 63),Z7726,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5009 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1520,(R Z6191 u82 82),Z1520,Z1520⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7056 u83 83) u92 92),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3575⟩,⟨⟨Z702,(R Z5381 u86 86),Z702,Z702⟩,⟨(R u40 Z1823 40),(R Z6480 u92 92),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2920 49),(R Z7197 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩,⟨⟨(R Z941 u20 20),(R (R Z5739 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),Z6687,(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨(R u127 Z3162 127),(R Z7430 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4274 u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4764 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1383,Z6088,Z1383,Z1383⟩,⟨Z2339,(R Z6916 u82 82),Z2339,Z2339⟩,⟨Z3320,Z7765,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z5052 u48 48) u76 76) u112 112),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6226 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),(R Z7107 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3635⟩,⟨⟨Z723,(R (R Z5450 u48 48) u112 112),Z723,Z723⟩,⟨(R Z1894 u38 38),Z6535,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u26 Z2978 26),(R (R Z7230 u82 82) u92 92),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3895⟩,⟨⟨Z1084,(R (R Z5824 u48 48) u112 112),Z1084,Z1084⟩,⟨Z2137,(R (R Z6731 u68 68) u82 82),Z2137,Z2137⟩,⟨Z3202,Z7485,Z3202,Z3202⟩,(R Z4444 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4544,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1218 88),Z5866,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,(R Z6785 u68 68),Z2189,Z2189⟩,⟨Z3228,(R Z7639 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4894 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1481,Z6130,Z1481,Z1481⟩,⟨Z2401,Z6982,Z2401,Z2401⟩,Z3434⟩,⟨⟨Z588,(R Z5175 u106 106),Z588,Z588⟩,⟨Z1712,Z6335,Z1712,Z1712⟩,⟨Z2781,Z7136,Z2781,Z2781⟩,Z3719⟩,⟨⟨(R u79 Z751 79),Z5606,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1969 102),Z6597,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3056 127),(R Z7281 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4678 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1286 u90 90),(R (R Z5982 u68 68) u92 92),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,(R Z6838 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3252 127),(R Z7677 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z406,(R (R (R Z4962 u48 48) u76 76) u112 112),Z406,Z406⟩,⟨Z1508,Z6167,Z1508,Z1508⟩,⟨(R u113 Z2537 113),Z7033,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨(R u79 Z659 79),(R (R Z5356 u86 86) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1800,Z6434,Z1800,Z1800⟩,⟨(R u127 Z2849 127),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3827⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5689 u48 48) u106 106) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2016,Z6658,Z2016,Z2016⟩,⟨Z3109,(R (R Z7342 u83 83) u92 92),Z3109,Z3109⟩,Z4146⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4726,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u26 Z1303 26),Z6044,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6900,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3271 63),Z7736,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u26 Z462 26),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1542,(R Z6196 u82 82),Z1542,Z1542⟩,⟨(R u116 Z2678 116),(R Z7070 u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3594⟩,⟨⟨Z709,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z709,Z709⟩,⟨(R u40 Z1831 40),(R Z6491 u92 92),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2943 113),(R (R Z7215 u82 82) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3873⟩,⟨⟨Z1048,Z5750,Z1048,Z1048⟩,⟨Z2107,Z6699,Z2107,Z2107⟩,⟨(R u127 Z3166 127),Z7436,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4797 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z6102 u82 82),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2345,(R Z6930 u83 83),Z2345,Z2345⟩,⟨Z3328,Z7789,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z525 15),(R Z5077 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1628 u24 24),(R Z6231 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2732 113),(R Z7112 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩,⟨⟨(R u15 Z730 15),(R (R Z5484 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1900 102),Z6548,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2986,(R (R Z7237 u82 82) u92 92),Z2986,Z2986⟩,Z3978⟩,⟨⟨Z1094,(R (R Z5833 u48 48) u112 112),Z1094,Z1094⟩,⟨Z2141,(R Z6737 u68 68),Z2141,Z2141⟩,⟨Z3210,(R Z7573 u92 92),Z3210,Z3210⟩,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4498 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1129,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1129,Z1129⟩,⟨Z2146,(R (R Z6749 u68 68) u82 82),Z2146,Z2146⟩,⟨Z3216,Z7587,Z3216,Z3216⟩⟩,⟨⟨Z275,(R (R Z4845 u48 48) u112 112),Z275,Z275⟩,⟨Z1401,Z6110,Z1401,Z1401⟩,⟨Z2358,Z6941,Z2358,Z2358⟩,⟨Z3359,Z7807,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5098 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1647 88),(R Z6290 u83 83),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2744 113),Z7118,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨(R u15 Z739 15),(R (R Z5499 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1911,Z6563,Z1911,Z1911⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),(R Z7247 u82 82),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4576 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5907 u92 92),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2218,(R (R Z6818 u68 68) u92 92),Z2218,Z2218⟩,⟨(R u63 Z3237 63),(R Z7647 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4903,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1496,Z6147,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6995,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3455⟩,⟨⟨(R u15 Z621 15),(R (R Z5188 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1737 u38 38),Z6348,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2806,Z7158,Z2806,Z2806⟩,Z3756⟩,⟨⟨(R u79 Z757 79),(R Z5636 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6611,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z3068,(R Z7289 u82 82),Z3068,Z3068⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨Z88,Z4698,Z88,Z88⟩,⟨(R u26 Z1292 26),(R Z6007 u68 68),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2250,(R Z6852 u68 68),Z2250,Z2250⟩,⟨(R u127 Z3257 127),(R Z7687 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4988 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1513 26),(R Z6175 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2548 49),(R Z7042 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3527⟩,⟨⟨Z689,(R Z5371 u86 86),Z689,Z689⟩,⟨Z1814,(R Z6450 u92 92),Z1814,Z1814⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7189 u82 82),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5713 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2027 u104 104),Z6672,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3127 63),Z7412,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4176 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4740 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1308 26),Z6067,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2304,(R Z6906 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3295 127),Z7754,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6212 u82 82),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u116 Z2690 116),Z7081,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3616⟩,⟨⟨Z716,(R (R (R Z5408 u48 48) u86 86) u112 112),Z716,Z716⟩,⟨(R u116 Z1852 116),Z6514,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2955 113),(R Z7222 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3879⟩,⟨⟨(R Z1071 u86 86),(R (R Z5775 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2125,(R (R Z6714 u68 68) u82 82),Z2125,Z2125⟩,⟨Z3195,Z7451,Z3195,Z3195⟩,(R Z4308 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1159 88),(R (R Z5857 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2150,(R (R Z6754 u68 68) u82 82),Z2150,Z2150⟩,⟨Z3221,Z7626,Z3221,Z3221⟩⟩,⟨⟨(R u102 Z286 102),(R Z4861 u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1410 26),Z6120,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2373 u38 38),(R Z6959 u92 92),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3378,Z7835,Z3378,Z3378⟩⟩,⟨⟨Z573,(R Z5141 u106 106),Z573,Z573⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6304 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2757,Z7123,Z2757,Z2757⟩,Z3684⟩,⟨⟨(R u79 Z744 79),Z5506,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1956 102),Z6580,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z3025 63),(R Z7255 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4636 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1273,Z5939,Z1273,Z1273⟩,⟨Z2229,(R (R Z6823 u68 68) u92 92),Z2229,Z2229⟩,⟨(R u63 Z3242 63),(R Z7655 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z349,(R (R (R Z4917 u48 48) u76 76) u112 112),Z349,Z349⟩,⟨(R u26 Z1501 26),Z6152,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2530 113),Z7007,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3462⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,Z6408,Z1787,Z1787⟩,⟨(R u63 Z2815 63),Z7165,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩,⟨⟨(R u15 Z761 15),(R (R Z5648 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1978 40),Z6622,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3094,(R Z7305 u83 83),Z3094,Z3094⟩,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4710 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1296 26),(R Z6015 u68 68),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2257,(R Z6880 u68 68),Z2257,Z2257⟩,⟨(R u127 Z3261 127),Z7722,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5004 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1517 26),(R (R Z6186 u82 82) u92 92),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2594,(R Z7049 u82 82),Z2594,Z2594⟩,Z3540⟩,⟨⟨Z695,(R Z5377 u86 86),Z695,Z695⟩,⟨(R u40 Z1819 40),(R Z6474 u92 92),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z7193 u82 82),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,Z3860⟩,⟨⟨Z935,Z5731,Z935,Z935⟩,⟨(R u40 Z2037 40),Z6683,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3152 127),(R Z7424 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4749 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1362,Z6082,Z1362,Z1362⟩,⟨Z2326,(R Z6912 u82 82),Z2326,Z2326⟩,⟨Z3317,Z7759,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z5043 u48 48) u76 76) u112 112),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6218 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R Z2694 u114 114) 116),Z7102,(R u116 (R Z2694 u114 114) 116),(R u116 (R Z2694 u114 114) 116)⟩,Z3620⟩,⟨⟨Z720,(R Z5417 u86 86),Z720,Z720⟩,⟨Z1886,Z6530,Z1886,Z1886⟩,⟨Z2965,(R (R Z7227 u82 82) u92 92),Z2965,Z2965⟩,Z3884⟩,⟨⟨Z1081,(R (R Z5785 u48 48) u112 112),Z1081,Z1081⟩,⟨(R Z2133 u106 106),(R Z6721 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3199,Z7467,Z3199,Z3199⟩,(R (R Z4356 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4538 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5863 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2154,(R (R Z6763 u68 68) u82 82),Z2154,Z2154⟩,⟨Z3225,(R Z7635 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z308 15),(R Z4888 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1471,Z6126,Z1471,Z1471⟩,⟨Z2384,(R Z6977 u92 92),Z2384,Z2384⟩,⟨Z3412,Z7845,Z3412,Z3412⟩⟩,⟨⟨Z583,(R (R Z5153 u48 48) u112 112),Z583,Z583⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6328,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),Z7131,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3696⟩,⟨⟨(R u79 Z748 79),(R Z5601 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1960 102),Z6588,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z3049 127),(R Z7267 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4035 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1282 u90 90),(R Z5960 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2237,(R (R Z6828 u68 68) u92 92),Z2237,Z2237⟩,⟨(R u127 Z3249 127),(R Z7666 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4942 u76 76) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u26 Z1505 26),Z6162,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2534 113),Z7029,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3491⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1797,Z6430,Z1797,Z1797⟩,⟨(R u127 Z2840 127),Z7172,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3814⟩,⟨⟨(R u79 Z786 79),(R (R Z5668 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1989,Z6628,Z1989,Z1989⟩,⟨(R u116 Z3099 116),(R (R Z7333 u83 83) u92 92),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨Z146,(R (R Z4718 u48 48) u112 112),Z146,Z146⟩,⟨(R u26 Z1300 26),Z6030,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6890,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),Z7728,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5010 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1529,(R Z6192 u82 82),Z1529,Z1529⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7057 u83 83),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3589⟩,⟨⟨Z704,(R (R (R Z5393 u48 48) u86 86) u112 112),Z704,Z704⟩,⟨(R u40 Z1825 40),(R Z6486 u92 92),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2921 49),(R Z7198 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩,⟨⟨Z1023,(R (R Z5743 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u40 (R Z2053 u38 38) 40),Z6688,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u127 Z3163 127),(R Z7432 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4788 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1388 u83 83) u92 92),Z6094,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2342,(R Z6917 u83 83),Z2342,Z2342⟩,⟨Z3321,Z7768,Z3321,Z3321⟩⟩,⟨⟨Z512,(R (R (R Z5053 u48 48) u76 76) u112 112),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6227 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7108 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩,⟨⟨(R u15 Z726 15),(R (R Z5460 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1896 u38 38),Z6536,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u26 Z2981 26),(R (R Z7233 u82 82) u92 92),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z3911 u86 86)⟩,⟨⟨Z1085,Z5827,Z1085,Z1085⟩,⟨Z2138,(R Z6733 u68 68),Z2138,Z2138⟩,⟨Z3203,Z7488,Z3203,Z3203⟩,(R (R Z4454 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5869 u48 48) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2191,(R Z6788 u68 68),Z2191,Z2191⟩,⟨Z3229,(R Z7641 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4898 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1482,Z6132,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6987,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3437⟩,⟨⟨Z589,(R Z5176 u106 106),Z589,Z589⟩,⟨(R Z1733 u38 38),Z6336,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u102 Z2782 102),Z7140,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3735⟩,⟨⟨(R u79 Z752 79),(R (R Z5613 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1970 102),Z6599,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3057 127),(R Z7282 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4680 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1287,(R (R Z5984 u68 68) u92 92),Z1287,Z1287⟩,⟨Z2242,(R Z6839 u68 68),Z2242,Z2242⟩,⟨(R u127 Z3253 127),(R Z7680 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4980 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1509,Z6168,Z1509,Z1509⟩,⟨(R u113 Z2538 113),Z7036,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3500⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,Z6436,Z1808,Z1808⟩,⟨(R u127 Z2850 127),(R (R Z7177 u82 82) u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3828⟩,⟨⟨Z811,(R Z5692 u106 106),Z811,Z811⟩,⟨Z2019,Z6659,Z2019,Z2019⟩,⟨(R u116 Z3111 116),(R Z7351 u83 83),(R u116 Z3111 116),(R u116 Z3111 116)⟩,Z4158⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4730,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1304 26),Z6050,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z6901 u82 82) u83 83),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3273 63),Z7737,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z5029 u76 76) u106 106),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6198 u82 82),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u116 (R u84 Z2680 84) 116),Z7071,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,Z3595⟩,⟨⟨Z710,(R (R Z5401 u86 86) u106 106),Z710,Z710⟩,⟨Z1833,(R Z6492 u92 92),Z1833,Z1833⟩,⟨(R u113 Z2946 113),(R Z7216 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩,⟨⟨Z1049,Z5751,Z1049,Z1049⟩,⟨Z2108,Z6700,Z2108,Z2108⟩,⟨Z3175,Z7439,Z3175,Z3175⟩,(R (R (R Z4298 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4809 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1395 26),(R Z6103 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2347,(R Z6934 u92 92),Z2347,Z2347⟩,⟨Z3351,Z7790,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z530 15),(R Z5078 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1629,(R Z6232 u82 82),Z1629,Z1629⟩,⟨(R u113 Z2733 113),(R Z7113 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3644⟩,⟨⟨(R u15 Z731 15),(R Z5489 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1901 102),Z6551,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2992,(R Z7238 u82 82),Z2992,Z2992⟩,Z3979⟩,⟨⟨Z1095,(R (R Z5834 u48 48) u112 112),Z1095,Z1095⟩,⟨Z2142,(R Z6738 u68 68),Z2142,Z2142⟩,⟨Z3212,(R Z7574 u92 92),Z3212,Z3212⟩,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4500 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1141,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1141,Z1141⟩,⟨Z2147,(R (R Z6751 u68 68) u82 82),Z2147,Z2147⟩,⟨Z3218,Z7596,Z3218,Z3218⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4855 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1404,Z6111,Z1404,Z1404⟩,⟨Z2367,Z6942,Z2367,Z2367⟩,⟨Z3372,Z7811,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5123 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1652 88),(R Z6292 u83 83),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2745 113),Z7119,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩,⟨⟨(R u15 Z741 15),(R (R Z5503 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1913,Z6567,Z1913,Z1913⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),(R Z7251 u82 82),(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩,Z4008⟩⟩,⟨⟨⟨Z35,(R Z4624 u106 106),Z35,Z35⟩,⟨Z1235,Z5915,Z1235,Z1235⟩,⟨Z2219,(R (R Z6819 u68 68) u92 92),Z2219,Z2219⟩,⟨(R u63 Z3238 63),(R Z7648 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4905 u76 76) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1497,Z6148,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6996,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3456⟩,⟨⟨(R u15 Z622 15),(R (R Z5189 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1751 102),(R Z6402 u92 92),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u63 Z2808 63),Z7159,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3763⟩,⟨⟨Z758,(R (R Z5639 u48 48) u112 112),Z758,Z758⟩,⟨(R u102 Z1975 102),Z6612,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3071,(R Z7292 u82 82),Z3071,Z3071⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4702,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1293 26),(R Z6008 u68 68),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2251,(R Z6854 u68 68),Z2251,Z2251⟩,⟨(R u127 Z3258 127),Z7693,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4989 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1514,(R Z6176 u82 82),Z1514,Z1514⟩,⟨(R u49 Z2549 49),(R Z7043 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3528⟩,⟨⟨Z690,(R Z5372 u86 86),Z690,Z690⟩,⟨Z1815,(R Z6452 u92 92),Z1815,Z1815⟩,⟨(R u116 Z2886 116),(R (R Z7190 u82 82) u92 92),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5716,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),Z6674,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3128 63),Z7415,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4741 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z6072,Z1341,Z1341⟩,⟨Z2312,(R Z6907 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3297 127),Z7755,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z481,(R (R Z5039 u76 76) u106 106),Z481,Z481⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6214 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z7095 u92 92),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,Z3617⟩,⟨⟨Z717,(R (R (R Z5412 u48 48) u86 86) u112 112),Z717,Z717⟩,⟨(R u116 Z1858 116),Z6519,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2956 113),(R Z7223 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3880⟩,⟨⟨(R Z1072 u86 86),(R (R Z5779 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2128,(R Z6716 u68 68),Z2128,Z2128⟩,⟨Z3196,Z7453,Z3196,Z3196⟩,(R Z4310 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1165 88),(R (R Z5858 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2151,(R (R Z6755 u68 68) u82 82),Z2151,Z2151⟩,⟨Z3222,Z7632,Z3222,Z3222⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4864 u48 48) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1413,(R Z6122 u92 92),Z1413,Z1413⟩,⟨(R (R Z2374 u38 38) u48 48),Z6970,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3380,Z7836,Z3380,Z3380⟩⟩,⟨⟨Z579,(R (R Z5144 u48 48) u112 112),Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6307,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2762,Z7124,Z2762,Z2762⟩,Z3689⟩,⟨⟨(R u79 Z745 79),(R Z5591 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1957 102),Z6583,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3031 63),(R Z7256 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4648,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1274,(R Z5955 u68 68),Z1274,Z1274⟩,⟨Z2230,(R (R Z6824 u68 68) u92 92),Z2230,Z2230⟩,⟨(R u63 Z3244 63),(R Z7658 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z353,(R Z4918 u76 76),Z353,Z353⟩,⟨Z1502,Z6154,Z1502,Z1502⟩,⟨(R u113 Z2531 113),Z7022,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨(R u79 Z646 79),(R Z5341 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z6410,Z1788,Z1788⟩,⟨(R u63 Z2826 63),Z7166,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3774⟩,⟨⟨(R u15 Z763 15),Z5650,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1980 40),Z6624,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z3095 u52 52),(R (R Z7320 u83 83) u92 92),(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4712 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1297 26),(R Z6016 u68 68),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2258,(R Z6884 u82 82),Z2258,Z2258⟩,⟨(R u127 Z3262 127),Z7723,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5005 u76 76) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1518 26),(R (R Z6188 u82 82) u92 92),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2610 49),(R Z7051 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3543⟩,⟨⟨Z696,(R (R (R Z5378 u48 48) u86 86) u112 112),Z696,Z696⟩,⟨Z1820,(R Z6476 u92 92),Z1820,Z1820⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z7194 u82 82),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3861⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5734 u48 48) u106 106) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z2040 40),Z6684,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3153 127),(R Z7426 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4750 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,Z6083,Z1364,Z1364⟩,⟨Z2329,(R Z6913 u82 82),Z2329,Z2329⟩,⟨Z3318,Z7761,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z5047 u48 48) u76 76) u112 112),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6219 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,Z7103,Z2700,Z2700⟩,Z3632⟩,⟨⟨Z721,(R Z5436 u106 106),Z721,Z721⟩,⟨(R Z1892 u38 38),Z6531,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u26 Z2972 26),(R (R Z7228 u82 82) u92 92),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3885⟩,⟨⟨Z1082,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1082,Z1082⟩,⟨(R Z2134 u106 106),(R Z6726 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3200,Z7481,Z3200,Z3200⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4540 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5864 u48 48) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2155,(R (R Z6781 u68 68) u92 92),Z2155,Z2155⟩,⟨Z3226,(R Z7637 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4890 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1478,Z6127,Z1478,Z1478⟩,⟨(R u102 Z2394 102),(R Z6980 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3432,Z7848,Z3432,Z3432⟩⟩,⟨⟨Z585,(R (R Z5168 u48 48) u112 112),Z585,Z585⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6330,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2776 u38 38),Z7132,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3697⟩,⟨⟨(R u79 Z749 79),(R (R Z5604 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1967 102),Z6594,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3050 127),(R Z7278 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4664 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1283 u90 90),(R (R Z5962 u68 68) u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2238,(R Z6834 u68 68),Z2238,Z2238⟩,⟨(R u127 Z3250 127),(R Z7673 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u26 Z1506 26),Z6164,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2535 113),Z7030,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3495⟩,⟨⟨(R u79 Z657 79),(R Z5350 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1798,Z6431,Z1798,Z1798⟩,⟨(R u127 Z2846 127),(R (R Z7173 u82 82) u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3817⟩,⟨⟨(R u79 Z787 79),(R (R Z5683 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2003,Z6655,Z2003,Z2003⟩,⟨(R u116 Z3105 116),(R (R Z7338 u83 83) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4138⟩⟩,⟨⟨⟨Z156,(R (R Z4720 u48 48) u112 112),Z156,Z156⟩,⟨(R u26 Z1301 26),(R Z6034 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6896,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3268 63),Z7729,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z455,(R Z5013 u76 76),Z455,Z455⟩,⟨Z1530,(R Z6194 u82 82),Z1530,Z1530⟩,⟨(R u113 Z2632 113),(R Z7067 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩,⟨⟨Z705,(R (R Z5397 u86 86) u106 106),Z705,Z705⟩,⟨Z1827,(R Z6488 u92 92),Z1827,Z1827⟩,⟨(R u49 Z2932 49),(R Z7200 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩,⟨⟨Z1025,(R (R Z5747 u48 48) u112 112),Z1025,Z1025⟩,⟨Z2083,Z6696,Z2083,Z2083⟩,⟨(R u127 Z3164 127),(R Z7433 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4288 u86 86) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z4791 u86 86),Z247,Z247⟩,⟨(R (R Z1389 u83 83) u92 92),Z6096,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2343,(R (R Z6920 u83 83) u92 92),Z2343,Z2343⟩,⟨Z3326,Z7775,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z518 15),(R Z5054 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,(R Z6228 u82 82),Z1606,Z1606⟩,⟨(R u113 Z2727 113),(R Z7109 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩,⟨⟨(R u15 Z727 15),Z5465,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,Z6540,Z1897,Z1897⟩,⟨(R u26 Z2983 26),(R (R Z7234 u82 82) u92 92),(R u26 Z2983 26),(R u26 Z2983 26)⟩,(R (R Z3959 u48 48) u112 112)⟩,⟨⟨Z1086,(R (R Z5828 u48 48) u112 112),Z1086,Z1086⟩,⟨Z2139,(R Z6735 u68 68),Z2139,Z2139⟩,⟨Z3208,(R Z7567 u92 92),Z3208,Z3208⟩,(R (R Z4456 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5870 u48 48) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2192,(R Z6791 u68 68),Z2192,Z2192⟩,⟨(R u63 Z3232 63),(R Z7642 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4899 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1490,Z6135,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6988,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3451⟩,⟨⟨Z590,(R (R Z5179 u48 48) u112 112),Z590,Z590⟩,⟨(R Z1734 u38 38),Z6342,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u102 Z2787 102),Z7144,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3739⟩,⟨⟨(R u79 Z753 79),(R (R Z5628 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6600,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z3061 127),(R Z7285 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4692,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1289 26),(R Z5991 u68 68),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2244,(R Z6843 u68 68),Z2244,Z2244⟩,⟨(R u127 Z3254 127),(R Z7681 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4981 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1510,(R (R Z6170 u82 82) u83 83),Z1510,Z1510⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z7038 u82 82),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3505⟩,⟨⟨Z669,(R Z5362 u86 86),Z669,Z669⟩,⟨Z1809,Z6442,Z1809,Z1809⟩,⟨(R u127 Z2852 127),(R (R Z7183 u82 82) u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5694 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2022,Z6660,Z2022,Z2022⟩,⟨(R u116 Z3114 116),(R Z7352 u83 83),(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4170⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4733 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u26 Z1305 26),(R Z6054 u92 92),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,(R Z6902 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3291 127),Z7740,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6202 u82 82),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u116 Z2681 116),Z7077,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3613⟩,⟨⟨Z711,(R (R Z5402 u86 86) u106 106),Z711,Z711⟩,⟨(R u40 Z1836 40),Z6495,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2947 113),(R Z7217 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩,⟨⟨Z1063,(R (R Z5764 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2109,Z6711,Z2109,Z2109⟩,⟨Z3177,Z7440,Z3177,Z3177⟩,(R (R (R Z4300 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4827,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1397 26),(R Z6104 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2348,Z6935,Z2348,Z2348⟩,⟨Z3352,Z7793,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5081 u86 86) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1630 u24 24),(R Z6242 u83 83),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),(R Z7114 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3645⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1905 102),Z6552,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z7243 u82 82),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,(R Z3986 u86 86)⟩,⟨⟨Z1096,Z5837,Z1096,Z1096⟩,⟨Z2143,(R Z6743 u68 68),Z2143,Z2143⟩,⟨Z3213,(R Z7576 u92 92),Z3213,Z3213⟩,Z4484⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25642 ok25642)
