import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 8560118010396182773810) (lf 57349)) (node (lf 6509830173) (lf 131951596797976) (lf 6509830173) (lf 6509830173)) (node (lf 15638012103) (lf 1008926176720978010) (lf 15638012103) (lf 15638012103)) (node (lf 13429788193594314408036) (lf 1062977068226936936) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268778631) (lf 3539327) (lf 8707773038774536716358) (lf 10268778631)) (node (lf 102816082649227) (lf 10469605404) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429357200) (lf 1062954524547579912) (lf 131956429357200) (lf 131956429357200)) (node (lf 16644980964) (lf 738667307118788620) (lf 16644980964) (lf 16644980964))) (node (node (lf 1224996691971768328) (lf 14362632278) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 123157516910646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 860280998322323492) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 990882084149297172) (lf 1007727) (lf 1007727))) (node (node (lf 1946378259) (lf 8264825971336519286800) (lf 1946378259) (lf 1946378259)) (node (lf 106115557187741) (lf 1080963973643681844) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 909832140437930040) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 7748434241857140441124) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3293529) (lf 8707854092572713254962) (lf 1204363)) (node (lf 15101075617) (lf 7084369463003828371480) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 8265123242996786741326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 828737101985120264) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 10939990040) (lf 5033517067) (lf 5033517067)) (node (lf 16040452267) (lf 8855274910680699322396) (lf 16040452267) (lf 16040452267)) (node (lf 5570600981) (lf 891789698409218060) (lf 5570600981) (lf 5570600981)) (node (lf 9150697582724241866934) (lf 8117306059743079727116) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 10939367476) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 119859653066816) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 1004418176631062564) (lf 8389369885) (lf 8389369885)) (node (lf 1958111) (lf 882803388063301652) (lf 1958111) (lf 1958111))) (node (node (lf 18143888187405) (lf 131951059927056) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 119852807847988) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 891820491177246788) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 8560136017098110894116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 8707854095871248138296) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 9150449835259330035736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551661581) (lf 74773166194696) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 7231889363602151653384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42333143932933) (lf 1008913529116033048) (lf 42333143932933) (lf 42333143932933)) (node (lf 32439284441139) (lf 7896134290838605381660) (lf 32439284441139) (lf 32439284441139)) (node (lf 794711) (lf 105014769303572) (lf 794711) (lf 794711)) (node (lf 16980599003) (lf 7231970430594467725324) (lf 16980599003) (lf 16980599003))) (node (node (lf 3557007381) (lf 131954818441328) (lf 3557007381) (lf 3557007381)) (node (lf 136902151184537) (lf 15033172044) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843423) (lf 1004423674323501094) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 891816085010481172) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719763613) (lf 963880281084444688) (lf 121508719763613) (lf 121508719763613)) (node (lf 581699) (lf 7600923351756606799930) (lf 581699) (lf 581699)) (node (lf 1621361843598311524) (lf 1062972120760156228) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440943) (lf 6936777503711955402790) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 8707908141265799938108) (lf 13355786375)) (node (lf 1908903) (lf 9298086838244058185752) (lf 1908903) (lf 1908903)) (node (lf 131405532717199) (lf 882780300131205128) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332403) (lf 7231970428395444469768) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301985295) (lf 1080971123422527516) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 12482723892) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 122608834625556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599021) (lf 7748542315054057996300) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429905047) (lf 1080981571400237142) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 138553095848026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 882803389875388466) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 990907372917112852) (lf 3482023) (lf 3482023))) (node (node (lf 1319055) (lf 7600761203478323494936) (lf 1319055) (lf 1319055)) (node (lf 12027664488512300269574) (lf 9150566950839874437184) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 1044946177043005514) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 8707908129171172032550) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 7453367409167124955186) (lf 155655)) (node (lf 4362346513) (lf 8264925054926368129048) (lf 4362346513) (lf 4362346513)) (node (lf 13490495625) (lf 1135043458961997944) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314358860) (lf 6567671468958578475016) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 110511187370117) (lf 878287698908119056) (lf 8707809069770579001418) (lf 110511187370117)) (node (lf 837765199679471754) (lf 123155772080156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026216531) (lf 76972189450252) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 846753699786293260) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187983) (lf 15033720928) (lf 1187983) (lf 1187983)) (node (lf 135802102669479) (lf 105565599039546) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 1004403882979688484) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 828753594659684372) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 7084252365015470014480) (lf 6107389979) (lf 6107389979)) (node (lf 105565801365660) (lf 109964048203828) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693605) (lf 1044940129259290680) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 6936804524210208047140) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3490139) (lf 8560136028093227171896) (lf 1597587)) (node (lf 319523) (lf 8264961083723387158552) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 8265123247394833252438) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 945830694041583624) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 878301993096364056) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 9150449837458353291292) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241689621) (lf 945860934504169484) (lf 6241689621) (lf 6241689621)) (node (lf 16712130793) (lf 6789149493632830849036) (lf 16712130793) (lf 16712130793))) (node (node (lf 82814444134824463330082835) (lf 123156241842228) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023605) (lf 138551351017536) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766813) (lf 1044940127917113380) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 990889780730806292) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569877) (lf 819734300642934800) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 1008923970718318644) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 909834883244310596) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 8117450188125295378468) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 7748515319844572790844) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 963880281621315608) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124504285601153036) (lf 1004392885984198664) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1974511) (lf 7453286321284087955464) (lf 1974511) (lf 1974511))) (node (node (lf 9887797112474236461066) (lf 1135014318682636312) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 63225878470707) (lf 9298167905236374257692) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510272537) (lf 97862910623764) (lf 6510272537) (lf 6510272537)) (node (lf 16846250203) (lf 8117414146134136815628) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 119859854393420) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 117661569302606) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 891817740988891178) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 1044938474622779412) (lf 17248952545) (lf 17248952545))) (node (node (lf 990895282853224602) (lf 1008885487811264528) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630403) (lf 109964048302144) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 945864786217418822) (lf 16712016103) (lf 16712016103)) (node (lf 3227955) (lf 8707664934791293583398) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 8707755023276515573828) (lf 13355901063)) (node (lf 1351817) (lf 9298122867041077215256) (lf 1351817) (lf 1351817)) (node (lf 13893181585) (lf 909832137216704520) (lf 13893181585) (lf 13893181585)) (node (lf 1990867) (lf 8117414143935113560072) (lf 1990867) (lf 1990867))) (node (node (lf 13892706443) (lf 1335348) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286629) (lf 13825065012) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139083) (lf 115461539381268) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050861) (lf 8117513225325939146764) (lf 17249050861) (lf 17249050861))) (node (node (lf 31337759285257) (lf 1080983770423492698) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 136355548954736) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 909832140035276850) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 1062977062656868372) (lf 3227913) (lf 3227913))) (node (node (lf 1269903) (lf 9150287705672744402968) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 117661166649420) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 1062972121162809418) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 6936804527508742930474) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 7453376416366379712562) (lf 1138821)) (node (lf 10805813393) (lf 83567984410648) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 981902372551442508) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 7453115184498247565320) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13490069641) (lf 927848735286345744) (lf 8707908158857985982556) (lf 13490069641)) (node (lf 8633913991695749628042) (lf 819740897712701468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 860280996711710732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 945832893064839180) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 16644333688) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 119859250413626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 882795693293994020) (lf 6510321741) (lf 6510321741)) (node (lf 2105535) (lf 1044926379994693652) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 102264245534736) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 1080969471201902644) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638241477) (lf 891817742196850748) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 8117396144929766834212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 7748515317645549535288) (lf 1409359877)) (node (lf 1368227) (lf 9297996766251510611992) (lf 1368227) (lf 1368227)) (node (lf 51132458688581) (lf 8855446081551400173658) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 6936714436824497684488) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 109964250251288) (lf 13624369291) (lf 13624369291)) (node (lf 1974447) (lf 981894680399265820) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 1044912086343999500) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712016057) (lf 6936777489418304241676) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161240211) (lf 1116999922186387510) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 14631370842) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520860) (lf 860288695038050342) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034785) (lf 882806686598234132) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 7084387473004291375120) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 1135030259721961524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 1004418178778546244) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 8707755005684329529380) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3342701) (lf 7453376421863937851452) (lf 1105927)) (node (lf 11745419399) (lf 927825091357147160) (lf 11745419399) (lf 11745419399)) (node (lf 12322920488879339913230) (lf 801715506838388744) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974509) (lf 6936804508817045258248) (lf 1974509) (lf 1974509))) (node (node (lf 702640716170477700) (lf 89620667072540) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619585683) (lf 13423198254) (lf 102816619585683) (lf 102816619585683)) (node (lf 991257) (lf 122607894986772) (lf 991257) (lf 991257)) (node (lf 2072701) (lf 7453367388276404027404) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 963883583041880142) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 136353267253326) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 1044940128319766570) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 990899676335603732) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 9150548910053085855760) (lf 270363) (lf 270363)) (node (lf 11953940561512599404548) (lf 963875879145537600) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241481) (lf 1004423676470984774) (lf 15638241481) (lf 15638241481)) (node (lf 3424567) (lf 7231970444888118886438) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3506557) (lf 8707773037675025088580) (lf 13745036271623)) (node (lf 1908873) (lf 9150593950447406153752) (lf 1908873) (lf 1908873)) (node (lf 15101141137) (lf 945830694914506760) (lf 15101141137) (lf 15101141137)) (node (lf 16846315731) (lf 8117450172732132589576) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 12483584058) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363464596172608782372) (lf 16643981364) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9224371956933029675210) (lf 120952655151124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980484317) (lf 8707908114877520871436) (lf 16980484317) (lf 16980484317))) (node (node (lf 101715094462601) (lf 1135030264486920288) (lf 101715094462601) (lf 101715094462601)) (node (lf 33539064504349) (lf 1008916279371497518) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 1004423675128807474) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 6936741473815424745508) (lf 3178765) (lf 3178765))) (node (node (lf 1564823) (lf 102264782405656) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 138551887888460) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 1044957723190165586) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 8117450191423830261802) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 8560199075189475590194) (lf 1138823)) (node (lf 12953329817) (lf 1008889885857579032) (lf 12953329817) (lf 12953329817)) (node (lf 99740291233317385855918146) (lf 1080987063388209228) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 738665108095533064) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 1116999919636250640) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 981870486713958428) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 680005) (lf 882810539720867852) (lf 680005) (lf 680005)) (node (lf 16577880247) (lf 6789140486433576091660) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319057) (lf 927848737299611694) (lf 1319057) (lf 1319057)) (node (lf 1515577) (lf 13423345728) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 909832139095752740) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056383) (lf 846770192460890132) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 113259361976336) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 119860189937716) (lf 516155) (lf 516155)) (node (lf 1876165) (lf 990896933999181884) (lf 1876165) (lf 1876165)) (node (lf 3440927) (lf 7305757420083579682852) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 8117477220718175928376) (lf 2483134469)) (node (lf 1315079680977813508) (lf 7896071238244798824472) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 51132458688525) (lf 860264503768612872) (lf 51132458688525) (lf 51132458688525)) (node (lf 70926084186217) (lf 8707601867903835865096) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559947) (lf 963859940656201752) (lf 15944059559947) (lf 15944059559947)) (node (lf 1974417) (lf 927827290380402716) (lf 1974417) (lf 1974417)) (node (lf 999917328870719638) (lf 90166329114644) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 7453313345080875483148) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946329107) (lf 13423108172) (lf 1946329107) (lf 1946329107)) (node (lf 16711622839) (lf 16913072252) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 1004410480183771174) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 990893079265738772) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572230797) (lf 8265006115321614434320) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 8265006136212335362102) (lf 12953526433) (lf 12953526433)) (node (lf 9076870068535266164902) (lf 1044942878508122180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260715) (lf 8117513238520078680100) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 8117477222917199183932) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 1080947480969445400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 860290892048072712) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 7748461248061741924360) (lf 1990771) (lf 1990771))) (node (node (lf 85771571798148) (lf 927848736091652124) (lf 85771571798148) (lf 85771571798148)) (node (lf 1089973376418857106) (lf 131953073193006) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978123) (lf 107758515421204) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227422780) (lf 8707745985290935238668) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159251) (lf 1135020368882270286) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 136353804124246) (lf 138001394393259) (lf 138001394393259)) (node (lf 827459) (lf 846774592856358962) (lf 827459) (lf 827459)) (node (lf 3293443) (lf 945866977925742612) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 6715317487938654404632) (lf 778255) (lf 778255)) (node (lf 1026930679425286276) (lf 8043744292016778559552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016073) (lf 1062958376529264710) (lf 16712016073) (lf 16712016073)) (node (lf 3277117) (lf 8117459196424061763622) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1188959098322862084) (lf 3408255) (lf 8560280149878373056580) (lf 1188959098322862084)) (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 123159128375440) (lf 1004423672310235144) (lf 123159128375440) (lf 123159128375440)) (node (lf 16980582629) (lf 8707773004689676255240) (lf 16980582629) (lf 16980582629))) (node (node (lf 10035172900632860393480) (lf 1638595) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 13423263798) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 127558314950676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 846766893925957652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101165338640520) (lf 6715299469142098378768) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311925) (lf 109963377033268) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 882806686598291512) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 6936777502612443775012) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 113259898847256) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 981902379933450326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 1044956066809110620) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227975) (lf 8707908131370195288106) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 8707691962986127622194) (lf 90117)) (node (lf 2214797329) (lf 136349643374616) (lf 2214797329) (lf 2214797329)) (node (lf 13490512009) (lf 1117012567778066522) (lf 13490512009) (lf 13490512009)) (node (lf 13429734148749317144652) (lf 1062977070374420584) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 110511187370119) (lf 1335363) (lf 8560235114981610897478) (lf 110511187370119)) (node (lf 129205167055019) (lf 113260167282716) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 1062924286098661384) (lf 1728595) (lf 1728595)) (node (lf 16913416420) (lf 747674506507747340) (lf 16913416420) (lf 16913416420))) (node (node (lf 9731956877) (lf 14362894422) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 860285396368900132) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 1044925280483049492) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 9150269686876188377104) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472891) (lf 1116992771199516724) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 945860937456959544) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 8117369123332002562084) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3342681) (lf 7231970454783723536440) (lf 1335435)) (node (lf 8265006124671490523280) (lf 900819991233216536) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129207314800843) (lf 8855419053356566134862) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 846751500763037704) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 10201096216) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 900825489059872796) (lf 11745419407) (lf 11745419407)) (node (lf 761925) (lf 1004411577950584844) (lf 761925) (lf 761925)) (node (lf 2039929) (lf 8560027917512914272268) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 13086851124) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023607) (lf 123158187999296) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718491165) (lf 990896932388569124) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 891810587452260372) (lf 1958079) (lf 1958079))) (node (node (lf 51129505521677) (lf 136349106503696) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564855) (lf 123151745384500) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 891820484734795844) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 8707709969688055742500) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 8707908139066776682552) (lf 9463472261)) (node (lf 125355399856260) (lf 9298023787849274884120) (lf 125355399856260) (lf 125355399856260)) (node (lf 59929625468941) (lf 122604673466376) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194349) (lf 6936777487219280986120) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887580933094851559428) (lf 1080953530968047640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 63225610018867) (lf 8265069172313467502620) (lf 63225610018867) (lf 63225610018867)) (node (lf 991319) (lf 122606955347988) (lf 991319) (lf 991319)) (node (lf 16980598971) (lf 7305757406889440149516) (lf 16980598971) (lf 16980598971))) (node (node (lf 83417800140907063963435012) (lf 136352865214584) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622809) (lf 16107044940) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 1044940128051331110) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 909830483788398612) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730829) (lf 981894679593959440) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 8043645209526441345082) (lf 614467) (lf 614467)) (node (lf 1621361844068098150) (lf 909835989198389318) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3457327) (lf 7231925408891845099558) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 7453376426261984362564) (lf 11208351879)) (node (lf 12416508041) (lf 8265105198911463276568) (lf 12416508041) (lf 12416508041)) (node (lf 8781650092016033906830) (lf 1004410478170505224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 7305757404690416893960) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 1116999920441557020) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834789) (lf 12885426228) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439179) (lf 111063492804628) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599005) (lf 8117477196528920117260) (lf 16980599005) (lf 16980599005))) (node (node (lf 7896026202252887867526) (lf 1117010368419266646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 131956428636256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1004410480989077554) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 1044950569250865172) (lf 3383707) (lf 3383707))) (node (node (lf 1564833) (lf 8043483061248158040088) (lf 1564833) (lf 1564833)) (node (lf 12027736546106338197510) (lf 8855446067257749012544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255266891) (lf 1044957722653294666) (lf 8255266891) (lf 8255266891)) (node (lf 3473729) (lf 6936777505910978658346) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 7748515314347014651954) (lf 155659)) (node (lf 6509830161) (lf 819738698689445912) (lf 6509830161) (lf 6509830161)) (node (lf 128106595131529) (lf 963883575726948428) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 6789032397843495747592) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490004101) (lf 10939924496) (lf 8707854105766852788298) (lf 13490004101)) (node (lf 1053944579064422562) (lf 131951865233436) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227757748243) (lf 122604941901836) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147447) (lf 882782497342128140) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 15033172035) (lf 88520417976457) (lf 88520417976457)) (node (lf 100617327796375) (lf 13423296570) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 860290893927120932) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 846767993437601812) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 95667175669776) (lf 10537361555) (lf 10537361555)) (node (lf 138551351550138) (lf 105558217064500) (lf 138551351550138) (lf 138551351550138)) (node (lf 6778560549) (lf 1062954527768805432) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 7231952429390097743908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 8707709980683172020280) (lf 7158066364012550996100)) (node (lf 352291) (lf 8855256894083166552088) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 8855446079352376918102) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 990866690986377224) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 878304192119652376) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 109961632383004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1004418175020449804) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 6936723446222775697420) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 107214598144054) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 1638476) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218653) (lf 1062954526426628132) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 1044932977064558612) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 864770297587728400) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 1008926169741606964) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577798375) (lf 1004413780731969604) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 8560172045895129923620) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 8117450201319434911804) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 981894680130830360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 860278797419986952) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 7748434226463977652232) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887797112474035109892) (lf 10940022812) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 92484965266054652776169490) (lf 11677368366) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120885273) (lf 122607492284436) (lf 8120885273) (lf 8120885273)) (node (lf 16846250171) (lf 8560136003903971360780) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 123158389325900) (lf 3691175955) (lf 3691175955)) (node (lf 67623924949035) (lf 119860592590926) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695200) (lf 909832139498405930) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248821441) (lf 1062952873400696852) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414157133615939724) (lf 7896134284241535614992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 1008916280579457088) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 945864779774967878) (lf 15638257865) (lf 15638257865)) (node (lf 3277107) (lf 6936804525309719674918) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 7748542345840383574084) (lf 13356032135)) (node (lf 1908901) (lf 8265123213309972791320) (lf 1908901) (lf 1908901)) (node (lf 16175079631) (lf 909801897895477256) (lf 16175079631) (lf 16175079631)) (node (lf 1990835) (lf 8560136001704948105224) (lf 1990835) (lf 1990835))) (node (node (lf 11745222791) (lf 548916) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286613) (lf 14362001460) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 115455096930324) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050845) (lf 8707809035685718540300) (lf 17249050845) (lf 17249050845))) (node (node (lf 1677893641) (lf 1117012567442522202) (lf 1677893641) (lf 1677893641)) (node (lf 35738222026805) (lf 138554572243056) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925351) (lf 945860937054306354) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 6936723459416915230756) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 95667712540696) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 119860189937740) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726091) (lf 1004423677276291154) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 7231952432688632627242) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 7748524321546269409330) (lf 1204357)) (node (lf 12953329821) (lf 927825091356950552) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 1008923970718318668) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168874) (lf 8117197971152999383048) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13490135177) (lf 963877532305375248) (lf 13490135177) (lf 13490135177)) (node (lf 1433647) (lf 864776894657495068) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 860285394758287372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130775) (lf 990868890009632780) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 16644595832) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 123157785346106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 1004410480049553444) (lf 8389402717) (lf 8389402717)) (node (lf 2056439) (lf 1062940778772611092) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 105562780467216) (lf 12550627475) (lf 12550627475)) (node (lf 138551351550108) (lf 1116998268757737524) (lf 138551351550108) (lf 138551351550108)) (node (lf 1941733) (lf 891816086688284732) (lf 1941733) (lf 1941733)) (node (lf 3522845) (lf 8560118002699601379364) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 8117450199120411656248) (lf 2483101701)) (node (lf 1400995) (lf 900825488791437336) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 9150593986731289870426) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855513644349823500462) (lf 7231862342004387381256) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 89620398833688) (lf 13624500363) (lf 13624500363)) (node (lf 16174817455) (lf 1008916278163537948) (lf 16174817455) (lf 16174817455)) (node (lf 118211661586583) (lf 1044957718492545036) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 8117369110137863028748) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161436819) (lf 963877535123947578) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719513) (lf 15034024032) (lf 106115288719513) (lf 106115288719513)) (node (lf 138553297944732) (lf 860290894061338662) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 891813885987192852) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663780156267462668) (lf 7600923328666862616592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559225) (lf 837769591349788726) (lf 12953559225) (lf 12953559225)) (node (lf 16577781959) (lf 990899682979577924) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 8117477209723059650596) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 8560181066288524214332) (lf 2617319431)) (node (lf 15503581351) (lf 963853888912982040) (lf 15503581351) (lf 15503581351)) (node (lf 13893198023) (lf 1004400582565707784) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 7231952413996934955016) (lf 17248952553) (lf 17248952553))) (node (node (lf 79174300680324) (lf 109962102800412) (lf 79174300680324) (lf 79174300680324)) (node (lf 837769598262853778) (lf 11677564974) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120967193) (lf 105015977410580) (lf 8120967193) (lf 8120967193)) (node (lf 68726792364093) (lf 7748515293456293724172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893319) (lf 981897981551394894) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648923) (lf 138552290541646) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 1062954526829281322) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 1044942872669356052) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 8265123208911926280208) (lf 270351) (lf 270351)) (node (lf 125357748953282) (lf 1008911876090331200) (lf 125357748953282) (lf 125357748953282)) (node (lf 136905372803273) (lf 1044943978019749958) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211577) (lf 8707709970787567370278) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13745036271621) (lf 3539325) (lf 8117513256112264724548) (lf 13745036271621)) (node (lf 15637880969) (lf 9298167903037351002136) (lf 15637880969) (lf 15637880969)) (node (lf 16174882961) (lf 1004418174752014344) (lf 16174882961) (lf 16174882961)) (node (lf 16846315699) (lf 8560172030501967134728) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608782356) (lf 16912449588) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8191345281055680184474) (lf 122610311200788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980484285) (lf 747687700647411732) (lf 16980484285) (lf 16980484285))) (node (node (lf 828750302635278472) (lf 5756068777307456864272) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860085) (lf 8265069182209072152622) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 1044940128856637490) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 7453250307880231714852) (lf 3195149) (lf 3195149))) (node (node (lf 1826967) (lf 105563317338136) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 963883583377424462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 1062964968028889170) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 8560172049193664806954) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 8117513246216660074546) (lf 1204359)) (node (lf 15100813465) (lf 1080947480969248792) (lf 15100813465) (lf 15100813465)) (node (lf 99739700883462732043010058) (lf 1135030259721961548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 747672307484491784) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 1135014318145765392) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 1008892084880834588) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 679957) (lf 882782499154460684) (lf 679957) (lf 679957)) (node (lf 16577781975) (lf 6936714439023520940044) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 981891932828155950) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 12885524544) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057693) (lf 909817291058266148) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 1044928579017981972) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 117657408552976) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 123158724870196) (lf 516151) (lf 516151)) (node (lf 1876133) (lf 990895278490615868) (lf 1876133) (lf 1876133)) (node (lf 3473695) (lf 7453331372673524531236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 8560199078488010473528) (lf 4630618117)) (node (lf 1315106070263537698) (lf 8043645190834743672856) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 59928551710733) (lf 630578720997998600) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 6567788562548890320904) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626571) (lf 963877532842246168) (lf 42332338626571) (lf 42332338626571)) (node (lf 16174817425) (lf 981870486714155036) (lf 16174817425) (lf 16174817425)) (node (lf 1108007568553951382) (lf 122606552645652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 8117396131735627300876) (lf 8255135803) (lf 8255135803))) (node (node (lf 29139004497941) (lf 117661167542358) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297241) (lf 13825065036) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 891817740720455718) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 1044936275599491092) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730843) (lf 9150449830861283524624) (lf 121508719730843) (lf 121508719730843)) (node (lf 17248559289) (lf 8855301946572114755638) (lf 17248559289) (lf 17248559289)) (node (lf 1908841) (lf 1044942872669577284) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 8560280132286187012132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 8707773033276978577468) (lf 9597689991)) (node (lf 1368229) (lf 1116976278525280280) (lf 1368229) (lf 1368229)) (node (lf 13893165199) (lf 846751503112175624) (lf 13893165199) (lf 13893165199)) (node (lf 7986896979) (lf 8117396129536604045320) (lf 7986896979) (lf 7986896979))) (node (node (lf 1171471) (lf 963877533110681628) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 136351119769646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 122608700391444) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 7453376395475658784780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 981902379597906006) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 138552827412566) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 1004406082942500914) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 990902974870536212) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 7084252369413516525592) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125357547602052) (lf 8265105220901695832128) (lf 125357547602052) (lf 125357547602052)) (node (lf 9150666052579048063176) (lf 1062972120894373958) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 8707755006783841157158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496369373188) (lf 3441023) (lf 8707854102468317904964) (lf 1188963496369373188)) (node (lf 10994736881380318601250) (lf 102265050841116) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131955221397648) (lf 1044940126038065160) (lf 131955221397648) (lf 131955221397648)) (node (lf 138555110080740) (lf 8560280116893024223240) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1224988445433233416) (lf 622627) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772698647) (lf 12214435894) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 129749620613140) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 882795691481792532) (lf 1056891) (lf 1056891))) (node (node (lf 828750302635278472) (lf 7084234350616960499728) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311901) (lf 100060658843700) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 882810542673657912) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 7231925407792333471780) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 1008923977697722454) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 1044957723861254236) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 6936804531906789441586) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 8560136024794692288562) (lf 155653)) (node (lf 4362346521) (lf 138548666662936) (lf 4362346521) (lf 4362346521)) (node (lf 128106595147913) (lf 1117015866312949856) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314408012) (lf 630578715964833800) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13490004103) (lf 734170311808974864) (lf 8560280150977884684358) (lf 13490004103)) (node (lf 129204361715851) (lf 117658213859356) (lf 129204361715851) (lf 129204361715851)) (node (lf 6107619411) (lf 1062972116733624328) (lf 6107619411) (lf 6107619411)) (node (lf 16913465572) (lf 801717702841499660) (lf 16913465572) (lf 16913465572))) (node (node (lf 9731956877) (lf 14631067738) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 136351656640566) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869901) (lf 1004400584444756004) (lf 6241869901) (lf 6241869901)) (node (lf 909407) (lf 1062939679260966932) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 85771570872336) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 109963645501492) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 1004418177973239864) (lf 7047258149) (lf 7047258149)) (node (lf 3391763) (lf 8560090981101837107236) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1597579) (lf 3359067) (lf 7453331383668640809016) (lf 1597579)) (node (lf 1335331) (lf 819738700165857304) (lf 1335331) (lf 1335331)) (node (lf 129206509461643) (lf 9298140911126400680014) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 882780298318872584) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 13087473688) (lf 10403029131) (lf 10403029131)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 761877) (lf 909832137485139980) (lf 761877) (lf 761877)) (node (lf 8121147497) (lf 8707601870102859120652) (lf 8121147497) (lf 8121147497))) (node (node (lf 5570256915) (lf 117660831105076) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136281) (lf 131954281152576) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218715) (lf 990882084351082532) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 909824986230177812) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 138548129792016) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 1008919572671742004) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1004411581708681284) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 7453367401470543560740) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 7305793462074738245692) (lf 11074084997)) (node (lf 1368103) (lf 109961363947544) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 860277697908342792) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194349) (lf 7231925392399170682888) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000833945388945089052676) (lf 1080971123154092056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 63225878454323) (lf 8265105201110486532124) (lf 63225878454323) (lf 63225878454323)) (node (lf 712729) (lf 97860763140116) (lf 712729) (lf 712729)) (node (lf 16846315739) (lf 7453331359479384997900) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 113262784528460) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 16643981388) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827031) (lf 882810541734133802) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 945859281344233492) (lf 17249018081) (lf 17249018081))) (node (node (lf 846764701413228684) (lf 1008916277358231568) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 680003) (lf 8855301948771138011194) (lf 680003) (lf 680003)) (node (lf 1621361844068098148) (lf 909835982755938374) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3506479) (lf 7305712385186817523750) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 7748524331441874059332) (lf 13355835527)) (node (lf 15637733513) (lf 8855401009271242670104) (lf 15637733513) (lf 15637733513)) (node (lf 15101190345) (lf 891817738707189768) (lf 15101190345) (lf 15101190345)) (node (lf 2023667) (lf 7453331357280361742344) (lf 2023667) (lf 2023667))) (node (node (lf 13892722831) (lf 1135014318951071772) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834773) (lf 1638452) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139091) (lf 111057050353684) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598973) (lf 8560199054298754662412) (lf 16980598973) (lf 16980598973))) (node (node (lf 1253401) (lf 1135024766928781398) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 136354475212896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 891817741525762098) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 1062964968028782612) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 8264843990133075312664) (lf 1826977) (lf 1826977)) (node (lf 12027736550504384708614) (lf 9150593972437638709312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 1062960575552520266) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 7231925411090868355114) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 8117450195821876772914) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 864774695634239512) (lf 6510092321) (lf 6510092321)) (node (lf 15638012041) (lf 981897974504865868) (lf 15638012041) (lf 15638012041)) (node (lf 1135039063399416036) (lf 6936606350433440595976) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268844169) (lf 819744752043212816) (lf 8707908148962381332554) (lf 10268844169)) (node (lf 1053937981793255562) (lf 136349911810076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 860277698176778252) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896951) (lf 891789696731086860) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731940489) (lf 15033983072) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 12482871354) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 1004406082002976804) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 882796790993436692) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 9664102416) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 963875879145439284) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906709733) (lf 882810542942093372) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 7305739405685070168100) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7305793459875714990136) (lf 1089541)) (node (lf 417827) (lf 9150404799263056248856) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 9150593984532266614870) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 1062924286098046984) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 864774695634100248) (lf 13624270987) (lf 13624270987)) (node (lf 1581231) (lf 927851484870721564) (lf 1581231) (lf 1581231)) (node (lf 5839151175) (lf 1004423672578670604) (lf 5839151175) (lf 5839151175)) (node (lf 17249018089) (lf 7231871351402665394188) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161207443) (lf 1008906383028650038) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 13826064462) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553499295962) (lf 1062972118612672548) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067521) (lf 1062947375842476052) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127537679366701088780) (lf 1008885487811067920) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 1080983764853276724) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 945863686705791044) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 8707745998485074772004) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 8560172059089269456956) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 1008916277895102488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339946054) (lf 860280996443275272) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175177961) (lf 8117369107938839773192) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887797112474236461060) (lf 10469531676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 92487031319406406334308386) (lf 100067235512366) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 991329) (lf 101159298072596) (lf 991329) (lf 991329)) (node (lf 16846119099) (lf 8707709956493916209164) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 131954482479180) (lf 5838659603) (lf 5838659603)) (node (lf 67623924883483) (lf 123159127523406) (lf 67623924883483) (lf 67623924883483)) (node (lf 17248821469) (lf 945860936517435434) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 909834881834975252) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873420) (lf 8265069165716397735952) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1728707) (lf 1117002671636545600) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 1004418178912763974) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391797) (lf 7231952430489609371686) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 8117477227315245695044) (lf 7305658333200028598407)) (node (lf 1515657) (lf 9298140881439586730008) (lf 1515657) (lf 1515657)) (node (lf 15101190289) (lf 1004413776705437704) (lf 15101190289) (lf 15101190289)) (node (lf 16577880275) (lf 8707709954294892953608) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 12215148598) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 15033172020) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 122609640030228) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050813) (lf 8560280119092047478796) (lf 17249050813) (lf 17249050813))) (node (node (lf 3825410069) (lf 1135026965952036954) (lf 3825410069) (lf 3825410069)) (node (lf 35738222026781) (lf 138555109113976) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 1004418177570586674) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8117315080136474017828) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 10200973336) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 123158724870220) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 1044950575089516626) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 7305793452179133595690) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 8117459203021131530290) (lf 1335429)) (node (lf 15100813469) (lf 963853888912785432) (lf 15100813469) (lf 15100813469)) (node (lf 58829174317131) (lf 1117010363385823308) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554371817700) (lf 8559919828922833928200) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7379382255801213173892) (lf 981891930814890000) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841409253391) (lf 109961632186396) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 1004400582834143244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 1044912086343385100) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 16912769148) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 131953878499386) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 891817740586237988) (lf 6510321693) (lf 6510321693)) (node (lf 2056431) (lf 801734195516096532) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 13422952464) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 13422395444) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 945860937725395004) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 8707691955289546227748) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 8560172056890246201400) (lf 4630585349)) (node (lf 1466531) (lf 864774696439644184) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 14965792788) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 8117306057544056471560) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 107212584878104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581201) (lf 1117002669220626460) (lf 1581201) (lf 1581201)) (node (lf 135804116066455) (lf 1062972117002059788) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 6936804511016068513804) (lf 2056315) (lf 2056315))) (node (node (lf 945853788618670227) (lf 1135014320964337722) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 136902151184567) (lf 16107765872) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553499295900) (lf 882810541465698342) (lf 138553499295900) (lf 138553499295900)) (node (lf 8657969249) (lf 909828284765110292) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736230924) (lf 7896071233846752313360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12953559201) (lf 900825490804703286) (lf 12953559201) (lf 12953559201)) (node (lf 16577781927) (lf 990899676537126980) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 8560199067492894195748) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 8707755018878469062716) (lf 4764803079)) (node (lf 12282290311) (lf 981868287690899480) (lf 12282290311) (lf 12282290311)) (node (lf 16040714443) (lf 860288693024784392) (lf 16040714443) (lf 16040714443)) (node (lf 1974505) (lf 7305739390291907379208) (lf 1974505) (lf 1974505))) (node (node (lf 85771571798154) (lf 109964250284060) (lf 85771571798154) (lf 85771571798154)) (node (lf 1089973376620322978) (lf 113261375242286) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549304248956272664) (lf 122608163454996) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 14020102025499227553884) (lf 8117450174931155845132) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282175639) (lf 1080977173353726030) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393267) (lf 123159664394326) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 1004403883919212594) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 1062957271447273492) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 85772107743256) (lf 778273) (lf 778273)) (node (lf 109964384813188) (lf 1116998268757835840) (lf 109964384813188) (lf 109964384813188)) (node (lf 16712081641) (lf 1044943972181205062) (lf 16712081641) (lf 16712081641)) (node (lf 3359035) (lf 8560172046994641551398) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 8560235113882099269700) (lf 9739988966106397196292)) (node (lf 1044936279761125512) (lf 95667980976156) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16175079569) (lf 990896930509520904) (lf 16175079569) (lf 16175079569)) (node (lf 16309182643) (lf 8707745983091911983112) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 13087801408) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363464596172608667668) (lf 102266795671606) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 9224371956933029675162) (lf 127556167467028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980353213) (lf 801730896981164052) (lf 16980353213) (lf 16980353213))) (node (node (lf 87971199107208) (lf 83572547584016) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723570860061) (lf 9150593962542034059310) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 1062954527366152242) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 8560054952304818077732) (lf 3244301) (lf 3244301))) (node (node (lf 1564815) (lf 13423018008) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 981897981886939214) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 1062972121699680338) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 8117513241818613563434) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 8560235103986494619698) (lf 1335431)) (node (lf 12953329809) (lf 1116976278525083672) (lf 12953329809) (lf 12953329809)) (node (lf 99740291179273090748661770) (lf 8043744299713359953998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 765686706262409224) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 878287699444989976) (lf 5033271307) (lf 5033271307)) (node (lf 11745452199) (lf 1080949679992504348) (lf 11745452199) (lf 11745452199)) (node (lf 6241804357) (lf 1004410478438940684) (lf 6241804357) (lf 6241804357)) (node (lf 16577781943) (lf 7231862344203410636812) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 105564055535668) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 113262583201856) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369933) (lf 945860936114782244) (lf 8389369933) (lf 8389369933)) (node (lf 2023647) (lf 828760191729549332) (lf 2023647) (lf 2023647))) (node (node (lf 33537051025421) (lf 119856431841296) (lf 33537051025421) (lf 33537051025421)) (node (lf 516143) (lf 131954818023476) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 1044940129527726140) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 7748479277853414228004) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 8707773031077955321912) (lf 2483200005)) (node (lf 1315106069256880132) (lf 8265006119719660945432) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625468997) (lf 1004379691844468744) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723052) (lf 6936723444023752441864) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42332338626565) (lf 981891931351760920) (lf 42332338626565) (lf 42332338626565)) (node (lf 131954281660560) (lf 1008892084881031196) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553853078) (lf 105014500835348) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 8560117989505461846028) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946361877) (lf 123158725419104) (lf 1946361877) (lf 1946361877)) (node (lf 12953526425) (lf 14362001484) (lf 12953526425) (lf 12953526425)) (node (lf 778327) (lf 945860936248999974) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 1062950674377408532) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914654638221) (lf 109960827076624) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545760) (lf 9150449851752004452406) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044900) (lf 1044957722250641476) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 8707854084876131860516) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 8117513251714218213436) (lf 10134560903)) (node (lf 1515687) (lf 1134990677303197720) (lf 1515687) (lf 1515687)) (node (lf 16040714383) (lf 1004406080123928584) (lf 16040714383) (lf 16040714383)) (node (lf 7986896947) (lf 8560117987306438590472) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 981891931620196380) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286643) (lf 138550143057966) (lf 33538930286643) (lf 33538930286643)) (node (lf 104575551798932480008470554) (lf 108864469516308) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020088513050138345532) (lf 8560181039900245147660) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282159239) (lf 1008923970718318659) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 123159932829786) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 882803388063408178) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 1044946171204288532) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 900805697581842456) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 8855401031261475225664) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 990902975072010314) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 8560199068592405823526) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188963496839159814) (lf 3473791) (lf 8707908145663846449220) (lf 1188963496839159814)) (node (lf 10994736874783047434250) (lf 105563585773596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131956429406352) (lf 1044909887320743944) (lf 131956429406352) (lf 131956429406352)) (node (lf 138555110080740) (lf 8707854069482969071624) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1224996691971784716) (lf 1335372) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 113261912113206) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321755) (lf 129757338238996) (lf 6510321755) (lf 6510321755)) (node (lf 1056879) (lf 909817289648668692) (lf 1056879) (lf 1056879))) (node (node (lf 101165808427144) (lf 684626313297985552) (lf 101165808427144) (lf 101165808427144)) (node (lf 68723570810909) (lf 963870381587218484) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 882806688410271800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 7305712384087305895972) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 119856968712216) (lf 2214830097) (lf 2214830097)) (node (lf 13490512069) (lf 1117010368754810966) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930637) (lf 1062970465587028060) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 7231952437086679138354) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3260747) (lf 7305793456577180106802) (lf 90119)) (node (lf 6509830169) (lf 7084333434206809341976) (lf 6509830169) (lf 6509830169)) (node (lf 15638012101) (lf 1135030264822464608) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590604) (lf 6051162634893771505672) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268778629) (lf 878285499884830736) (lf 8707908146763358076998) (lf 10268778629)) (node (lf 129205167022219) (lf 119857237147676) (lf 129205167022219) (lf 129205167022219)) (node (lf 7718232147) (lf 105012755857420) (lf 7718232147) (lf 7718232147)) (node (lf 2023543) (lf 828739301008375820) (lf 2023543) (lf 2023543))) (node (node (lf 9731956873) (lf 15033172003) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 138550679928886) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369947) (lf 860288694903832612) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 801731996492808212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 702640710196887568) (lf 3959644179) (lf 3959644179)) (node (lf 139101174472861) (lf 1080966172666970164) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 990896933730746424) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 8707664933691781955620) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3391835) (lf 8117414170323392626744) (lf 1335443)) (node (lf 303139) (lf 7896026202248525037592) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 9150593980134220103758) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 891787497707831304) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 107212584681496) (lf 11476770955) (lf 11476770955)) (node (lf 16040452239) (lf 8855301932278463594524) (lf 16040452239) (lf 16040452239)) (node (lf 565269) (lf 1004413776973873164) (lf 565269) (lf 565269)) (node (lf 8121032761) (lf 6567788564747913576460) (lf 8121032761) (lf 8121032761))) (node (node (lf 5570453523) (lf 119859854393396) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542169) (lf 136352327729216) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890977949) (lf 1004423674189283364) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067577) (lf 945853783786012692) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 7084333429808762830864) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 981902372551442484) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 909834889686761540) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 7748515306650433257508) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 7453367414664683094076) (lf 13221568645)) (node (lf 30239724199943) (lf 927851484602286104) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249052438445024641036) (lf 738665112055087112) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194345) (lf 7305712368694143107080) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797105876965343236) (lf 1116999920173121560) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 32439284424723) (lf 8265123215508996046876) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120967255) (lf 105015306240020) (lf 8120967255) (lf 8120967255)) (node (lf 16846315707) (lf 7748479264659274694668) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 117660831105100) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 16912449612) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 882798991828877354) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 990895278289027092) (lf 17249018049) (lf 17249018049))) (node (node (lf 990879889489084556) (lf 1117002668415320080) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614019) (lf 109963645648954) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 1004413780866187334) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 8560090982201348735014) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 8560181070686570725444) (lf 11208417415)) (node (lf 1515685) (lf 9150548914451132366872) (lf 1515685) (lf 1515685)) (node (lf 16174932169) (lf 891787499385962504) (lf 16174932169) (lf 16174932169)) (node (lf 2056435) (lf 7748479262460251439112) (lf 2056435) (lf 2056435))) (node (node (lf 11745222795) (lf 11678277678) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 622644) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439131) (lf 122609103093780) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180221) (lf 8707773006888699510796) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1677910025) (lf 1008926176385433690) (lf 1677910025) (lf 1677910025)) (node (lf 9224227823600260169882) (lf 138553498501216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 1004411580500721714) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 1062970465587003412) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 8855139800492854706200) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 9298167925027583557696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 1062960569982378058) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 8560090984400371990570) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 8560172053591711318066) (lf 1106053)) (node (lf 10805813401) (lf 109961363750936) (lf 10805813401) (lf 10805813401)) (node (lf 1044945627757707400) (lf 1008919572671742028) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135039063399416036) (lf 7231754255613330292744) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 110511187435657) (lf 107212048007184) (lf 8707908153360427843666) (lf 110511187435657)) (node (lf 1053944578863022218) (lf 138548935098396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 1004393985764278284) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 909804095509004300) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 16107462768) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 113262180548666) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 882810541331480612) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 891803990382395412) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 100065222246416) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730652) (lf 1008911876090232884) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1908965) (lf 882808887433527356) (lf 1908965) (lf 1908965)) (node (lf 3473693) (lf 7748461263454904713252) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3375457) (lf 7453367412465659838520) (lf 872488965)) (node (lf 1351843) (lf 7084387477402337886232) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 9298167937122211463254) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 6789140484234552836104) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 864774695835664408) (lf 11476885643) (lf 11476885643)) (node (lf 1433745) (lf 963880281889751068) (lf 1433745) (lf 1433745)) (node (lf 7986667591) (lf 1044940126306500620) (lf 7986667591) (lf 7986667591)) (node (lf 17249018041) (lf 8560054939110678544396) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013756563) (lf 1080963977066709046) (lf 12013756563) (lf 12013756563)) (node (lf 11511308769138242387992) (lf 14362935382) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 123160135155868) (lf 860285396503117862) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034801) (lf 846777889042399252) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 7084369458605781860368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 1080987063388209204) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 945863680263340100) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 8117459195324550135844) (lf 3227943) (lf 3227943)))) (node (node (node (lf 882795696314450053) (lf 3244397) (lf 8707746011679214305340) (lf 882795696314450053)) (node (lf 12282355879) (lf 1117002668952191000) (lf 12282355879) (lf 12282355879)) (node (lf 12322920488879339945998) (lf 860285394489851912) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 8707664918298619166728) (lf 17248952557) (lf 17248952557))) (node (node (lf 702640716170477700) (lf 13087506460) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 105564793733166) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 794649) (lf 101161445556244) (lf 794649) (lf 794649)) (node (lf 9298289549712696230074) (lf 7305793435686459179020) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 136352529055820) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 131955220676686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 1004423674591936554) (lf 15101304993) (lf 15101304993)) (node (lf 3187075) (lf 945863679390810132) (lf 3187075) (lf 3187075))) (node (node (lf 990895282853224588) (lf 8265105194513416765456) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 927847081589702720) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 990900776048754758) (lf 16712016101) (lf 16712016101)) (node (lf 3424565) (lf 8707691956389057855526) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3473789) (lf 8560199085085080240196) (lf 1122313)) (node (lf 1908921) (lf 8855446045267516456984) (lf 1908921) (lf 1908921)) (node (lf 16175079625) (lf 945860934235734024) (lf 16175079625) (lf 16175079625)) (node (lf 16577880243) (lf 7453367386077380771848) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 12214362166) (lf 13892968591) (lf 13892968591)) (node (lf 33538661720085) (lf 16107044916) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410684874907) (lf 120959097602068) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 8707854071681992327180) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825410057) (lf 1117015865977405536) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311931) (lf 927851486078681134) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 990896933328093234) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 6789167521225479897124) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 100065759117336) (lf 1237135) (lf 1237135)) (node (lf 118210990497927) (lf 136352864600140) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 1044950569250971730) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 7748515309948968140842) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 7748542335944778924082) (lf 1597573)) (node (lf 10805780625) (lf 981868287690702872) (lf 10805780625) (lf 10805780625)) (node (lf 43435877294091) (lf 1008926169741606988) (lf 43435877294091) (lf 43435877294091)) (node (lf 138554573168868) (lf 8707493781512778776584) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1138699) (lf 1080971122617221136) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 85767007666204) (lf 61026049810471) (lf 61026049810471)) (node (lf 761939) (lf 860288693293219852) (lf 761939) (lf 761939)) (node (lf 16577880279) (lf 1062926485121302540) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187977) (lf 107214061273134) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 138550948364346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057741) (lf 891802892548751396) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056415) (lf 828755793682972692) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 9664299024) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 117661166649396) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 1004418178241675324) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 7231970443788607258660) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 8707746009480191049784) (lf 1409392645)) (node (lf 1351717) (lf 7600923333064909127704) (lf 1351717) (lf 1351717)) (node (lf 59929625469003) (lf 105014367084580) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946281) (lf 8560027915313891016712) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 927848735823216664) (lf 1155085) (lf 1155085)) (node (lf 1974465) (lf 1135017067730141212) (lf 1974465) (lf 1974465)) (node (lf 1108007568553951430) (lf 105014366601236) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 7231952416195958210572) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677893651) (lf 109964250579008) (lf 1677893651) (lf 1677893651)) (node (lf 12416639129) (lf 16644636792) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 882796792805621798) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 945857082320945172) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186381) (lf 8043645186436697161744) (lf 103914386186381) (lf 103914386186381)) (node (lf 17248559293) (lf 864791189114060854) (lf 17248559293) (lf 17248559293)) (node (lf 15503777959) (lf 1004423676336767044) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 8707773020082839044132) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 7748542341442337062972) (lf 4764852231)) (node (lf 15503646887) (lf 1008889885857775640) (lf 15503646887) (lf 15503646887)) (node (lf 13893197967) (lf 828737104602660872) (lf 13893197967) (lf 13893197967)) (node (lf 2105585) (lf 7453313342881852227592) (lf 2105585) (lf 2105585))) (node (node (lf 85771370446980) (lf 107212853313564) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089971177395601554) (lf 123156980039726) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 107764957872148) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553852) (lf 8560172032700990390284) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14429659287) (lf 1117005970372755534) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 131955757547606) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 860290894866645042) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 1044943972181000212) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 702645108243398680) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 7896134310629814681664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145161) (lf 1044957722384859206) (lf 16175145161) (lf 16175145161)) (node (lf 3506491) (lf 8707745999584586399782) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 8707809066472044118084) (lf 9739988966106397196292)) (node (lf 1400875) (lf 10469408796) (lf 1400875) (lf 1400875)) (node (lf 131956429406408) (lf 990866691188293640) (lf 131956429406408) (lf 131956429406408)) (node (lf 16980582643) (lf 8560199052099731406856) (lf 16980582643) (lf 16980582643))) (node (node (lf 18143082815497) (lf 1638563) (lf 18143082815497) (lf 18143082815497)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 127550328922132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 828752495148040212) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 101165808427158) (lf 684626311687372816) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738221977629) (lf 864791188308672564) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 1004406083345154104) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 6789203550022498926628) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 10201169944) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 1008919579651211342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 1044956072647655516) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 8560280135584721895466) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 8560280139982768406578) (lf 1597575)) (node (lf 15100813457) (lf 6863008534118911098904) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233316286277107722) (lf 8265105228598277226574) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 801715503818244104) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 10200834072) (lf 2885902347) (lf 2885902347)) (node (lf 11745452175) (lf 7084369465202851627036) (lf 11745452175) (lf 11745452175)) (node (lf 6241804309) (lf 891817738975625228) (lf 6241804309) (lf 6241804309)) (node (lf 16577650871) (lf 7453223273088327909388) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 13423370292) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 117660629778496) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241755165) (lf 945846088077295652) (lf 6241755165) (lf 6241755165)) (node (lf 2023615) (lf 846774590507466772) (lf 2023615) (lf 2023615))) (node (node (lf 51129237069837) (lf 123154966773776) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581247) (lf 138551887888436) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 1062954528037240892) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 8117414159328276348964) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 8117513249515194957880) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 8855301930079440338968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458639373) (lf 105012487421960) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723048) (lf 6789167505832317108232) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42333143965709) (lf 1008895936929988632) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 1134992876326453276) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 122606686879764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 8707691942095406694412) (lf 16980599019) (lf 16980599019))) (node (node (lf 3556974613) (lf 123158725681248) (lf 3556974613) (lf 3556974613)) (node (lf 16711688377) (lf 14630469708) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 1004418176765280294) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 882808885621522452) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506840682637) (lf 927851484065415184) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 1117002670965456950) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 1062957271447494724) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359023) (lf 8707908128071660404772) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3539313) (lf 8707854098070271393852) (lf 11208302727)) (node (lf 1368201) (lf 8265069170114444247064) (lf 1368201) (lf 1368201)) (node (lf 131405532717255) (lf 882810539452432392) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332435) (lf 8707691939896383438856) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 1008913529384468508) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579237) (lf 12214255668) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 108858027065364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025498287898684) (lf 8707754992490189996044) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14429642887) (lf 1008923977362178134) (lf 14429642887) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 131956025983066) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 882810542271004722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1062960569982205972) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 702645109854011416) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 9150548936441364922432) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 1004423676739420234) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 8560280133385698639910) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188963496839159812) (lf 3506559) (lf 8560199086184591867974) (lf 1188963496839159812)) (node (lf 10994736881380117200906) (lf 13423050780) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1080987069697294480) (lf 1044957718224109576) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16913465586) (lf 8707908112678497615880) (lf 16913465586) (lf 16913465586))) (node (node (lf 1224996691971784712) (lf 13825761358) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 117659958689846) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817037) (lf 860278799299035172) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056863) (lf 945846087204503572) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 7895891089861657165840) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696718364) (lf 1008906378532012084) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876069) (lf 891813887665029176) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 7453286336677250744356) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 123155503644696) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 1135024767264325718) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630988) (lf 1062972122370768988) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342663) (lf 8117396152626348228658) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p30258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfde1e483f687e70f241f943f587920fd2215c3cb085510b61e5842c89270f3424944b78a8a12da25cc54509710ef61cf83bc8aa315042a844f98a8613e227ac54309e913ce2a184f289ef150c27b50a5879642928bdc3c922f545e619d91788b6b0f342da514d84664532869c54521a543fe11a90fea1b30e8c86c50b7809642da8c0c58f0cf91e5e3cb81daa2ff15b433e47d190c61f42304c29f01560a320cbc1970c1145f602f806b081d45ee03585b707f503ae07580e7005545e61d1869502aa0c4a248c3cd092145be0ab916ea2ef060c0d740e3832e038c0fb47938fd21e4a8bac1890d76121426f515d8d860d8224fd15d1f4e3bec24f8fa887b3011c1ec517389a213342618a62a2e3188c310857c9cd339a48b881a9035638128b8ce2b034a384a734ce231c1a069c73444918cea12428b7c5450d360fb425e516d843605da248c133092145ae207845307f545a67638e8909423b028b3c185090a13728b2c54104361cfc2a8436387420d8a8b1c21b0aa145862f0809b0abe09f441f87bd8fb61ef21edc04d07b516d62a18545091916c62da85b10e49457e3618362a2bb457477f849d1e01457625484a11f71440e39e9102a2b71d041de5159879a12428abc5a300aa17048aac07b2197211c3b6c82d0ed91efe86587bea2a7037414d436587420d928a8c3a10d860d928a7c18f039545362fb80b3051d090e117859b04853bbe2c185c09dcf18bc315857c9dc708ac04d827e9db3103c22c83fa9dab132c2648c049da305bc0b58e8697072e0c7688ed508663bba768cb831da210c476c4ed1886e2e0a5c9c455085d2e0e7738ee3087a3b425bbce3f02d63c5a50eca21143a2e4c5bb832d17052e4e1908325172528765108a1d14160c8c506514b8e261c24359514982ae12ea83dc439086a41ea8a3c1dd03ce05d28a2c22b014209fa8a1c22f22851fc641687f08f1307740f3817a8ca720b43c446478ca6191c39251438092090a8a0c6f50cfd1ede21e843f1c2d1b3e2b5856d0d9d1ebe0a081ae8eff0e7c3a5822107791a363a086f882ff082c39a85390c3a0e7406e8347105e20cc43b885b0f2a1efc43a877f10b244fc14d80fd01fe18f431f82770b4a014c04d802f0bc2160413f87bb0f6e20b4430875910761ebc006855f049a052c34681db0e0e05fc35a8364a27f18741ce80dd0531215e435886d10ad44f629c87350a9544ee88f873b0e4944e61e485470a8a0fea89bc16f02d63cc289ac2ab015a03bc2155133814209f23e3c8650f8d05f65a085fd16cd05e60bc81df02f944c6099849486030e6c180512f8ece1fb2884c397221144b601a83d0a25702a4214512983220634214512790ee1efa892c8310f1b21b43c6512382ae05ea890d0cb1029447e35f86bd0af903662f7863281ab035400880d8a23b02a4215511b8be610ac21380230d8a15f288cc1d701f9445e36085290df144560c284e0a227187431f5111815210b2887c58d0bd61842886c539041a44242a5910b8fca20d641b8834a21308341d851078d7606241a7510587421b2c881c6210e4944062a183a10d9a1c9287fc67502660b5a0e7c6650afa1a4434041cd839a07740e7484b8abe212c303423f8b0a08fa87ec5a700b20f9287dd09d21f301e487bc7a30ecf219c3b350f58086043c06850f3822a034a878c19b09ae1b4429950ef8d861c92876c84f0f49212e4258865107143ae1138039048143a62ef8602a1cf010c08680d2a1cb178430150e3843205da870c20f02ed437e1e8860721bb1fbc427c861109d042e0de810b019d1d6e3f8875b21b71ea484e50d98d3e05841894801900221943f550d7834e032a86ac80110ca1e8211ec03b0456162c11e50d38d3e058425d47878f4e214c3c34771900221943b850d18d521ab439243d780960f5a304c6c109e918161e590d08aab18242aa8604a1a317dc059842aa19f1b2c1b050cd814e0a7414650c7896a1a823d6d0c70f591ece2a3863108c50f561e383d48ebf1d7c3d947fd905a1ff2865c87710a91fd643288008e9f1d3c3fa50c98fea431e4328840901f216c4074f738bc2177c7b947b590ca1ed2862c59507b5430e3fb88029087055c0fb47cb8b460f8a3a9c75310851d5e3ab87ca8fef1d4c3fb50c18b3a2ef285fc3c707b142f61e383daa177181c85cc80110ca212a85bc591078e101c1eb50b5878e16641ed48098eb62022859c8650f591f263e490b190c21eda5dec22f048528b6419876390b61dfa30bc15b02be00aa309c6170ac6184a0aec15d02b200aa0a9c15302a200aa3b0c0dd01fd0ebe1cb83ae8d0b187439a853b01ba082c2a5882f10661d8c3b088250efe216427080fd087618f233fc6850aca19fa510ca2d177a0cac18f8a20977b28b45de831d148128b6194831b064e28b2533c4cf099a13045334b11a1620dac58884fd162542c659084fd164542be24b84a3206142b60ef81e7039542ae8559033086a40e2855c439087e40ba854c20f214f05540bd50a5831a064421650a3a14640f4220902ea14710ec21a9036a1431104823509f83c207a40e54ec99d923b3421f905e9d93110421e8ec8a13b089c11e406380c6019c0fb509b866e05540bc509980960f6a7b0c49909463d8284bd095212e00bc0198e80a12f425470c80391c0942560188037007a381a849c20d0759) (ReplayFast.packedGroup 6 0xde43968327075948ee1d0818f03ed48e60c78364a41b48341e851ef870a47ba8bac20d22e948de0c7915ea46b19ac3405233841244fc39b91270fba0ec2918c1850a121eba917c1e90c120d928fcc1fd0e5202fc8fc51f3907247ca88cc1fd0f021e4488c451b817e146a916c0df0a3707f428d922b945a03f28fad1f501f948a602180cea43f487c0ca82d2a44f164c33e522580a6093290fd0ff243e0b52911c5f5051d4886100851aa43f19cc27a521d903220ca90dc161097948660ab84bca22b1cac88a44f3879a0f2c27952178f2a207290ac06f01fd484e89980fe89bf061426f42f18f9e0bc2908c7790fe5483e13f80530eb21eea906c5c124171d4c3f650c5809643128f1c3a123c50f5602383d4a41316cc1fc520782aa05da0e5c1910a4e072a902c5630ae61a02901c2b90c25474e8e9844ea403163c34051ffa31644228fec3af03621e443f251fb81be03f28fcc5fd23a947de0c5818d005547d63b18798902f209c40b51f390aa18f28f8c74b0aa147be0c79150a3db1664340468583121aec34251eb8e161c4c37c48518ef221428f4c6970e49479e20991e58c3e113a8f1c6c706c619be3378724a3c3187c14c51df8b8247763a987a2a3b700ec06551d98d960d928ebc6c10a4a1be28eac0dd0c3a437a8d3c37b234d474e89980fca3a3037407e451b8a361cac2a551bb86f646ea8e7c5ed0515210e2a28842a39b1cb41d786db2397214c3ef516b841a45aa8c7c61d231d21363a9884ca393012c1ea518f8e6e463a8e3c1d72365471689f91c3a24e1dea8e0c6bb082613828dfc15d062946f60708450a37707fc28d916aa3731b3427c51b78c36459a8dac0dd23670ebc8c580fca31f463c8d8d1530c7946762fe87290a46061435b84130db6467427051af904a1e2a3c9c79310e546b6168830ea357055418a5115a22a152a88cd119036146a62ca83d2a34f1cb41d751a5832213da8d1c61b089d46862db83f8a33f1adc270519d8fb621c28cdc589233346148cbd0ed0c0d46568938298a327066436684f6a3231c6c25e518f83fe463639b83aea3171e043f251758e720eba8b5c739075e442e885854aa2cf037c227516190b218fa892c1b1224a152a8a9c7e710bd44d62a5883510b91e0e3c1882aa26720543bd512d8c3e0a6a88dc1ef02f5445636d8853106144368c38a2d01fd440e02d805d03ed43ee3ac879a907b076c41e50df81fa18f43c1885ea19b0fa425e509381be03fa83dc1330cea0b620bfc3a102fd2e4e1e5916a910308ac8b0487f87962e4a43ec3bf21bd1a1627f868490f70f2c89a4879806643ea43bc53b22cd21b61cb910c81c7150c071486b8a7645d2433c43b20f5219635f910290c70e748a94861877e44b242dc5e5226520de29d91148f970f043e5423f844e08fa085c043021520b61e5911a905308cc86642cb845a0b2a11cc22704710ec61cb83b085330e7414c427b845609ea13fc22b04fd09f6115827c88430f0c210476184121d822a5c5390a950f7e1e083de87cb0f041f2424d84520932125c22904950926114824885370e7414d441d8786107211dc227047509061138240859f08b416742cd845a0b323f4c39721250eb61cb83ac87570e5c1d543a9872e0ea21e8c3bf07a10f861e083e087c70f041f143e787820f9a26ec53b09b9138629d84e0889f14fc22747958fd21e523f3c7e90fcd1e0e3f4878283b720dc0ed4791906e1e42408c8371021206e41b881a8fb720dc4144781906e1e02006c7db00191eae3ed87aa8ef31f6c3bc476f8fb61dba3acc82d0eb1208641688208eef20b43bb485990b6216240cc85b10311f0e42d87c28f9f218c3e7412990da04a2429c86d10d5209e4368826901b21b440647cd90da1f3241cc87710711d7643b875c904b21dc412481590ee20523eac8770fa9207e429881e8fb3214c3ec480590c220123bac8610ee91f4e43387d28f3f21943cf474d90ca1d32383c87d0e0d21d64408706907f21e4383483d90fe1c1a41dc87b0e0d20e643a87068abf20ec2af479f9072157a3cec83f0abd1e6e41e855e83b71e740ed47998f36076a3cac79f03b51e163cc81da8ebb1e540ed41298f0a04a2006c75d00191d663ac800c8eab1d5400647518ea200323a6c74d00194626229842e869f0e641a744df8a76137a226c53f0899114629f845088370f0c20d441f8786107a20cc3c308313d862538f608c1308cc30450c5878e43120cbc543032d45761d0915c87b30f1c1ec515b873e456a8b1c54122c542661e3909887b70f1c1ed51498a8a45228afc3a122bd461e105913ca2131ce488451458bca4512894c3cb225144ae1e5912aa26319d48985111879644428c2c58921d5441e1cc9106a23b0f2c88e50fd878243f21ebc3c707ad433e1d090ce85570e9415544638a8e118a144c23305110a36119828c851708cc145518387964262278c54309e10f4e1e383d2885f0f2c2174429879610a2213c3cb084d0c461d18310862b0e8c18a431787460c5a246c3cd09190d9e1d0836686c30e841b0435f87420d7a12cc23104b10a3e119828e85a708d416942d7846a0b5a24ac3cd0929123e1e6848e87f30f241fc44bf8a8a12fa25ec545097912ee2a284ba861f0e8c187431387460c4a16dc23505b50b5611a82d485b308d416c429184660a421fdc3c907f5)) (q (ReplayFast.packedGroup 6 0x19fc33486f11ad612746b7422d845a1f2c3ce4d7580aa05a403d47cba56a323468c8dd91a0635d4020909d0f96097c6274dd987420e8c1d28dd385aa0b4c2b68d658036096268cc3a1074649cc6af4c8d87420e8c9398d648f3b0e841d192731ae508b61168db91a52097c63d92b51ba60154020825d213a36243d4876d00f605a467a479b8136031a116c79b191a08b4161c25f18bd08b6116825f190108b61618dd9257a08b42f08d18845b0b0c6ec822d0cb2198c3ce4dd984be31a2637c7530b7d1e7602083a3074a097c637909d0f521fc41e8843d088231d49618c38845b01041df92ab045a1e72161c041077e4aac11684330bbe3764161879da57e1e72955d2b507460e942cf85a304b2017c6324dd98866348e02082410f521fc41e84bb384be3192161c3a107460b141618bb29a33097c6264c8d8f36097c622479ba56a1e6c6d08d15191a376264fc75b07a1323602092b5074a0e7c84e87a90f461db43f8875310c2110464f8c8d0c6a4aaa646c3a3074a16fc2e2859f04b20144268807a8f374aec6878d2b191a1e6c68c4c8d806a168c02a843307a21fac3f987ed0e9e1dbc95c479b806a168c02a83c1045a4af468085e12582211c3cd85c10cb2198c68e8c8d07a21fac3f9874f0ede0f94265807a991b0e8c1d2843d0882348c64692c389c602a4249842d003615ac12c52c1806a168c02a87fd0eda0f94262807a8f9700d43d487f110c2110421987caa577168c02a80332576427295fc7ab21391f2e2d180550f421ea43d1874f0eda1d4c3e5807b00f216fc10180df0c6e474a95ec3a1074a0a462fb80b305214aee3d087a90f461d3c3b692b98ea60f9403d84cb0b810f6e2cc83da9b9347742df4dc38bc21e7a6b4c033006232da6a6c4c322ad352e00990bc99d315ac2154ce384b2003c85e43db87b62de2654c58523be08fa652d0f72139324e3fb87509923112c079863508f50f6e95a81f107420e8c38f83a507b642f41e9800f0022004c0168047009609642b5856d0b3e172c1488c910856112c25e91591926321c24d8ca899271c7c0f884bd22b20e841d182db19260f046528cf5187e32dc6608cc719d2161402a82270136049c95b909c994b0f048ac83a107460b6c6a5809b194a313c62282e719c5352e8ac849b1a99338e1e0809b047232943d08c6f0e9e12b41ef4c9399ba126c6e44c9187420e8c16d81f10e3e324464983c3013a352c6718ca51ba6352468a8d650b0a08ac2f2909d097a1e848ac879f0cc63722671c3c307420e8c16d81f10e3e31146268c7b189e089c2f28585097a42748ac87a119c631ba6a5c3c307420e8c16d81f10e3e33d465b8cc1198e161411385e5097a42748ac87a119d2338e331879e994b01541d083a305b632946808d030456047c3a6816b0eca01ea652c05507420e8c16d8227194a1d3c3a683e50242047c25591591ad532963d0926b213a0b9c2c28d729927338c6e18d4b18d234646b483c10456026c02a82e7023e4adc9354c91995e321c64f8c93194a30e46468c91078208b4173811f00aa028411f92b78eb21ea295ac3a3074a4ace2db806b04b14ac62f59110a55f0254956c01901a14aae08a82bca55305bc03d52a78caa11da952c09d0f521ddc06552a388a61812950c5a307bd4a7e2719110a53b01841fc529b8142179420f5299813a032a94bc64d0c254a5620483d8a527070c1d0839f071f1bd41c752918b324262947c40707a54a36334867aa39f0e841d18d33826619d416d4d318bd61832697c84f0c010016001800504fe1f241674cff8caa0af265ec3a1074a4a12625c3a1074a473a5bcccbd251a34cc6978b7919fe07c40f1826904ce312c0b98d3102d227b2946cb7919fe4a2e1d081e303d60e7c943914307121bd40e351438b36450a697c3a107460b949398d2ea503165c8a14d4386da2b8269dc09b01952de693b8d2f16f20b9c65e4d358eea1e925bccb7904de34ec69a84a7197934ee5bc928124ea350c2c28b7907460e7c019823f0f521e8c3b687531a761a8c1a28165251534ee2e085a31a754a2e03d80551a770ff469d5289838e0e22943c3a1073e0e2a942c0a705114a0e3518344a50309b462552758b320f4a69ec5a300aa0f925bcc23716f234f469a927504ea024c1ea527583e2078c93a927f812605ea93ac1f103c649d293ec5a31ddd49ee1d2839f057934f65bc8d3124f62bc43538d430b1e1a0433484991a7949ee0f881e302f61c4438f82710d652de669883a3073e287493d85d916f149ee1d1839f1a6228745c4c7110e3e1aca5bcc3a3073e2de45078321171149e608b8094a4ef0e841d192738cd60b52205c40b24e549d60b992738b220f62938c61d0c7949be1cc86b9107149b639b91b3841246ca337c6730cdd1b6e35c86daa4d700f411c41b1817e07f40d852698436055c2a892678e1612f290ac5bb242a103a932c0e123c9498e0ab8174a4c301ec87b8240a4bf066436684f4a4bb1d1492c525ba3160ec292cc2150aa1495e40e87e702de442292ac20b23f5494e30d863ca4a321643c7524f82fa2d8a76aca4d1daa2fea926c4cd149d492e0b084bea4931adc88a5247a48e2ff42698a48a48f131c2648a4ea48b062c0e2508b9706219c8368441211504b6098812d03ed490e2fe8b6ca48328142fe8a00a47f10241ea523d840a) (ReplayFast.packedGroup 6 0x17fa63fc5410a8644e463f53258a8a151c2d285a3197e45ec6705217a42e113a0d1c43f0076068c07b80c49a7315142a385a50b4634e48bd8da489b7136c26c883ca64703cc31a847c9a8335048bd8dd0a63b0d0c0bd5313853a0962985ccf3261a125c67650eb807242726dec58521d501162cd8045177933e62a18547225531fe948854103ca07b42a1930a811f33e49898dbd0b3231fc04753078a82150c89cc6f50a59380e02c85a707c531fe94a816b18fd37c608a84789baf11e415c847694ab018489c408f811e4c4c6de408f9be2295404781f303ca12b46eb817507ff15142a383fe952f2e8c54b850317410ffe03083ff07e929763788a5c9bf715040f281ed0a8614bc98381c4892b15142a185470852109c01085730929378e2a18547016617dc2174cb38cd60b62530c6d10a61295652a86d11bf629762a085430a59295652e808f0a86298452a84851be129867018a611b7a29b46f1843b252232ca536c5430a8e10a421380110ac642f2530d31d0866378a52ec5430a8e4c246f1932314da29842098a5ca6471bc46fd532186a20e2a98fc5450a8644c298dc35107114c6633586829bf737ec2a0854313fe13f44fe51e181c24782989d31919f1023e04782b926264c6c98985470a82024c23c531d8a86151c895930919661104701408f8a82151c23e93130a82151c23b808f263707cc0f28174a63312846f8d30d1be14c5e39b861b041245868b083b0a62b1cdc1d553138a8a27ea8b0d1610fc54c468e586d8a61f329403f4cab894e322a64ac5450a86046c090811f1956325433a8494a61b19a42da530b838a14ba898c3cd2261323e651917b191d4c262a185470bd6109a983c5410a861bdc29651fd8e7e14ac92c51c78a4602fc0fe872906f6471c8fe53058d9a06641b251a180d64682981c7430d6543be39e90eea603482c2df52ff8b06498297ec05904954bee2d683f6a1b71ddc86d52f986a2453297bc6c109e14bd62f68610a5e7161484e52f18ca21842977c5f7085932462ef843b083a3244976c09d0876031a975c52d032214d2974c52d0a6a4b9e0c884f8a5cb0a741464c919922180a971c34705b54a4e2d280530495107604e85df0839492e2d190bb80aa0f8a6d9c5e11dc533be2d29224997b168c2e0441d88761072181c30305ad321e22083d08f731a7c92547578ac6158422983f7003210aa2abc09d0bbe10ec85d841c801700e40198e0e800b00142ab823b0f421ed43e3800a800b0b3400287570f4e08e2165c03d0692047c13f87b90f6a1d5c3d082cf0aae0902005c2cd05961574005827e84e705d41398176871f32f46438c9919ae0e841cf84a5071e36ca643ccbd190e128c253929319dd4b6e0ff91fca21f045406a4d8d8c9a443a669c58b008242721c7c1c3071d32f665e8d8d094e334a6a2c6f11983164c3414cbd997a3264643c4a7190d32f696d9277198249dc6af82e3074232f496e8d44a5bf05ac03d4cc78bd61852660ccc1094e331a660d2df094e3302970c36f15c5330665e8cc0a5bf0b8c1d092dd86922b8296dcd0f094e32da96cc73307612bd61a48af49b2b158c6ca52d78026008487952d58802176a969d0b304954b4600c80d2a59f066c06a52af80864aba966c01300420342965c0210026034a6c1c58d1b054b26029816900e912762b2849ca58f17f486f52c580a2091413a52c38caa176a960c05300f54ae6122806f04e94ad6009801b24f14aae08a80d0a5070afc68c50eda1da180a935c079219616fa930c6a70b8137862f085df1aa24af46f050f7908216fa6eccdd9006a00bc64c4dd998be00ec61c4da78b4616fa6d0d0c30839366687b926a9ad300f46b48c3e96f319a48ac498f8642263a028cb7904c201425dacbb5064a2f3268ecd03239e34726c8c09b013a351495e8da69b07192c2ed405196f2096c0284d49806a1fcc3f6876f0ea601ec1928eee87b71db4161405187b60144646cc8d0b0a160c6874c8d9b72162c694405187b601445bc47858fa21e12634c56b0c192ece2c98d98971315842b586108f9717ac88e449d8ae61852131c5930de219ea116c4e30919014611687110e3e014424e87cb0d6607c40f1826302e91f2e1168051191a4ad43e58263188a32dc207816b141d1f2e1168051171212762c98d0f196e128434086691a390b0e02a807a80a308b464692b50586129c028405f807a05a49304051845a32346d0805100be33d402a80410b260e8c1cf8dd904821bc43d487a30eda1d4c03d927d02ca1a8c1a28681143a19a46c3849d1b05017e03787cb191a4ad46258d49256a017c6b58d9080bf0e841a4840f1709014695a805f00a22eca02fc25f18f501466d092ab00820efc2c982270e3207ac1d183a504821e843d487a30e9e1fc43a983d124fa1a8c33f86810de215b432c85730cd209643cf84f500a2006402f83e3085a10546344da1a56a0b0e6d08db90586168c1d1839f0066015412087a90f461db43a9807b0b8205943518a1d068a35ea6ecc5a30b2609043d187530b7e170431a86a31b3318346cac5730cf932366ec8c8d1a1e357c1738cd69adf05949414c8d991a37646818cb705ca342c6b5c6f3250d32363e582e30b26323494384990d0619a46ca4c8d8de61bc42518d988f97376495a8c8d1ae6010484e85930f461d4c93e86a30d02))) (q (q (ReplayFast.packedGroup 6 0x3929dcc15b09254ede0c681c6a76b051c90e510b80f21d9c3a8419589ee13c40ca91588fd31ce488587e8a767149427b53b18b4632a2987c033261d4ebe193832115bd4eb68518ebf1d6e10cc75c53ab9cfe39dc21d8e14a7532b3c19689eaa74f06640c98492a74b00cc9ad805521f14e8e0b08314a743010475b52d3a5a61e829cfc01b012934be1c286f8993f010464f4a2d9a5e1e9207cca2d01f14bf62d392fca73b4234778843520f94e2e097938aa73704b424950d58072436c3cd40c98072436c0644e3b9c5a0b9c72741d185ce38ea0dad0d5083d06ce0d981d103694e6601e909ca72f00041e8539583860e4a9c3c0a5270d3ede7d68ea5086a3eda924c20724912f9652084cf17c94e4e0cc8366819b03347db8fad08623ef29c8cfb324b203529c7c05326e54e362d292930f5b1eb42df538b86a60b62926c4cf24994e26345814710794ab600792aca6f34de4582831b164d4e1e0db80cea70b10cc43053838f621ff487e53818876113a9b4c01126d14dfe59b832d16314df63a783e4a6f700c47195379863e0ca457b537795e617f457353758bfa2ca27d9c1c301a93e968658078819b03347d484371f490336219843d1f650326066800301914dce01a9372880b101403092faa6e701e4897d12f10c12c5e9b9837906d62c5a9b9cb0906e62ca2762cec508663b0274fce9f1f4a10ec74e4e9f888210cc74f5371886a3b329b7c0a701a54db65a3936b961a0dbc58d5369803202529b3c12b05ad4d9601a8053252632fc03c5363842207129b0c06107ed4c0698083d080eb00cc03a520d8b064832165c2e5059521fe2f7887e90fb161c43e5211807648429afc03b190d4926280924880bf0bb402f51b5841246d243dc3a510f5299e8b98a66a677082c99d51e5807a4792673c59319cd43be1d090eea6bb169497f51e781c2479a8e0c1892381474610491d090ef142443b535b80664bca005c041001535a611b8d68a34f07fc8d341cb842a072a42dc22b10b51fa639c87e8a6b30e2c1c9818f06cd4d5e2c18860a6ab026c2f0827ca6a7138c216521b8d3e486a9a8c5a90b561c9290ec68b060111462a5921d08a14d3e0108013022606fc068534d832213d29a5c06907e94d260f381df038d4d1e2d783f6a68b1c8c38d854502be12f49a1c06503ed092e2d2824a800b01446c48d511ae60d2417c800480eb329403a48bb8cde0b62072c54701ca07da45cc8b9117615f29a0c1ff041208144b95059a68210f42199058a683412c21b9046985b04fc4f44a7194e2050409e8a0c94e3276c09f8a9294cf299c5388a67098a30b299fc5f7016614a4216533d8c5215f299dc0dd2456461a436c73910d94ce606f861b08a147c611091f0a66f02c4275842ca667029c147533184260ef2860c49b21814cbe2478d4b8aca352a995c74f0f3e105492553258b7637342175323899e13145fd52bf97fa130460252b1866605da905c66b0cf9479617682409b9b126c6e690c1a61a129c6d84dcd8b324a5466185450a8634fc84c8dcd1a96123a6e6cdcd18e7126c6394dcda12e373424d8d209b9b0154647858502d60b0c8ab87650e9e130c1f24dc38ffa1ea26bac0311ae934fe02690c09987330c2dd842e9987126c6614d39806633f695f884899db37241204ce78de6183a661d30d198517fe3f7884f0bfd323e2d185a5261a323c66184991a71323e2d185a50b764c34661849b00ae4a446474cc38a8a151c69f917b1b99323e2a28547191d32fe85987649957014c2e087ad0495322e053828c905317b4414475b96961d6a61ac76f0ffd1d6e6558c9c885f122402b808f191632ec217875b19f9212e2c986808eb716148628cdb00821d6c4254b4b8a82151c328855e9097150c9588ce707a210c452e8cf28cb716541eb442f9096023c2448cbb0b0a015c645865b0ac6166466d8041085e339c21983d1257e1fca217c5430a8e02a4217484b8bbe17849988ce68cb7196c2448cbb00ae322c047884b2132336a425c84b19f2339a425c2270b0a4c941e2804108660f443f5879f0cb21fb43a98eef0cbf1a8c340455f822a11f229bc22b0b02370a244c0572286322a062c6510c25015e0629309018a023c67e80571bc6330c2c08a6d19b600ec220853707a1015e0478cfd018a378c6618057197633cc2448a6d19b512262cd84430bc24c942c0803b0abe122232dd30d19d9157e43e8659265d14de2f0809b088200ec9914495a4163bba244c44100760efc2f0822b0abe212c3ba85211a75015e9958cfd2666031404784950a8e15142088c35264a33b42448cbf22f6338404d80390a6e0f142f08585044e42743d087a30f6a1d3c3cf875304fa197c32d85bf0c6e18e438387c310320a6c932805707c512261e285e1013600e42c282270a8a14dc2a18547213a1e843d187b50f3e1d4c13e865f0cb616fc14a82970c721c1c40c91e5169612245a4533580a621e224ac49501894cce06293319bc6330a997c6d10d054cb615e825d05554cae98480c4a653164c3799318a64715042a19322a64f066c29753238fe61fbc3bc884f0196181c530c19b14c14c2e2d285bea57f161495f5211886a0f426fdd21107a103169858ce718fe336c01d808f0b0610d41e887ef109e1fcc3bc809d016e15042a185470a5e14b46fd819b0da233f406285df2646) (ReplayFast.packedGroup 6 0x536e3d5935a9a93169402987eb1a9242cc912548b81c2522a3f4c20d0fd1536633b8679267953561d186950e494bbe05992ee80d701aca6a54d7802a008c069406380c60962a6ac5b707ed534e34d84bca4470d6491154d18cde0b529ddc4ad2775533e7b38f5508623d7aa66c6710cda1c9225fc6970e4a19c425f54cb887e4d5aa64c1fb03fa25f2a63c6670cca1c92a62c6b12281530e2cd8682a9831b0c1b3512d81c244b2a5fc58d0bb552f63c687df075152ee348868f0af9496e104925aa9730cec8d554b78ba64c0aa5ad2ed0ee2107292dd25b01fd0fb636086bd0e2619e49dc83ed223d52ce37b81c680ff1a4c25e407d80fe000403e54b18b2242faa57c5610aca4f949dc849300360fdaa56c3f3285e52ae2d98724a9534d442ed54a7a28e071a2cec59d217d52963a28550a94708c4155514da29a0aaaa50c2092899019603283f4a1530cdc854549f84120eba3dfc61d0c7a1efc14d548b8c3e4994a45829aa93b496c07e4787807a09043c38142a93719a424654998ada176aa04c5712811525e5728b1906f22ce2a4ac26d02ed524e30d944ca4db037c936549191ee23e40154c698ac231a2845c23502a2055484552e195c24b84579548f8be6109a2e6c5e90c1d171e2e685c7223d52368f092652917206c3e25325a64a023a8d8c73723620eaa95bd2b70471075e0eb844ea913048408f900aa90f4bac9b18534a90b1154302547787925212908c58324214b2601892c8a6bf161c9af54758c8651da9f5c58b28e926261018988a7671b049d953b58d2a4faa192c325276946f630f91bc847f00cc11f54718b1243aa9e6c6c127994e8e34f93a2a46f0e1491b44db8a76136a90bc53f242d3b66a258ed8a57f51c495f534788b24d1aa42c5af0af9520e25b84e3277151c6266947093f7130426789faa8c32c6ca308a80a9030fa490d43d98b2a0f62a3fc0591925348e2c58d2297bb13245ee4a658982299289ac735226a18f28a9d15328b151f658c947b90da2ccaa3cc5af08b218caa27d44f164551368c69153a2a65132a3bc59527f143ee02c90faa8eb161c2c18fbea8e716142c4858b20f951c62618bfaa8db161499a534587e64d1ca2d946d09ce4d12a37c45f01b151b69a3945b0036124aa35c05500a63f6aa1ec675287951a601e8e24a8cf16241205465948a13445f75449a8ca2c62a16d4492859519653f836d1615518e5a284d313ed514e102832d28b12f965f2943389a2514aa16d433285951861b68b0ca8bf1c8c390945d825a123aa18c0150046035a5fed43109a213145fe545b8e3616bc9f2942ea7371c8c390939aa6ff4dfc4fa541b8b164e3a926d24d28362932a2cc7370761515e21a94558b16327aa29c4cd1479513ea278a88a8a305ac797544f86da2c4aa26c7370c79512e1e483c7081d5126a19820503fe2792892c5170a95422e16b857902a541c62f78455084d2e0e105912490cf2e0c8458867088610fc8385125817e1464892544780b20932a22c1df0aa1510e811902b086640924c4c20503f62622a20cf2f1ff60b9c7c4543f90a61b52426c84d0c0103e607c854aa87b04cc24949bba87a50fc4dd832b12f550fe1938329130550f657889ab065a25daa1dc043012911463958450994b329403d541b89a2506aa1cc0150046034275ed0431d7a110481a54378e6e0eb2a1ac7330759445621a8f54978b17f488a4aa78cd60b5a54eca9d17222f141b88aa6985b0504616405f8b12017aa19c20d0402081c4ed54319492130c527542f8b5e0fca923c21f0aa12e1e2b08b868f9b1f343ef4ed5a48e3b52a16ca3d03f62a9276cced90b5e103a5c3c5630c652a862c39372953b2a8454e836d170d2a861bb836b15414fc62f7842a926f07fc9f8491f926e23541bb891ea857029405181f6a853003c00880f0a84f04bc1a982d2a84b17c41465423815e07daa10c00f1779507e4f2814114315076007801901ad506e2678c04a833051418b5417830a076aa0ac5f10515504e02e8162a8230ddc918540f899e27d2a06c31d15ed502e47c88f70af9502600e83f6a80f4c142974ad581ba2b52a02c56d0ae618caa01c53f23821aec41f5401864e2bc26a1d4011a8629daa00c37706d629ea9ffd3ff062d06be29081aea7b74f6c50184cf16c91ebe0c183710f5d4ffe0f38366a7fb179c30753fb846208d4188526f8be2322a434d26f0d720dd443486d8907f209c41f53f98bce184287cc03321f24d6a99ec62d26794fde545837b16d54dc682d9371209d3d967b284991ea92c1e1908b06a7eb0df453e53f3965e130c59b53f18a3e1cbc2fe837b0dbe472c1d653ef966e4fb626889f4a7d7093c19c93a2a7d30d0c386871b27bd4f9e2638b1ea7cb12ec25b815f07ed4f8e58c832115f14f861e683c9096d4f7e2ec86b2914b2284452857c92272444489857c921b2424486857ca7bb14642a553c1a78227b40a089d4a7b7134426689fea7b319a434053d786864c0a9eac0f103ed4ee625e93b9096d205e055828c8f27470440b91e6835f1b643c981aea7a34f449e9c32d065227b29e8c9f306562b8a178c2f10fc14f3e09e81b2a79b14a48d253cb817e29fa9e4c021003603c29e3d1e716614f160b08316a78704f409f8a9ca78304f409f8a76a77f015469e8c3500f14ef61c182d8a7774e0c97e40e58422)) (q (ReplayFast.packedGroup 6 0x11ec07981171c8a05ac03b87650ed21ed43a7809f0e9a1dd49aa83e3023a030c14a82970342485a794c129088219548074f258252110480782c71ac6110c806843b2012114c97d801900d210a427581f70a9e4a9a78ac0ad08ae10a2724cc3505853326a388f7a998b15b42b285da829b13a4a474129a4ea392421d8f250812101c8098e491e56387c0948f270eaa42d402694dd1de904a68098055005e39242218f29199233141e0848309c634fc9778ef51e2a089c04d85e1274a537ca6e874d01ee03d404f8d3d029a04a43cb50139c9210ec80983fd1e45404e7928f2319d31d5c22990bf001e004467483f69c933924808c01321693e0e37a8f7f8b321a0a724d0171c9234fc01b843b088605ac24d901322b212ac7c1931f1efe49d420383fd2032508c8084f839a7e3e0c93a840707fa407c80a9423a9ba34f2809cd3f1f0249d420383fd203a404c9ad83db87b61ea280bce491a7e10ec22185730aca42f41e9801109360ff480b8407085a508c80f84e32039405e3349016a84715cc215844b0cd23e0480994dd2495392621d84431c91393637a86829c9348fc7268e49216a004c24d8e4b282f19a498fc4e309254b1e242870109bd42e606f81ff072e14fca2c93170fca505c85c527f8436055419b927ea5071a54a5c50b98fc621643f2881b0f021cdc10492530c36037c2c0844f01fa177c05c86072172538a3c2c51510d90c960a387850649490e0fe80bf23a9484e3a39504a3d3158c2b98682a1f702a487945918b224a3a876d291038942de1d081e303d60e7c1c494b307153d9608d84929bff09c40bd4deb8ae6124a6f1c2c11ff5377e2a291e89bb319bc16d47af8e524b1a306c51f0f5d074e2b2860c82030d4c16d40fb81f6074c0804dd18736051c3ca4dc983c607c40ba4db981be484c99c4db78d861a326d6c5610ada1a0a6c8c1910a5207226bdc2890156508a6b8c335116b1a5435948b3916a22cc0154d5f84be4e8a52dcd5f2802296a6afc329065a28426a7c58504752ede51a8bb7063a2e2a2e7c5c90b9e15f269ac58b0b0a40d268cc039048234d40614c15a4862da2529ca53182a131452d4a53898613445294d0f8aee15a43064cd78aea159c3064c998466528a62fc5d50e860ce43594ae1a3ee0712477c09302f123ae3da87a128e10b1e4778d0f15c232646c8803919ae0b1c62f8d5e858f01441d182e71a322b7c11482c70582091c47592b69a330e8c1d28acb05822b3264cc8ef071d317e1d183a11a66126c6d64ae191de335c68783a115c20b9c68c48efa28601441358db90b4a4a0c6af82671af60be41348c5f00a609343d88229074632646ec8d911a9e23bc3ac4d4fa506357c08f8cd69a4f1624876947099e73d94253849b20ed26061028209130132b62f0860698f302a4873447f88fe349c656848918f236dc2508cf29a8308ac04d874c99e74c346f54cad88fe09ac693459d809a167264fc22921f531e623f8d3f1a4d11fe2a08547195a11dc23f808f195a327c6db85410a8e102423e8c7901e6350487c447f88fe327c85b8db6995b32b42c485851bfe19340474cad8c6a11fc64f8db7195a42dc0474cad991e16fc42487ab213a00f46794c9f88fe162c6a78cad193e150c2a3912b1bbe192c2198dfe995b353c31a8cad18f2162c0478c8f1b924d6a6a7c47f0a82151c2af4cad8b16010423f8cad011e323c84e87a30ea616fc31a85410a8e043c23e4cad88fe15042a3810f081a4c7a23fc47f18f2150c2a38d4f1b6e32b46ef84270ac64a52656c47f18f2353c6db8cad0b0a5492656ccad013a11fc63c8d4f1b6e0ffc6e883c10072089c84e87a91bc635c43ac80591b9a5496205808e9bc7102c02b4d4fa61a12646f5447f88fe35062a2854700a601546a0447f995a00e411385410a8e11fc6a78ddf0786027421a843b1b6e37fc3288cf308ee35c41fe875102d637443b382c29a9f4c246ff844114da36da3aac4ad1a7911fe65687551bbe378c6a7809b28aa36dc9868deb078a11fa3aaccad07860274a2a8db708ff11fc6b88cf288ff00e411385410a8e1d643aa87a90eea4d6c06380f3011e1954203847eaa47029c873531f8caa11fa6b8c121023e35c498f8deaaa43401c9dd900aaa3f16149ad91dd19794b4e969909ca1c70cf4871551d8322085429381c889bf142426f51af8a1248c48d7886aaa3703748fa55198d2612da8a4c6692291309e2ec853f0a72134461354ed808653b2a8bc1572a2b083c0ba55138b3219eaa88d0d9287a434aa1ac6d9239650d2a87c5930c195436362857d084613daa85c6670cd24d32a83c19923721244a8355098332541e3668362aa0b0d0410c83bc90e721cc3f383aeaa0737cc2508dbeaa031a4c86654f98796164ca7c54ff83d213e28dcc19923711b1636286c90af953f62fe8dbea9f70ae406a40038a7e14ec00154f98bd615f2a7bc03b29d220041e846458c8a1c92a7ac53f0a7602842f28420a9e714fc29d853d0a7230a41f48c20a9e31eaca3854ef9b864a8220dc0a901a5000e3fc874f100a1fac20d800307a153a629f853b29d153b6054802aa9d71d3c1f044198a7e14ec2ef8418a54314fc29e92a0a9d3027420d54e780aa0f8204fc7b5013e09fc0c3874ca9cb139c249848f0d2e4862a71c5df083d53860178078a9bf1e849ad54dd8ffe) (ReplayFast.packedGroup 6 0x3df61e483cd1f0212b47be4f2387920f3479384ad1e45518e2bc85671c991f2634a8310859f049c1a482cf0f924512a2dc18f06bd512e2bc85670d05511e2ef84330c054e166a4935698bf1a5462f52618b0e4e1248bc61d0c36245c9308944a853161c30190dd10c144be897807aa847169ca2353eb89fe1e4a9eac20b01f948ae105922b0a954f2e29292f6a26b186c89a53c587920f3429e853f116e48544a853bb84260e1c8ad5327855a23d297bc3cb079a4bda97dc5210a26237a0d7c141035d4b2606f84350882468c8909252a5531764a2552a787920f3490ac157097118fe90a863ea53b086ca5252798d264f82930c63107920f2c0778462a44b079c0ef81c8a43b0454012801701a5481e3a492588f6703bc3d951dd85620a32338c671091943de8e481c6a03f0cec90350198bfa44d27dbce9f1f6d405e2c9861089db1c942769012a02b116ca14500b9c02110465746db86de1b6a6f2c441086a3792804c5b30d264a72803c5e70bd21c927f2d42b27a93eb6334868293cf4f0c4f3814114352f8e39d86b297bb518c5a04b91947e2f745f14b818266434a515ca2b17020c8418e8b909f0b133c6154f6582b616f2794c66909253c9638d870d0d6535c6a3993eb1f5a16047d54d618cee19e42be4c6f8f46156c6374d5d8e8e35c25ddca4306e628ba5c0ca1b063628fa515cb8114560c9c5dd4cc98dea530a440c4991dd520ee2d9869307f51d7e04e80c68ea33c0c1728f848dab160c2d293008d4b05841fd463b82ae16f634984ba892b0804281854a869b1b5442b863a830f1a7c9e24171892a4d5a094c4e3287904762208129030e391408e876f0f5651c43a88f7a823b21240948441030e3914017811d0b7a3deca3887a90eda05c4807840104de1d7a0b8c44102523deca3887a10f6a061c08e843b201216ec20792a308a63f949aa8293069a0c6413a917d02e245ea1a6d4710f421ed49aa8db30f521db48598589025211040c38e45005e35746b08ffd04ba3f0c2d28053244a4cd414b82950b7e170403d8147243a03dc31c86a5064a1f441a6883a8b7b04a422085bd109204a4220826b04b6403c7e185810f7b16949304751805e1d423afd0071ffa1d5e0b782c28ea3096c1338fc31ffa16de02992a8830f04742208129030d13a622a80d8830f100c2069007201e16042d1826904da3dec7fe947123ba49820b8c5b704ba436412c411d888204a4221900d0876402408e85810ea205c42a78187200e046423c8481089618d42748e4524961d3c87b44e982e204643ab820f07cf4f2c4ca41878a9e114c08c847882e304a4220843b20120f9c05680b100320b1c6b18443201a07dc0b8900708a64d1c3af83f7096a15ac21384e90e4a153432b847682e304a422087bd1f8605c4722843b20120f9c0598fe500420474221900d07ba505c80584ad030d1ef60948441023a05c4722843b20120f8c803825b04ba3dec7fe86a72a3d05c608e8129088210ec80483e7016202b41638d6303ee1d5c0b88ffd0d4e1d442c085c110921eac1348cc88ebf114c9a5475787ce006400892788ea316942d18fc307c6401a245d0cb0b810f9e08e8129088222047e183e71c8a014c01785a50b02122c3a885c10d4e132c7fe807b0ece1e8c9ad82671ef51d46094844107ce391408e88811f86014c017884710921db43d5807b26b605bc7bd85bd84ce3ff2245c12908820f9c722811d11023f0c21d9009088640347928fe5091616f40c384531bad16f627186690852123429784532906545c349924c8917110409482c71ac6110c806843b2012153c24584e31e2a04b4a0b448b88861104094900d0a9a0f9c722843b201204744408fc31e4a3f943a882c71ac6061c3ab8453295a516c2148ddf0e4a1494349867a830f1104094900b078a014c017809b045216046ae8d61200e548469e93bf052a1ffc3a780f70f7a1d7c3b7800d108236cc67782c3030e0c9465e43e7823a04a422088811f8616942c08443201a10ec804811707ce10a4215847b08f2138c2b585630ae618d4292900b26c2401c02c84ad07ca1d3c33d88410d4616f21f3c441025210ec8048443201a04744408fc31e4a3f9404d85a50452112c229900700b2122c1e084e326a615cc790803707ce1ffc7b2800c87cf0f9c255848c891704a422088811f8610ec8048453200e01641e0844b0886403408e8f251fca026c2d28229201609a47bd803928e21e843a7874d0a6e122c1f34f258bee4a8c9a990070342402c14993ba910304a4220843b20120f8c8038245023a096c12f8f7b1c8a51c43d487fd0b460f042c08443088204a4806843b201200bc02a924b1a7a112ca45860508523f94271822b01362204805848b0eb104762208129201e04741308fc28ea317cc274842c87c7114c035411d8252110421d9009023a115c794810908f5047609484411e42110c806843b201204747f285f701664d4c24d900a834302cc2fb828c823b1104094900f0caa11040948443201a403c79080371e4a401c08e844b013610ec80481a100b2169c1e082290ea21fdc1f141a188aa522427182712912046c1638d63034212042a69013a99a124a0d0ce45006e03cc236932701861dcc3b392c904de3ff208ec12908823c9480380590b4e0f041148f21006e357421d90090c0a3f9404d85e11e52)))) (q (q (q (ReplayFast.packedGroup 6 0xf1e2798265003e005c94e848511be4bdc4b38509078d009697d83c6802f24c4242801f04ca009400b83cb079a22242b3821b0aa24594238846f08ca1c240688cd709e2225c261894e8acf13cc440893089e7130449843c784ca0f1c1e684df9ec23d4424d9072890b121400f88d504ca497426088a7127d12162bc85670d01007e13285790ace15d42b784df003e22e44af848524ba221a242c01f11b615d42b785670af222e413283c7079a04f47b08f510053125c7a7401f84ca22ac471889d0e8a11942a881dd09e61314014801f004a005c45e88b7090a22ca444c4c3128512161e583cd090a104c47084a71eb1099690e8264910f13444b142cf8cc60b3a3dcc20f038a1ebe0f3817684cb09943d784c10f724a9c415c4cf21011ee626689628f5f099493c84df114e130449d44df8a9215e42b385750ade238c26788b884cb22443d782650f7222243d784c30af220ac4a7826309bd20ae0cd82650f721ebc44d882b094e484c1a188ef123e52ca415c7af113609943dc921311ea066c822882b06ee0db444386f109be248a443c3cb079a24d23dcc57919911ebe3dc92a712761ee495387ae8f731ee493c895a8f5f11c4237889312c2254423288db0f5e251a3dcc7b912c6231c44c89248f7315e4014801f0ace00942ba856f002e0f241e583cd09a222e445893e109721ee423786870e261c6c0f381ef0736231423884f908c61cbc44388bd116e4f14459841301be186c8d188190e0e1adc4ab88c8912322444af8895a4f24a9c4b784d111812246a2586f109be252a447c34311dd0996454826512192206261896e90570da41bd921311e90996132944a89bf0f1c1e483cd09be2374470843b11ca3b4a26fc3c9079a236448184351dd612b476f42659152226c47c847108de099415f91fd2796119426f882b111e2254448841311c211043788902905722a41e383cd123620ac4408952911f47f405f88ce905722a413283c70796246c20986f50de225ac7db82e3124d137e29e894d111e252446b8945122e07f40c284850986037c4a7917912560e6c0a787990f2a1d8c42c882b09be1bec1e383c90c7d23962568ece91c30f1c1e483cb079a415a46ec4410866246a46cc3c707920f3483b84ad20d122062428ed30de210cc440489b9136227626288b09137131444e4897912e23644aa891912b1225e46e8895112e226c20985fd1205237646e84131206246c05f88e10bfa239248dc3c907960f3476d84ad1dc1237646e896d123625a244ec47108ca00a400f8025002e0f2c1e68887116622dca2591fd2796227445e80bf090a104c77048ab89863df2454c93124f222ac454894e915724c445583c9079a12e40f383cb27c21c4c27c92a724f24222455c93124f215e42b388ab0cf64a9c8fe908b113922ae4988ec704ca0afc0cd908b1155246e8fc91c7264e246a48cc89123f2471c9938918a1170f241e684b903ce0f2c9f0871309f2226429948ab87924f8438d83cb079a12e40f7846303ce1c4c27c87b907361a1c953927909f6231c45e88b7118a1cbc30d940311560d8c1b4919d0dea2322763c93107920f3425c81e707964f8438984f9254e49e476390898a5a22644609081899a231a763c46f24f23b1c26889429d8f4a9c45849319262257c4adc95b11b625468fe944a8f5f1ebc4a8495b9262257c4ad893a92cb17f4679495b88de25842388893128e1ebc23289508f5f07f405f861b01be1ebc07e89650ef64f2c40a895b1267104c8d149318af2159c2ba856f099e133445c896311ab24ec453c09325510996a318931114e235413288da924b15e42b3867a84cb512c27d85790ace15d42b791fd12be133c26688b912c6484c47a916b0aea15bc2b3857923fa257c26788b9099a258c90988f50e76083c0148025002e24941b58933246e0b5c845869506764a0c0bd82650d65238e26084c511812356a3188a7121a22261e383cb079a1314a2591fd2796227446b88dd0986121446a88e308e211bc23292131112238446c88f508261cdc83592c91dc1240e1e483cb079a42242569080914f229c261890292d725ac76384352089240e4988902914f24c445389029e470cfc3bf48a7a946066ca31933b1e4623d41bb94b9098a229c477891e926b24d48dc8532a9732bc42628343114d3c8e2bc80290efe52e479182d706660cd47bec4c5118d3c8e79182ef1ef952e65789213098a229a99dd463267552ce1e483cd29654cee99d9044a9673d042568f44a6770f3499d54a392622434481533ba676520e24c8f44921b15e42b385750ade1304486533b878e0f34831c49b094e412282bd06b095a418a822c3c707920f3482484ad20893b1e1e483cd1d8612b47635051817e4cea4b5c3c907960f3482884ad20ad24c6a3193e107920f3425c81df0796079c38984f912ae071429948a9a54e1344014801f004a005c45947b987920f3495392790f7222a4268893092af0f241e684b903de0f2c9f0871b08c6079c38984f9028a4a9c93c87b90052007c0128017113222f445488c7116e0e6c26688c1116211bc8fe8471118a227445988870c36061420981fd01be485a44cc3c9079a12e40f783cb27c21c6c23181e70e2613e493c84d1099e25ac4ab896f128647f423888e3129e226409e80bf08263a3aa39c6b70e5a1b627c0c0bf23e9) (ReplayFast.packedGroup 6 0xaec4458325057601d411a8233044a457447988d703fe08d4119822522ba23c40c188fd10be15a42bb82b90c22243c17f8737231a24143f286bb0a1a1f6c27092db23820304a5a918e864b0ad444582bb80ea217c1ce857b046a15a42bb857101ba07f434682bb0efe0d2c0c188e7067e0cf447688e9122622941608d5906490d2e11a8233044a457447842bb846a08cc112915d11e20aec1a788f30d1a01d40c2853b10be07f406e839d092a1d740ed834b0fba1f143eb88ed293e0ea488386fd05f2218a24ac4d7046a08c40a2849511da0c3c18c83a90fca1e44a0888e8892b05142bd8027029e2404237849308d6502425c434f857601d411289050ca20bfa1a5c85f01ba0e7411a82310eba1f74a4f83a90e660c643e4891085ff1cfc8eb42bb90be03cc441427985c63c1a123c61d289901d634689090a72232c1008235046608948ae88f10306125442f839d045e08c403a8f6b1ef20a5c14a8247121e1cd417f88ed11ce0d3a123c235046608948ae88f1045e3de41a5885f04623dac14a8297048e23b435a853910be0e7411a82310e7245d43f287dd03b61a1c41c424790be0a5414b8539073a1efa03ac9091196080411a8233044a45744788183092a09e403a8247057615a42bb8231002a50c447e8611217a3aac7e984411fa10bee100913c848f232c45c88f280eb03cc29c8235046608948ae88f110be0e742bd85690aee15c414b82950d1223b412382b511e61ce48ba82ff0fca076c0a382fb114a3fec046826f1c8640142c280748d13217c14a82b5069f08d41188187120214e442f839d0af615a42bb857111e645d43f281db028a05241878337114909e648488cb040208d4119822522ba23c40c184950046005444580cf04f20d3c34482fd1d611a2642f82971116037429c839d06961a2447687bf85fe1ce435ac2b711e51a2629c885f073a08d4118818712020adc479873922ea240c3ee868912210d3e00a8023019e222c46582311d560bf605f88fc84f3217c44580dd121214e41008235046608948ae88f1030609e436882930462243c15e873511ce2e0c47682fd069e1efc7e08589058246621a7c8e711da08943a0873510be187406e8539046a08cc8ae88f1073a15ec2b485770ae20bfc1a7814705f6229419e8ffa869f1cd429c875d03b620bc42a87d7230e18f41a784fb0bf61ad437c42fd90be03741ce823504623aac75882fd23e91a3611a8233044a4574470449591b2089442f82b5056e222c4658909121e44fc30e87350f8a449c41a8855230e125431e84fb120a17ec360868c91b3242411a8233044a457447988cb11ae22e645988fc9143217c441c29305791f563f283a8844b23a446f88f3122a236444188cb044a469c3ef8853046a08c447a87c9117223b44828917112623c2112d1a70fba1f543f2879103fe09b413788e9044a23c444992311209220e46f891511b223cc396890d11e2246418c826d04de0eac3ee87d511d2089635c8883046a08c411288ed030e240c19b89011222132c450422590be08d41178225046208cc1608fe31ef23f04802834f1c8609e4123935b0066027c3d04919921a23c446f891511b223cc11a823111d223d448b87c911d9245e18d8de2921b08d4119945a91b323cc11a823311b20dec1af818f1195240e11a823106721f2246cc8d911e51a1e34394188d131a2441c48f9807634ea46fc8df11ce23b246fc8e911f215ec11a822f0ad208cc33e874724260ef40ee835f11be510418e88a091f30cfc47ac5690af619f2473c23504620cc4188830f0e16077c1de48e5830606ba471c21922b5217e47382af10bd238647488f106e2232a46fc8e9122a0dcc47848c582ae01fa45bcf0505c23e1a42fc8e7118a217c158847c907b08bc11888b685ff0d2c17e82ff10792376a60838891b7037c92d48d986de23c246bc8cb06da23c246ac20928b1217e47388fd0562217a467c1ef05552326104949290bf0abc2bb88c5004610ac2b494d70c22217c48788c723fa222c46588c5017e07f447f89050c36037c20991d2918f15a400a8525217a219a42fc90f118e231444588ff122a037c394925310ba217c40d87e72346104c482889311e2232415688f291930dbca4f48c78bfa2452462c0ef0c6232620c4c6bb0312080c3979388918314ec0c281fd1f0122f615c86109173143ca3948b78686176413a48b38a3245aa449c199112522c62b4857b0d0522ae31582aa91530d0433f46df8dbe126424d8f308dbf3cdc25390308dbb1b7c37d86dc914f005c2e386468bff0d8c1af85f519150f1e0c783c706ca19cc38482d706624cc22adc55b0bfd22762d285850b81226e34885b891331cb498883aa912f03440219262912b169c64f4893846a08cc366836681f3080428c80bf01f122460f7817691131cdc8b0488784164752440c51110d921ae3b091c310c51f4e3e987a2907f1d149ef482b8d2a0c522bcc381266115d601a912e8adf0e0c15e4567a1563aea279d05920b6413c218905e89e31a2441f886a890b112c23e43cda19232f21e5c1ef08c50f2606f8932878f0e04a2d4265887603f20ebc81b0fb6104c0eb919e804b0dd48bb401fa87e20c200bc01f002e4a9c93c882a803f0f241e680170972077c13293e10e16154444a4017890a13cc132801f002e4a741e3802512e1)) (q (ReplayFast.packedGroup 6 0x1bd465d82e11a0a19ac387871d0cfe24c435946db8db61d6c66882e919a91d6e17682ef1aed1b6e6848cbb05d634322dac31d1771157e67082e71acd151e25690fc88f3014c4804477807a32a2239c51309fa2d8220bca5b17aa28d41958b8a80af015c20b80570a8a150c27e84c11821105e2a08b4087af145427e8aba83db15cc2b2861080af105c23981ed00ae101c1eb85410a8e11da20bc3d70a82151c23b8431086e10e420b8dc11696327220bc40700af11cc02b843908f21d6c23c847300ae10e41eb84170a82151c23b83fd1696328a20bc47908e6015c21c83d70a82151c20b847708122d2c61e441788f211cc02b8439011e0f5c992842f006208a402a83c30a82151c23e80f300f21d943a7924b082e1d345a58c9488f311e4239d3090db5015e02b81ed88e636ac6f4843f1696329a02bc3d70a82151c23b847909f607cc2a081e503da150c2048c6d1696329c02b81a702d605d40e389e509fe278a23cc3d70a82151c2af876087af15042a185470c6a0f5c21385b50caa023c32887611bd20454239858108f20ff42048dc718da01540478c8f0b7e211c3b68901085d1c860298055198516d62da85470a860f5c21385410ca237c43b045b58ca210dc2188dc107fa376c2048c850caa18d404785b51a7e34b22dacc8f0b0a1c842df865910821d3c3aa85b51be91c861e182270b0a16fc995884087af19441eb4717801e4b421ebc7210e2e1b6c2fc876107ae11cc6f484311b8111ce21e84371b550f5e025856307ae11cc9b747618ec232d421c8de88ec3110c21b8ca68db7150c2a3912b14da1b6c6e0844319391b6e21e843f1969193e28b886c8c8b193c322460d8a2e1fa22bdc841197915be45e815b0971127e2c786b12415125639691b4803b0074474434f8c3a24420d7c51722d5030639485fd24e102569ad80330f421ea43d190b30eda009e3a98cef05ee125200ec095035e119c013801d00460054a4840958ad215ec34080c1012a1202060c57b0ad21a0c30680c10bb20254481807510be0a4c2bd8235004e08bc2b480150dda42f415e833f0d661a4c8ac849f0dbe0b7c176834f09463c821a7c85f045e08c418c827500de15bc18e892f111a0d3c496456f90be221446188bf069f037448b4095835e119403a857b0ad20254726929c812b1d142bb807519ce00741178231002a02542b782750d52183492c9439069d183603a857b0ad239322b7c07510be0a4c26cc3b3057912be2fe9152869f15ec2b48683002a15a40d78745217e15440f1854700ea1b94392845510ce24e217ec51920a106be45881af00ea0bf41c388ca85fb217c1a78635110506be44581af03fa217c06e82fd01fa1df43c688e911fa183447844958b8235bc03d4149828e052448641af90be0d3c0d7863500ea0a4c2b78914835f23a41a78729068e01d41b4888b03fa12540c286b7035d1256478889312090d3e1a782b7121d0d3e1a7888b11e6242447f885f00ea0da439c91b522ea1f943c08761005e1f74893881b22d6187c93291bd23c244b421c84af09b21252257c07506d245d43f387390a72217c1ce8875095e43f43fc880509fa4a6a161c4cb0585125693291bd23c244b494d880b10061dbc3fb82c3099243f21a7c90f0db624d41a78577004610ac15b8023002a033c03a836910be0e7444588cb11fa23cc06e81fd118e241424a88c0926b1b6c15b839300e91b6e49a888b11fa23fc47986db23fa245236dc85f00ea0da439691b5293e1f943ef881b10a6479c9328905087610e444986db11e124d603a8387116124ce0a981749263163c341492b972e13045cd492793f627fc2628b54924b01a49a14923817e446248fc72906521b5c8e593149237083c3c481c481db03b401548e58d72239248cc6f50cd24e9c8af49178416443245ec4b724361a5c16b450b8152012c06985950bd622f20ebc50b0c36075a489c227256d244628b9018921b4e0ca1145c5806a34f402a87ff0e9e1dbc420807b09a249f22e1c5c50aa6170a480c03125bd23d62d794aa91db09841554017802e35822e7c0170b9d239e00b94ec91c3005ca8646c5802e1b1246fc01715c1236600b91f687db005c1f645c7802e171a46bc017297522e600b91be914b005ca6c48a1802e4cf2443c0171dcd215600b9170907b005c89d41cf802e073a41ac017223d057600b815c82a7005c0a94617802e185a015c017005515f600b857c8ba7174c3ebc69326051efe10483b08db71cb436d46b5a50242da346c43529ed040609781008d1316148f24687841a26022b8c0a7244511d61fe8ce881d7005c149885f01d50d2e2d79344864b07fca0841898baa4f5a03ac189064a01d4235890911fa0adc47982258a2245aa03ac22500ea15dc011842b279a06241a5885f11fa23fc48293eb121214ac23a94d7039906260c480750ae204540e64571844a01d429584fb0ae20c94479916b121115c615a8188864b23f42bb8569046a08cc112915d11e201d4192885f0af615c434381cd09f614a4482879311fe11a4a054687822a0c921a7c5690aee4bc2192c34b064a0dac474432591e60adc0c4c235046608948ae88f1044a01d445093bb0426364442f839d0af615a42bb8571067e0cf4198888b121e241448988a511da037430e853b03110aee39a88868183024c41e40759196) (ReplayFast.packedGroup 6 0x2a42fc4c638d8e1b2c2e74b81970243622a1c3a10a82150c6314cbb83ee04ac4a74cb58d9a4e4a5bec1bd16f932ce3a3890895c300645704ca7836e22c4478800f01a5328e4499158993f0a2414580110ac62ef264ec88d0d0215843504c998422071a64ac5b100c5323e27a8866990b359416b4c7f832a1232639c1bb10cd2d867ca8b611e7931b639d88848adf43fc2b745b5971e16d451e4c638d8e15f24d5cddf0d3615f24d4c9ab12ee0c844d4447f88fe133c2628bda98bb32fc03d4c5380924dba624c46722f5310e103897a987b1b2c2be4c3582de05b47164c119da205b47024bd591262ee6096915897533b447054b8da22a3d7a5c5ce8b1d2e10cc7474b83841e071a34ec8f507ed1a6634e86990af90d5e149885f074a0a041ab815303ed2df696580d302c622c22f9c5f30a812d86173900296971aac35785408bdb17b42be4ae18042058a254cf8b1f2212a477b4abb86ae0e22377c6e70dde150225ac16f157501a603484b495bf083c0e2492d925a40aa55dc16d1c4529b6a288e508cdf0914028866f061a23a42be492d925a418252ec1e903c2072252dc1bf037207da52ac04b26dd27ee0b181f693c7083c421498788c611f24c0c5950c2125e6446857c92e30964031818f283925be2c1930092db014c2d2926a92d717543a1914b18be25a62d8825892cf4c0c2c988d6822323640fb41038222040c0fb49638b323eb24b0c96112ee05044b94961827a04fc4c3495f92be3a942c08ea292bf16142c48ef092b732cc16a81590bb525660a990e092af4de456f8ae306462bc238cc0b50055176e41583150b56176a27bc71909ed1d7e01c90db0ebd25565c68a1506422df23afc0390ebd254e34993e492a3177c69341b58bbe06d24a7c66f05ad15563698554896b12d4904494d8b1a34c24a5c3a302aa07da4a4d3052879251e1088864928b108c36494ff08c5250e39f85250aa124fe25884e509ce150402b93468dbb148436e493b8436055c0bb493981d60aaa49ac29d034124be229917a925b3d2c73690551aea1d9c3d186891f46129c69f904e92574e8c24840af815e07da492c213031e0e040e24917966a2cac2fe8b38922b0d0c0bc44f5885610a42f984f4921f164c66091e90cca199c322860e92131a4c3594905880612f2481c90302de05ac77b49039c5e05b470c48ff8cf623f433286670c8d23f6a4c867a8477162411d405780ae249247ac05711e9191602b8644914f015c45348f380ae5342478c0571fc923a602b900689db015c27648c780ae404a461c0571af5230602b8dd8917f015ca2e44bf80ae12fa45dc057117522f602b94a89163015ca15489380ae5332446c057298d222e02b94ac80c7015c031488580ae5352441c05726a1191e02b864690eb015c877466f80ae19ba432c057247504b602b812c907b015c8f147f780ae440a392c05710c916c602b85b08e43015c41e454580ae43422a1c0572209150602b872483ef015c0fb432583fe0ddca5e83248913083c9a4817688ff28f42608a38885f1bdc309440d80ae24941fb408f8342464a02bc057011e0f3c860842e87ff133c5d441f3834a34620f2c5a70f3d023e2a190c119b5015e1ff85410a8a24ac2068875011e015c23f81f3187a150c631853103c907ce43a8cf918da07cc9488c6283e721d404783ff00ae11fc691843303cb2974642408f811e0c6424481f303ca31240bd816f0e4111de3d187531b4d023e3fb8875110a122462483ff0d461ac40478c8f08ee310a43ac875110622161ff8af107fe15042a284cd09862ea2441c5d90d4612241ff808f191e4c344418d21093610ba441c033195121d61ff85410a8a24aa3fbccd1261a126c6c247618b9615f2390c3ff0a82151436dca190917130450a4489891209ac04744898b761224245930d0db634fc6d846db8b76126c244448ba61a31cc2c185bb0915157e2b68680893f30d42a343ffa61a127c1ff85430fee34842508d128a87015c63f847e87ff150c1ff8875011e1614390805708fe1bd43b085990d0619ac2458c528a631104a2a43ff90ea4c94298930d0db60ffc64e8db10abe15842c98a551b823694a388dc30a8d157e36d876107fe358c335872100ae393423f43ff8e42015c23f8875011e4c942c28c8f0dea4c343b091410b320ffc35186830b8219ac4208d6d0abe1d3c2a346db879e150e860849e8a63015c23f85430e421bd42a081c30a61127e390805708fe1bd436d8761085e127c66547218db609b43fb872118ba31241778c428e4321d404787f70ec2015c23f87211a0a19ac6a2848b0b0234b2390c875011e4c9464785850e4234e42e047218b0a1c8464786db0a8215148b9833d0129122e0478721191e07cc2a0854503ca10bc0ba890122e6122a43ac26f0db5200e01992c08fef099c36d47e780420a3a36dc6db0a8615143b08d552262361424d8cd08ec31b6c3b082e505c61f9c684826b09111f9e137842e8ec31d843f3930d0936365a3f3c057260e11fa3b0c6db00ae11fc66a8cd1298a10ba38ec979063625ea36dc6db04d61b6c04784891b9a1b6c24482e105d6091418c805708fe15042a1871d2272356a38ec59b0e3a07cc18a866b0eb70b5c0098bbc8e1f0a0c1b246db8632015c23f86db0dea1c3c17682df085e332c2c793188e1f0c6436d805708fe))) (q (q (ReplayFast.packedGroup 6 0x10c481e455b87a2156c4b74201841608044b94a27806a010471745d78636289a2eac5d70baa447c897d30322431a4c69c511fa49a175e2ea8275081e119c2eb94b71076003c12145d794ce174c9ed45d58baa175c926511ba2aa16fa88ad033086e40ba886c8b101a1441e81b903308863ada882c0d12759440e449848ca1df22348c050db95e213342688a18945b28b484e50c18de2184a665c9f5167b13145974b0d932e2cf45408b3f15ce2c340fe8cca8fa743043bf432f865e1f4c12050d188de0354864d1fd0c25431e3a482b9272143068f890b78ca210ba855d1f1062b04547d9406b80d60c52850cddb05ad12fe0ab89ab097e1c6c8a49476a11732742a0406980d2118a844c6f50a6942061198ffaa0ef078c0f8817aa0d31c4c3478aa4a0bf178469343ef83c2446a036c3ef00d90a1614282aaa0b718c43d980ef229941668b58b1a862b4e8c1f9934b0b660c5282bd2f527f20aaa82ac63101de0aaa624cc49081d414634c8310a08b045452a5039806a00fc71050318be217d42a240d7814e035a80cd25322424ce2809d17b081d401e1f4847ca00b164c0f68680a0070a84a1250018d26249a7fdc6ad0d521c8444689308a0314048b54fe7825e0d927b0cddb05b1137e3a39330877b0b5c87f8f64843b08743a383bc88c317bc21584ef08c207da014cf6109be12940144f5fa4be3d7a676c4ad12192f7e2c285a519d929ce44382aa94d313042678a68948330bc2628a72947328e426184c5148128e65ef84d114710d661ac838a93bf050409f89de9fcb0c141a981f696272d9c5898b229fc7129ca414fd19cf23e8226ec18509b923960f388e4869f081c1a74fc98d2654645f189629f8706f40db81f69f5b00ac6edc12b1bb53b6e7478612916b1d1445a4eb9a75a3edc1768b8a8acf42ac2b38edb08623ae25c6cf3b1f260b9c8004b8b97162e3421d84411e99183e2c988e90dc2183a7c3c58523be42727c2c5ef084d3e0637286829efb4d4c2b9931e9ef72a9c3358cf9825e04ac67c82d4885b17bc2164f5fa69a0e327acc6830be7501444645ef8bde17ca416d3f1105933f667e889c9e9f28dc2648bd68ddf1c8437780749e6f19e439043ff898a0ffa775c5f50be22d2a773c6f1176512fe8c884be9dbf325c2208d8a9db742ac75b4ec580823b12753cea7023a3f22768c70123993b3e03f8d389aab355458c4ec783c2118a416c82d0a811b269f8842b08521b245a54a6f8a520732532cec714ca29ba763c4c51f092ade28a8513156d342601d8d089d8b00e401e8e8a9d6328042628b569d2312f425b815b282d22562f088948d2f19ec94686969d1f164c37488e90c21074e2b981d29cf339e417782e31e5539e680282e71e9138b625384991d2210d47ac4e1d9ef63bec1728f969c233f9c1738f1a91cb077c0e241f385de07ca1b9c37311c937d60f088909bc711046f148df80ea237a6c2c5b3218d23b631888ec928b19cc6c246298c5225120acc15923590f6620483d89be3138c2b1842d004215942494de981160214048801d005516c612285b0869b1ca41a64de38bc250a204fc22b013d0f1e1c083c699970dc48d74131826253925f3c20f294d2ec65a28b41098e2cf2564cf0d05ce3f0a552c2b9003a332a1bdcac9154a0de41bd8a9a86270c4c9fd815c954b2e3c1be8aa495932b245f38377176128a6393943491734fec45c46978d2e12da2dac5b51bc6286418d8a289bc70c841938b7e9bbf10cc81c4ddb825e07da6ecce530882397a30bc6170975332e42a8cca9b9b081c51a4dc79b8e38442198e169b8f110421a8e78957f144455f4dc3825a231a55fc5130a2a2afa00fc72b003e152a6e0cb19166e0ca45724af9966e2c641918af8880b23140ab840502f536c63498be29b574f445019401164d36964ff8b65065a2c8a4d5c9ab0a8134865998b391632525c6904d6595e635945714d97962e4b826adcd5b13e52d665ac93f516511fa64f989ff1ab61fa26c8c73d0df136161aa82d49af702c42144d779652145c58d4d599ab227ca4a3c393128e0e2a3c9c79316151fa66b087e89aeb503c5994d6f83fe0ec26b6c88d2401359e59984cd166d35961bd8a769ac71c5437c4d61940a145c4fb4d5b940a0dbc4f84b1386de2c4a6acca0506f627526aacb3906f629fa5acc37906ee2a3a1d5c73307552d565ac8b6509862d525acc4cd09822d6269cd32313e9237646e83929a5b497c2488cb48b6301442d84d238cee1b9433c885518d931ce8948c729a43183459545078a0e2d7268cc9f7167a13245a044f783d613da4fdc021016227ea0c9c3650326253c1b04d1385ae4d624fdc7f713f534361eb8c170a122af21ebc51107ad140e286850317d912fe25f94d30af9342601f8e809a0b1a6c2dc4cf9874207da674c075002d1eb62d287ad19dd33862c2896c99b715848bf4cbb82a605da44ac3c111292b8666d8ec486b70e841ad8cba91870a2457088c299b710ec8504cd7a0563ad42209022976b061c035921a94672fb48b58bc894472ed45278a23064628ca373c6e70bd218525dfc69302c52ed65da8321065a2efa608c16d02de38725d4cc111751335634c831699a312c42a04ccb8bf215f2664c58d0c21330e4468680917b163c37288bc987b0d9c3638c3c998302a423144f586a243fc27a85f8997f) (ReplayFast.packedGroup 6 0x2349ed52df89a6493a968c08d27dd4b260468bfca583147c54552b7a7ee2c925c8c08d05722e42584cd431612474a956cdc702d62e2a885c3c100aa442a727ce09023a393a336c4b10b6619b43504fa59f4a170288ad23722292e765cf8b9d0bfa2e52954c26f02f12bae2618aeaa54f16248cb9470811b045c6e48117011a05e2934cbe30d0524c649886e30a8904c69348131242949f639f9246842f23d41fc408da4fa11c41a1808d042e04248a3884327e54a6e00890b4a4fb023410b926306862d52753c2e31d4d39be93192be9b8f371c737500d80a63942167d0332096403416e82cea2ff0274a714abf957e2d9c2908a88a2ab165c97a40b1816210aa2afc5610abd428615c9004a0e7166491a4d9f9b3e14c46854fd18cd6475a6b2cb591ac935ee53f837716311d4673c87511fa113ae2758d7a960b2c1421d906e8a0728cc555850317d52c26584837114f92eae8d082ab20aa50ba570cae126e12a6654c8ed71de210f47764a99953241f421f90909533110c22090788c1f1c4c384860e952f2a645d58a96a04341cc8aa4817a142205c7f34f679f7a3d9c1739020975745fc2868baa98871a1c62149b98d0e49f410189b8a5131f341d44c3d83ba30f293ec687188628f2100d4c904022af28a4c20322913d6e7b484411d293b8678984411d0539d621e84331eb539be73a8e6f0876383a2b7d21b0add243e1368651003a09bc93d8593121e1ba437092790d5619dc770840ea4f31944802527183f2071ca16526b9ac227fa621c20b1885462e2cb9420929f462c4a74ee191d23b828d8c46f0c25409e318847c9fff0374070899899c74d044ed4c1f99c646c2499c5390a7a14fc60f4083810624ca7c8d0271f220b8c7ff525583ce457a8d1c5b104b145fe54c8a9a9dff1a9c9064cdb89323bfa437ccdb251a13e2407c80f10dd3e7e8d18af096271d1435940958b0a0252518cb13099e28c2489cf9f1e7d02ee05d807112253b26956917e91db181476448998c5a2262142c7451211039e073828481df03bc47645ed89f6219a119c2330bd9250600e82b9128113d61a984f492b719ac4ad4c9d8e1632724b8c3a112e131ce0db8c72917b1bb445e466f846a19ba47fc58f11fd247e1bc891ea477400c1ae4b6d96da28125b9c61b16e506a68fc81ab03523a1a918c25305552db65b684d316cd487612e90550579482680185409fcf0b5c7f382d4a3f33cbc81381a71d6947de5448377164547d65a284d113ed478e96580d523de0b6a1aec35d0a8145c615e825d22e1477e19e88e28403081c10051d785ae0b540979150a3ab093c15e51d39a862b8a8e6c2a70579470e19b90a6a383520453351bf849e4e8a044c089010600aa699c70b1a6546c68be8258861f0c44187870b288946be207846507f546b62048178a357101c13a51a395260cb44eb519f8e0246c254cca99152d467691c9406953313fc28c8a98930f261c2405199928a509c64a519187fa486a076c01d07fa03b423e498787fa261a8c7c013273d462e1d082d2a30f01842019346a3033d4c173900ea2ff007496688e6a2f3015443c94e10aa7154c9be8764a2ef07842a8497f898625fa839c2d30ce60d92836c72f0c7914162828aab0a122faa282c5050a3e2ac2809c2f7068931a601a803f1c31074e0e98c690b2653e49fe84629a1b468486992b287af0f5c6864ff189fe14645584d0583d207840e24bbb88b6103a5d0c3dd26712ad6232901294632eec1b58379146103b623180e981d203b2460cddb118122661f88d048e332ad42618aae8917133c245436f86de22620f9c09b01e607ca1f5c3eb08b6114c38c46718d8219c2167d00d1fe241cc167906c8a2314445d084fd174545863859160a2e7434c5334d0d9a1a141428f8ac6a2e3415423e51618e261c6c4d545118a2214145d5515585ae05440ba514da87a4c1483d5149873a546a7cfce89086a3d0a0c9c19305aa5014479419386ca064c0f49405214134ce389871b0e3e26aa67cccf905ad25264a48d329dc323d42be4b0f9f3e3be40d38e9a960b10d4220908c91e32d4c58e836f161d1f9e0df81b911e11ede250843308823b82301d04f0c050c7e18f831d06562c122fac7b71cea110c707435d8bea0d743f388c089f31b1427c513d963621b45a0511b80a6169488d5139933e02fc5444c53856e3702069c17901a52fbe5bc84f886472c8c5b2832316011a6634c91aa948b2fbc2618be8919f0e8465191b8815f02ac057471d87ce2caa2eac71d135114ae467882a81a7034c2ea846f056e4dfc62f910681a7194489c86550baa0ae400e8a4508de034c75f930304ea166c46b913b07ce14ac8f440d38caa44e415c82750092314c06980a92606166c8344a458caa175489c846f148a4c0c262869317d144ee75b84a71d0d44e62ea846f27dd44c60f581e325112df606a80d300322df2583ca05160e2ca288fc9d5064229e24c7c98f12e94456a84852c95ab424c56a80fe931f263c4c95107a7c627d2834c69120d143762f791109ce311047384cc18146330218fc9ef14060c7c4f64dd99bb2382a827d0dd07a141063df918b23a13afe8838ebf087e11048204ebf9d7e10f475d503d94fa02fc4c94ec9a2a24c146bd4ddf9d923b048278443209525ce9ea925515a925be4b79115087a377a4b7d0372082)) (q (ReplayFast.packedGroup 6 0x1c8c231405ba8764abc02d805d14b50db681e80bf06da2642337d0d90cde4e8a032d1a120aa01945d54de18efe1202188d17b0621009e3f587f30fda42cc3b7802692cf161c2ba4787a3d6358c39046998b164cd2160c271058249ea283cde11c0111ce239850716cd124612b869886af15bc2484089841e023400e8adf248a02248a340b381661ac4138817881670d0c0bc8087041e0d0c0bb8179203e452c0f783671aae1ee41c283a11e4a0d5c3a1888d1efe01141a8815102ae066c046801d02a602cc143896716f2223c0b286df1ae23c9c7db8b8b05da1e1c71694889e4f2e54492c63b05da0b7c79084991e4d0d5e1a18179010e083c1a1817702f2407c8a581ef06ce355c3dc8925011a0d5c15e4d57811a355a1b3c18f06cd2fc65f88bc906f22e52055c08d07de02ac0785017853a09d21b3cf7b06cd40368068fca9f5b17ac4c04fa783f607fc4f94f4f87360e5c57b4f4d846a4af40598fac8e1700e467e46bb8afa221c07345098e361c4c385800f002613f2278c70b060e253a1ccc3990a121aec29d84f094c346143d487770f421fd401c85df013a107c8cd80cb09ae29823f3c7170fce0352038d161096d002600480710f0d3cde0108011050224e2550c44115413a3e0d281d6858732f41618d3c8b9b164c2e693fd16962eca73ac2bd076609d232dc44b08f5142e1fe91c881db194488786130096196c28592cb28ea47f40764d5780864dba43cc0551201154e256805510f2154c03c4cdba6b61e843a7951f19b6132c69e44778b0a11dc9ad4d2f8b0a11dc9cc4cdb8b0a2efe02a8ca4929309a413389489723099c134825b151f34fc0694375813642c43ba884f1b66032c1ba8cac951b54445334a8b88a6103a544c0fd27aa26e2343c68707612a1e33b85ce950b014c6524a2d8b1228b2541c6c31a5d25e62af859b12f12a06965816294ff533c73a8f51086e3d3253ec251057929ee15e82a3854609d2539c22f057a096c5394a79803a29de44382bc90a3214447c4a758e361c8c7478d6293ab00e495290ea930b0af419f93ba920b186c8b7406983de01a2466c33d0579232e046886d1e9e44d45c848c5a0b60af241fc4b914cd18ee31d84a719b518ee7d3849b1df50b0613782c08af743fc92f921e8463091402882311e6d13f64428bbe84cb15443a4847a83af099454481d709fa2a2a228c4130ef620548db41d78c6a075c4ea8a7f01260f240eb89d511de2a3c54582651512075c4ea808d130a0c6419e8a7d041211942bd8a828793099454481d713aa086c046898508a20c6419e8a7d11aa1f9453f881b128611945408a8707922a0a228c1d702f22752160c26101a509960eb89d5011a26141058549099a13045468a8514fe1a4c46281572a020f7454180df04ca2a3c55f872b08a2152c380861b10622a2c42994b70682359436c426583ae275431d869304ca232c39d83ed110a150453b90ff14f20e7c1d08a7d14f6350c1c482c11aad075e0eb90168f7f1a5441f41d783ae131454241d783ae0ab427e8a8b14fe232c2688a8d04ca1d1434981d7074a15041f68a8f08e226142328a830406059453e93b5223e15ee2578a8083af13f454584d1151a29fc238898508ca2a0c30d80df0a7e080c34988cd14ea0e740eb8a7d0e6e20fc18c83390f7e48cc46d931722a629e43f2807100e616042f081471036076c99c809f0af5075e1328465150611c44c286930e8a232c1cf91f10a822a041f68a8f0bfa1ca4060901910ba0f740eb84b709ca2a1a310c06b243513f62378a7e895f186c257426594fe1c3438d88cb09fa099454586210c4611bc5448905151a52dc18c8341002e48244368a7c920b0994545846f099a2a22132c4fd04ca2a2410d86350e36476c0ab890524c5099631a84cd04c9476e8ed8264a41313ec8b18abea3b7130c54244fd93aa134427e516f81be080c196945321df454c3f2878110364e0407e44fd93aa405c2378265951a17645458a8d0e2a1c3430c871b119643bc04689850d660c641a08a7d0e6e082446a87e50fc61e0440d885904ca2a2443684c122a613ec27e8abf150a17ec37c8a870cee19e490c916f0712221ca37919284cb02344c2861908ca2a0c54080df089e099492950ef95162a3438d88cb13aa405c2388b13130a476c54790ef1501476e33b8679110e0cfc15e50ef84060c6430c85fd22a60cfc53e5017899e2a226fdc5eb202d37360468bfd08e2299a684d22324112bf62f0827e94af15148774a15807637ec8ed49299d8a34222ebc5d7142924864908bd3040a295a490c20d1b9924765e98a57064e2e8a468c07506d22474490892911662342566cafd24ca2b3299ec3a3058e287476f533b992e10fc6c34b7b86420c9c5bd48fd8b1e23f2857d0af2066126481f4d638e1a358a995c12d282d4c9e293925891e7150418388f2871b0e342999325a372181465a532381021e22652c0331949252612d80d2925724ac4a4531f8ca249ea078c05b01e14c561f884bca62347f48d850c981aa4324240530783fa02fc0d650cb80f2432c65e4a19a60e28641028b8ea61b4b449704969830e2ff2184c541061225a22b2c5610aca3212984d1930b5f16bca375307840e08345065301830e299a76ac1871da94bee0468d74a5ef2bb45718ae70c9e2bca968c47125a1023e0478cb4a5c3) (q (ReplayFast.packedGroup 6 0x287e2d28fa4929b312c2cb805107420e8c4a68af51b3a35446c4927719ea35cc0b482f90692287a57ac05100a600d41d1839f0b0616949b980790ede18440f688490bd617043518a1d1b02098c2188d86929b01441d083a318b231546269277189e0be457a45b783c607ac2db894d04d2099c4a4927b18ea316461c80b7038a3a3c61f4c3998ea045461c4c75811a03cc02885a5058e160c1cf803500a64dcc03c876f109217043518115267925361c782c71b3e253469582c70b6e160c02885a500764bcc3d187530b8216fc35186351a1e49ec63a80f328d9343e16385b700a209b49ae8d8a929b0b1c1d083a5129a17742f0828b0a6234024a6c2c7088200ec2db8583209e0b1c2db858308820e841cf936b0c0d16de1608e01058216dc1638d290a620e3a2dbc2c11b3a078c0f5894924f6045465781c51d1e33d2160c26b04de2534163805107460e7c6838271188a0b0483b85b70eca288c3a790b308023454a11854705f23472160c94d04de341c1d1839f0bb20b04883494d846e0e3c4a682711a1d31d62989455190210fc7738c749a1f194c61f494d84de0b1c028858b008234cc84e87a90eda25342db8d8a929b0b1c2c580510082343c84e87a90eda091403780d30b6e515499d84350de225346c042c1811a0b02699c531058d00960fe844121ca4d546d988f9195a1484394802524a2444a687c0b704d60e3a67cc8830d651e6e39b8d6e818f1e6c063809905312c163358f7e925734cc30b40d18152114c0688dd72a3a10a2458c4532239225e10981c489df062c2778deb2149194e25382c68c0317ac978448580aa432a0f2c3c103c90b2e5a9948b15b909269d68dc702d22e2a120c51903ad08ee890924c8003168c65e8f87108200049be41b98afa20d447486f8828719ac7264113814a110c04b81130286421485a8013282e126c841414388ea025a089c4751ead029605288b0820b37c485e801100263df2052ce950b12025c23a8edd247e2efc70a4097912e10cc21d802d1dae2c142c48e9524ea48fc1fe8e15177e3b72016c115112e10cc5828d0f2522025c009802d1ea602940218e730b1209043d48653020a403c08f816b259e050a082c097160a225c2198d0f2522004c7a980a5008639cc3358aa7020a40d40b480d513da06fc8534105a522225c2198097005a2c142c48d0f00263d4c05282410f420bdc85980431ce60b1c18183051faa014ca11824920ce0a4c80a8a5b01a9029616382ef05ce0bb4826900f206a19ac553938b060a040c7d94097912e10cc94882c71a1e2c1404b8f5305de0b9c176904d201e40d43358fb3022604147b08fe519f1025e44b8433160a4a441638d0f0b12177c04b810f003a02947f980a11f664134242819b037206fc7a987f7007a0b2c11d8241201e05943d087a90cd61ed43298afd02860d1c08d82db0056028c4a54485821e3ecc8268589014a3fcc05082c70bbe4b3411d8f53007a0b2c120900f0f421e9433587b50fea213c57e849b068e41d416d862524fe121211dc10f1f6641340528ff3058e016c12f840304da3f54833823b0f421ed43a78afd0a8e0d2483a892b201d0296087936e812f225c21992911ea618045828589112e10cc9488e73006609043d2884f0f421fd43a787b5112e10cc9488d0f160a162424d9075022a3fec16385df01a24b3404b80a5014e2de479484851fe612ac272854f04fa443414981610966325483390fd1fa91806582889708664a4468785df03863d4c826811526de3fcc05082cb201e126c8a69074890b177c29a852f0da2135c30084210c6a12125dfc16b177d343e44b8433086e41e421d92911dd92c1644b8433160a3eac44b84330876450c76b4b05960a225a668cf6521a60b5a582c43b252222c669f8ea2912f17ec6878ee5160a225c69f8fb4912f225c6878ee50bf62c142c4903b247e49d473b83fd1dde015483f48979a1e3b942fd8b051a7e17ec6878ee5160a3ed42c48f5d1f6a48fc73b816b150a09747ee46259ff602349668f2916f2139444b81e10a9e12046eb862519a2118a44bc1571162225a7fdc54d0dd614d26dbc6490901343e948906f094e3d72514c08d0572490235dc71b1451008e01186ba836b16240da4c438b0e511a2dbc0350b6d13c638d84f080d31c6c03449b9870636da494c69b26291b2e1e789288c5726e42a48c4281cf18ac07344f58d9613d2230c71b08c1156e2c0855a9987163c7fd495b8b1e256a0e9cd0f03a5180e2c38602993b16646614a298e3e327244bc08d112d20de2c790808e4f1bcc3788f468e0f1adc514439b87361c9c34587068ec3037c0c28413260e1e2c40a8825089e1c0441b40af815e0a322e8c5d10ec144d60fd81fd03fe25ea75dc59325e906a60d491f91d76069479c511f811a2f722f3c5e70c65331e2ca8cc6980b16240b58a84979b2f34398873317952f3660287391799033e01680cf212d43ee1a1943aa1634a7c27185731e2a124c9a7812c8093012487d450f84e24aa20dac43b013a51c40da85df0876275428792a6a03f09b449d50198d4e05bc8ab4f27815200740218ec900b6054c52d4eef82de3292716c0430835324e01992f30f461d4c2c285a51dde134454240ed8ca2184c08a910f01da47f4240890f04e91f2e22987ca97571654947499180aa324c69e405d83ea) (ReplayFast.packedGroup 6 0xe5464882c11e850e563d187530f521db43d0874f01a23be41a48e23006603b47a5858900923cfc1fe82c31e810e3e1a48e2301a23be40248f3f08ea11dc7a04349809248fc79f40d1809234fc79f40498092388c12f80491c4609a40028f0b0092388c1df80c701da3d2c77c80d11e8201642d383a11e9214c4744804328aa10f4219936f1e8e3d0c78c8cd30f421d3c29b90b107ca121c7a240d18092388c1a480491c46100c77c80411e1603b47a58587018e14c4744804304da3cbc1c783d1086603447a1438f81da3d2c2c387ed0ea61ef21a4c2711e9101261d180ed1e9601247448441072a0d2477c4049872a3be40768f4b00920e5477c826b1e92096c7858d49071d0126930804887470e847a4404980923d0a1d0c39504d63be21cfc0051ad90e5600280ed1e96515424c8531087a10cc7a28e891e8e42c47a140c7818e03cc0768f4b022e04547118e89088200bc21d84431e7e3d0c7a38475020a3d047a283951e9212b49df439581da3d2c06381151d1211042c88f3e871f099c79740c7818e3cfc08b8e23072a045474480ed1e9603cc1c7439581da3d2c08a8e891df2031c2988f3e818f03cc0768f4b022e04547118e89005e031c20383fd1e923d042c0805520323cbc13390f91df1031e08a8e89022e388c01782b5011a03cc0768f4b072a27dc2ce8b1b1df208148c694710fba0abc3d4912715a61ddc30e80c6872b0ae45a1438f84b63c2c0298aa085f300cc2a942958b261802076c2951e9203b471182691df20e3c79782f91d1200e412f8f0b0d4e33f21c7c0ed04da388a17cc0ed1c460bae08686510c260354864952323fa09b412f91ef080611f49dd88c481db0bac74490c505d63a24037829505f2099c12e80ec85f33cbc79f82951e920bac744806f0ca2045430980d5250207b486491fd27763be4076847d23aa20a422591e31e3e0b7c11f87a10e9e492c7a0845307d24f34a4d8fe285d70a547a482f91e7e0bac77c8597016e1804489834984ce096c79793851e150be61758d3f1df10bae01782951e921614175805d0f421ea43d1874f0eda1d4c2ca82c31e820ff41e942eb9e7e0b1c7a382cd887e5152163c65121810b0623a81051e821d547a2429597563cfc326858d0c023d0c138826104d6184c14a84310e4d0a567858ef90b16388c029857504de05bc7974291864e2c6211ecd7b15c902be00280ae83eb0ba416e82eb1de907ce31d82e90dbd07c6324947883d700b47df41e385ae43fc00d8cd11db101463139026800b014493a800480bb16148754051800a014402590b50009014602883a1073e44c402e86f500a101769438051800a101c2048051048a01740e2cd3f04e9017611e8005218a0ff4203840903c607ac13381f5038a0c643288005218a17ec0f9871f07fa07c425e83a103d60e7c7d6931f2182017427b847124e2513c4658b11152d07d66ce81f51a1508f60028d3f000a102420383fd0742078c0f5839f24ee43b411e8d031a1632dc17291d2847b01440fa8e0118f6301467a41f59ad201442d292f31f0e1e843d4874f0eda07d426590fd18ca11e466e41f59ad24bcc3d0874f00a216947c38585150a319426190fc83e700142048dc8833b44d44c48ce282d30204043802a80f3161c42890e4804b162c01d909d0f5211043d2884f0eee1e843da90d5004a23e2002c2c1000a194c67a4005833a01e4002826d02d235ac640416980f205a40ce826d188a34cc0b4838e833b05a41c78169033a341c16381f30a62362a0f9c19d00f20d220cec169189e0b340b4838f058e01441d083a503e607d42208de50522354c0ce823c83eb00ec02885a51dfd07ce01d80510b4a34ac2208efe833b1e8c3a9935c82d34a2c0024079800a0b04163805107460e7c029807904ce252493d80f3011a067405b81690b062bd49b986a3143a1ad476f4169a4f602341338d8919ea1e7402882f9074605a41708a0a833b01e44a4927b05820b1c0ce8115195d067604680f304ce01441d1839f15ea1a8c50e8115192d01e61c782c100a20b1c0378005048a0e8c1cf8079033a03cc0468af50d460d1413a419d858e0b04646800500f206740378051048a0e9473a419d80a2169401a86350daa16fc22088490f564d6c3288d2a80f334a403c80f3033901e603c819d816e49ec98f8635201638042838d2680f3014415c941b016e402c21f842f1bed00161608051048a2534002806f04ea0b042db894d1896001402882c70e4607d41cf80791a52194499680f30d3101e62db85fb129a312c0f982c1000a014402982c7006a32341df872303ea0e541cf855d186e342c680809b0ca24cb4079808d00f24d9457a896d0eca1da414a8297216635043ba906d19de052c061885d1f4e06740ed455d80a21694029839f012907ce4a6838e800b16dc625800503e60d2662a82cd822e4c7a0f9c26d129a311462c85b7189631341608c8d071e30fc0f9931e800b25341608c8d058e1c446ce8d29008242743d087c7000a0b0416391cf1bda128467a400585d2354418c80511ae6001417c83490aba0b32388c71101e64c7c2db4711929a0b0418c8c39131e313c18c87110e3e1acc3538093138d313e16092c4931f0e8c1cf898e98730c640288245022e09d24a6c5b705820b1c1348267129249ec079808d12992bd602980350b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3669f83fd1a2e2ffc44840779a7e0ff42cc853d0a7201dc68b849b112205ac2528d1f0ff6349440f86f509aa1a8c9464077880e0ff429e8539071a1ffc41188911baa05ac26a84a50d4e373c03b8d7e871b101c1fe876f29b621e46ea423f8de6184a09ccd3f080e0ff42cc929518fa311c63392a10ffe1eac3448c570272316c03b84a518ed04e61778dbc80ef166437a8143076614d44b18465071900366019275080e0ff42cc9295047e34fc84b8c31034a003463e8c4718ce316c95086f502861ffc29a8c510f5646c41739185190500360d284fb093600346e58d930cd23e0a006c16b09360f04448805502721ffc3fc876f100a01dc05f80b929d200341138baa847f101c1fe8599252a300c69f8c31034e349463b8dcf1bf205ac0a0823e9863310466f8cf719b632e2604c4651839301629f8ae89053120423d91fd08aa20a45574c039912129c64d9275247e164469f83fd187642546588ca125422ffe0b58e4897ab36a42ef842096f702a40538b7a96bb14ec29c8b5d0a522d9a4c7cc4119f6339444884330005016e087805b1d92263c03284571bad2f3e21d84411b512ee61fe84011b752eae68d8d25020a347a5bdcd4729ea36a2321c64327f12a8605b85fb221e184c49dc7050a7607540ec86ff0a7247f49e68c3121be274a313c6510c4d24966eb814d0a9a1a72473c53f0a7211bc2338b4c91ab161c64348918a7e14f4a73441988661062405c53f083a53c4405471fa5960354993871e8f2714fc5e7853917a611945e447119c0e38cc2208e388d9f4ddc57746539f1611047ca4627822a4322169c2d31a960b52247d32f091911760328b5487eb1c4446a845d08f6189ca2f93c9091d0fce1fa83f30ca6063c3674083801e006404143ad84125272132cadf031a0222032c06523fa223c33f4065875a09b4107889100ca239c550808d04ca070c3bf847b056224ec107817702aa149c38884fb0dbe2cac57c8b3115a22cb4059879291cf0994046847b041e05dc0f38adf23fa0adc1c58065041e05dc0f38adf01664502132c065041e11ac293893b0e222a848fe8613122e33ca040c9250dbd01961d68081075a083c046826516f62df42a8870d240e47c400e8a2502ee12240a8804311ce00ac23180a700c92df6107889096f709b41d64b4b811a0074043808102212a861ea83ac8e0f51ac03d43ad875a4a7452d43adaa2e0eb2261c3430cfd0eb648a8aa10a4e13ec8fe808d21520e9c57c83ad09862ffc4e08b9717f208241bc8706875b2bc460189c718120de4104872d075a472ca394aa196320cf40bc43f580ae0fd254bc2b104b1296e8fe867e94af0cfc26f4a2582ae4382276d099081d04c60ab821b08a6115c09881f6861314dc360885c82b71a4c31890cd07d21ecc0ad84ed2a31095e2c491972139095612b8255106a0c222dcd1eb0b7206e2508c01d057a221c9964a0b854a0af24fdc1a903ad18be31782bc80cb019415e462f8c5e48c21edc1d703fe07f44c9423f847e00cc1ed462582760122002c0050c49278e0028cf8837300140dc49df800a42c2072c00501c926ae00289fa931f00147934787800a1e1a02dc00500b51f9e00287e6931300146534979800a25e22e6c0050b9901c6002807092db001452b496b800a34224a6c005233123ce00288f2842f001410b493f800a3f92498c00526550c2600283089227001484548ff800a24c240bc005102d230e00288c291eb00145be48e9800a48ea1aec00506b9064e00281929183001446048d5800a440a465c00521b9231e0028a5a88c3001423048c5800a327225fc005097d22fe0028cc2917b001465148bb800a3d8241bc005106d229e0029030885b00142164893800a376a307c0050c1d22360028eea911700145dc4883800a3f0a416c005105917be00285ee8ddf0014377485d800a3e122f9c0050be51b2600286c890a3001476d4843800a370a414c00513551fde00288bc8d3b001434e47c7800a32523dec00516951e7600289e28eeb001449f4769800a25aa081c00502051c9e00288fe881b00142064057800a015a392c00511e9191600286448e4700144534721800a23a2276c00509d91c7e00288c68e23001445f46b5800a22ea34cc0051119194e002888a80c700140314647800a210a2dbc005110516560028646825b001409640e3800a038a2aec0050fed154e00287248a8b00143904541800a151229bc0050a8107de00281f68a0f00145ea44f7940a133c5b344cb808605e225ed159090f0014a02889288f30b7c1768f2a88632cdc19589f487cb0d0c5f143a5a3ae457219dc33b24260e9219dc33b0d2a0f945f18d5d085f0e4c059838a87cb098494143a598be4a0c04691d4818f031c7a443a38412186c06f90ef11a90e8619e833f23e90e56508831b14490e3e5bd8bb6869317644844111800a083c0884313833604f44ef8a108583004c168831281db00147ac40d1a566434c8bd404980923cfc06385911e91031e0688ef900923cfc06380ed1e960d2471182c11e8e0e847449471036a1e841ca8f430e9e11d41c78f410c6a196c92543a181a23be41a48e23006601241d08f3e8583034477c83491c4600cc0248f3f05823a241d0d2f3072a4722160c0491e7e034477c83491c4600cc0768f4b0b1251c43d087a90f4a1d3c3fa8777109e) (ReplayFast.packedGroup 6 0xb1c046834d08d22acc163808d069a14e40d28b410012300c21f87710272366c2118ce6869b03940048c030a7e14e45618c0f14be10fc09e8cf0834b300c0d281ab19e10b1e0728c0303b314e40ead139168104de00484a719ed03961f88009079e1c1429d81d503b21bfc29e8539026e07349a48369058e04e460b8c13032203940e389c904261e4c1d787e50fc61e0442c8bed08ce0fa431f8c18858f04dc0e6853b0a72164c37986150dce17ac8d28771182d04de1638539026e0d343468bec8e07195c29b468d80120f3c60184350882379c277ccfb09c6540a1a6c53b0a72300209bc009180614ec29c8137182e11040e9c4a719f504de1f8846709f6066c0048c030e0a1c0c29e85390a52074c36c8c131832306c1f481371bce0d342c1868c826f300c004803b0a7e14f42c388d50d1a1fac50a81371b89074e29483f108ce14e4271924f03a50fc600483cf180614fc29d8539184220a46078dd708820fc4271852909de540c67d43f19bae14fc29c853b1842064464c83f09087128c67848298a7214fc0048c03181e10d4407c4a719c91fee23386128ee300246018435087e377236cc009180610d4220843f1bce43046ee44ef8bd6239ca8741d3801212646f941398012300c220843f1bf904de00394ea811302fc4e94077857249f4309401588a60184492400d84d636ea004c009002a074c23386d9218236fc601800919b2005403b80890272074c36c800d07d22f3c74886931806002466c8015011204e436c800d179e300c0048cd9002a01dc044813903a611a436c800d003a0fa429d8539026e126c2968c331b5e1bd426884ef15be29aa006c19b006e14ec29c8c17093636bc00684e31b511b660048cd909cf12946da41d3827200540e983f191ce11f20e9c009002a14e409c853f19b202340488a5f02d6318209ccc0300120054044853f0a76119423791fd236236fc05d8c23181a17f4612408999b214fc044846508e204e455c8141180904e60eb853f017e2662044c53f0a7204e40448ac2827314e409c8abd0113069c0d280891b6904e62348539227101de00a8c030a7a14e403b8139158a24cc2348c13017e273a09cc53f0a7a11c42328ac1181602fc4e54077802a002429f853b0a7a01dc09c84650a4e307209cc53b0a7a14e461489330a52119c6098c2f0c2653f46154077802a00246da8077039a14fc29e846f08ca47f410a8613181631cc0e34015980614fc29d853d0a7200545fc8bfb17e611b45f489c1017e2abc05dc527032208540e3401580123364601853f0a7614f429c8015017636d40d38aad15662ac44698aab08da11ac21c84431b5236fc21185931a621ba43608828817700540048cd9180614fc05d854f0a9a074c09c8cd907972aac0a08b9483a702342368aad027a291a09cc53f0a7600740e980bf155a04e455841d3803a14fc29d89c3137e04e624d81370eea36ba05dc0150a72002466c8c0315660694044d0891b1d00560048cd9180614fc29d8539002a022405d8c0117ee24f45f68137893636bc33484e3179e36fc2c9826311420f2c03f40bb8a76149c0328a4b027e2e62044c53f0a7602242a7854d0a4e2fd422c845b0936210c6d740898a7e14ec29c8c0117ee24f45f6819108a611641f8845b179e1e746df8a4d249a164c0b686c50f7a35f200ac009180614fc29c8db5002a02245fb84531b5210e45f64089801236d4601853f0a7608540e3819117ea114c5f584391b5100560048db5180614fc29d801523fa08540e381e903222fd42358beb03a6110c6df40158012368c9a48c030a7e14ec29c8c0117ee24f4a858191002a164c2c7859b1b7e36ec68894ef28e1005649488e0801314fc29d853d0a721664004801509f602ec09b808918022fdc5fd893d2a16064447088a1038e0fc4763408989f64d241fe8088826f00249a4853f0a7614f410a81c7032249d41fe846524b2499c60e40bb801213ec05d8215038e44a42329274817700242cc83d308ea13ec9a480898b3201dc25c807f27b101de27d81cd06d2300c382853b0a7a14e46148c1312660644221846708d2071c61589cf042652845ed40158012166429e853900ee49d469f90b5247e0ff484b80110026005409c84e70ee210443fd8cc7104604dc6098933185e022423380bb19f504de23285270851022638186ff0a7a14e40448c2f06d21b644078136904701c4a8c8d94826f14f429c8c131266111423380bb8bfa30aa044cc030a7a14e44728089290e12e453189cf182624cc4ae8c2f027e04dc23380bb185617f464147fb8da247f45ae47718a7614f429c87710dea4f348fe88e5097230a23b8c53f0a7614f43b8867b1b2a199c03892e925ce30223b8c53f0a7614f4a8c8771181214b23b8c1911b5a13e2273d0b5071b004c794852912c504e62cc853d0a7232e468b8c4702d6224424d87fb1a3e207c794810509ce135429486a310dd01de004819b1806073467880771a7e349203bc03700ee04e46ee843b1bfa08fe328823e8273166494a8c7708ea373c44887ff0f564d6c2c88df880ef166494a8c77001a377423a8dcf11221ffc3d5935b1bf2101c595400da9d21dc494c4009801a49d420383fd0b324a5469f90971862101c1fe8c03027201dc1c688231baa364c0b5858505de3294004930e904722443ff876f10f1)) (q (ReplayFast.packedGroup 6 0x2d2c48d40e7a286039c12f80e70b8a04549dd80750cf209840b18a7b057a47545058a7d04a61e1c11888c70d2605e454040e78c2a17149dd807501ce045433b86790e7609d43548723057a2a1c44386bf0bde17e2073c6150b8a19dc33c80e700ea005c08693bb21ce028c54381630c5d039e086856b0d7e439c71680e7154a261230ac5c522864a14999829d014e229c87382748b8b0cfc2e28615111a4cca30ac6b102c6045435580750cee19e439d82bd1422221c1f88a5c8b8b1aac39d80750cee19e42e288550a6e1b8c0e645c5839a0d0c355873b222e01d433b86790dc61ef44438985042219dc8fe8d0508424e6c25d89268737083c5a5931d0d01000e001839a8a7f000c8a4453d800647ca29dc0031ba114e6001886889df000c3cb44e780061e620edc00303b51356001875c88b7000c3ca4459800620e221ac6ed0dca14da1a4cd750692249a210c8e50dea4d2220cc541073d03360668a7f05de13ca1f8c6e30a6d071e9a4820f02ea071c0f48b4a804f014c2d280268223055408843e393ee133c5a043e19d9e49321a6cb1b06362bea163c4d312e9098e04689fe83b32adc60385211565058e15c8679003a19dc42a816303b21ef437182c704c635d2163c2b9240e0352131c2b9003a11bc1f6892683b30d0c0b1d14b0cf219dc3a182b9003a215429b8691110a19440b18aa523060ae47168717152e034a0b1c69102730ae452a80a70e2e439c98980d2826f06445f7400d8e2e50ec80480651982375a004c1630fcd00162c786990af9000e00284a70006002400692911b45003609b8009001a3184087801d01ca010c002826904da09c46888d7d1b761a243d087f516f62564914400d827204dc00280090062098c6dd800d1a220b1c3588d7d05da189c6df81d928cd0b1e32a8088801b04dc0068263826e0024163935b03b304dc002849b1b5e19a40b58031027214fc29d853d0a721e843d487f50eda2084401807b09aa34dc00384a50d460f8c6da8da904c610842ef8dbe827304dc00280090a7e14ec2018bb918c200c40b581390ac6164c2cd8dbf1a224d6c3d087a90fea1db403d88b1000e2f5209cc137000a100c630849b1b5e00240ec81391b52114c89584e309cd0b1e8a18d1083b3001424d8daf0cd205ac29e853903b2201a09cc2c7027236fa163c005093636bc334816b0a7e14ec29e85390bbe108400389010ed6076640f865f09a904de2858008800b000c004800519b2142c66f4005801204540ec8009069a310400283e121a233ec09b84fb08320b1a1f0c005069a31040018cdf079e002429f853929e60f8467d890f0f9605e466780d502de4f343fd8a5e87c3076429f853907c2128c1638433181d0f860018cdf0a7a14e422983e919ca10cc6094005869a000c66f81d9001214fc29c83e107e210d45fb8453249a04dca8b8004886b0d3462083f10006337c0ec853f0a7610d45fa81370a9e15343ba44358006337c004845308d633948648cfb08334984400841887e314f459743e1869a0f841f8845b0006337c29f853b0a722fdc6008459086a1ef222dc34d07c20fc435781d9001214ec29e845b17f24c9c9668b7888b70d341f083f10d5e000c66f81d90a7e14ec22d8bf5026e153c3ba445b869a0f841f8800319be14ec22c87bd166210d60ec84e5026d0fc667b8c410a7a14e40bc8ccf02de1a9c5248a4d050a293a1f0c34d188200740018cdf0a7e14ec29c858f0b5a1004954826f199e05bc5258a4d148e1b1422c846b0a8202221a6c0090006337c07280610806010c00e81d90a7a14e409b89df000a23640328bfb1bae116c3ce41d9893233aa072c40300c250ea044c58f0b5a4b52001c53d0112000c07283e103b231c42e28dee83b3076433483f11a8a000c1f080e519ee160c1a643f1826e03921f0c00307c2076467b43e181ca4a843a788410b464bfc1368ccf03b3129c072c00301ca00246dd92a10ff220145bd81d921ce31820ecc0e503b1000e1f080030c9a163c0e9c6431712183c2a094be8007000c0e943e180060f840e9c0e503a636fa1f0c003001202dc3268dfb252e0f8449d80d487c314fc29c808d08d211c46138a5e800709c400142c7801233944ef8cf0800703940018c6103b3015444887ff0ede0762001c08900060b1c25183e0858f161c2fd808911221d3c3f58861087a0b1a1f0c00918e231dc4ef8c6a858f0b1c2538cf1069b00244ef898e83b3240466c40038a7e14f42c384330832000c3fa83e10fd64e5a09cc009022a19446fd8aa081cb166484c80088113126424d800925223362004c1d901ca04e4044854f034a0024163c4a719d5076624c8008834b138c78a8930827304dc00440e58012039409bc4a71085039604480e50a4a15340048c03027210d4a7487f50fd648442538499026e33ac2c7865509ca25b49fe8c0319f6202c1358cb881cb022460180090a7e14ec09c843501c904e6407800881cb30342328bea811314e429d8139180214ec29c80e502722b1c29f8c21180611a40448c16827314e45a081d901ca300c29c80bf02720ae40d28467138904e66018009088204e41e782c683b3300c004853901ca2af42208139079e0764163c6d9218213ba0ecc0e50a7214fc5618467156504e609c8c0301ca0ae40ec41a58a7e14e45618c0f017e273209cc0e50a72) (ReplayFast.packedGroup 6 0x10b2168ce811e0a10ec77e42a9806651a2085d369008650ec9c3810b0ab908d622b80f084230f9c69341f988622b920f8c21b1295078e0539228837f19e433b888718d9040ea1e891881d70ad408a81030cd6212c0468103055e0d1418380eb05720c6405a82bf03c6158c970873f08da0bfc8fe8b87084e075c9e0853717163e9c36181be83c7040c91a41bfa8c20ffa081c0b50cd61aac39d8339020503ae05a866b20e61cec35580eb02070b5c8eb802111d103ae19c9072816b19ac37a81e3020607e405a93bd23e20ed40958b8102ee299a05ac1f903e21bcc335938b083613a40f192010abe040c1088159037e1bd4376838926360b4411a82bd23aa022c8df8de920aa24e40758d2d0e36217405a42358836078c08181f903e211bc12f93a30126299a0fcc26d03e31bcc335938b083613a40f192010abe040c1088159037e1a042cd86f5240a103c11a83b3060e09741c484350c9207c48e68293127e0cdc0fc82a91532075c9e08351069a17d471543519ea23d542218e8a869b3b846499365017e3a02154c31906d20afc1ff42358cd6078c90084e90836103c08186810b36481413a824f061a07c421a42118122103c08c810908d2015c35281f6837f1bcc08a81be82071bd437686f303c64814274841b0cd64e2c372936724e60e141c181030cd60b5c010857b24020844207918910ce0d32108c66b05ae00842bd90ff26ce084448984030971084638d887f0976219c136845e83c7106c33582110cf2008c274841b0dda19ac11a82a9073649cc1c184190cd61bb420d84e900460aa41cd82d70dca1bcc33c927306a2078c010838321fe4d9c2de86f5046a10d446b84f5092e0af227ac46709e9125e049825f055607842a8892683c70b5c00d90ff26ce16f411a840f0e4a15f40f18b930bf10e6e33c849708350aa69c58091056a103c1c4839b0232042423482d7055224fc35944e9883619ac2cc849720220b5a24bc66b09171a0434a8339042249a222fc8ef14a5106e37a86e50836117c37688850cd619e411a8855110e125c869848b0706357419a826112b5122e19d848b0579125e099907b06ae4c24249448ba48e34e222fc6f5083643fc335867905ae004c85f8028883719ac340841b0dea43fc2cc802888371bd4376841b257e458c5fe441b8d3e10d490d90d320f61bd433581330926464c22f86e50dda1a7400c93f08833215453c43ff83ae27dc5738b1b02764a241794103820606fa1cdc1190212224a1a6c1d716362cfc573834d06490b7681f849b1e710b564f489db0652275a119c2750562468a108c5d9240106fe06a815982b219ac1c282d905aa008437686e5070e47f40df830711e625ac3249170837f05641c2866b05b2008416a801320f6008c8fe823512b245ca0acd1fd0046056483d866b05aa45cc335815905b2062c9658ade82b306fc2b1866b23de1b0c0c7815905ba084411942dd84260ab4198881684670ffc119802302b20d14168866b092647f49e688ed051b5204926423382b2008c869834482b3063c36191ef037e166c2cc858f0ac6008c8fe866b046a4eec108922f0466097c146828102b24d9c16b90ff143a004c533861723d64cfc46393ad07c505660ac8de924990a368f791fd19160a345378021151a0b5a119d3bb202e09d415e85650e7a0c3432485368423083c304894b1ef506fe011923481cf1b8437480e70a6e19142c993f881cf19942c98681004719e401186e10de601d4073860b11ae1912073c73b00461b8407384190de601d433c87bd1b6219dc29b869129f24f34a4d888504663f9c8f793bb0de247f40df90c504220b3c16e849920b90b76857849920363fd416e92dc8423144458884a3092e41220dfc7bd215a427c1cd834881cf008c33c93f8804719dc33c80e70dea008c20d81f3091606fc2848985042213a49db862d0d91142615c801d10a906fe0738385083606fc37286770cf214243118aa48a1319e433b841b03e6261410893cd0046122c084939b084216f41a183fe8917039c33c8677083607cc38d80230dea1b9439d926913c616542ec84e924ea219c595441b8046039c37a86e50f7a10d4244869307ff47f44934253a16a004c5bc42318462094a154c0571075094e2da84c112a908c623f85b5064e13042eb402381ce19dc33c823103e610d4348825304be008c87342a387fe1b6a129c0e70e761b9433c8677046207cc20c87bd055e10d4149885f11ae450c0bc9017054617e44418509083508c607381b7037a450c372873b046210643de888502c61f1c4c2810d04e908c607383870cee19e408a801d10aa0af20f9c29310be221a0dfc2a12829039e39d80e7150647bc91b86c303e6450c05381bf21ce400c20c87bd0a6e221413a86911ef60aa44b841f381ce19dc0c786c300ea19e48fe936303e61ef4452885508f907ce073818f26c6225c39d9117246e50f433b8cd1150613ec05986c300ea19e48fe862717c61a545538013177a42d436f85b508fe45ac0f9848a81cf01d433b867923fa17149dd80e7039a1084371823104a61854313c6a90b2a29dc47f46159b62249a129c5c50e76039c21081cd0462445c03a821126c6491479484210b7a0634371867923fa0abc14482530e36235c2fc84eb08d234e2129c6770cf21cec93485370bb222946eb42319a0a))) (q (q (ReplayFast.packedGroup 6 0x45443bf82d303b6092e9e0804883b72a748e994610792147c0fa8f90836b11c42c991b10ca23aec0da90c123e106d639f81ed142207846a28550808f19342c681b508e24bd4664804723e215440f082bd04c222aa0dac64d0e7e184a0d1d17b09620342091c0dd01fe44cc932405b8b12275201dc03b1e62016c79d81a31e7a0bac7108d3f1dee161409141a380763cc42ae805b1e76160401d8f31247e3884091c45f24e9016e01d85911e6100ee01d8f3d0ca200ec79e90c10345011e32590c08077016c81c8047092e1fcc3d5803b1d0e450c79d92f31ded011e023826b0b29016e01d8e87034617ec24e84331e6a12cc02d403b888200ec24e8e20807706d479d84410076161c1df8ccd26ae14c43f587f31dee42cc3b784f504b603dc07a8f090452169436a805319de4a4c0b8807b028e1a2c149824b04ee068489f8f350f821f1404e87d103b61d340918300849706d479d84410a623bdc12d8f090b4a05c49ab87eb216633bc345803b0daa18dc31c85870fde213c3f987790f6a068c27d8f170bc2026c13f88f90a7232b200ac403002906d629884ec83470b6c71081a31e7a15ec74382cd1e6200ec0da824b1e7623543f687530fd642cc2c38f39087e0efc4a4825b09ea3c2407982290b4a33bc94985c105261a8c15e8243002619fc16489b9193e3c5a16dc2690369092e13581b4834706d427481b50b2e180479a82eb1c4217ec2bd8e87059a3cc479c8ccd09e60274a6587f30ef2068c3f587f52166160c01d843f0b4a014c36a938f19de092c0b885750e5e03d40a3868b0c3a14f426d85e3083d0b3669f81b59e7206d42518f30836b15ec7438ef71e7216a479e81b51e6a11d479982cd0c6a195479d923f08ee3882166c5a91e7a3bdc2bd8e871e720b340da8f3508ea3ccca3887a10e9e0b6c79d923f1c424e9492580f30cb50b6e2d48f3d1dee15ec7438f39059a06d479a84751e660f04a3887a121661d3c2c4822704c252c42058f090026388497e85a728460b24a4690ba85930bdc3da85e11b661e7c1a382c90cb20b6c78e45a9a3520b3677b85a91c420b3479884071e76161422f42cd9dee15ec74382cd1e71117e20383fd08bd16a62bd8e871dee0bac2048f3d0a623cc22bdd2911e623ce42bd8f3d087a450c2cad4551ded15ee32885658c26039c887455d9a7e3bda2a1cda124951446054850b809643ca27ac25b271e3c22279c25b1e1113b61358ef689d309ac79d42eb84d20f641758f308923023400e85610ad61242175cef70b260bac3008e8728ae3cd2259c4091e6209a479e8ef7008e515224ed45504d23bda24bc58707a2011e0238f31088210cc21e8e871e6a3ce44ef86de808f34fc2cc90b51dee426402385891d0e388421d8f3508ea164422fcf3325763cea1e6c3cd0ea910c61c9871d1aaa0354765843104da097c1348eb51d563a6c353889d0b0a21243d591e5009110c606a871d072635547068ecb0c6a117c76185a30862170c2df86a30b02125c766443180aa211c3b68430892f1274913445f81aa1c741c98d55056219fc70686350d46317c2e192b3108e3aac3b68053086324040244335807600d40208e0685670acc19a89dc885b2d444fc832d1639080e104820313e50c4686c83fb0b660c4220dc31b13dd10662cb915514e50ffe01183fe880b10248d543ff86324eec6d543f98dc61bac29b41378caa04da1f1cc6322950f8615f950886af54241ab91b8873708640ab83412a021014659435983ba1eba19ac13d0282283a159c13d027e2a520c9c21902aa4ac20b1c43506b21ef20a1c70d0e361c84664400da5f611b4157800d1bae0ae48fe8b87280a1a0a006c2b9170e09bc08c83d3022a09842d486330be20ad406c85e70286219c0b1800d0711058e2d482b90bce03641388dc7275a05bc15a808d02c62b846a189f282c716a431985f1170e1c5438690cf23b2079c2ed819282870ae415a86190b7602344fb8b43163608144448061864e2b9a006c6f50a66050c65a400985660ae4004800d06860cfc32a80610e860074863864904ba226c0b186ab0716150c88085990272103c69c42b384da003209cd5190cd24ee2006c00918be195415c930322961a3c3488163056e4b2c09c8d1280130ac432a82b900121c5c3b4800d026f2a3c13a400d8572194432a80091e4a03548a58c5f26061a4409c92392596058c34982b721ce38b40068137012611bc204852d07360f8a004c26d0012195403080c6801319241598dd7068619543a182b901aa47f492c871f00110ace1a18319056e018415c846708d60354a3e83e109f64892063c40f0b3213b2004c0612a320ae48e492cb0e2e031c15983350011031ea4b9063018d0a4614889f4875b1ccc1d643f785720354030840308ce11bc324865707ee545c9ed43f785721c5c1fd85610ada16cc39283f72a2a299a1fbc3f7086a19fa1fbd2250dc619f21cdc96f09e629fc0b68d5a80c3018415c92ca80c31954030840329f6119c1ff883b02c636b41fd95170a1652dc23784190632058c15c8c5f05620cfc553839b28b6365c97b87e9027e031a1cdcfb3037a2624259802880c30ae41ff94fb0e860e6c98181631b5a01841fc83f72a2e11ac6ba4419814e058c8f491dc87ff0ae438b406180c243ea1cdc7130d26085a1c2cb71208227121a6c5370d8a) (ReplayFast.packedGroup 6 0x13ec0eb81fd02be0c6c1d487e50c4e446209dcb2501b6280404689a100ca075c0fe853902762dac95b8521234e1f8427a87cf16be0dcc577839302820ca41f082f28277036c500806503ae086c04689a1128645945af862709f6061496d815f15dd038e0cc81d70a2a038c592886d0276036c500833b16060c6c57740e382c2038c06d8a0102ae08642668b69068237fc1f2419982c2036c50080e3041e055c13983e502750586349813a81c72dac2898b350276038c06d8a0107362c9495b916a81c7036c50080e3063221b45928341027713345b440e381b6289450040db8332036c0fd869301c60cfc58940e383f6176459a40db964a036c8fe8b6b01c60de457740e381b647f45b5872d040a0ebc3ef885301c613445b48745264e51cc5af40e381b647f45b5851d1685036e07180db256e0e4c18040db81b6075c0718b6b15de0df41d9830081b7075c577813b01c62dac1be819904421d2c0b2877f0722036c581831d0939036e577869f02c24e8c86c82c1048a0afc16483530c320a940fb8ad901b6098414d82850f822da43e7832b05e5038e0718aee83f713445b440e381c606662678b6281c71cfc0eb813b03f605940718b03063a1274316830108c22c941a2838907520c9434986c30fca2d7c29b881b0a4a06649d984550c3249f42088b4f22ce2682316c1d702760da45a18b35008e119423882ff169e26842868b5e81c7038c1b4815f164a0cc43bf40e383ae04ec18080e308c30ad437a846081c70c040b0869f0e7e075c09d8b2507120c9c36183250a6e2d7c29281992766497c071846193422d0c06a862725823a4a071c21f01c611821b9c1d716d62c9439681ff162a0dcc577462789462d0a2ebc5d715cd188e1da82bc890f30545a2422f8efe08843a5855104d608bc37a914123d2166c46b86b2825b04b42434437886e0b2a0e4c20f03910fbe1098191039107c63c483ef03e10a66431920f0531154e2a988750c4633a22fac5f51c2639c473e46178b4616947ec40958b4a0252041c08d003a020a1f8c6bb07e11856031932304b105ee107817a8c17135c8bf45bd86d248e458b423592c201244c9898d02bf0ddc0eb40918572024202dc43b00b5041e083823480f3110403c406d82be01b2114c69113c5079611481e48aef00442de42a98d9615da0acc0e702b1050e02082a8821f19040a140e5821e0392160c021058118262cc93d889230cdc24846018be615f22fdd239031e19cc1af409580a602521b6c19b06d917ae21d8a608bd30f044c845e7845e25e227ec4fd0a6d1186386846086b70d6c460450d8a1a1d822f1c0ad1355176e25189a28baf128c4c645c58bfa14742e0ced128990a3e150828f0d7e14da28bc517178915d639591248a6715d40eb44f189e2075a219d2370572056216ec16b007506a60d4839917ba0b741ccd23f02f10b760d4846f28c906a694881a884a7233c29941a98b2249d42198b130d1e22d4238846508de10240bc825303523dfc01186f503ae1dfc2e041a982f249748f881d7071e00ec0d482dd06d2069c5d483988867164493a840902f20ff42198d188b830e3c278c3130075094e4b18db104a512c627884b08b7b008405389388b6f03748e891b30ef61bf48ca45b388a6375c275814d0a9e153402b869c8b53129c01d439580760bbc815438f976e0e3c1ca45a793d20c9c5544595a00e3462068c46901a2103a2b6c32716510d3622a834c866b0cd40058e33005e3a722b0c5610ada1a4493445878b9222fa2c1c66918fd15ee2bd86cb0aee0f5484b457b8d9615dc20490968aef3b1474e80371df515d618980488ad3004400c88de8abb082427a453d8a6e20dc8a544938d2a22e2243c487092504b69e4812c8a731ccc3978b2489eb1cb4439947289e71ae442b86d685c30124a2082ed05c23de2276c66b016a1a0a273c4e70f860a62274c5770ad2184226dc1cd1cd2075a0c9c219032637d47bd44b3811a2332258c3b326b1128e05f81d685b3008479b82d8893f0acc01d449da78200ea24bd3c11b5600ea22fc049007607d48e9443f8d2a2142219cfc9081d107e1fb840e881719440ed91a887b3162481b43c9a41649cc41a80b50e1d0efe75f8d8d0acd00b60168f68873328d452c897d24da29421aac04118d100fe01f803d26f50d2686194e286034f0c02442eb8b6e4b0a16dd3a915b501ee01e8d9900f50b4e02c849f12010b3604b9090859314dc1aa86b483471cbc1cc4091812211a430982c908020b345f181a3231620ea166c1db0c2604542c986110bd6190c5c4808d2182011c1668a67011a0ad42b38a1d0dd219ba166c047223d0b2604881db081e1764046804727b5076e69f81db04ff26042f481ed28ea164c3de868083d32dcca2641db8c2643040ed86f3218a011c15a808d01ce1ba40eb81a9069236aa0edc40707b246ac5c483fd28ea3eb4023847d130e1ecc0f481e107de29ec0318d5d238106d62db8725081d068e13a82af0345011e237827f008e11c40da877f057a097c86081da84ff011c136827f0dee46c213fc4710fa6011c23782bd04be076e23785932362415c39f9176808f46c437991b10e7e11c42c986510c221c840f68b8926223aec02381b50efe43042a881db03c210620edc77f04ea475453e81db081e46bc258802883b723bc39f855103ba)) (q (ReplayFast.packedGroup 6 0x3a842208fa883d32c8c0f4820513fd07a612381e883230ae42c592df090d062e5348a4080ff01fc9ed414d843e04640848115029a10840fb8191031649d4046802307fa01dc794883e843f053415a927507fa11a40488077043e0da4986873b06de2c2437c88ed06ae14ba10fc263029a075c10f86f5027a012210fc1d704c6045408b821f06fa012210fc2b5011a01dc0a6927507fa11a4372821f04fe1aac85a8927002204e4364825484c70ad4046807704c60e7c27d916b13e50e7e1cf8049011a4f021cfc07724ea11a415a808d04c605341fe86e5043e09fc3558677216a0044364825527720f5c8b5847e84ff0ad41fe808d068a486c6e6421f829a1b943768d3f0b3249d42348591022e0ae415791ab0be616c40f3c48b183d053615a814d072601dc0a682b524ea0ff40488591022e02340f3821f06f6133c6ac421f925a055c2c541e780ea166493a8469057219fc8f48dad0d5e0abc300414d92c6045415a859924ea11a403b814d0a5a521c27693250715053608a81cd2692042415a894680c7343425b90d309721a6c0f3806281db0b6ca45842c80ef11c4595807704fe480a03bd2d100ee03b423882b5011a441c06cc005116901de3a2807701da0abc08a821f08da045c15c80f30b823afc9d68dd9096a0534275839f0452036499a88850f8e150203bc3e100ee11c407682b5011a09ac272c8b5220d01de1f080770a9a11c42ce80ed022a087c236808d275a13f427186de87c311c42ce82b5055e03b408a846d011a139451193ad08222b4458c8b3707c227d2272c47101da11b4035921b259101de2388115022e03b410f94a50b3a17d403b808d04d62a640b786a7149d0f8610292d90fca206c9328b2c8697481433f8943084d03b623880ed167a02344fa40ed81da11c415a846d011a0d145da80eb0cfd03b6157821f08e211b415c87450d5652942728537170e17cc1a583e101d9139615c8745043e529435586e30b961394a5780ec8b9736b44a944fd829a13ac21490711e2a07dc00c802109f9171e04b939c8b8311c493a41b1882606c22d5c2050b8101fe03f89268b4f195420f458b811a28a44fb45878d32530a2b3c6771b62222a2a0cea91f9e11047e642959d7e0a542b3407780ee11b475f82b501222c644408b3280ef3afc04880771bad148645b8f9486bb0bb416f8f2c843b0cfc10e85d90caa378218fc2a106b90b5616a8a9313ae0c8454842d585aa276c18d89d885ab0c9c18e8a9e81133e7c16a832b0b4d00162c785210caa0c7c0028075011214e634092050cd201c218fc31f0a42143c1378a670cfe47f424b43bf92fe260a087c521021e11c41df44b58ca63a62087c4b50a421954087858f258616ac66280050112143c3938bfd05fe4ee225ac5210a1e4932002c0050a420efe28793da800b148433f85210b1e48d418f86550fee1bd437691fd08e2172c2a88389000a007461e431f855a0c7c1df874b0a710efe2c582b50caa0c7c00e85210112163c25a431f8a821bd48f8826f0a1e148415a85872776164406a8bdd21b60c7c1df454184de148432a8089056a00743bf8481240a15022c5c5210a1e299a2c3c26f0b1e148413082b5003a48d490290508a831484287858f0ba219a40388a668a7b131426889d08a731954290858f0cf623f423285f28a43195429e85870a7209ac13885d9021e09bc2c78521186a162c2a091f10efe49d437a84ed0d0619a404086ce8a4309bc290453d8b0e007445385cf0cd619a413785c90d5a1aa429e826b0bb2400c00894b10b5b020457245878bb223dc2ec800d0b0d162e2ec84808a8b22942a24541857a03bc23d45398bb2143c4fa4523a83e04f409f8a9a8a430b741ec451d822a4eb2002c01d19fe0e2415082830009144e33e8d970cce0d8a27ac74922c513a649187d4841b0824106899e89c34f9c59344b5a51a208a01fc03f1df5118671282e71c890f864a193b887b316441d7c5a91ca50e7e2c583d887370ae400e85c70a8105ce452843482d30cf40b4817286e7176419f8cb2836719440d94255a32646941c441b386e606cc2408593012206cc15782b5011a13a4309885127f21ba407586ab068a095476a43918b4a48320d9c5930366184c13fc73f0de2491a0d9c27f03664bd423d921d067e40121bec16b1cd10dce0ed81b2832f065c21542c7858e268a1b7cb090d8635921a9c37d0c490c064b0803a85e73a9c57042c196662ce44fa92491661078e2408db70e05043608681e283a727cc4ba88c913f1043e32a858f03a6043c32a85d917661ba41cf42a59c92151a139c59b263107ee06a871700ca50ea0d8c185017e06c496d878b0df6209427041b38122243a0abc4b514d902460ab8090833307344fd41578572055c37086f30de229d43de847125c1055e15c85cc827716b46c140a5814a3bc207ec6b906dd036e07e80db1d6103f606d8b5701fa075c032815681fb06640fd8b6b027602344d08b4303364b0431381fd166a11945a780df01fa1df43c681b302822bba0fdc19b011a26843138b4303fa036c5ab81fb16be2cd42328b4f01be104c07e878310ed07ee10d89428333036c5ab815789822d8a09dc37d15dd038e291892281b7036c50080e316c6055c871813a82c347c48a0877e8277036c5008065011a2684592813b16d24a7419d8b0315de) (q (ReplayFast.packedGroup 6 0x16040fd800d020a3e6c21d809d0bbe150c225847d0a9a153c160812d1a7a135c1a442c785264d549498f71053a3daa160c05f098a353215ac1fb247e101c1fe8f9925223a6c02f8e310ffa202469e875509563e740828f9b091e10ec3054229880e017c1fe8f990b02211c6d341fba522073458781d680bf0ad402f9029036641840fd82c1209a110411441fb80be07ea160c05f205206cc83082671f421624024923f1cd649d41fe8bbf20a50ad676582af2522413202fc05f209a0abe253804880bf49d402f811720c1017e91f8e6b07fa414c02a804900be34fc7d0428784da011213fc16b009108a6a2a8fa083f7099c8144045808a024c1144045856e09fc0fd80ab0caa021414386a30e8624248a580090562317c02284092346346432a86510a8212d475e8cfd0e164e82143c27f01562f940fd8467057201bc143822516a2098c4d14287856207ec23380ab057218ac03792d90fca1e0456a82c7044909fe15b8dab0caa195c15b80ab1212317c118422581562d945918733057201bc0fd8da508ce0892131c20b23fe424a129c0b50cfd08a60fd80ab04522df41ac879d257d07ee055924d0caa07ea114c655016748fc15b93032012452c3a1822903f602ac00482b91b6e375c00e8df508c602cc244802904a6108c00b843084a74c0c33287d7091902ce981900901560ae46db8dd703f637d4231800904a6008c059838b0f71094e29784e322961d0c11482b9003a14bc31480170a6907ee055912e81e3525c1598393009102ae91f8655056209fc15782b908de07ec324826308d60adc3a4801d02fa317c3eb914b045203c438e9107043613d4055808704a6512414386f50ace45a2143c2b90861094e0108287002e094a078c065042a4da4461918f282603c443242af84c611bc15b87490ca20ae40be8c5f0d6641a433c910700ca10c213fc2b908de195413482b108d60adc208827f055e4da403283db132a2cb41248ad0855f317c15c846f04c60adc00e8087220d09fe2378c5304c5021e043821b1975098e237846b056e0ae432a8269056207ec3288263275a2caa131c2b908222c644ca8b2d15a20824124c1232572522a112cb23133e236c5a64207a40a179a0fac7bd0cfd06fe05f91fa83230e74273417d82fa064495f417d837e05f40edc2b115a106fe15c899482fb1944235937f05722c645968b370e662c64032817d16561c748fd91b50ef60da46aa881505fe4f1a0c8c191037e11ac92641bf95f20c6431041a5a2d62cca0c8c19121362be20c8c3191abe2be20bec1fd04122a8a0a6c0dd01be2dba08cc2b12565045e32881da822b0b840fa803b05de0b947bb40eb8162229458240b18d561abc2cc83f90d3247a46d6857c811b0d0c1cc40778566012200fc3051ef50036058801f261a008c08c8117001a0904436400d822e0464046801f261a008c05882b5001a053403b8523021e042402480eb0d561bd41c4843514fe04548384117811a01dc05880d10232007c98680230162045c0af8224822f046415a808d00ee007c9868023016200340a6811702fa133c4eb417d8046234418c873b11660da4584836f13da1be48ce93af110a06fca42926f0491046615a8077011a27dc08c84cf1239046600f930d0046075c05882b500ee0234278878501d61aac5d1810f064a14cc60b86e50dea0e2421a8255022b521465a410f82be2bb2084c523007502c615a80771646023415a8061899e27ca00fc01f011a27dc0588109003e0182084c01f056a2c6a068caed064e27fa058c2b5016235941c9808d003e14ca058c08d00ee007c15a892113ee02c415c84cf17da2f4c60c924f08d2513430d8c0e8163046408a801f056a01dc1b48d97229e13ec89e401f856a01dc046801f14320ae406d8aed15e6244430e82af1595007e15a8077011a0ae406d80b101a203cc00f89f313fe49ac1bc916a803f0c9c5918d77040e007c380891081e72ca41938a0481a30ae406d8a290bfa15b2058c2b901b601dc04680b10bfa13da058c1910d4602c415a800d029a01dc08b80f31cbe40dc08a81190a3a043c75f81a51d7a2bd40848541055e0342084cb3916662c64a4b860c81630c6403b82b525ee045433f86a3001a053408b8005055e099c12e8109066a098c0be80b11c9e1c446e38cfd05c60b0471e417d8cfe045418c8077056a4bdc00282af04ce0974084808d04c61aac35782b901b600340a685c7153217bc27d9337058251f41af8469162e05f2058c0f3022e0534006811504ce19fc0028d7104fe1a8c19a84850162014c50f40b18cfe042408a831900ee0ad497b8005055e099c12e826305821aac35785ef08220ae406d800d05e611a405882cb06be17f46cb8fd285e7375c48b84531fb50b0615a8077011a0ae41b4838b26b232d4a478469122e0b0213fcfb7255a4c3a131c117029a0cd4355800d1ae21a8c18c82b500ee0ae407981a1111a17b46e385c71f6e3e1c99a947d0b3e0bcc234863302c5091e140896a8213046408483391ef5064615a8077011a0ae406d819125ee2db41238b650c9e2c9a123d4330123247c1bc919e801b031400681b32142024403b808d03d336c469c400da142480c2c68091001a01dc04685c922421bba0c8c077032105f610f824702fa07a2123d16b13e62b3c1a78b28843f41645a042059f7a) (ReplayFast.packedGroup 6 0x29ea038c01d00e112260068a72890f00343434485801a4cb2240c00d243911f6006862a84030034100447b801a3ffa238c00d11e903a600e80e887d700741f5446d801a1c72235c00d227111a6006903c887b003438b4433803a13e2218c01d097d10860068b0c839700340e5440d803a348a203c00d1351005e00e801687eb007447043ed803a0fb21f9c01d11ad0f9e00e88a487c30074a3b43df801a26ea1dfc01d11410eb60069386839f00740e743ab803a20d20aec01d02b9054e00e8152857b003415e4223801a088a1d4c00d13590e7e0068976805700740154399801a26921c2c00d13190df6006899e86d700344ba435f801a264a1aec00d13450d5e00689b0869f00742be4349801a262a192c00d134d0c260068998860b00344d94303801a265217fc00d13790bce006899c85cb00344cd42e1801a26ba163c00d12f50ae600689b48537003423d428b801a11f212ac00d132d08b600689b6803b003400e42119aca0dbc37c41e382d6381a0beca13028227820b0ca6717fa00340be84650396294c0b08a3901b60e8c4fc84c51691076e01d86df094a16a45bc949b0cd240cc00980210a4e08b4882416182c2299a0e5c53d077d03ae5b0835d0a4101d61578e6100ea102c73640758396136c0ed82af1cc249d40e58e0d1c6200e41578e61000a017c2cc90b50092004c03a82ed05ce3944721866b060648d471e86a319f901d61578e6107fa398c03a84650a9e072c7068e310072001402f8581230a4ec43d087a90f4a1a8c3fa8777109e0d2c732809d0bbe10eca71929921e2181a03ace31055e39840f1863503963834002805f001a120423e83fd0896398c2d18075230a17ac3d08e650e9e04141ef84ad1ccd01d61578e610092166403a82ed05ce394472180eb2469078e0ed8e31055e3984002805f24ea01241fe8d2f1cc5076e1578d3f1cc1076603c80da8397012494884a71cc1062639e8467061105f6533846f17f90356948817d0caa0ae406a804523fa06240d2c46700f1062620f8dd682fb4a440bdc07904da169a0a6c0971cfd04e61b48553289103f60aa804502f501e65c882b100bb04e459b805d01fa01949f6405d857204e40c483a702fa017407e836900f21f943c0947b09f62654568924d23a202dc0e340fd80ba0da409c8189074e05f415c839307121c7407e8bcd070a21b427d80b5011e3fc428140fd83120e9c15c871d027205f4235814c80bb06240ec805c80f30eac1d48209138d017602e80b70272062415c8995166e0694568405d827206241d3817d0caa194431a81cb00f2076402f8eb51f1240ac7f4803900ba026c2f087a11a4e28b43da844301fa2bf20eccae5074e1944a4b81db047901e63288ae503120e9c0ec8079292e076e1b58433161501e60ec819b03120ae40e58995041204e41d3817d166e4b643ee912715a2037432a863500be01e42c281db21d61e8c3a985bf2616168414d40798ca218d47b88fa3025a3a6c03c8f9683b319440e58189074e0ae431a823d03b23dc47d1812d1d36178413683351f2e0f9c30141d98caa06241d3823d00be18d40f141cb83120e9c32a86350342072c11e805f04aa07640f1c58503b600e40f1947118de08420edc65500be16140c483a7027218d4136825d1c1a3aac01981da84230ae431a821084ab06241d3823d027205f432882b90c6a3ad47c4902b204a0f9c4a841cb8272072c902828a83b31954328805f0c6a09520e5c19b034204e40c483a702fa195432886350866063ca4b805f0396076412ac12d1f6e09b412e83351f2e1b547b541d98caa06241d3949700be068413b81390b0a076401c81e30a62016c82386490cae20f4a8941e38caa194402f8189074e04e431a826d04ba39b47e981dba2361eb40b2901283b3195402f8585031218d4136825d1c1a3aac0198ce10b6e4e320e5ceb51f1240ac02d9024829b265459b814d0759069639991b483130adc58c4139856e2c6407882b7031204e418c8d2082730adc0c49497056e03c432a8189027200240d284fb091244ba0c4c0f1056e008c0c482c703c606920c4c2b901e2195438e8b91001215ec0ed8635056e0c641a1826d04ba08f4159862b075238147418e811d2a1f94670878101ba2a2209cc1d904a903c615b82b1057203c4011871d01aa49d411e8b91027206241a1821b06761a440558615026d04e601186d10caa194431a82b30af6012474a8e971d161bd42ad843d1d2503c6078818906860b82078c2b701e20adc00494970ca211ac59582150272072c2b4842924ea2b8209cc215056e11ac3a1838b031e4c9c92e84fd05ca1a4c09c8dad08190b9631a82b900122cac3a186550ca20fcc1fa92750b8e2e2c67984a709362e4474f8d2f20c90b86055813724ea1954142846b056e0ac43a187130e361a4434a80092346006400d88bd05c2153c30a91070dbd0b8632894a503ba323c59542559aaa06920f1c50509f618d44a082b70caa194415c81d90d8219e40f18d910fae235c1c482550bee34b2163c02304790b060028284856b056491b4229801a12020fdc00504e904b6096840b1f4504b693a923f1c62101c02f858125223a6c01783fd1f3240647c481fb025a3e720fdc25d247e38c47b582d3009104b691f8e31080e017c9488e9b07fa3e6415a87b10f760b1c1148635005e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c404382b701aa142444285370f7a1a4c081923f015609a4158805d012614cc1188cd68207055c34882b1172207ec642811502f227b2043c08701c209bc38d80710dea008c1f2824a81c30014792408780e21b8c37a80230f7a021c0bc824a810f19e4371873b0a6e0fcc3498885010e01c401186f5247e1bc404980e1247e14cc145910f15c214942a785e308510386232852f0a66443c2118ae0810f01c437186f50cf2008c39d829b07ce14dc3de83f300ee040c0708df50452118c21280868207245403b40e18e761c949b09009059d01c603886770cf2043428483bf27d20a6a038c6770cf2043428483bf00461b4403880e10546040c2678a9b175e2e945cd83a906e6122c5c785b516fe051c0f8410380e227b2070c0710cee19e40868509077e008c29280e113ae0e7c50d8a1313ee0c0450b40e18dea3c8c01181d7098a19dc33c810d0a1201c4292871b0dea008c09e8ae70206038411a41038cf219dc1df8ae881c306fc286877b174e2eb440a8ba1277101c633b8679021a07cc1df86190e36008c12b819d04ee0ddc0a0837100e2149416384c506b60644192822d060a0ae41ab839d030a104c07081030976051490b419182820ddc33c8677021a0efc38d86f503220d84081834d17ad0d6e086871b0dea19dc011946106b62f421b0c14106ee19e433b810d077e1c6c37a850d03222f641adc103069b12ec6689254858f28dc16389f70a1a28ea038c27706e20ddc0118257033a19dc33c810d0a1207cc37a84fb00e20d3451f407184ee0ddc12b847f004619dc33c810d0dea133ca278bcb09160e941de85f112320f84038434d947a0b1c50388ad115e28bc39a817e84ef008c0eb42578cee19e4086871b0dea087419f9268821b1b8c3de86f5021a1dfc909873b029f400429b410d8cf21b8c39d853707e6177434987bd110a1bc437a867700461b440a78277074a17dc141950729360d34046835902f237d4679836304d204341ad863b0af6086c516825703ae0e1456582fd15d90d36371873b0a6e1a4c442814f0f7a008c24e8955069a4ebc4f6434d898a283213bc0231611079e1e98d3f03ce07ea0a7c02302be053a0c8c371178614345e0414f8cf21b8c39d853707e61a4c44286f50cee008c58483a504ee17dc141950703ae2b3c7a7835f07b62bdc58f8b2101ba053c0c284ef0322209c963417f82fe152a180c451037d0b5e6088b76837f07f40df42cf8cf213da164c0b51fa1041e29383ee815b02b408340e781ce445a146c0e7070e1d0488b426189d608a20b1c6ab02c508fe1a6882c83e30e8c85c41ed851a299a0f0c50709b622f209dc3b7059104be1ef8300825736ac8e1895681df011c2038116808f0db402380c50dd21bc42c98651022e4bd40f6855103c21222023c04703660314379811523521b8407385930ca24bd42b284d706c22c2422f84a71d81011e08b80c5036603bc0238269025607c409d88b5025e19d48698bfc825f1cfc0d980ef045e1944378855103c21062095c0ef0b2e1d6c07785970ca215cc30840ef859e03bc16b865103d903be07782610b2603bc167865103664bd4095914b0cd608fc7f3412b822e011c097801b21fe04ac2b583c904b104ae0d9812b087e05e40108013095a2ff2077c12b03660db421f80ef0b1a09d2077c117080e04ac1b6843f0ca206cc248827525ea03bc25f44918ca20a6a21fc1b3022e45b495a42cf859e0db60238116859f045c1b68221059d101e0d987d286db045c062873f080d0b3e16780c5022e1cfc1b684078de215421b6c11703664e8c09d88b504362ff2167c651094904ee0d980d91b06124409d856f17f906562738b44822f194411486510b264bd400281b30c2637ec86081ed0c1e159407386f324f210fc6d88117074a475c2c1819507ae075c21082cf0932249c82e8ee924260db2170c4070a060c9c18e82e0851f04b47cb4289851e0a2222dcd97071601221aac6671f010d469d584090b8d04d61ce80dd08b500ae09a802a856b194431a90371fd63e2c82f8eb683eb086419e8093224506de2969111036e14ba08ecf6703ea081408e844105ce0d420faceb31d260b9c75041c386e22f1a054c0a92222232c95592050d561a543bf84cb220e127a02bd1af00ae103a0bdcd63096d050e8fe910e807f0d540a1803e82e705cc0ac910e82e748dc8874051a21e01440b991fd02f60ecc1458481266606de011920480a3443c0e1805124ba19fa028c17b09b20ecc1458051090215c40fa417b82f6443c0db81c3037a43dc15a8713221e070c903800901aa0ecc1fb838b0d9a1b1c9dc8b54856b4114324865701aa4b5c258853683b751547b9887c801b00340ed4173801a0ad200ec01d02e502c600e80b0810f0074043420d801a0832281c00d0ba913e600e853889ef00742a241d3801a074a0b4c01d02d10c060068300846b003411a44f5803a1802276c00d0c45136600684d889d700342ca44e7801a176a1a6c01d06990f8e00e83e289b700349e444d7801a175a1e4c01d079112fe0068cfe821700340854159801a056220cc00d08310f6e00683da8973003450544b7803a16e2088c01d0221075600681d4833b00340ce4051801a01420dcc01d037112d600e8cd4895b007449540cf801a033a252c00d23a90db6006836c891f003473a448d801a) (ReplayFast.packedGroup 6 0xe412f90eb1f9a1e8402c81e50f6a42cc6a0824d0cb23b8c08d82f725c5026607790370bc231e475b809b1f160a4c475827c806f03840818f8b01ba31e475b8039000e34d481a893503424be47e68293204616949698059205a100c2d99033052a06ac04c400781c2037408180ef206e3e2c69a90351ffa032c63c8eb7007200ec17391850f421ea48598777006e3fac49a81a11f9a0a4c2d292d325fa001c81684030b6640cc14a90d6806f3e2c63c8eb701de40dc7fe803b05ce46143d48777023e00e4113809b006e0422078c2e70075032e0708ffd01ba040c7c58d35205e032c75b95231fd603c484e803d007503c60708eb70f42443c070903501ba040c0779037008a036c31b86390192177c1e18f8b1a6a089c6bc87b50f3e4514330865d058a11643bd80fb0709032e070810301de40dc81785df07863ff47c58d35206a089c6bc80392146027408787a10f521e943fa8777109e107407880cb25da43a430380df0d6e07f407f86390c6e36e43bd84590b4619743cf410fa8e23e2a084d033002a40b41e0875900b20422086c3c528fe151a064c5a502110266070810301de40dc3698f8b007234d481a90eb01921ea43d387a50eee1f6442780cb0aaa026431c925b06fe0bbc01d410984be3f32081c26901b9038691f80dd81ba394c070840b1cbd038606e8e5301c234fc71740e181ba394c07092911c15038606e8e53216a51c43d4877707b239740708e3f0076040c72d8037888600da081c3d91cba038408194710f461d4c2c480dd1ca6166493a86f507fa46b472a8cbd0d461a5c0b041038076004ca3887a5007202dc71f858900ea0dd40cc843b1cae505c24d8e5881c3038406e90b51ca503c621d917e81c300442dd823701ba394c2cc80e1080a0a74972856b0ae6079a070c0dd24ea394a01bc1a7006e34ea06ec3cf075d035e04b80a5059a10e484640b380f20a6a043c4cf13ed01c606e818303020a6202ec011047d0136136840e808f0d7c19e802586d60094268835c804b0dac1c283b306a600041cc40178632147c0ff805d002e05940268047004a086c06d87370f361f943f184650fb6206c42c83090c3612bc31e83990876250c22682f307ba137443b8483242a0b9200bc05d074e066c1b5801706d208d202ec3190a3e220402e819b03fe0c6408784e880bb07fc18c846f01b60e8c274846506ee2ba2026c1ff0a3e0dac023846f01b61e6c3f287910fb62044026846522c60c2425783990a4a0bcc0c28413035a111c25084dc809b1cfc3a28399126e0d72023c78506f900960cd8319004a11bc3c281d4804b066c236401783ae147c00b8469279e133c3c78b230ec60d7c0df8b1d08ca2c6200bc1d70a3e067418c8017297a4f3a00bc01701b6133c235846f08d9005e0eb813d0a3e067418c8047002e50dc3f284cf0f224f3c236846b08ca0092023c19d008e00042688b26808f075c28f8319286e13443f28791279e0004273402583ae04f428f819d0632005ca1b87e50f224f3c2518309095e0e6200bd10f036611a49ba8e96801b01e41144001800a000433c804d001a357400b80250ac209d41568c1e804b0cfc0064017801a0cfc000800d00ba47c40bc81e8801b017433b867900461cec006929d002e1b94370914b004a0fb4338802907fa021a012c6e506de01da00bc04700ba1cec37c804d00e2000400b90b5002200944b582bd0d56405a012c05d0e76009437c408f8626075a012c05d001a1cec2a881dd0046007605a88dc802f0174006801d009a000439d8023221e425c94e80710cee19e435186d1081e06d400b80b303e63c9412e85af0be2219c0eb831301ae00942d2808e81af3c4c0ed8f0c816714dc3de8693156a07ea00ec05d0e761be4006855103ba02d402680710cee19e414d83d307ce00743de86910d260fd4a4d85ac804b3da478d8f531e06009474a408fa41a3e1c77d400d80e20a2c1f380010e7600343de8179029d0036038873b0e261b0c8a5800d25360a24240408784ba05ea006c001122a452c33c83ab04ba22640068d38809b19e45de805d002601340478693010d023e39d82670d6501c633b86790a120e6c000873b00e234fc85a800f011e1b9420687bd0465023e33c807107a619dc284839b07fa194402e873b0df205ec12e914a80e319dc33c85090736035415b865100020174011873b0d46023c05986f923d606e436186c10b3e0f5c038818910ce518402f807502e2412a038c08f00460174328873b01661be436083d723d6035415b8070816719dc33c85090736000437284350f7a1a4c0698c4900f1023e23780f080e304e46ef8a328003000413680e0800300141368000801b01741f686710051000607786770cf249a41f9914b0046000402190f501ae32fa000d23f04d219dc33c92690d2a097c038805d01de47ac1f98db12296008c39d86a3011e100c049800d00020e0c15683b5118617e405685070051000611880ef1ae212a42d48109206a40b42608000801b008c2bd805d01de19dc33c926923d602d434a8db10d4647c4059800d09e102ce16a838f0a3e047454c82050c2e32a2047cdb100ba08a494e92b5010f2de4014407180ba03bc33b867924d247ac05a86951b62008c15b80ab056248fc1c4808f293642bc05980930461017633b867900461cec37a86f10dc6)) (q (ReplayFast.packedGroup 6 0x170c8bd884710921db43d592f30eae3ec2026c015063204dc12281a505620adc076807b0642495c62f8acc80971ce410683b110da193c3f284391036012c00093da80972b749328b52808b00e405e8739005a075c31a81d908de083400a81a505622e4415b80090ca22b543b188330fc615d42a591090872110c1ff80f305962f7c71c4039805a005431a81a50562002459d8ad313ee187c26985c3108e1ddc01c826310d60c641228136807300bc92b929924c900b631a81d908de08340d282b1056e00e4022804b009a00b43b18973017e00045ee404d83362d344838ad712162d040ea89ff0c3e06fc039877b224e205489691e124ca46f40a485e5014201c429f404b8336012c56b8b6703aa0dec24a404b83361ce48dd8b4715ba128c28f847b245501160cd863503b211bc10681a505622b543b187e3234e00b415881a515aa1dec893863503b2443c00a846f1722002432a8651169a2b5c5a081d5024644b44af8e17082a2134985402d90661ce428a854a802b18d40ec846f034a0adc0378093050e075c00a802d00730df41b591bb09a60e64000835c805b0adc0d2863503b211bc0378093050e075c00a847d04da0ac456a876310661f8c8d3802d0002317c5a98b67160e098a016c47d17ba089439c93dc802b2c741af8b231636037c28d80f916521cc40008b26801300e40168079002a0fdc2048008807300b432a801504da107c03c402d805a00e403c801506320adc1368b1b08de2d0443684fb17ce021a016c6550ca200b40528ed70caa012a016c03900f2119c32a8651005a181404b8058805b01e432a802d088201141fe804d28e22e447d5404d80f20ff432a84031ce600543d4876d04ba3f5402989011ea5011603c86510caa00b4237843b0882110c01c801500b60f040268a991fee102413385e117ce39ec7dd8045005e01542c49471194a03dc07a87a102ce1ed43a7809f04ba4d5409a8fdf052e20742278e0280b7044c833404d8caa00b404b8079002a013403c8039002a119c85a80110d9210ac21485291b2900b601c86550ca23fe401680598b8e035c7b486510caa126c85a838d211d00b601c80790caa1944237802d1532102423a8be7269201fa022c37d06d613248bc402d80f2195401c846f0136066c328804506fa00b473f802f01861dcc3b384cf00f9011604d822b002a09b405e86550ca213ec20880151cfe03dc07a825d1fc201141e78475020a1114843908f102604340928ced0a760a92022d07d094e3d6a01cc03900f211bc5a081d7002a0c6415b8785163500e600a804504da00e2022c079002a1954328809706a242342e38ef104ce0ff404e84a3005e3efc84382272216046c8bc82f909562de4847403980f2075c00a801700f2119c30281d708de00e415b8468807319543288ef11c2a02947578ed70bc200d432a86511de201e423380150c6a099c15b8ea306be2c74591922d145900de0008d64805b09b400ac63503b2005423780370caa194401680a5008a016401c4045802a00dc32a8651005a029402c846700b611bc0358b910caa00dc04b8605056e011409b8245056210ec03d844312060b5ca3887a10f6a4d546d9948b068e2d3458e809907fe21b204ccb1d059623c40d7407b93f2522c4f5406b8caa194402290431cfe421c02a816f17223efc7b482ed00f5016e1fe801480b346b400ac015005b0fdc0164015806e194432a85c7153201140698655081e005408c4045806e195402280ab221e01e4049840900723b5c025c4a71d2900e625181d506d6134c264835d0ba60b9201bc03700f2024c4fb804501560804233804503ae02ac037825516822cec84987631066134c9108b4500022d1a01bcb91006e06a432a804b00723a8ca2a8ed680971954328907d28aa3efa01cc2b716360ac403c846f006e119c0d486550c6a00e47d58d2715a62cec12a820d0bbe092201cc3350ca219546b886350a620f4471b87ef1bc6213c7ba81a118863ed201bc0790352169a018c40f03b100b631a81d90caa443c02280c6801302dc32a840f0ca2014402f8b910a2200240a6865500a2017c207846f0ca200c428887670f4600240f5802d00660bbc11c400980a2443c15b850b031a411400480d508de4db42fd8365260a1c4c9dc8bb0806319543288037208a142c88792d7087a03540048051009614440c680a3056e017c1588031041e044481085ff1b2d00c612e8030806f195476e805512023a52018c03702d600c44fb80970e0d00de5ee802d814a1444016401588a624bc869840122fa04a41884007800e09c406e400781c2040c7c580dd206a34d40779037000e005481780371d6e032412f8fcd007600e401e939905261e8496987b500b2216c8168feb1aae039201cd0350192177c1e18d35044e00ec9cc87a10f6a1e7c32c910f008a0af487382130146029c7f59145068e22ea01bc01501ba038408180ef214640dc81785df000e3e2c69a903504be43ac02d8d270ebe3f343d081fd0b4a42cc3fa841d1b72424c06591c525f9005600380e101ba040c07790371f1634d481a8c791d6e00e401b8feb0bc20264056801504be43ac7e682b50f421e942d282bd0f6a0dd40658ee3204640b41a383b709da461c201845300d6230200ac0ef206e178463c8eb71f1634d481a8295002a40b42d180cb8782) (ReplayFast.packedGroup 6 0x2f401d8417011210b41bb850d17c1012e00b91fd0efe04bc23280090a4a012c01d8417011210b4286805715c60cac51d405786520cb450b404ba3fa1dfc0978465011e29c49e98047813202ac06e83a302d605f201cc0090dea005c01c91fd0a66011c1d08b1a808f057c5734039807247f400b8057221e03bc9e08b8a807300e41fe800100ae34fc91f801701de47f488793c105a2011c2cc84f8808f072c251895f014a3a3495d8e048073000400b803923220e841a24039802e294a00fc6f50011005e00486f5001203bc292854f23fa000401c923f1a7e05e49318175228e49d402b9291003e457c0eb84210096050400b804905a2011c17180bf1d09012e5758af0807300e400080090a9e1cfc02580b30c620164931817502aa0fc202cc0390012153c02580b30c6200941fc80692929012e00080930095015e0128008809700248a3854f24c6157c2878056807347f40048039221e34fc00085250e7e009437192050abe012c2cd861900b20d3c21884650cd609a48a3915f01de019c38c814100922e2c0e1406783b22bc454a8b971732068c5c2403980021cfc01c9275240a157c2cc8465014100e628780090a4a47f43688039004a02b4a4d80930166112c05c910f01de35c403340b9807202b40498001148902b680f803880cf33cc5c587b709363b4c2ab906a807300042af80090a9e05d4931914702f203bc8fe8057004a007c8af803900920f2c0a18ae08073477ca24400981de02b4004873f0df21af48f580010abe06e42cc91fd055a084401c91650a6500e68878dde801303bc033825d0002019c1d9806701721cfc8b18465068a15440ef92050dca02d40c38317096a1c6c2cc80c3084e1814215803910f6008400440c38b0600a205dc71b05424ffa05cc06722ca02e41a280b512d102e61d980678e7e458c00080b900ce02d48f8830f143902e603391fd09e2443c14a8591247e0712033c06700021cfc8b18465017247f406180bb23e22872061c73f22c616641fe91f109f228740b0406780ce47f48b2849e817b30b457840678e7e1b942d880b900ce006c05e40678e7e1b942d880b900ce02f612c82ad00022be2033c0010032019c128804d044205a40fc40bba40a13c44b7911d052902e612780ada3e2013200fc1ef003d02ae037802c80fb4acc03e40a985260132053c0bb00a25472051c58f05d5002600484bc8143002427a409f8012036a04ec00904c1026600489e6812f00245ce4087801212e2042c0090d9d01fe00484a480fb0024247407b8012123203cc009090101ce00485f280e3002448b406b801228aa030c009182901760048a6480b700245c34059801218ca026c0090579009600486eb0002016434c805b000a0174292854f25de47f478a82ab00c201ac039807103ae12cc13683a1004a0d2c34093c1017e114c2bf804d1c0901c602e85250dd61bd4895846500e101ce133806080e347f4054406b8012016402d805d0a4a3c5497782ab05790186004805900b601742928f1525de0aac37a877f05790176004806b00c20a2c22b84530452001402d805907f21bd4000805d057a416c155915f267e01c413a8093011602141118f4c80e30c1c2b786ba80bb01c40048229051600143758001240a157c02e826d151501c600486f522b6077c375933111c60a2c22980010a5e138c41f406b80120a2c114800504d234fc545406180b21bac34c93370ac60004340405b80121bac37a806101ce138c02d828b08ae114c00080590dc624d403591df27b501ae0048485094a125c90a891280c3016c0009205266e1bd40db852f15be4f6a02dc001240a1494213846500b50166004845500b241c202ec599216a073c02e405b8012359c14d93ef02624fca02cc52505150156004828a809b3a0474a92bb1d19012e34c82070002530a022c08d228100e68a09205032d00b62d48006802b2afc8d2847280130adc31a81d908de00245918061056e002431a81d908de2c8c00a802d026e0d0c017c4cd164d00b612e81788013005431a81d908de06941588009041a00b401c802f063205e2017c397221221b43f287dd0f02206c0228915005d011688487e5103621b41a4830904aa012c120402fa24e13ec56a8973016e03d401781c703ae128c0ca819f01722cec47d8ad3098e13548de912d121a052c2f44039805a18d40ec846f002a06945a6837d168200e402287e50f0206fc0eb888f2a2e2d5201cc63503b211bc5a082b115ae0df40d28b4d002a0adc18c8137048a44b43e28781037e075c44780fd064500b631a81d908de08340d282b1005a2d341be8ad7168227fc01c87e301a2011610683b125b21cb45b2800116cd00e631a8b91001219443b1881923f6424c93291bd087611dc0b58f04805b00b40eb8015034a0ac402287c3103200e41a48309225a091409b831904aa012e932841123ce0bcc9e6864f073100e60228763034a0ac401c8972808b1ce401681d70c6a0764237820d002a06941588b910012195432888330fc6152c8ba91090d4e0c641ff82750b8635841228849108a0c9c0b787ab109e353c71c85550da610da01cc7390c6a0764237820d002a069415882b7007202f4022804b063204dc122804d087610e42a5882f224e015416d912d0859015600a8319026e18d40ec81a51722002432886a30ba6))) (q (q (ReplayFast.packedGroup 6 0x36b41de831f00f20fec2079497009d016601883370672015e02393da808300c4335804126ce01341dc833f240a19fc05782c8809f418c024404180620cc4026403180320084040803b05de16a48114029815a27d200cc0b50cfe00a412e83b3011e09bc33580b526520da400386a306721abc553927321fe25141de801b068e1ef476c821700622ce40278019016e01e4020404f92ca515200cc237000e00fc6b8909d0f421ed404480191b663fb47f78e41079a3fca014c007046e0014014827500b20ab402b8d5d04a500a601483b7076a001c11b804f000a05e4335938b03f60ab44a68d5d06160c3491a81f700b604cc26d8bbb00c5016e09d80e900b5018e0318bfc805302d433f8237000e07ec00280bf081e4ca4047804f0cd64e2c1b480c300d601541f581330051030e1608ab480d700140038237004201aca2a8eb915160152035c4fb000e05e40358003043d02fe994808f016a19fc11b8007007e00146b8909d0f421ed40bc800d116a49cc88383470b523fac81b8db31d6d02260038ed71c1e02547564059846e001c0fd80b5072601ec03f805880d744dc06e816d1c4901060ec8303165a49b458c403d8c1200044b140199eaa41f47eb803d19f9001e136802100de00b404080070812001c049800700de00b4010800500320bb416f825f00d602b4195825301823c84783804119f901ae037802d1b5600660038093000e17647928001004201bc01682e904be022c00c804306e635742384043816e00840268393272a15dc92e849308fa0b8403580fb0ec61f8c8c680968033001c2ec86a3004201bc01682ed06da08dc1548d71213a1e8c3a98019017e515200cce8b1ea61c2c786400787aa006413680ef004201bc02180810076001c1778c7928865152021c26d0032022408580431bea0eb406182192156191c95f40c384da032c044c25f04da00843518089010200ec002803d05de017c67e8fca811300640858001011210ba00cc26d07aa008406480c3032608dc6fa83590432191c0bb81510031030e06180cb80de370401640c9818607e405540c381de008403780c3010200ec003839505de14c475a40c38112030c000842e818709c40618747001e031611d86b2818709c4037802d09ca0032040c2e90101030611b8479171902fe7ad935d1dc101b602482e71f8100ae1d98abb048e0a0414f86651b0a19b4350806d009e00aa05ec0b50dda16648a394c1048e0a0c0e740b9855a028a059c04d015b00e4447804b03ea2d52051c0a300960132052c16b0059028e05180a5111e2b42052cad7099e00e2051cad7099a2dd42668ada814305bc16e4099a416144a04bd40d13e50246016803b02d600e2047c0b526410226007800c810b0e4c004800c81030bb4024407d809a0a4c2d28caa80d33c942c34067822a008202bc0571ba501660de8f7a80af015c1c0910e80af443c0c7805706620ab41dd85ff25ae253c93783c680af443c156818f0af21c241b28c8b14ae05cc6ca403993ee000e04f803900ae000c4ff89f3001e280a001c00306d60164004806680b300e44ff40578072015c00489fe80af016402b800306d6019e0eb91c71409016601c85fd13fe002450240578e5e0dac001803900b2019c4f2924300ad019e00486a30cfd0166001836b0072276c51e80091486356407188710db9015e1568a08800700e41b589ff001228140018a03001e27cc10180590b89000e01c89ff001228142fe80570042019c156877f020e27ac19889fd0c3a03044f786b710b2000a033c009140a27cc1bc81d308ca27d202bc021007227fc0048a050bfa015c4f993d10121015e1b4803913fe002450285fd0e520ab41c089eb13e213cc060403980ae0dac1058039140a24443808517055a28144f9805986f2008201cc03907fe016444089f280b30ab402bc36b113e228c01c820b0e6a27ac30e8911140a01341c3828d13fa13fc342817f13e100e62a4836b00aa003401c85fd140a075c17e89eb27b6152439d815b124d00e62a4836b0946003402a82bb03ae27ac28c82fb1062203422484110f660fa44934021804200e4571804b801e011e004867e80730e9c0108009018a011c01c802108ca2ba4010806500720e1404f8ae713da24141d18af106321efc9d74047804200246b28393010a135c8878ecc80730e140ec8021001208241d38b9f172a525c2e24025800a452a010caed099e133457889ed111e2b9200fc7c904e609d2007c33f045e003a00ccb790101003e3a5833f055a08848f8877f0d460e9c0048315216e036400f80050d66452c13a807d0cca468c3e3800f003206ec08090b5019e103c6b8846d00e22ea489d8ea501d60cba00fd1f100120cfc110874b04e21acc3328f7f01b21dfc85b82c1004a11940108b79003d00860098021256a054c0bb4025a3e2002419f874b0d6619947bf8f25044203643bf90b7055a0b040f08cf3010a02047bd84db129d007e5538cf30102025a00bd29300a63172004c0090e7e007c00b802500021bd437180a30096012200bd1fd002e4f02012c26f003f005c8fe801f05660024077801f028600e493a8025171500e6000801728ca007e00b80090a4a13ec8fe84650072000400f877f025e012c2998049017a29c40238057011206c4216404b802e47f43bf812f08ca0024292804b15e2) (ReplayFast.packedGroup 6 0x8407780a900023c94012802b0006005c01380ab002a002c2de8b58802f02a403f87c9105607ec335801701160572015cd75050a332a013c097275e106a011c1b3003b09bc007401ba05640348118cd712cd006614980b2802f0b640514007800e240a00ac0071f11004e00382f48007003c1b4800300de09a4055809304be022c00b80011e4a010c0098021002a00e200bc0030126003c6d580aa80271024001c003002600040174013801e05e2001c00304b6013469f800f02f2103c00b82432286004c00c93210f92024401c92a3255a0e3a00ccf25008214ac5534017801e05e49ed800f072605e410a803902560042001c021001e013413a8293202e093c003838b068e01ec1c9836902f2000c1f1804106ce43fc0e0821512063d7c4ff89f3140a14044fe4003800e288406e8f931f2a3dbc2c085e104f61eec3fe87f1002e3e2c51383d1000613440304017800e3e4c1fe8f8d0eaa00f47c74015800e04fc1938b1b1e0a3a042208efa8023029401d400f84da004419f800f002e00549264017867a004200ac04b0023099c00780151aea001c00b800f0022008c59c81d900321d1492e932709f6006c2fe94971f45006e59c8bf105fe2f242ae8bea8033003c00a8d750022005c0078023167207641b4801524ba13ec4fa8b1900e216aa00bc015001e4fba00ac3430022003c032820f1cdd00460078011002a08f403b4015801e0212008c343001e359c00484c2801f09b400b801107660ee400a800f0032006c19f93da8037545c1998341228e020c0e488a91db21aec1fc401987fa031a00ac0110766005c19f800f04ca4f6a007c00f14b5004600c825d002e0044133802106320144948840f003a1a8c00091e91162009c02a83e900360afc00a401b800e1d4470e80291462445400d4027814e001c133863b25ae3ca200cc01700ca545c48a8b54802b001c02e847f03161cdc243837905e100460038011081e005400c80551516099c7db809c8033009c12e80150022005c10a874508ca497499384fd0042099c0038fb7003204fc4fb4027802a00761a2804703da015200ac0070022005c032951700aa099c54589151f6e2ec2008c3fd0056005c00e825d004e004400092eb00aa14b46d6803d0162166422a84328023099c0e68001216a36b401e85990d5e1aac008803506aa08fc00a402b802e007401384650042002410a925d0e8a3dfc058866700e60a84153833906ce00e409f845a804f0d148c8804714cd007600b808d2a2e117200cc0071ae2425c70c8ef31e0a3c0c7408efb004e4d7a00bd10f002e02b419f8267003213440ca401b800e00fc0668391094e3bca00bc01b001200049ed800700360074019826704ba059484d9147009a0a4c00b8b0922be43fc31d401b803a099c12e8d65003601346b28293002d00760288033081e09741c98001016a00741a28187000200c200ec6e50dda06d405a800104ce426c00e804d00560e2200ed147003900ce0038021007a00cc1338045025a00dc0af8d65068a002486984e123ed0116019825d009a0e4c1c480010dca1bb405a83450176231201ac0071c6a3db47808fb905a63eba019c00704ce24548a3859900b604b404c8b09246a457a00bc007051e01d401a80168033001c00c4029800e0abc147401983c63a0200bc00700be01d400b8f6a8017405c0514007801600640108007008a05e405080288033008400580330032001406040418002452c9ac4033846e002c00385bb04ea16140198021003200fc02092f30f521fc4022807f02f2028400189f313de218418d8ffc808b010400c800701ba0bb470f4033801600cc00c823700cd010616f80f0806708dc00c800b000e164413a804d010e405c02086650cce10d49ac400b804209bc12e800b0766016401080191cf2008402485a500a616140198ca509a23e1a005c25d04de0084022800b00b2008400c82370ea206cc11b8d7100660084027804880170144022825d04de002a027c04d052601f42688016801706cc0108019000e002c031804f0a6201e2027c019000e1182005c021000e002c0d982371ae2006484e87a90eda013c0298095120246047ad9454809f00645649455094e3b82022c25d04de013c028826f04ba0114027c021003239e402c80950093006402482ef04f1012600c806c808b00f412e81b3004200640038045009249d4031806b009e51c403cce0505ce3822027c7a10e9e151c1fe804e80d700640038e2905ce392a031c019000e38ea024c019000e074470d404584ba09bc93a8045007a018c1fe8049009a0a840b1804700d501260d980210032384403c82e702d640747e38121009101e60038237212e00647958e951ec63da47888f570136198c0938589112901ae00c93010689018e0038237212e00842c2809525e61e843d487a30e9e1db43a982c307fa006478782e71f8901160039147008a2e0c02dc393009a02f41c440598032001c03a82ef05c6387a027c019000e389c1738e468093001c11b90970366008400c8053012a200c5428e110eca15646a0895e803319ac00c80419efe00048f640318012299a017c00927b5006e13f807480330014010803100820ab400c801b068619fc004815903ae0504024815f005e47da00dc0590062006402082ad21fe2a9c00d866b000e0d1400086af0d56)) (q (ReplayFast.packedGroup 3 0x2b4003802101560c7458084c915fd0016001809f01721874599820b12222caa001c00301de00740bc80210006002c032800916b20e4c077801d04d2024c00a80051b81002e08b801d000623bc08b801d001605e4001400b822e00746b3800584d2000c000833b085e00a40338df5006e083c7bd40038046001401080ef001609a412d80170026000c01780211b5609a469f802d01de450c00840139b56493406e800916722c644fa9497247a05ac3e68012802f00840058d3f04b609a40779143002e000c000802101de007c0168011802227cc00d83791409007e0008021003e009a00bc29101ba02844fa400b80ae) (q (ReplayFast.packedGroup 2 0x2b4002837300022d9c2648b5a800f359c00280011671001600180050016000c08b8007043a003c00484df03ae00841a980ac8013000c0038117043a003c90987470189001e0018009000e002e056816527b500266b3800780060ecc003826b076e1b44034400780060ecc00285d9076e24246ae80030766) (ReplayFast.packedGroup 1 0xc025800300020df405c800506ba134c00c8302800b00041be800d000602b41b984c905c9000600180010016001a000c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30258 : (runProg 6 (evenMask 217) (s30258,get4 s30258 0) p30258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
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
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h74 h84 h86 h88 h90 h102 h104 h106 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,Z7575,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R (R Z4949 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1850 104),(R Z5779 u36 36),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2775 u22 22),Z6702,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u84 Z175 84),Z3886,Z7774,(R u84 Z175 84)⟩,⟨Z1063,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1063,Z1063⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6022,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),(R Z6884 u74 74),(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4290 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,(R (R Z5348 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2351,Z6174,Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z7049 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4747,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1529,(R Z5518 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2542 49),Z6462,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,Z7221,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3730,Z7628,(R u65 Z28 65)⟩,⟨(R u79 Z794 79),Z4980,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,Z5828,Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R Z6736 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4058 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1159 88),Z5135,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2145 42),Z6067,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3068,Z6913,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4386 u90 90) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R (R Z5368 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u42 Z2367 42),Z6212,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3260 127),(R Z7097 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z682,(R (R Z4796 u22 22) u86 86),Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5554 u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),Z6534,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,Z7245,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z7683,(R u1 Z45 1)⟩,⟨(R Z889 u22 22),Z5010,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1943,(R Z5959 u74 74),Z1943,Z1943⟩,⟨Z2886,Z6783,Z2886,Z2886⟩⟩,⟨⟨Z265,Z4108,Z265,Z265⟩,⟨Z1236,Z5166,Z1236,Z1236⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z6110 u74 74),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3153 127),Z6982,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4578 u36 36),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1439,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1439,Z1439⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6280,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7119 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z713,(R Z4862 u36 36),Z713,Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5655,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6564,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3539,Z7321,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,Z7730,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5035,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2019,Z5991,Z2019,Z2019⟩,⟨(R u49 Z2930 49),Z6829,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4180,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1291,Z1291⟩,⟨Z2319,(R Z6136 u74 74),Z2319,Z2319⟩,⟨(R u122 Z3208 122),Z7010,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4684,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,(R (R Z5411 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2525 113),Z6411,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,(R Z7159 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z744 79),Z4913,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),Z5745,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),Z6618,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,Z7395,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,Z7589,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4962,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1857 104),(R Z5788 u36 36),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2779 u22 22),Z6718,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z182,Z3980,Z7806,Z182⟩,⟨(R Z1070 u86 86),(R (R Z5084 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2095,(R Z6031 u74 74),Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R Z6890 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4298 u22 22) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1376,(R (R Z5352 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u42 Z2355 42),Z6188,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3248 127),(R Z7056 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4757,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5532 u36 36) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),Z6482,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,Z7227,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7640,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4987,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),Z5853,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6742 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4072,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5146,Z1167,Z1167⟩,⟨(R u42 Z2154 42),Z6078,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u122 Z3099 122),Z6920,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z429,(R Z4406 u90 90),Z429,Z429⟩,⟨Z1407,(R (R Z5372 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2384,Z6222,Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z7103 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z690,(R Z4813 u90 90),Z690,Z690⟩,⟨(R Z1627 u24 24),(R Z5573 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2621 113),Z6539,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,Z7253,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,Z7691,(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R Z5015 u36 36),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1948 u40 40),Z5964,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6810,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z271 u22 22),Z4120,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1248,Z5189,Z1248,Z1248⟩,⟨(R u44 Z2249 44),(R Z6119 u74 74),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3164 127),Z6988,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4604 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,(R (R Z5391 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2454,Z6314,Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R Z7125 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4872 u102 102),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5708 u36 36) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2682 84),Z6578,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3557,Z7330,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,Z7739,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5046,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2063 104),Z5998,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6835,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4258 u22 22) u86 86) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1299,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1299,Z1299⟩,⟨Z2329,(R Z6146 u74 74),Z2329,Z2329⟩,⟨(R u122 Z3214 122),Z7023,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z579,Z4700,Z579,Z579⟩,⟨Z1500,(R (R Z5415 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2529 113),Z6418,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,(R Z7170 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z748 79),Z4919,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,(R (R Z5755 u36 36) u102 102),Z1796,Z1796⟩,⟨(R u113 Z2731 113),Z6624,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,Z7423,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7597,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z4970 u90 90) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R Z5802 u102 102),Z1871,Z1871⟩,⟨(R (R Z2802 u86 86) u102 102),Z6723,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z186 84),Z4020,Z7849,(R u84 Z186 84)⟩,⟨Z1075,(R Z5102 u90 90),Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z6042,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6895 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4306 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1389,(R (R Z5358 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u42 Z2359 42),Z6195,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3252 127),(R Z7065 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4787 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5539 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2570 113),Z6498,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,Z7234,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7646,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5001,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,Z5863,Z1929,Z1929⟩,⟨(R u127 Z2852 127),Z6753,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4084 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5152 u36 36),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2229,Z6091,Z2229,Z2229⟩,⟨(R u122 Z3112 122),Z6960,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4464,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1425 84),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2397 u106 106),Z6246,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3270 63),(R Z7108 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,Z4838,Z695,Z695⟩,⟨(R Z1631 u24 24),(R Z5583 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),Z6548,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7263,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z7697,Z88⟩,⟨(R u84 Z949 84),(R Z5021 u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2002 u40 40),Z5979,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6818,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4134 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1273,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1273,Z1273⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z6124 u74 74),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3177,Z6993,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z539 79),Z4628,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1478,(R (R Z5395 u22 22) u86 86),Z1478,Z1478⟩,⟨(R Z2503 u108 108),Z6338,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3319,(R Z7133 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),Z4892,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1735 u36 36),(R Z5719 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u84 Z2689 84),Z6588,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3575,Z7343,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3878,Z7746,Z146⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5052,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2074 104),Z6007,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2955 113),Z6844,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,(R (R Z4266 u22 22) u86 86),Z349,Z349⟩,⟨(R Z1310 u58 58),(R (R (R Z5338 u22 22) u86 86) u90 90),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2342,(R Z6155 u74 74),Z2342,Z2342⟩,⟨(R u122 Z3220 122),Z7034,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z599,Z4720,Z599,Z599⟩,⟨Z1506,(R Z5469 u36 36),Z1506,Z1506⟩,⟨(R u113 Z2533 113),Z6436,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z7191,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4940 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R (R Z5760 u36 36) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z6664,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7449,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7609,(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4975 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1892,(R Z5811 u102 102),Z1892,Z1892⟩,⟨Z2806,(R Z6731 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z195 1),Z4044,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1153 u24 24),(R Z5110 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6062,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u127 Z3057 127),Z6905,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4340,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1394,(R (R (R Z5363 u22 22) u36 36) u86 86),Z1394,Z1394⟩,⟨Z2363,Z6202,Z2363,Z2363⟩,⟨(R u127 Z3256 127),(R Z7071 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4791 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5546 u36 36) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6518,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3463,Z7239,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,Z7663,(R u1 Z41 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z5006,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1933,Z5954,Z1933,Z1933⟩,⟨Z2870,Z6762,Z2870,Z2870⟩⟩,⟨⟨Z249,Z4098,Z249,Z249⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5157 u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2237 u108 108),(R Z6103 u74 74),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),Z6974,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4554 u36 36) u102 102),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u84 Z1429 84),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6256,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7114 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z706,Z4855,Z706,Z706⟩,⟨(R u88 Z1649 88),Z5604,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2645,Z6558,Z2645,Z2645⟩,⟨Z3522,Z7279,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,Z7708,(R u1 Z104 1)⟩,⟨Z969,(R Z5026 u102 102),Z969,Z969⟩,⟨(R u104 Z2009 104),Z5986,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,Z6823,Z2912,Z2912⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4160,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1286 u90 90),(R (R Z5324 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2303,(R Z6131 u74 74),Z2303,Z2303⟩,⟨(R Z3200 u58 58),Z6999,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z550 79),Z4648,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,(R (R Z5406 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u49 Z2512 49),Z6407,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3325,(R Z7146 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),Z4908,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1762 u106 106),Z5738,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2693 84),Z6594,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3602,Z7366,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3882,Z7763,(R (R Z164 u20 20) u36 36)⟩,⟨Z1038,(R (R Z5075 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6016,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u122 Z3002 122),Z6861,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4276 u22 22) u36 36) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1343,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1343,Z1343⟩,⟨Z2347,(R Z6160 u74 74),Z2347,Z2347⟩,⟨Z3227,(R Z7042 u74 74),Z3227,Z3227⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4738,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1513,(R (R Z5511 u36 36) u90 90),Z1513,Z1513⟩,⟨(R u113 Z2537 113),Z6453,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,Z7216,Z3380,Z3380⟩⟩,⟨⟨Z758,(R (R Z4944 u22 22) u86 86),Z758,Z758⟩,⟨Z1815,(R Z5774 u36 36),Z1815,Z1815⟩,⟨Z2750,Z6691,Z2750,Z2750⟩,⟨Z3645,Z7486,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,Z7576,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R Z4950 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1851 104),(R Z5781 u36 36),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2776 u22 22),Z6704,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z176,(R (R Z3911 u22 22) u86 86),Z7784,Z176⟩,⟨Z1064,(R (R Z5080 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2083,Z6023,Z2083,Z2083⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),(R Z6885 u74 74),(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4292 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1369,(R (R Z5349 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2352,Z6182,Z2352,Z2352⟩,⟨(R u63 Z3239 63),(R Z7050 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4749,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1530,(R Z5519 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2544 49),Z6470,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,Z7223,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,Z7633,(R u65 Z29 65)⟩,⟨Z810,(R Z4981 u36 36),Z810,Z810⟩,⟨Z1911,Z5829,Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R Z6737 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4059 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1161 88),(R Z5138 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6068,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3071,Z6914,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4388 u90 90) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1401,(R (R Z5369 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2368,Z6218,Z2368,Z2368⟩,⟨(R u127 Z3261 127),(R Z7098 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z686,(R (R Z4797 u22 22) u86 86),Z686,Z686⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5555 u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6535,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,Z7246,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,Z7685,(R u65 Z62 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5011,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1944,(R Z5960 u74 74),Z1944,Z1944⟩,⟨(R u104 Z2888 104),Z6807,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z268 u22 22),Z4110,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1239,Z5168,Z1239,Z1239⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z6112 u74 74),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3154 127),Z6983,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z480,(R Z4584 u36 36),Z480,Z480⟩,⟨(R u84 Z1440 84),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6282,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7120 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z717,(R Z4863 u36 36),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5658,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6570,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3540,Z7322,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,Z7733,(R u65 Z126 65)⟩,⟨(R u84 Z1004 84),Z5043,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2029,Z5992,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6830,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4184,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1293,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1293,Z1293⟩,⟨Z2326,(R Z6138 u74 74),Z2326,Z2326⟩,⟨(R u122 Z3209 122),Z7012,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z562,Z4688,Z562,Z562⟩,⟨Z1496,(R (R Z5412 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6412,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3341,(R Z7160 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z745 79),Z4916,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),Z5747,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2717 49),Z6620,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3617,Z7412,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,Z7591,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R Z4966 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1860,(R Z5790 u102 102),Z1860,Z1860⟩,⟨Z2781,Z6719,Z2781,Z2781⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z3986 u22 22) u86 86),Z7813,(R u84 Z183 84)⟩,⟨(R Z1071 u86 86),(R (R Z5085 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2099,(R Z6032 u74 74),Z2099,Z2099⟩,⟨(R u63 Z3025 63),(R Z6891 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,(R (R Z4299 u22 22) u86 86),Z390,Z390⟩,⟨Z1381,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1381,Z1381⟩,⟨Z2356,Z6190,Z2356,Z2356⟩,⟨(R u127 Z3249 127),(R Z7057 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4784 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5533 u90 90) u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6486,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,Z7228,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7641,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4988,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),Z5857,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6744 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5148 u36 36) u102 102),Z1181,Z1181⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R u122 Z3101 122),Z6921,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4436 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R (R (R (R Z5373 u22 22) u36 36) u86 86) u102 102),Z1410,Z1410⟩,⟨Z2390,Z6226,Z2390,Z2390⟩,⟨(R u63 Z3267 63),(R Z7104 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,(R Z4815 u90 90),Z691,Z691⟩,⟨(R Z1628 u24 24),(R Z5577 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2622 113),Z6540,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,Z7254,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,Z7693,(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R Z5016 u36 36),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z5966,Z1977,Z1977⟩,⟨(R u104 Z2897 104),Z6812,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4126 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1256,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1256,Z1256⟩,⟨(R u44 Z2252 44),(R Z6120 u74 74),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3165 127),Z6989,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4608 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1465,(R (R Z5392 u22 22) u86 86),Z1465,Z1465⟩,⟨(R Z2478 u40 40),Z6318,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3300 127),(R Z7126 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z721,Z4877,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5713 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2683 84),Z6579,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3559,Z7332,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,Z7742,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5047,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2064 104),Z5999,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6836,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4259 u22 22) u86 86) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1300,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1300,Z1300⟩,⟨Z2330,(R Z6147 u74 74),Z2330,Z2330⟩,⟨(R u122 Z3215 122),Z7025,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u44 Z580 44),Z4704,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1501,(R (R Z5416 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2530 113),Z6426,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3355,Z7177,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4937 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,(R (R Z5756 u36 36) u102 102),Z1798,Z1798⟩,⟨(R u113 Z2732 113),Z6660,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,Z7424,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,Z7599,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R Z4971 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1873,(R Z5803 u102 102),Z1873,Z1873⟩,⟨(R (R Z2803 u86 86) u102 102),Z6727,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z187 84),Z4028,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1129,(R Z5104 u90 90),Z1129,Z1129⟩,⟨(R Z2134 u106 106),Z6050,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6897 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4308 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1390,(R (R Z5359 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u42 Z2360 42),Z6196,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3253 127),(R Z7066 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4788 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5540 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6499,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3458,Z7235,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,Z7648,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5002 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,Z5864,Z1930,Z1930⟩,⟨Z2855,Z6754,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),(R Z4086 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1217 88),(R Z5153 u36 36),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2230,Z6092,Z2230,Z2230⟩,⟨(R Z3122 u108 108),Z6967,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4492,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1426,(R (R (R Z5378 u22 22) u36 36) u86 86),Z1426,Z1426⟩,⟨(R (R Z2399 u102 102) u106 106),Z6250,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R Z7109 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z696,Z4851,Z696,Z696⟩,⟨(R u88 Z1643 88),(R Z5589 u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2634 113),Z6554,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3506,Z7268,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7702,(R u1 Z91 1)⟩,⟨(R u84 Z950 84),(R Z5023 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2004 104),Z5980,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2903 88),Z6819,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4150 u36 36),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1282 u90 90),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2261 44),(R Z6126 u74 74),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3197,Z6995,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z543 79),Z4632,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1479,(R (R Z5396 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z6342,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7134 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),Z4894,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5721 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2690,Z6590,Z2690,Z2690⟩,⟨Z3582,Z7351,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z152,Z3879,Z7755,Z152⟩,⟨(R u84 Z1016 84),Z5053,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z2075 104),Z6008,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2956 113),Z6845,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,(R (R Z4270 u22 22) u86 86),Z353,Z353⟩,⟨(R Z1311 u58 58),(R (R (R Z5339 u22 22) u86 86) u90 90),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2343,(R Z6156 u74 74),Z2343,Z2343⟩,⟨(R u122 Z3221 122),(R Z7037 u74 74),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R Z612 u74 74),Z4733,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1507,Z5484,Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z6438,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3373,Z7194,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4941 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,(R Z5762 u36 36),Z1812,Z1812⟩,⟨(R u113 Z2743 113),Z6667,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,Z7450,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7619,(R u65 Z25 65)⟩,⟨(R u79 Z791 79),(R Z4976 u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1893,(R Z5813 u102 102),Z1893,Z1893⟩,⟨(R u63 Z2814 63),(R Z6732 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4048,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R Z5111 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6063,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 Z3061 127),Z6906,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4352,Z406,Z406⟩,⟨Z1395,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1395,Z1395⟩,⟨Z2364,Z6203,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z7079 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R (R Z4793 u22 22) u86 86),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5547 u36 36) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6519,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3464,Z7240,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,Z7664,(R u1 Z42 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z5007,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1934,Z5955,Z1934,Z1934⟩,⟨(R Z2881 u24 24),Z6766,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z251,Z4100,Z251,Z251⟩,⟨(R u88 Z1228 88),(R Z5160 u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2238 u108 108),(R Z6104 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),Z6978,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z471,(R Z4568 u36 36),Z471,Z471⟩,⟨Z1430,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6258,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7115 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z707,Z4857,Z707,Z707⟩,⟨(R u88 Z1650 88),Z5605,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2647,Z6559,Z2647,Z2647⟩,⟨Z3524,Z7287,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,Z7710,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5027 u102 102),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2010 104),Z5987,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2926 49),Z6825,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z300,Z4168,Z300,Z300⟩,⟨Z1287,(R (R Z5325 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2304,(R Z6132 u74 74),Z2304,Z2304⟩,⟨Z3201,Z7001,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),Z4676,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R (R Z5407 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z6408,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z7148 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z4910,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5739,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2694,Z6596,Z2694,Z2694⟩,⟨Z3613,Z7368,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3883,Z7764,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1045 u22 22),(R (R Z5076 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6018,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6878,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4277 u22 22) u86 86) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1349,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1349,Z1349⟩,⟨Z2348,(R Z6163 u74 74),Z2348,Z2348⟩,⟨(R u63 Z3232 63),(R Z7043 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4740,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1516,(R (R Z5512 u90 90) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2538 113),Z6454,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,Z7217,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4946 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z5775 u36 36),Z1817,Z1817⟩,⟨Z2753,Z6692,Z2753,Z2753⟩,⟨Z3647,Z7567,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z7585,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R (R Z4951 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1854,(R Z5784 u36 36),Z1854,Z1854⟩,⟨(R Z2777 u22 22),(R Z6713 u74 74),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u84 Z177 84),Z3974,Z7791,(R u84 Z177 84)⟩,⟨Z1065,(R (R Z5082 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u42 Z2084 42),Z6024,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),(R Z6888 u74 74),(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4294 u22 22) u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1370,(R (R Z5350 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u42 Z2353 42),Z6184,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3244 63),(R Z7051 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4752 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,(R (R Z5522 u36 36) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z6472,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3403,Z7224,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z7635,(R u65 Z30 65)⟩,⟨Z811,(R Z4982 u102 102),Z811,Z811⟩,⟨Z1913,Z5831,Z1913,Z1913⟩,⟨(R u127 Z2840 127),(R Z6738 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4060 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1162 88),Z5144,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6070,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u44 Z3079 44),Z6915,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4400 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1404,(R (R Z5370 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2377,Z6219,Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R Z7099 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,(R (R Z4798 u22 22) u86 86),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5562 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6536,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,Z7249,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,Z7688,(R u65 Z64 65)⟩,⟨Z917,(R (R Z5012 u36 36) u102 102),Z917,Z917⟩,⟨(R Z1945 u40 40),Z5962,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u88 Z2889 88),Z6808,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z269,Z4112,Z269,Z269⟩,⟨Z1242,Z5179,Z1242,Z1242⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z6117 u74 74),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3162 127),Z6984,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R Z4592 u102 102),Z512,Z512⟩,⟨(R Z1443 u90 90),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6310,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7122 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4864 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6571,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3542,Z7323,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,Z7735,(R u65 Z127 65)⟩,⟨(R u84 Z1006 84),Z5044,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2061 104),Z5994,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6831,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z335 79),Z4188,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1294,(R (R (R (R Z5330 u22 22) u36 36) u86 86) u90 90),Z1294,Z1294⟩,⟨Z2327,(R Z6139 u74 74),Z2327,Z2327⟩,⟨(R u122 Z3210 122),Z7013,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z565,Z4692,Z565,Z565⟩,⟨Z1497,(R (R Z5413 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z6414,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7161 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),Z4917,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1789 u36 36),Z5748,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),Z6622,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7413,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7593,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R Z4968 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1863 104),(R Z5791 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2800 u102 102),Z6720,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u84 Z184 84),Z3998,Z7815,(R u84 Z184 84)⟩,⟨(R Z1072 u86 86),(R (R Z5086 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),Z6034,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3031 63),(R Z6892 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4300 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1382,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1382,Z1382⟩,⟨Z2357,Z6192,Z2357,Z2357⟩,⟨(R u127 Z3250 127),(R Z7058 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),(R Z5536 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2568 113),Z6494,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,Z7229,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7643,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z4989,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),Z5858,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6746 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4077,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5149 u36 36),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2191 44),Z6088,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u122 Z3108 122),Z6922,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4454,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1413,Z1413⟩,⟨(R (R Z2395 u102 102) u106 106),Z6228,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),(R Z7105 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z693,(R Z4822 u90 90),Z693,Z693⟩,⟨Z1629,(R Z5578 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2623 113),Z6546,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,Z7255,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,Z7694,(R u65 Z71 65)⟩,⟨(R Z941 u20 20),(R Z5017 u36 36),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1998 u40 40),Z5970,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u88 Z2898 88),Z6814,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4127 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1257,(R (R Z5314 u22 22) u86 86),Z1257,Z1257⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z6121 u74 74),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u127 Z3166 127),Z6990,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4612 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1467,(R (R Z5393 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u104 Z2494 104),Z6326,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3317,(R Z7129 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z722 u74 74),Z4879,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5715 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z6580,Z2684,Z2684⟩,⟨Z3564,Z7333,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z7744,Z139⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5050,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2065 104),Z6000,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2952 113),Z6837,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4262 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1302,Z1302⟩,⟨Z2338,(R Z6148 u74 74),Z2338,Z2338⟩,⟨(R u122 Z3216 122),Z7031,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u44 Z581 44),Z4708,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1503,(R (R Z5417 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z6428,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7184,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,(R (R Z5757 u36 36) u102 102),Z1799,Z1799⟩,⟨(R u113 Z2733 113),Z6662,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,Z7444,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,Z7601,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R Z4973 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1874,(R Z5805 u102 102),Z1874,Z1874⟩,⟨(R (R Z2804 u86 86) u102 102),Z6728,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z189,Z4032,Z189,Z189⟩,⟨Z1141,(R (R Z5105 u36 36) u90 90),Z1141,Z1141⟩,⟨Z2135,Z6052,Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R Z6898 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4310 u22 22) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1392,(R (R Z5360 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u42 Z2361 42),Z6198,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3254 127),(R Z7069 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1553,(R (R (R Z5542 u36 36) u90 90) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2573 113),Z6510,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,Z7236,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z7649,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5003 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,(R Z5882 u74 74),Z1931,Z1931⟩,⟨Z2859,Z6760,Z2859,Z2859⟩⟩,⟨⟨Z244,(R Z4088 u102 102),Z244,Z244⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5155 u36 36),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2235,Z6096,Z2235,Z2235⟩,⟨Z3124,Z6971,Z3124,Z3124⟩⟩,⟨⟨(R Z455 u74 74),Z4512,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1427,(R (R (R Z5379 u22 22) u36 36) u86 86),Z1427,Z1427⟩,⟨(R (R Z2400 u102 102) u106 106),Z6254,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),(R Z7110 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z697,Z4853,Z697,Z697⟩,⟨(R u88 Z1646 88),(R Z5598 u36 36),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2635 113),Z6555,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,Z7269,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,Z7703,(R u1 Z92 1)⟩,⟨(R u84 Z951 84),(R Z5024 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2006 104),Z5982,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6820,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4152 u36 36),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1283 u90 90),(R (R Z5319 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6128 u74 74),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R Z3198 u58 58),Z6997,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z544 79),Z4640,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1480,(R (R Z5404 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2510 49),Z6404,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R Z7135 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4905 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5723 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u84 Z2691 84),Z6591,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3589,Z7359,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3880,Z7756,(R Z162 u20 20)⟩,⟨(R u84 Z1020 84),(R (R Z5073 u22 22) u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2076 104),Z6014,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2958 113),Z6846,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z354,(R (R Z4272 u22 22) u86 86),Z354,Z354⟩,⟨(R Z1314 u58 58),(R (R Z5340 u22 22) u86 86),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2344,(R Z6158 u74 74),Z2344,Z2344⟩,⟨(R u122 Z3222 122),(R Z7040 u74 74),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4735 u22 22) u86 86),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1510,Z5504,Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6442,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,Z7199,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4942 u22 22) u36 36) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,(R Z5763 u36 36),Z1813,Z1813⟩,⟨(R u113 Z2744 113),Z6668,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,Z7475,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,Z7620,(R u65 Z26 65)⟩,⟨(R u79 Z792 79),(R Z4977 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1894,Z5823,Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R Z6733 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4052,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),(R Z5112 u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2141 42),Z6064,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3062 127),Z6907,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4378 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1397,(R (R Z5365 u22 22) u86 86),Z1397,Z1397⟩,⟨(R u42 Z2365 42),Z6210,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3258 127),(R Z7095 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z679,(R (R Z4794 u22 22) u86 86),Z679,Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5548 u36 36) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),Z6522,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3465,Z7242,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,Z7665,(R u1 Z43 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z5008,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1941,Z5956,Z1941,Z1941⟩,⟨(R (R Z2883 u24 24) u40 40),Z6768,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z260,Z4104,Z260,Z260⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5161 u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2240 u108 108),(R Z6106 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),Z6979,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4574 u36 36),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u84 Z1437 84),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6270,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7116 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z711,(R (R Z4859 u36 36) u102 102),Z711,Z711⟩,⟨Z1655,Z5606,Z1655,Z1655⟩,⟨(R Z2668 u36 36),Z6560,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3525,Z7288,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,Z7719,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5028 u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2013 104),Z5988,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2927 49),Z6826,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4172,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1289,(R (R Z5326 u22 22) u86 86),Z1289,Z1289⟩,⟨Z2317,(R Z6134 u74 74),Z2317,Z2317⟩,⟨(R Z3202 u58 58),Z7006,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),Z4679,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R (R Z5408 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z6409,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7149 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),(R Z4911 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨Z2700,Z6615,Z2700,Z2700⟩,⟨Z3614,Z7374,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3884,Z7766,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1046 u22 22),(R (R Z5077 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6019,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6879,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4278 u22 22) u86 86) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1355,(R (R Z5344 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u42 Z2349 42),(R Z6164 u74 74),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3234 63),(R Z7045 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4742 u102 102),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1519,(R Z5515 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2540 113),Z6455,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,Z7218,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4947 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1845 104),(R Z5777 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2767,Z6695,Z2767,Z2767⟩,⟨Z3649,Z7568,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3666,Z7588,(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4955,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1856 104),(R Z5785 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2778 u22 22),Z6714,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u84 Z181 84),Z3976,Z7794,(R u84 Z181 84)⟩,⟨Z1069,(R (R Z5083 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u42 Z2086 42),(R Z6030 u74 74),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3018,(R Z6889 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4297 u22 22) u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1371,(R (R Z5351 u22 22) u86 86),Z1371,Z1371⟩,⟨(R u42 Z2354 42),Z6186,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3247 63),(R Z7055 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4754 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1542,(R Z5529 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2547 49),Z6478,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,Z7225,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7639,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4985,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),Z5833,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6739 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4068 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1165 88),Z5145,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6072,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u44 Z3091 44),Z6919,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4404 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1406,(R (R Z5371 u22 22) u86 86),Z1406,Z1406⟩,⟨Z2378,Z6220,Z2378,Z2378⟩,⟨(R u63 Z3265 63),(R Z7101 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,Z4802,Z689,Z689⟩,⟨Z1606,(R Z5572 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z6538,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,Z7251,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,Z7689,(R u65 Z65 65)⟩,⟨Z934,(R Z5013 u36 36),Z934,Z934⟩,⟨(R Z1946 u40 40),Z5963,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u88 Z2892 88),Z6809,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z270 u22 22),Z4116,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1247,Z5183,Z1247,Z1247⟩,⟨(R u44 Z2248 44),(R Z6118 u74 74),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3163 127),Z6986,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4600 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6311,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7124 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4866 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5663 u36 36) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6572,Z2678,Z2678⟩,⟨Z3553,Z7329,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,Z7738,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5045,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2062 104),Z5995,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6833,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4254 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1296,(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),Z1296,Z1296⟩,⟨Z2328,(R Z6140 u74 74),Z2328,Z2328⟩,⟨Z3212,Z7014,Z3212,Z3212⟩⟩,⟨⟨(R u44 Z574 44),Z4696,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1499,(R (R Z5414 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2528 113),Z6416,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z7168 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),Z4918,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1791,Z5749,Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z6623,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,Z7420,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7594,(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R (R Z4969 u36 36) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1868 u108 108),(R Z5792 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2801 u86 86),Z6721,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z185,(R Z4016 u102 102),Z7840,Z185⟩,⟨(R Z1074 u86 86),(R (R Z5087 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),Z6040,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6893 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4302 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1388,(R (R Z5355 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2358,Z6194,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z7059 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4786 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1550 u86 86),(R Z5538 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6495,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3455,Z7232,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7644,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4991,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,Z5859,Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6752,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4079,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5151 u36 36),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2197 44),Z6090,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u122 Z3110 122),Z6943,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4458,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1420 u20 20),(R (R (R Z5376 u22 22) u36 36) u86 86),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6242,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),(R Z7107 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,Z4827,Z694,Z694⟩,⟨(R Z1630 u24 24),(R Z5581 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),Z6547,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,Z7261,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3813,Z7695,(R Z87 u74 74)⟩,⟨(R u84 Z948 84),(R Z5019 u36 36),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2001 u40 40),Z5978,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2900 88),Z6816,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4128 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1260,(R (R Z5316 u22 22) u86 86),Z1260,Z1260⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z6123 u74 74),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3175,Z6992,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R Z4616 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R (R Z5394 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u104 Z2495 104),Z6336,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3318,(R Z7131 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R Z723 u74 74),Z4890,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1712,(R Z5717 u102 102),Z1712,Z1712⟩,⟨(R u84 Z2688 84),Z6587,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3566,Z7341,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3877,Z7745,Z141⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5051,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2073 104),Z6006,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2953 113),Z6840,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4263 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1305,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1305,Z1305⟩,⟨Z2339,(R Z6154 u74 74),Z2339,Z2339⟩,⟨Z3218,Z7032,Z3218,Z3218⟩⟩,⟨⟨(R u44 Z585 44),Z4716,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1504,(R Z5465 u36 36),Z1504,Z1504⟩,⟨(R u113 Z2532 113),Z6434,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,Z7190,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4939 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1800,(R (R Z5759 u36 36) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2738 113),Z6663,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,Z7447,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z7606,(R u65 Z23 65)⟩,⟨(R u79 Z789 79),(R Z4974 u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1875,(R Z5807 u102 102),Z1875,Z1875⟩,⟨(R (R Z2805 u86 86) u102 102),Z6729,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z194,Z4040,Z194,Z194⟩,⟨Z1142,(R (R Z5106 u90 90) u102 102),Z1142,Z1142⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6054,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3056 127),(R Z6899 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4336 u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1393,(R (R Z5362 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2362,Z6199,Z2362,Z2362⟩,⟨(R u127 Z3255 127),(R Z7070 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5545 u36 36) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),Z6512,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3462,Z7238,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7650,(R u1 Z40 1)⟩,⟨Z864,Z5004,Z864,Z864⟩,⟨Z1932,Z5887,Z1932,Z1932⟩,⟨Z2860,Z6761,Z2860,Z2860⟩⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5156 u36 36),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2236 u108 108),(R Z6102 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),Z6972,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4516 u36 36),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u84 Z1428 84),(R (R (R Z5380 u22 22) u36 36) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,Z6255,Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R Z7112 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z705,Z4854,Z705,Z705⟩,⟨(R u88 Z1647 88),(R Z5599 u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2636 113),Z6556,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7270,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,Z7706,(R u1 Z101 1)⟩,⟨(R u84 Z952 84),(R Z5025 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2007 104),Z5983,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6821,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4156 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1285 u90 90),(R (R Z5323 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,(R Z6130 u74 74),Z2295,Z2295⟩,⟨(R Z3199 u58 58),Z6998,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z545 79),Z4644,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1481,(R (R Z5405 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2511 49),Z6406,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z7142 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R Z4907 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1761 u102 102),Z5726,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u84 Z2692 84),Z6592,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3595,Z7360,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3881,Z7757,(R Z163 u36 36)⟩,⟨Z1023,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1023,Z1023⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6015,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u122 Z2992 122),Z6860,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z364,(R (R (R Z4274 u22 22) u36 36) u86 86),Z364,Z364⟩,⟨Z1341,(R (R Z5341 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2345,(R Z6159 u74 74),Z2345,Z2345⟩,⟨Z3223,(R Z7041 u74 74),Z3223,Z3223⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4737 u90 90),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1512,(R Z5510 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2536 113),Z6452,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,Z7215,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R Z5764 u36 36),Z1814,Z1814⟩,⟨(R u113 Z2745 113),Z6690,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,Z7483,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,Z7627,(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z4979,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1896,Z5824,Z1896,Z1896⟩,⟨(R u63 Z2826 63),(R Z6735 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4057 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1158 88),Z5116,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2143 42),Z6066,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3063 127),Z6909,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4384 u36 36) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,(R (R Z5367 u22 22) u86 86),Z1398,Z1398⟩,⟨(R u42 Z2366 42),Z6211,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3259 127),(R Z7096 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z680,(R (R Z4795 u22 22) u86 86),Z680,Z680⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5550 u36 36) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6526,Z2594,Z2594⟩,⟨Z3467,Z7244,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,Z7674,(R u1 Z44 1)⟩,⟨(R Z888 u20 20),Z5009,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1942,(R Z5958 u74 74),Z1942,Z1942⟩,⟨(R (R Z2884 u24 24) u40 40),Z6781,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z4106,Z262,Z262⟩,⟨Z1235,(R Z5164 u102 102),Z1235,Z1235⟩,⟨Z2241,(R Z6108 u74 74),Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6980,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4576 u36 36),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u84 Z1438 84),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6272,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7118 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z712,(R Z4860 u36 36),Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5615 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6563,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3536,Z7290,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,Z7728,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5032,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2015,Z5990,Z2015,Z2015⟩,⟨(R u49 Z2929 49),Z6827,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4176,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1290,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1290,Z1290⟩,⟨Z2318,(R Z6135 u74 74),Z2318,Z2318⟩,⟨(R Z3203 u58 58),Z7007,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z556 79),Z4680,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1494,(R (R Z5409 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2524 49),Z6410,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z7150 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),(R Z4912 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),Z5741,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),Z6616,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,Z7392,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3885,Z7773,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1048 u22 22),(R (R (R Z5078 u22 22) u36 36) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2081 104),Z6020,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z6881,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4282 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,(R (R Z5346 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2350,Z6170,Z2350,Z2350⟩,⟨(R u63 Z3235 63),(R Z7047 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,Z4745,Z618,Z618⟩,⟨(R Z1526 u22 22),(R Z5517 u90 90),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2541,Z6459,Z2541,Z2541⟩,⟨Z3395,Z7219,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4948 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1848,(R Z5778 u36 36),Z1848,Z1848⟩,⟨Z2774,Z6696,Z2774,Z2774⟩,⟨Z3651,Z7574,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30258 ok30258)
