import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 8707745998485074772004) (lf 57349)) (node (lf 8486322024707295297670) (lf 1135030264486920288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 7896071254737473241142) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974505) (lf 8707493781512778776584) (lf 1974505) (lf 1974505))) (node (node (lf 1122437) (lf 3342709) (lf 1098971775351881770) (lf 1122437)) (node (lf 133603213615283) (lf 117658213859368) (lf 133603213615283) (lf 133603213615283)) (node (lf 999917328870719638) (lf 9298240000213807661152) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 747674506507747340) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3422740499) (lf 119859854934106) (lf 1044946176572997688) (lf 3422740499)) (node (lf 1515577) (lf 1008926173768187994) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 15571083284) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 7748542315054057996300) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 927841589735833654) (lf 1044956073117319238) (lf 1319063)) (node (lf 11806492703664705601568) (lf 7084360467899201519662) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 909834883244310596) (lf 1925227) (lf 1925227)) (node (lf 3178773) (lf 909834881834975252) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3195219) (lf 8707854084876131860516) (lf 1597575)) (node (lf 15772016811) (lf 837748699420753936) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879339945998) (lf 1135009369000869946) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 1044926382142177288) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 9003074050948594499626) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 1135002774078980142) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357895706) (lf 945860934235734024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 8117306059743079727116) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 113262784528424) (lf 909835981346619452) (lf 1237015)) (node (lf 16711622839) (lf 837768490630152232) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 990896932388569124) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 9003074034455920082956) (lf 8658067577) (lf 8658067577))) (node (node (lf 6510092321) (lf 1008913531397734458) (lf 127557442404434) (lf 6510092321)) (node (lf 1459208065340948484) (lf 8265123225404600696878) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 9224444023324234301610) (lf 990900776048754758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326247) (lf 1062964968028782612) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 7231952430489609371686) (lf 4630683653)) (node (lf 1433647) (lf 8043591143241168617488) (lf 1433647) (lf 1433647)) (node (lf 1974497) (lf 9150566950839874437184) (lf 1974497) (lf 1974497)) (node (lf 139104664576181) (lf 828737102253850632) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 878301992559493136) (lf 8117450195821876772914) (lf 3154255887)) (node (lf 134702591025331) (lf 1116992773615976502) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057741) (lf 860288693293219852) (lf 68725987057741) (lf 68725987057741)) (node (lf 9298289549712696230074) (lf 7231925394598193938444) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10738647176) (lf 95668450983982) (lf 134148203937852) (lf 10738647176)) (node (lf 138001260109995) (lf 1080966172666970152) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 1098983323579875366) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 127554489204756) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368227) (lf 1116998271643877440) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 9297996781644673400884) (lf 15503843527) (lf 15503843527)) (node (lf 1135039063399416036) (lf 115461539430482) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277107) (lf 6567806592340562624548) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 990883183661350950) (lf 11208351879)) (node (lf 1433745) (lf 963849490866470928) (lf 1433745) (lf 1433745)) (node (lf 14832787653) (lf 8043744299713359953998) (lf 14832787653) (lf 14832787653)) (node (lf 7986896951) (lf 1044943974328483848) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971784716) (lf 10940022824) (lf 1098976173398622258) (lf 1224996691971784716)) (node (lf 93696104730989123407855654) (lf 1116998271174115392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 1098983321835044876) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 76971720015884) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 927848737702264884) (lf 945863679793578052) (lf 8043618171440365453450)) (node (lf 1423205656265465908) (lf 136347495530536) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 15638257863) (lf 882810542673657912) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 127555294609428) (lf 3178761) (lf 3178761))) (node (node (lf 25841275035655) (lf 1008919579315667022) (lf 25841275035655) (lf 25841275035655)) (node (lf 50033081294923) (lf 8265069185507607035956) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 1062970465587028060) (lf 16040714415) (lf 16040714415)) (node (lf 3350935) (lf 1044936279626022948) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3195211) (lf 909817290588504100) (lf 548869)) (node (lf 31338833158153) (lf 1135043458626453624) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 1008906378532192310) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255348851) (lf 828737101985120264) (lf 8255348851) (lf 8255348851))) (node (node (lf 2885787659) (lf 3449251) (lf 8707746001783609655338) (lf 2885787659)) (node (lf 6863008549520194945170) (lf 136349911810088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769431) (lf 630578720997998600) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259286072) (lf 882782497342128140) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013723795) (lf 131952335356016) (lf 1044956072177795128) (lf 12013723795)) (node (lf 35737953558569) (lf 1117015863360159840) (lf 35737953558569) (lf 35737953558569)) (node (lf 827427) (lf 134153237331988) (lf 827427) (lf 827427)) (node (lf 2105591) (lf 8707773006888699510796) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 1008906383028650038) (lf 945866978328461386) (lf 1269911)) (node (lf 1153027620231119008) (lf 9297969756748374245422) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960491) (lf 990899676537126980) (lf 7449960491) (lf 7449960491)) (node (lf 3293461) (lf 1062957271447273492) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3408215) (lf 6567806593440074252326) (lf 1335443)) (node (lf 102816082649227) (lf 963849490866176016) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893197967) (lf 963875879145537600) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 8707628889501600137224) (lf 2007157) (lf 2007157))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9002839868166017318962) (lf 9887797105876965343236)) (node (lf 33538930286629) (lf 98966516105268) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733439131) (lf 127556167729160) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 6567788564747913576460) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237139) (lf 123156241842216) (lf 111056580591676) (lf 1237139)) (node (lf 16711688377) (lf 981883680853491752) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 1098983323445657636) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 90163980304404) (lf 8658034801) (lf 8658034801))) (node (node (lf 15100813469) (lf 105564055633984) (lf 1099005866521034834) (lf 15100813469)) (node (lf 1876165) (lf 9150666020136072118318) (lf 1876165) (lf 1876165)) (node (lf 68727060930637) (lf 1098987168514957382) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195179) (lf 134148203937812) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 891803990382575654) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 9297969740255699828752) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 891787497708158984) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745239183) (lf 878307490117713936) (lf 8117459203021131530290) (lf 11745239183)) (node (lf 1098979476296319140) (lf 927843788289327162) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305051) (lf 909832137485139980) (lf 15101305051) (lf 15101305051)) (node (lf 70926889558077) (lf 828739301277106188) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12349341832) (lf 963877534318641198) (lf 129757942218812) (lf 12349341832)) (node (lf 1126004372998078634) (lf 927847081589604392) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676933) (lf 105014769680426) (lf 15906676933) (lf 15906676933)) (node (lf 9482761497348356702400) (lf 93462515236884) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 29139809902597) (lf 113262784528460) (lf 29139809902597) (lf 29139809902597)) (node (lf 8486466157489704943750) (lf 8043645206227906461748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960527) (lf 127558315819090) (lf 7449960527) (lf 7449960527)) (node (lf 3359031) (lf 765702102512386084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1099005863568244774) (lf 13356032135)) (node (lf 1974417) (lf 7896134284241535614992) (lf 1974417) (lf 1974417)) (node (lf 134155184259268) (lf 9298140911126400680014) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130791) (lf 1044950571398348808) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956873) (lf 107214464581684) (lf 1099005864373551154) (lf 9731956873)) (node (lf 101717107957911) (lf 119857237147724) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 105015306240020) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 1098955282677465100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084556) (lf 1008913530995081268) (lf 127556502880324) (lf 990879889489084556)) (node (lf 516151) (lf 1117005965339246632) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 127556168122424) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 101160975794196) (lf 3293449) (lf 3293449))) (node (node (lf 56628540203047) (lf 1008923977362178134) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829174300683) (lf 8265123228703135580212) (lf 58829174300683) (lf 58829174300683)) (node (lf 1657395039200723052) (lf 134155989409908) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473729) (lf 909817289648865316) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 945846087607533604) (lf 77978150488493595035746308)) (node (lf 32438747488267) (lf 837755302262030352) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625468997) (lf 8855446061760190873654) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255332403) (lf 127552475791368) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403029131) (lf 3187075) (lf 1044950573680050218) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 837765198671986734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 189124053827673) (lf 738665112055087112) (lf 189124053827673) (lf 189124053827673)) (node (lf 141303956283625) (lf 1098955282677137420) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 138549405122684) (lf 891820483057057852) (lf 14161436819)) (node (lf 66524816023605) (lf 810743593928343592) (lf 66524816023605) (lf 66524816023605)) (node (lf 106994141370981130044981282) (lf 860288694903832612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 990868890010189836) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 864793393975787578) (lf 127556905533514) (lf 1237135)) (node (lf 614467) (lf 9297996778346138517550) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 1062957277017636932) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 1062958370958917652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3277145) (lf 8117333095634495160358) (lf 872488965)) (node (lf 1941675) (lf 1134986279256391696) (lf 1941675) (lf 1941675)) (node (lf 131405532684431) (lf 1116998268757835840) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250681396) (lf 7305712368694143107080) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731940491) (lf 107212853870608) (lf 990889780730888242) (lf 9731940491)) (node (lf 64325255864357) (lf 1008905283047260212) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191345281055680184474) (lf 1098983321566609416) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 1044926382410612748) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 136350381572136) (lf 1098989367538040892) (lf 12282159251)) (node (lf 67624059232307) (lf 1135006070465789992) (lf 67624059232307) (lf 67624059232307)) (node (lf 8929278100447367282850) (lf 801731999512805414) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 990882084149297172) (lf 8657969217) (lf 8657969217))) (node (node (lf 15100813457) (lf 963875884313002048) (lf 1099008059235991640) (lf 15100813457)) (node (lf 47834057990151) (lf 8264961099116549947444) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788191944845590604) (lf 127556906377290) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3326251) (lf 134155988795412) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3514795) (lf 127554489384998) (lf 1105927)) (node (lf 11745452175) (lf 8855256889685120040976) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469747699730) (lf 963883575726948428) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664461493) (lf 127552476119048) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892706439) (lf 963877532305375248) (lf 1044946176170344498) (lf 13892706439)) (node (lf 1499191) (lf 1116994972639232058) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 76972190007308) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 828739303156154380) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 1080959579020197934) (lf 1044943978355015748) (lf 10537361547)) (node (lf 35738222026805) (lf 1080969471201902632) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369543845) (lf 105015306321970) (lf 15369543845) (lf 15369543845)) (node (lf 3260675) (lf 1062942977795899412) (lf 3260675) (lf 3260675))) (node (node (lf 10773348921001831055364) (lf 123158389325900) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1908935) (lf 9298023803242437673012) (lf 1908935) (lf 1908935)) (node (lf 16175194347) (lf 15570034776) (lf 16175194347) (lf 16175194347)) (node (lf 3359035) (lf 7231925407792333471780) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188959098322862084) (lf 3457393) (lf 8707664936990316838954) (lf 1188959098322862084)) (node (lf 92484965266054652776169490) (lf 8855446040869469945872) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16376365252) (lf 8265123247394833252438) (lf 16376365252) (lf 16376365252)) (node (lf 16577880247) (lf 127552476348424) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940489) (lf 107215269888064) (lf 127555697344568) (lf 9731940489)) (node (lf 100617327796375) (lf 138548935098444) (lf 100617327796375) (lf 100617327796375)) (node (lf 70925010313305) (lf 107764957872148) (lf 70925010313305) (lf 70925010313305)) (node (lf 1153060609606975724) (lf 882782498684698636) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120957017759884) (lf 1116999922052169780) (lf 8707854102468317904964) (lf 120957017759884)) (node (lf 1564855) (lf 1135026961187029032) (lf 1564855) (lf 1564855)) (node (lf 136905372803303) (lf 107758515421244) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260685) (lf 107756703416340) (lf 3260685) (lf 3260685))) (node (node (lf 100617059360903) (lf 1008926174237950042) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 9150593965840568942644) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 202318730371180) (lf 630578715964833800) (lf 202318730371180) (lf 202318730371180)) (node (lf 3178821) (lf 1062939679261163556) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 127554355396644) (lf 1335429)) (node (lf 10994736874783047434250) (lf 1080949682140479504) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12249124504285601153092) (lf 864793388137316410) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443662547) (lf 7231862342004387381256) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 3416479) (lf 1044956071238271018) (lf 13624270987)) (node (lf 31339638579221) (lf 963865988238589998) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398212635) (lf 105012487749640) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284712) (lf 738667308729532428) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 151736094466066) (lf 100066497314856) (lf 990899676335603772) (lf 151736094466066)) (node (lf 12416639157) (lf 927837185984806952) (lf 12416639157) (lf 12416639157)) (node (lf 1876163) (lf 891817740586237988) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 1044956069225005068) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 927843788759089210) (lf 8707854105766852788298) (lf 8191210140627507527822)) (node (lf 1663171) (lf 9150449847353957941294) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 909835982755938374) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 1062960569982205972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 7453286337776762372134) (lf 1409392645)) (node (lf 1941669) (lf 6862999522521609830416) (lf 1941669) (lf 1941669)) (node (lf 1695889) (lf 9298086860234290741312) (lf 1695889) (lf 1695889)) (node (lf 139104933028083) (lf 8117369107938839773192) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537279629) (lf 878297594512916496) (lf 7305793456577180106802) (lf 10537279629)) (node (lf 64325524299797) (lf 837769596718497846) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810525) (lf 860277698176778252) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 1044928581433901068) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 1062964968028782652) (lf 14429905047)) (node (lf 67623924949035) (lf 981884780365135912) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 882796792805621798) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 801731996492808212) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 1008911880586788928) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 837768491838160948) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484331) (lf 1062960575552520266) (lf 16980484331) (lf 16980484331)) (node (lf 3506479) (lf 747687702123823140) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 8707745999584586399782) (lf 4765048839)) (node (lf 16040452239) (lf 8043645186436697161744) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 1008923970718318668) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 882780299661443080) (lf 2023543) (lf 2023543))) (node (node (lf 18143082815497) (lf 1008913528579162128) (lf 8707809056576439468082) (lf 18143082815497)) (node (lf 65424767508519) (lf 963875883843240000) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103322218653) (lf 127552744841228) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 882782497342455820) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 878304193998700596) (lf 8117477227315245695044) (lf 14698111123)) (node (lf 1423172670715281460) (lf 117653516156968) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 6912794663) (lf 105015306551346) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 882803388063301652) (lf 3326211) (lf 3326211))) (node (node (lf 15369412773) (lf 138549404860492) (lf 15369412773) (lf 15369412773)) (node (lf 1613961) (lf 1008905279020564532) (lf 1613961) (lf 1613961)) (node (lf 16040943823) (lf 134153237332056) (lf 16040943823) (lf 16040943823)) (node (lf 3244349) (lf 1044932981091090468) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1188972292932182020) (lf 3178869) (lf 909820588183748650) (lf 1188972292932182020)) (node (lf 102816619602099) (lf 102265050841128) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 8855446081551400173658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 1062977064535949320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319057) (lf 113262785167438) (lf 8117450199120411656248) (lf 1319057)) (node (lf 9076653869361651925158) (lf 1080977170736480334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450662432) (lf 12818513940) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609204256988) (lf 9002893890470824935436) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 221199) (lf 864791194952532022) (lf 1044946177512521798) (lf 221199)) (node (lf 70922862567481) (lf 1117024657037197352) (lf 70922862567481) (lf 70922862567481)) (node (lf 16175145189) (lf 15571083324) (lf 16175145189) (lf 16175145189)) (node (lf 3440913) (lf 120952453562388) (lf 3440913) (lf 3440913))) (node (node (lf 819750800901554310) (lf 1080987066810892384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461643) (lf 9298276004821570879540) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177961) (lf 7231754255613330292744) (lf 16175177961) (lf 16175177961)) (node (lf 3293509) (lf 7748515306650433257508) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 9002893903664964468772) (lf 90117)) (node (lf 31338833174565) (lf 1117024659922944112) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 8265006136212335362102) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2105585) (lf 9002641686692668473352) (lf 2105585) (lf 2105585))) (node (node (lf 1187977) (lf 3252619) (lf 7453367404769078444074) (lf 1187977)) (node (lf 102816619585683) (lf 119857237147688) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951382) (lf 9298276037806919712880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515480) (lf 765688905285664780) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3422773267) (lf 123155772080163) (lf 8707809059874974351416) (lf 3422773267)) (node (lf 35737953558581) (lf 1117012564825276506) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 129749620350996) (lf 876645) (lf 876645)) (node (lf 974959) (lf 909804096448970764) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 927848737836482614) (lf 1062977068696698950) (lf 1319055)) (node (lf 11806492703664705568800) (lf 810743595539005486) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449976939) (lf 945863686705791044) (lf 7449976939) (lf 7449976939)) (node (lf 3195157) (lf 107758045659156) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3277139) (lf 1062977066414997540) (lf 1204363)) (node (lf 12550758539) (lf 864770297587630096) (lf 12550758539) (lf 12550758539)) (node (lf 12322920488879339913230) (lf 8855446063959214129210) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 765686707470549000) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 3383707) (lf 828760191998033970) (lf 1155085)) (node (lf 29140480991253) (lf 819754098697355316) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825607806998102042) (lf 945830694914506760) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410180968632) (lf 1044925282898968588) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3691175955) (lf 117658683621416) (lf 127556636950588) (lf 3691175955)) (node (lf 12953526453) (lf 864790088797028392) (lf 12953526453) (lf 12953526453)) (node (lf 1892515) (lf 127556167958564) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 765702099425329172) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319069) (lf 1080966176089964602) (lf 1062964968028831826) (lf 1319069)) (node (lf 11953940561512599404548) (lf 8855446057362144362542) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941613) (lf 127556637155398) (lf 1941613) (lf 1941613)) (node (lf 3375401) (lf 120952453791764) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 1044936279760240678) (lf 4630814725)) (node (lf 25841409253391) (lf 8264952072126085890064) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843345) (lf 9298140903429819285568) (lf 1843345) (lf 1843345)) (node (lf 16443662517) (lf 828737104132898824) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301739535) (lf 837759150552727568) (lf 1044942877635412018) (lf 5301739535)) (node (lf 134702322573477) (lf 1135007172125491254) (lf 134702322573477) (lf 134702322573477)) (node (lf 12839492374438441861196) (lf 105012756185100) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2072701) (lf 1044932979480477708) (lf 2072701) (lf 2072701))) (node (node (lf 12349341846) (lf 107214061273134) (lf 127558113525820) (lf 12349341846)) (node (lf 138001260109979) (lf 1116994970222805032) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638241477) (lf 93464864194602) (lf 15638241477) (lf 15638241477)) (node (lf 17248952545) (lf 1062940778772611092) (lf 17248952545) (lf 17248952545))) (node (node (lf 1400995) (lf 1116999922857476160) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 864790089602433076) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 115455096979538) (lf 1957999) (lf 1957999)) (node (lf 3309875) (lf 765702100633337892) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 127554489614374) (lf 13355835527)) (node (lf 1974447) (lf 1008885487811264528) (lf 1974447) (lf 1974447)) (node (lf 16443482323) (lf 8265105228598277226574) (lf 16443482323) (lf 16443482323)) (node (lf 7986798647) (lf 909801897425715208) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224996691971784712) (lf 95668451639342) (lf 1044956071775141938) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 1135012669683630144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 1098955282677751820) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 990868890009960460) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230797) (lf 963877534721294388) (lf 1044950575424880708) (lf 121506572230797)) (node (lf 1564735) (lf 138546787221544) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 882806688410271800) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 1062947375842476052) (lf 3211529) (lf 3211529))) (node (node (lf 56628003282983) (lf 1135020368882270286) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829174317131) (lf 9150512901047276126260) (lf 58829174317131) (lf 58829174317131)) (node (lf 8855513644349823500462) (lf 129757942898796) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375425) (lf 8707691955289546227748) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 90119) (lf 3260747) (lf 8117477209723059650596) (lf 90119)) (node (lf 1333096278779019300) (lf 85771570970640) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 59929625469003) (lf 1116992771199696950) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679251) (lf 74770817384456) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033271307) (lf 3473785) (lf 9002893906963499352106) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 138548935098408) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549304248956297302) (lf 105012487421960) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775554793) (lf 909804095509004300) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 131954482839664) (lf 8707854095871248138296) (lf 14161207443)) (node (lf 66524816023607) (lf 1135030261869674592) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 860278799299035172) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 9002920912068589207564) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 1008913531129298998) (lf 1044950575827533898) (lf 1269903)) (node (lf 1597507) (lf 6863008546213539004462) (lf 1597507) (lf 1597507)) (node (lf 8255266859) (lf 127556503724100) (lf 8255266859) (lf 8255266859)) (node (lf 3326229) (lf 1098986069003108372) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3424599) (lf 765703200144965670) (lf 1597587)) (node (lf 8633913991695749628042) (lf 981863889644093456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 981890277923455040) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867061) (lf 9002776794681489833992) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1207006482449645572) (lf 3539327) (lf 882803388063383602) (lf 1207006482449645572)) (node (lf 33538930286613) (lf 927840489754443828) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139083) (lf 127552476405768) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 6789149493632830849036) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237127) (lf 123158389325864) (lf 990902974870536252) (lf 1237127)) (node (lf 1116998273120780468) (lf 1008905279020367912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990851) (lf 1098968476817285156) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 882795691481792532) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319057) (lf 107215269232704) (lf 127558113525848) (lf 1319057)) (node (lf 1613957) (lf 9298276001523035996206) (lf 1613957) (lf 1613957)) (node (lf 13429788193594314408036) (lf 111063492919370) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244331) (lf 127558113525780) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 945847186716327974) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 7084369458605781860368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 9150666030031676768320) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114405) (lf 945830694041911304) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222795) (lf 89619861962768) (lf 1044943977147056178) (lf 11745222795)) (node (lf 134152768102578) (lf 963872585308356666) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218715) (lf 945860934504169484) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492573) (lf 7231952416195958210572) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1269787) (lf 981880387217866798) (lf 134155988795452) (lf 1269787)) (node (lf 1126004372998078618) (lf 963875879145439272) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676901) (lf 127556168007722) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 882798990016725012) (lf 3162371) (lf 3162371))) (node (node (lf 55528894308389) (lf 117660831105100) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630405) (lf 8265006135112823734324) (lf 1630405) (lf 1630405)) (node (lf 7449960495) (lf 1062964968028889170) (lf 7449960495) (lf 7449960495)) (node (lf 3424567) (lf 1044928583044513828) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 801734196187250730) (lf 7305658333200028598407)) (node (lf 131954281660560) (lf 8043744265628499492880) (lf 131954281660560) (lf 131954281660560)) (node (lf 14765670596) (lf 8855446074954330406990) (lf 14765670596) (lf 14765670596)) (node (lf 16712130775) (lf 8707809033486695284744) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956873) (lf 100066498150454) (lf 9003074055346641010738) (lf 9731956873)) (node (lf 135802102669491) (lf 123155772080204) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 4228349972) (lf 1827031) (lf 1827031)) (node (lf 141304224653533) (lf 7305793435686459179020) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 120957017759898) (lf 1080962877555081268) (lf 1062957271447437380) (lf 120957017759898)) (node (lf 516143) (lf 1008926169741606952) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 1098983324787834936) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 127555697311764) (lf 3326217) (lf 3326217))) (node (node (lf 56628003266567) (lf 1080981571400237142) (lf 56628003266567) (lf 56628003266567)) (node (lf 99740291233317385855918146) (lf 9150566944242804670516) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 202317723713644) (lf 134155988795487) (lf 202317723713644) (lf 202317723713644)) (node (lf 3506497) (lf 90165859549220) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1044950573277397028) (lf 1106053)) (node (lf 58827831894059) (lf 864776900026302480) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458639373) (lf 9150593966940080570422) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 1062924286098046984) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 3219847) (lf 8707809052178392956970) (lf 11476770955)) (node (lf 1482805) (lf 864786796436258862) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 860288693024784392) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 6125057699778824273932) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 945853788618670227) (lf 138551552606332) (lf 909834881834975292) (lf 945853788618670227)) (node (lf 66524279119913) (lf 837765192095219752) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 105014366797860) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 127552744783884) (lf 2056383) (lf 2056383))) (node (node (lf 1564823) (lf 878307492936286266) (lf 1062960569982320714) (lf 1564823)) (node (lf 680003) (lf 864786791067549742) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1062957271447494724) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 111056580591636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3293529) (lf 1044928583178731558) (lf 1409359877)) (node (lf 11476967565) (lf 6641611572038928285712) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092016033906830) (lf 1135012667535753280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 7453286321284087955464) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537246859) (lf 89619861667856) (lf 127555294691378) (lf 10537246859)) (node (lf 64325255864341) (lf 1080962877085319220) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675162) (lf 1098953083654496264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 6567806579146423091212) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 138549404860456) (lf 115454627168316) (lf 14429642899)) (node (lf 33539064422427) (lf 837769590141796392) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852630117) (lf 860288695038050342) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 127554354970644) (lf 8657838145) (lf 8657838145))) (node (node (lf 15101075617) (lf 963877535526600768) (lf 1062977070173093980) (lf 15101075617)) (node (lf 56630687883271) (lf 9150404814656219037748) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314358860) (lf 127556905590858) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359023) (lf 1099008059235991572) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1062940778772791334) (lf 1543577607)) (node (lf 16040452267) (lf 9150404794865009737744) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668770955282) (lf 981897974504865868) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549813) (lf 1062924286098374664) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892968591) (lf 981874338628845584) (lf 8707773027779420438578) (lf 13892968591)) (node (lf 31339772796967) (lf 1135009371148746810) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 990868890211549196) (lf 139103053766813) (lf 139103053766813)) (node (lf 68726792364093) (lf 8117396131735627300876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 1116988376039227438) (lf 8707755023276515573828) (lf 12550643867)) (node (lf 68723839311931) (lf 1116998268757737512) (lf 68723839311931) (lf 68723839311931)) (node (lf 9003074085041038983332) (lf 882810542271004722) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3285391) (lf 1098971775351734292) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414891845003001860) (lf 131952334995532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630345) (lf 927840484519936052) (lf 1630345) (lf 1630345)) (node (lf 16175194343) (lf 15571083352) (lf 16175194343) (lf 16175194343)) (node (lf 3473723) (lf 7305712384087305895972) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 9002812842170206535722) (lf 9740061023700435124228)) (node (lf 92487031319406406334308386) (lf 95667980976168) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1062924286098604040) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187981) (lf 10940022860) (lf 1062950674377441336) (lf 1187981)) (node (lf 135801968418983) (lf 963883580424634446) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600517664) (lf 107758515421204) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153060609606975708) (lf 8117450174931155845132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270359) (lf 1135006070465912884) (lf 1062977068562481220) (lf 270359)) (node (lf 1564847) (lf 1080987063388209192) (lf 1564847) (lf 1564847)) (node (lf 16175145191) (lf 12818513980) (lf 16175145191) (lf 16175145191)) (node (lf 3293453) (lf 108856349261844) (lf 3293453) (lf 3293453))) (node (node (lf 127005875364007) (lf 1008926176385433690) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 9298167918430513791028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 6051162634893771505672) (lf 16175194349) (lf 16175194349)) (node (lf 3195205) (lf 1098968476816998436) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1062939679261392932) (lf 1597573)) (node (lf 10994736881380117200906) (lf 1116978479159509008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249124504285601153036) (lf 8043645209526441345082) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662515) (lf 1044925282630533128) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 3441021) (lf 8707854088174666743850) (lf 11476885643)) (node (lf 64325255864371) (lf 1008901984512376878) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072694859) (lf 882810539452432392) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360888) (lf 7231862344203410636812) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1243022085866012676) (lf 102265520603176) (lf 127556502716476) (lf 1243022085866012676)) (node (lf 136901614297269) (lf 1008901980485435432) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876131) (lf 909832139095752740) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 8707854071681992327180) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 963877535123947578) (lf 1062977068965134410) (lf 1318945)) (node (lf 1728707) (lf 9298023799943902789678) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 945864779774967878) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 1098989367538040852) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 1044932981225308198) (lf 2483134469)) (node (lf 1941645) (lf 7084360451406527102992) (lf 1941645) (lf 1941645)) (node (lf 16175079631) (lf 8855401031261475225664) (lf 16175079631) (lf 16175079631)) (node (lf 16712114419) (lf 1044932979212042248) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246853) (lf 810737552788455440) (lf 7453367409167124955186) (lf 10537246853)) (node (lf 64324987297813) (lf 864791194482769974) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555817037) (lf 738667311078342668) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 8707628891700623392780) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416376969) (lf 837765199141748782) (lf 120952453791804) (lf 12416376969)) (node (lf 94905178124558541550665754) (lf 1116992771199516712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 945860936248999974) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 91263491948564) (lf 17249050817) (lf 17249050817))) (node (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 7896044232040197341236) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091621) (lf 1062960569982378058) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522863) (lf 7231871364596804927524) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9002893904764476096550) (lf 9597689991)) (node (lf 96218744414351) (lf 8855301925681393827856) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309248211) (lf 1008926169741606988) (lf 16309248211) (lf 16309248211)) (node (lf 8121147479) (lf 1044942874816839688) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 1116999919636250640) (lf 990889780731117618) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 981890282352754752) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353181) (lf 127558315245580) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672121417788) (lf 891789696731414540) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 864790095440904244) (lf 1044946177378304068) (lf 12550627467)) (node (lf 11658900736126696767540) (lf 119852807847976) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 13208400242012120989734) (lf 127556168073266) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3350935) (lf 891810587452260372) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682161262724) (lf 138551552344140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1908873) (lf 1080962874132234292) (lf 1908873) (lf 1908873)) (node (lf 16040943791) (lf 134148203995224) (lf 16040943791) (lf 16040943791)) (node (lf 3277117) (lf 9002812838871671652388) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9731907719) (lf 3228021) (lf 93464394432554) (lf 9731907719)) (node (lf 100617462112403) (lf 105563585773608) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 9150593986731289870426) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 1099005861554978824) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 117658684194902) (lf 1044942878038065208) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1135020366265024590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821469) (lf 6376062996) (lf 17248821469) (lf 17248821469)) (node (lf 1056891) (lf 7453376395475658784780) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 878307492667850806) (lf 8707773038774536716358) (lf 188431)) (node (lf 70922862567457) (lf 1135039055815114792) (lf 70922862567457) (lf 70922862567457)) (node (lf 16712016101) (lf 134148203995196) (lf 16712016101) (lf 16712016101)) (node (lf 3457297) (lf 15569747988) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981531652258) (lf 1080987068958376032) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314768011) (lf 7084387493895012302902) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952557) (lf 7453115184498247565320) (lf 17248952557) (lf 17248952557)) (node (lf 3342661) (lf 882795692824231972) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 1044943976207532068) (lf 155653)) (node (lf 22542605918217) (lf 1117024662070427760) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688581) (lf 8855301946572114755638) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990771) (lf 738665108095533064) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 3375481) (lf 882798991359115306) (lf 1138699)) (node (lf 133602945163411) (lf 123155772080168) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553853078) (lf 107764958093380) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515448) (lf 801717702841499660) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570256915) (lf 123156242333792) (lf 127555697573944) (lf 5570256915)) (node (lf 31339772813353) (lf 1135026963334791258) (lf 31339772813353) (lf 31339772813353)) (node (lf 942181) (lf 129755190755348) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 8117477196528920117260) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564833) (lf 963877534855512118) (lf 1099005865715728454) (lf 1564833)) (node (lf 12953526433) (lf 8264952088618760306734) (lf 12953526433) (lf 12953526433)) (node (lf 7315742795) (lf 945863680263340100) (lf 7315742795) (lf 7315742795)) (node (lf 3227925) (lf 990899676335603732) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3293523) (lf 1099005863434027044) (lf 1335435)) (node (lf 15772115115) (lf 79169937801232) (lf 15772115115) (lf 15772115115)) (node (lf 13893198023) (lf 9150593969139103825978) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 7231889363602151653384) (lf 16309182643) (lf 16309182643))) (node (node (lf 42332338626571) (lf 3408255) (lf 7231952437086679138354) (lf 42332338626571)) (node (lf 64324987412517) (lf 837768497206870068) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439179) (lf 74773166751752) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 8707601870102859120652) (lf 2056315) (lf 2056315))) (node (node (lf 3691175943) (lf 117660831105064) (lf 1098987168514752572) (lf 3691175943)) (node (lf 136902151184565) (lf 98961147199528) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990891) (lf 1062954526426628132) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 801730896981164052) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805813393) (lf 1116994973108994106) (lf 1044956073922625618) (lf 10805813393)) (node (lf 1459221259480481796) (lf 9150593962542034059310) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68726792478797) (lf 127558315720774) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424553) (lf 15569977364) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 8707691956389057855526) (lf 9463472261)) (node (lf 61026049810471) (lf 8855247882485865283600) (lf 61026049810471) (lf 61026049810471)) (node (lf 1974417) (lf 8855446067257749012544) (lf 1974417) (lf 1974417)) (node (lf 139104933028069) (lf 1044936277746974728) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301985295) (lf 878304191582781456) (lf 8707746006181656166450) (lf 5301985295)) (node (lf 134702591025317) (lf 864793393506025530) (lf 134702591025317) (lf 134702591025317)) (node (lf 1567305453124927564) (lf 882810539720867852) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 68727732084845) (lf 8707664920497642422284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12349259912) (lf 927848737299611694) (lf 1062970465587003452) (lf 12349259912)) (node (lf 138001260044443) (lf 1135009369000722472) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241445) (lf 882810541734133802) (lf 15638241445) (lf 15638241445)) (node (lf 17248952513) (lf 1098969576328445972) (lf 17248952513) (lf 17248952513))) (node (node (lf 1466531) (lf 1135012670153392192) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 7600923348458071916596) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 127557443248210) (lf 7584211023) (lf 7584211023)) (node (lf 3326259) (lf 7231889378995314442276) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 1044956070969835558) (lf 11208417415)) (node (lf 1581201) (lf 1116971880478769168) (lf 1581201) (lf 1581201)) (node (lf 16443400389) (lf 8265123242996786741326) (lf 16443400389) (lf 16443400389)) (node (lf 7986667575) (lf 1044946173351772168) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971768328) (lf 98966986522676) (lf 8707854092572713254962) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 113260167282764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 105014366601236) (lf 778319) (lf 778319)) (node (lf 139105067180253) (lf 127552744554508) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682637) (lf 981883685752750132) (lf 8707809066472044118084) (lf 121506840682637)) (node (lf 532543) (lf 963883575726948392) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 105015709204536) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 1098976173398310932) (lf 3227913) (lf 3227913))) (node (node (lf 56628540153895) (lf 981902377450422358) (lf 56628540153895) (lf 56628540153895)) (node (lf 50032947060747) (lf 9298086853637220974644) (lf 50032947060747) (lf 50032947060747)) (node (lf 1974385) (lf 129757942218847) (lf 1974385) (lf 1974385)) (node (lf 3408193) (lf 9002839860469435924516) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 1044946175230820388) (lf 155655)) (node (lf 1333096278779019272) (lf 783712106733486096) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 51132458688525) (lf 8265105215404137693238) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679219) (lf 882780298318872584) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 3506553) (lf 8707755008982864412714) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 810743600907714606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 189122443157590) (lf 74773166194696) (lf 189122443157590) (lf 189122443157590)) (node (lf 136905775554745) (lf 127552744226828) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013756563) (lf 136350381867128) (lf 1062977067757174840) (lf 12013756563)) (node (lf 66524279136297) (lf 1135039057962696816) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 860280998322323492) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 1044950571666784268) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 1080963977066709046) (lf 8707809069770579001418) (lf 1564827)) (node (lf 565315) (lf 7084387489496965791790) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 127556502937668) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 108857557303316) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 7231889380094826070054) (lf 7158066364012550996100)) (node (lf 1400997) (lf 1008885487810969616) (lf 1400997) (lf 1400997)) (node (lf 13893165199) (lf 1008911876090331200) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681444) (lf 801715504489578504) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1207006482650996740) (lf 113262784528419) (lf 909824986230259762) (lf 1207006482650996740)) (node (lf 64325524332597) (lf 963869286773473332) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733373595) (lf 1062954524547579912) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 747674507984289804) (lf 8255135803) (lf 8255135803))) (node (node (lf 1499287) (lf 131952334995496) (lf 127556905418812) (lf 1499287)) (node (lf 1531963) (lf 1080962874132037672) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 860280998456541222) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 909817289648668692) (lf 8658034753) (lf 8658034753))) (node (node (lf 1581217) (lf 927847087293972544) (lf 129757942218840) (lf 1581217)) (node (lf 1630279) (lf 6863008549512073887796) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144652) (lf 111057050468426) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3260715) (lf 1062970465587003412) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 91265371176998) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 7896026197850478526480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 9298239982621621616704) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114357) (lf 74772696760328) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 9002902918560800620594) (lf 13892706443)) (node (lf 134152566751396) (lf 1008908581582143546) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709890977949) (lf 945832893937762316) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 7305739392490930634764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 1008901984982138926) (lf 1099008059235991612) (lf 6107389979)) (node (lf 1126004372998013082) (lf 981890277923356712) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547845) (lf 1098971775352168490) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 945849385739436052) (lf 3187075) (lf 3187075))) (node (node (lf 10773132748219717271556) (lf 119859854393420) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15637995717) (lf 8855301945472603127860) (lf 15637995717) (lf 15637995717)) (node (lf 7449927759) (lf 1098993770618060882) (lf 7449927759) (lf 7449927759)) (node (lf 3473719) (lf 6789203550022498926628) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3408241) (lf 7231925411090868355114) (lf 1122313)) (node (lf 1466419) (lf 8265105194513416765456) (lf 1466419) (lf 1466419)) (node (lf 16376365266) (lf 9150593980134220103758) (lf 16376365266) (lf 16376365266)) (node (lf 16712130743) (lf 9002956938666584981512) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187983) (lf 102265521406010) (lf 882806686598266936) (lf 1187983)) (node (lf 101717107859607) (lf 131951865233484) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 12818284564) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 7453367388276404027404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 1080971125033140276) (lf 1098986069003272260) (lf 990879889489084556)) (node (lf 1581247) (lf 1080983764853276712) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 1098979471933562936) (lf 15503777959) (lf 15503777959)) (node (lf 3178765) (lf 1062950674377408532) (lf 3178765) (lf 3178765))) (node (node (lf 56628540137479) (lf 1117010368419266646) (lf 56628540137479) (lf 56628540137479)) (node (lf 99739700883462732043010058) (lf 9298140896832749518900) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723052) (lf 134155989672052) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3522881) (lf 990882084149493796) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 8707809048879858073636) (lf 1138821)) (node (lf 10994520702000933650442) (lf 85771571265552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551661581) (lf 9298167919530025418806) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 1098953083653881864) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 3375485) (lf 127554758049834) (lf 13624254603)) (node (lf 33538930286643) (lf 95667981221934) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 828737104602660872) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 6567779557548658819084) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243022085866012676) (lf 95668450738216) (lf 945863679390810172) (lf 1243022085866012676)) (node (lf 66524816023593) (lf 864786790262095912) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 882810541331480612) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 1062926485121859596) (lf 2023663) (lf 2023663))) (node (node (lf 1826967) (lf 102265520750650) (lf 1098989367538155594) (lf 1826967)) (node (lf 1614019) (lf 7896071250339426730030) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 1098986074036666436) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 990902974870536212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 801731997163995174) (lf 2483101701)) (node (lf 15906201765) (lf 8855220860888101011472) (lf 15906201765) (lf 15906201765)) (node (lf 1843407) (lf 8265069192104676802624) (lf 1843407) (lf 1843407)) (node (lf 13724936101522781798452) (lf 7748434226463977652232) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321394720901) (lf 107212047712272) (lf 1062947375842558002) (lf 86321394720901)) (node (lf 33538661720085) (lf 1116991674104348724) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029609626) (lf 105012755857420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 765688906493804556) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 810743601377476654) (lf 990907372917112892) (lf 12282159239)) (node (lf 67624059232299) (lf 864791188308672552) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315693637) (lf 105014501015590) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 1062939679260966932) (lf 17249050873) (lf 17249050873))) (node (node (lf 1335331) (lf 981890282822516800) (lf 1099005867192123484) (lf 1335331)) (node (lf 12027736550504854511682) (lf 9297978767246163886132) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091627) (lf 127558315753546) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440943) (lf 6272640672762163413028) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 1098969576328626214) (lf 2617319431)) (node (lf 11745419407) (lf 7084387473004291375120) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 1008919572671742028) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 1098953083654209544) (lf 16443547829) (lf 16443547829))) (node (node (lf 7600842263877932630150) (lf 981891930814890000) (lf 945853784188928050) (lf 7600842263877932630150)) (node (lf 31339772796951) (lf 105563585871936) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980386013) (lf 127552744579084) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419804) (lf 1044936278015410188) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 1135002774548742190) (lf 7748542345840383574084) (lf 14698127515)) (node (lf 68723570860085) (lf 1135012667535654952) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 882803389875388466) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 828760191729549332) (lf 3293443) (lf 3293443))) (node (node (lf 10773348927598900822020) (lf 131954482479180) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15637995657) (lf 963869282075770932) (lf 15637995657) (lf 15637995657)) (node (lf 16175194319) (lf 129755190755416) (lf 16175194319) (lf 16175194319)) (node (lf 3506491) (lf 7748434241857140441124) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188972292462395396) (lf 3506545) (lf 828755793951522858) (lf 1188972292462395396)) (node (lf 92487031301390908245950482) (lf 98966515908648) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587207) (lf 9298167937122211463254) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 1044956068956569608) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 13087506508) (lf 1098979471933276216) (lf 10805715081)) (node (lf 135801968320663) (lf 981897978934149198) (lf 135801968320663) (lf 135801968320663)) (node (lf 106390194929471084095537184) (lf 108858027065364) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606910172) (lf 1044942875085275148) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270351) (lf 1135014320561684532) (lf 1099005865581510724) (lf 270351)) (node (lf 1581121) (lf 1117015860944044072) (lf 1581121) (lf 1581121)) (node (lf 16712016103) (lf 15569772604) (lf 16712016103) (lf 16712016103)) (node (lf 3326221) (lf 111055640952852) (lf 3326221) (lf 3326221))) (node (node (lf 127005338427527) (lf 1080983768276009050) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314800843) (lf 9150666023434607001652) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974511) (lf 6567671468958578475016) (lf 1974511) (lf 1974511)) (node (lf 3227973) (lf 7305793448880598712356) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1098968476817227812) (lf 1138823)) (node (lf 12550791339) (lf 1134992877669023760) (lf 12550791339) (lf 12550791339)) (node (lf 12249124504285601103884) (lf 8855301948771138011194) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880275) (lf 8707601867903835865096) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 3506557) (lf 1062977066817650730) (lf 13624369291)) (node (lf 33538661834789) (lf 1080959578550435886) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033349713947) (lf 882780300131205128) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315284664) (lf 7453223273088327909388) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1243022085866012676) (lf 105564055535656) (lf 1062957271447273532) (lf 1243022085866012676)) (node (lf 12953526455) (lf 1116988373152940072) (lf 12953526455) (lf 12953526455)) (node (lf 1925351) (lf 945860936114782244) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 1062977064804384780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 981886984287633466) (lf 1099005865984163914) (lf 4362346513)) (node (lf 1613893) (lf 1008901980485681198) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 108864469663814) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 115454627168276) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 9002812839971183280166) (lf 4630618117)) (node (lf 15906152589) (lf 810727102864588816) (lf 15906152589) (lf 15906152589)) (node (lf 15101190289) (lf 8265123235300205346880) (lf 15101190289) (lf 15101190289)) (node (lf 136905641320629) (lf 8707664918298619166728) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 702640716170477700) (lf 878300893047848976) (lf 7748515314347014651954) (lf 702640716170477700)) (node (lf 93091568025198314593337380) (lf 100066027733046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057755) (lf 860280996711710732) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 9002776796880513089548) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416458889) (lf 864786796906020910) (lf 15569977404) (lf 12416458889)) (node (lf 94905178124558541550600218) (lf 864793387331960872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 127556167974950) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 882796790993436692) (lf 17249018097) (lf 17249018097))) (node (node (lf 417827) (lf 1080969474624847936) (lf 417827) (lf 417827)) (node (lf 98531217821735768159698950) (lf 8855274923874838855732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980517101) (lf 1098989372571549770) (lf 16980517101) (lf 16980517101)) (node (lf 3162419) (lf 7453232293481722200100) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3457383) (lf 909818390100131878) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 9150449830861283524624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 1117015860944044108) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 8707745983091911983112) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 1134996725959720976) (lf 127555294920754) (lf 10035172900632860393480)) (node (lf 65424633258007) (lf 1008911880117026880) (lf 65424633258007) (lf 65424633258007)) (node (lf 1135030266232520860) (lf 1062954524816015372) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852565098911132447113276) (lf 909804095509331980) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111115) (lf 98966985867316) (lf 8707773037675025088580) (lf 14698111115)) (node (lf 1423205656265465914) (lf 123151745384488) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040927463) (lf 127558315556914) (lf 16040927463) (lf 16040927463)) (node (lf 3482023) (lf 945853783786012692) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 963883583041880142) (lf 1368103) (lf 1368103)) (node (lf 127556637982856) (lf 1116991671688069172) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040911055) (lf 127558113550428) (lf 16040911055) (lf 16040911055)) (node (lf 3309885) (lf 828752495416639524) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1122439) (lf 3277173) (lf 990885382684377130) (lf 1122439)) (node (lf 133602945179827) (lf 10469605416) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116066455) (lf 9298167939321234718810) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393817) (lf 9003074032256896827400) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3422724115) (lf 117660831678550) (lf 8707746009480191049784) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 1008923974744932438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304993) (lf 15570821140) (lf 15101304993) (lf 15101304993)) (node (lf 1056879) (lf 1044943974596919308) (lf 1056879) (lf 1056879))) (node (node (lf 86441664369572614215221262) (lf 100066497495094) (lf 127556637098054) (lf 86441664369572614215221262)) (node (lf 11806492703664705601592) (lf 1135043453861691432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712081641) (lf 891820484734795844) (lf 16712081641) (lf 16712081641)) (node (lf 3490065) (lf 129749620326420) (lf 3490065) (lf 3490065))) (node (node (lf 1035923583015338118) (lf 1117015865977405536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212802) (lf 9297996782744185028662) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974509) (lf 630578720528236552) (lf 1974509) (lf 1974509)) (node (lf 3162439) (lf 8117450188125295378468) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 8707755005684329529380) (lf 286725)) (node (lf 31338833174537) (lf 1135039060579942512) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 9150449851752004452406) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986913395) (lf 765686706262409224) (lf 7986913395) (lf 7986913395))) (node (node (lf 1812045835) (lf 3424633) (lf 1044942877098541098) (lf 1812045835)) (node (lf 133603213598867) (lf 131951865233448) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 860264503768612872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 76969840640012) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570453523) (lf 123158389817440) (lf 1062950674377670712) (lf 5570453523)) (node (lf 66524279136309) (lf 1080987066341130336) (lf 66524279136309) (lf 66524279136309)) (node (lf 827459) (lf 129749620613140) (lf 827459) (lf 827459)) (node (lf 2105595) (lf 1044946173620207628) (lf 2105595) (lf 2105595))) (node (node (lf 1826977) (lf 981884785264377910) (lf 9003074066341757288518) (lf 1826977)) (node (lf 17248559289) (lf 9150395804158429397038) (lf 17248559289) (lf 17248559289)) (node (lf 7315742763) (lf 107758515585092) (lf 7315742763) (lf 7315742763)) (node (lf 3277077) (lf 127556502716436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3342675) (lf 9003074047650059616292) (lf 1597579)) (node (lf 15771984011) (lf 927820693310341136) (lf 15771984011) (lf 15771984011)) (node (lf 16040714443) (lf 927847081589702720) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056519836713138) (lf 1044928581165465608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1206973497100812292) (lf 3473791) (lf 8707691962986127622194) (lf 1206973497100812292)) (node (lf 64324987412501) (lf 864790094971142196) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 990866691188293640) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615723) (lf 6272640659568023879692) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838921751) (lf 119857706909736) (lf 945866977925742652) (lf 5838921751)) (node (lf 16711622837) (lf 963869282075574312) (lf 16711622837) (lf 16711622837)) (node (lf 1925315) (lf 1062939679261450276) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 828752495148040212) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329821) (lf 1116999922454822970) (lf 1062977069502005330) (lf 12953329821)) (node (lf 11953940561512599404548) (lf 9298167915131978907694) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129722662989) (lf 1062958370959122502) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162411) (lf 129749620555796) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 882796790993616934) (lf 11074084997)) (node (lf 61026049810447) (lf 9150395787665754980368) (lf 61026049810447) (lf 61026049810447)) (node (lf 131956429406352) (lf 9150593972437638709312) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980582645) (lf 882780298319200264) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956875) (lf 864780748316999696) (lf 9002893911361545863218) (lf 9731956875)) (node (lf 101167217918116) (lf 102265050988602) (lf 101167217918116) (lf 101167217918116)) (node (lf 1567320846489067610) (lf 882782499154460684) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732084797) (lf 9002812825677532119052) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101165808402568) (lf 963865988708352046) (lf 1098999263142838332) (lf 101165808402568)) (node (lf 855786745484361882) (lf 105558217064488) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 882798991828877354) (lf 16443613413) (lf 16443613413)) (node (lf 17248821441) (lf 801734195516096532) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351717) (lf 1135014321366990912) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 7896071253637961613364) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 127557442461778) (lf 7584210991) (lf 7584210991)) (node (lf 3424565) (lf 7453250307880231714852) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 1062977066549215270) (lf 13355901063)) (node (lf 1974465) (lf 1134986279256686608) (lf 1974465) (lf 1974465)) (node (lf 16443482309) (lf 8855419053356566134862) (lf 16443482309) (lf 16443482309)) (node (lf 16712130803) (lf 8707773004689676255240) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956877) (lf 98966516031540) (lf 1062977067354521650) (lf 9731956877)) (node (lf 101717107957927) (lf 117658213859404) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 105014500835348) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 1062926485121630220) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87971467575436) (lf 1008905283517022260) (lf 990899676335767620) (lf 87971467575436)) (node (lf 516155) (lf 1008919572671741992) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 122607895248952) (lf 16040911015) (lf 16040911015)) (node (lf 3260681) (lf 101159096746004) (lf 3260681) (lf 3260681))) (node (node (lf 30239724199943) (lf 981902379597906006) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 8265105214304626065460) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723052) (lf 129757943160940) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440961) (lf 882795691481989156) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 8707773020082839044132) (lf 155659)) (node (lf 1400875) (lf 810733704497758224) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 8855401025763917086774) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 945830694041583624) (lf 7986896947) (lf 7986896947))) (node (node (lf 9597722763) (lf 3539321) (lf 1044946175633473578) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 819750800162471982) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 189124053770326) (lf 860277697908342792) (lf 189124053770326) (lf 189124053770326)) (node (lf 136905775456441) (lf 1062926485121302540) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 136352529350776) (lf 1099005864776204344) (lf 14161240211)) (node (lf 35737953542185) (lf 1135043456009207928) (lf 35737953542185) (lf 35737953542185)) (node (lf 942187) (lf 860285396368900132) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 8707809035685718540300) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 1080971125167358006) (lf 990902974870650954) (lf 1826971)) (node (lf 581699) (lf 8264979110216524578862) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 127558315704388) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 127556636950548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3211609) (lf 7453250308979743342630) (lf 1089541)) (node (lf 1400973) (lf 1116971880478474256) (lf 1400973) (lf 1400973)) (node (lf 16040714383) (lf 1080969471202000960) (lf 16040714383) (lf 16040714383)) (node (lf 112434676557187077582389300) (lf 7231925392399170682888) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86321394720907) (lf 89620667826192) (lf 97862440943666) (lf 86321394720907)) (node (lf 31339638464533) (lf 981883685282988084) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675210) (lf 1062924286098661384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 7453232280287582666764) (lf 16980599027) (lf 16980599027))) (node (node (lf 1761431) (lf 131954482479144) (lf 1062960569982206012) (lf 1761431)) (node (lf 33539064487979) (lf 1116991671687872552) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 860285396503117862) (lf 1597603) (lf 1597603)) (node (lf 8657969249) (lf 90165859352596) (lf 8657969249) (lf 8657969249))) (node (node (lf 1843361) (lf 927848738507571264) (lf 134155988795480) (lf 1843361)) (node (lf 56630687948871) (lf 7084369478396991160372) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408012) (lf 990902975072010314) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309867) (lf 129757942218772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882795696314450053) (lf 3490145) (lf 990883183661121574) (lf 882795696314450053)) (node (lf 11745452199) (lf 8264961079325340647440) (lf 11745452199) (lf 11745452199)) (node (lf 12470404365078690807826) (lf 9298276011418640646208) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549861) (lf 990866690986704904) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222791) (lf 927848735286345744) (lf 909824987169898546) (lf 11745222791)) (node (lf 134152768102564) (lf 1080966175620202554) (lf 134152768102564) (lf 134152768102564)) (node (lf 16980353243) (lf 105012756414476) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366077) (lf 7748461250260765179916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 1008913530592428078) (lf 7453376426261984362564) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 1008911876090232872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 860288695843356722) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 127554757672980) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927599102173218) (lf 123156241842252) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13356277897) (lf 9150449850652492824628) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 120959097602136) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 801730897652367396) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061023700435124228) (lf 3441009) (lf 1044932981493743658) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 8855401004873196158992) (lf 32439284441139) (lf 32439284441139)) (node (lf 16376283332) (lf 9298167932724164952142) (lf 16376283332) (lf 16376283332)) (node (lf 16577880279) (lf 990866690986934280) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 105564056289344) (lf 101160975827000) (lf 9731940489)) (node (lf 135802102669479) (lf 136349911810124) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 6375833620) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 7748515293456293724172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120956816408716) (lf 1116991674574110772) (lf 1044956072983101508) (lf 120956816408716)) (node (lf 1564859) (lf 1117012562409111592) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 107764957872188) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 1098979471933243412) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 1135024766928781398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 8855446060660679245876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202318730371182) (lf 1099008059235991647) (lf 202318730371182) (lf 202318730371182)) (node (lf 3547567) (lf 127554355167268) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 990882084149723172) (lf 1204357)) (node (lf 10994736881380318601250) (lf 1008892088102420496) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59929625468941) (lf 9150666024534118629430) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846332147) (lf 738665109706276872) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 3391869) (lf 1062942977796276266) (lf 11476787339)) (node (lf 31339638579237) (lf 927837191219560494) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978123) (lf 74771019038728) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185273) (lf 6789140486433576091660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 151734014066692) (lf 98966985670696) (lf 107758045659196) (lf 151734014066692)) (node (lf 106115288719541) (lf 95662612267048) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990885) (lf 882795693293994020) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 1098955282677694476) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 107214866579514) (lf 1044956073385754698) (lf 1564815)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 1098986069003329604) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 127556905418772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 7231925408891845099558) (lf 4630585349)) (node (lf 1351821) (lf 9150368766067990708240) (lf 1351821) (lf 1351821)) (node (lf 1974479) (lf 9150512907644345892928) (lf 1974479) (lf 1974479)) (node (lf 13724936103172250566708) (lf 801715506368626696) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731940485) (lf 783715955024183312) (lf 1098976173398392882) (lf 9731940485)) (node (lf 64325524299813) (lf 1135006072613863476) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956382669815962) (lf 76972189450252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 7231889365801174908940) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 878300895061114926) (lf 127557442355260) (lf 14429642887)) (node (lf 32439015923739) (lf 100060658843688) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 882810541465698342) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 1098968476816801812) (lf 17249050865) (lf 17249050865))) (node (node (lf 303139) (lf 981891934036115520) (lf 1099008067020685420) (lf 303139)) (node (lf 12027664488512300269574) (lf 7084387492795500675124) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177963) (lf 1062960569982206015) (lf 16175177963) (lf 16175177963)) (node (lf 3457327) (lf 6567788577942053109796) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 1044942876830105638) (lf 4764803079)) (node (lf 16040452263) (lf 864770298393133072) (lf 16040452263) (lf 16040452263)) (node (lf 16309215443) (lf 981902372551442508) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618513076) (lf 7453367386077380771848) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 1044950574216921138) (lf 1187857)) (node (lf 31339772698647) (lf 927847086824210496) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101304989) (lf 127556167761932) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419772) (lf 8707691942095406694412) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 819754099167117364) (lf 909834882774548548) (lf 12550627475)) (node (lf 68723839311925) (lf 113254932774952) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986798631) (lf 1004410480989077554) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 97860561813524) (lf 3318163) (lf 3318163))) (node (node (lf 12148056197) (lf 136352529055820) (lf 12148056197) (lf 12148056197)) (node (lf 1908933) (lf 981883680853688372) (lf 1908933) (lf 1908933)) (node (lf 16175194287) (lf 129749620613208) (lf 16175194287) (lf 16175194287)) (node (lf 3178813) (lf 801730899531415588) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1188972292932182022) (lf 3539313) (lf 882798990016872490) (lf 1188972292932182022)) (node (lf 92487031319405306755432466) (lf 100066027552808) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106488855) (lf 9150666042126304673878) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 8707854069482969071624) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187977) (lf 113260637683790) (lf 882806687940509752) (lf 1187977)) (node (lf 7010591510958326464662) (lf 1008919576698421326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 111057050353684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1139548161054703836) (lf 8707745985290935238668) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 778273) (lf 837769597188259894) (lf 9003074065242245660740) (lf 778273)) (node (lf 35738222010401) (lf 1135030259721961512) (lf 35738222010401) (lf 35738222010401)) (node (lf 136905372803301) (lf 15570821180) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375377) (lf 5906071572) (lf 3375377) (lf 3375377))) (node (node (lf 127005875298439) (lf 1135026963804553306) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410416439435) (lf 9298239976024551850036) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177961) (lf 630578718649188360) (lf 16175177961) (lf 16175177961)) (node (lf 3260741) (lf 7453367401470543560740) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 1044956070835617828) (lf 1204359)) (node (lf 11745452171) (lf 810727101253877776) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 9150449853951027707962) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 747672308961034248) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 3539325) (lf 1099005863836680234) (lf 13624500363)) (node (lf 33538661834773) (lf 1116988375569465390) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 909801897895477256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 738667310608580620) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 151736094466052) (lf 10939367464) (lf 1098986069003108412) (lf 151736094466052)) (node (lf 136902151184567) (lf 819754091852234792) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 105014367027236) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 1099005861823414284) (lf 2105473) (lf 2105473))) (node (node (lf 6509830161) (lf 1008908582051905594) (lf 9003074068540780544074) (lf 6509830161)) (node (lf 1459221259950268482) (lf 8265105211006091182126) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 15772246187) (lf 108858027212870) (lf 15772246187) (lf 15772246187)) (node (lf 3211559) (lf 127557442355220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3178845) (lf 828753594928267302) (lf 2483200005)) (node (lf 129753781928076) (lf 7600869285471334072336) (lf 129753781928076) (lf 129753781928076)) (node (lf 16174932113) (lf 8855419045659984740416) (lf 16174932113) (lf 16174932113)) (node (lf 16980549875) (lf 9002812823478508863496) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 819744752043212816) (lf 882803389405626418) (lf 1171471)) (node (lf 101716973740197) (lf 1008906382558887990) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605901) (lf 860285394758287372) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 801717703512834060) (lf 16846119099) (lf 16846119099))) (node (node (lf 101165808402568) (lf 878307492130979886) (lf 129749620555836) (lf 101165808402568)) (node (lf 102816351084699) (lf 1008908577555300392) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 1062954526560845862) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 91265370996756) (lf 17249018081) (lf 17249018081))) (node (node (lf 1351843) (lf 1080971125838446656) (lf 1351843) (lf 1351843)) (node (lf 14430101703) (lf 9150422829054728552500) (lf 14430101703) (lf 14430101703)) (node (lf 16980484325) (lf 1098989367538212938) (lf 16980484325) (lf 16980484325)) (node (lf 3227955) (lf 1044926384021225508) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 1044946175365038118) (lf 11208302727)) (node (lf 1581231) (lf 9298023783451228373008) (lf 1581231) (lf 1581231)) (node (lf 8929206034056095482002) (lf 1135030259721961548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896983) (lf 9002893888271801679880) (lf 7986896983) (lf 7986896983))) (node (node (lf 1224988445433233416) (lf 1135014318145765392) (lf 1062947375842787378) (lf 1224988445433233416)) (node (lf 93694038668630720082395158) (lf 1080969474155085888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 1062926485121916940) (lf 794719) (lf 794719)) (node (lf 114852675792886373586534460) (lf 945832893065166860) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 107214463926324) (lf 9002920942854914785348) (lf 14698373275)) (node (lf 1423205656064114740) (lf 131948912148520) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 16577798375) (lf 105015708975160) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 97862440861716) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 1008919577168183374) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1135006070465986612) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 127558315901020) (lf 16040911023) (lf 16040911023)) (node (lf 3326269) (lf 7231952429390097743908) (lf 3326269) (lf 3326269)))) (node (node (node (lf 9731907717) (lf 3309941) (lf 127554757820458) (lf 9731907717)) (node (lf 102816485367955) (lf 113260167282728) (lf 102816485367955) (lf 102816485367955)) (node (lf 1108007568553951430) (lf 9150666047623862812768) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926621122649) (lf 738667307118788620) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5570207763) (lf 119857707450458) (lf 909828285704781880) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1080981568782991446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564941984) (lf 15570034708) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007735) (lf 8707754992490189996044) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 107214598144054) (lf 1062958370959065158) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 6862999539014284247086) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621465828) (lf 909834889686761540) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522833) (lf 134148203708436) (lf 3522833) (lf 3522833))) (node (node (lf 1035927981061849222) (lf 1135030262339436640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 864791189114060854) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952553) (lf 1044912088490803208) (lf 17248952553) (lf 17248952553)) (node (lf 3211591) (lf 1044942876695887908) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p32807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bba063c15d018e0662982c6b5069113e626f84f8a607174c2e88530a6030dc409682f6a5ff212c443c889110d4bf605c816ea5f7158c2bf4f0b880e105478552f98e121c3c37752f7871a010408d92ad07494bd61cd839508dd4bce0a880b302cd4bc639b85bd0de14bbe2758673078a1212976c4eb106a4b5c3398484a5d706bc0a152e98e6e490496a8530a5cf0f7421283c8a5cb0e642cf8530a5c7148401081fea5c3139c0d7873909fd0d2e1b7834aa5bf06bc27f47b18fc21ec296ec13f25b7068c0c4816aa5b34b5496b4229852200b4114815b06994b5e02f81fea5ab15ac2b3871ca5a708741a44275837a09d209fc1a3027d4b4635a834aa4831cdc92043898e760e223b4c8450ed14b3e0e0856303f54b361b681ad071147d62f787b3a3ea1eca965c0c104990d361b7834ca5930dbc35a834ca58f054c0b64f1b8b0e16348ae4f098bbe176c2984f058376022410d4ef387ba10ac1e44eed9dda3c1477984071e353c167768f05080a3bda782c40b1ddb3c2478284111dd94b1638787070d414b0e39186d8a58304bc24151e3872216348f192b8a57f10342049170a57b00f41d352bb82fe06240a052b98376023410d52b78c3211aa1d3c535074d1d3620a85350b0e0e340dd8089007a1d323fcc8450ff14ad60bf8189028d4ace2a8804d03b54ac62a78656a55f03fc01f82bb240648223c4c8450f114ab63fd878b8fc21e2a360c51d0a3e1b0241ac56d10694aae1b6874703660e22954c73b0de94a9e39792a58b8e4a8e42692a190e621c42f7529f8b8e0dac060824aa53b1c8c35485a9097e1b6c94dc5ed112e226443652998e4e0dfa94bc4df0e5e13da94ac533006a4882949c2371db1489e2999226a52314dc2c381bb0112488c10c928fa3da1e42946c60d01fa046c13a928b8f7a1e02944d2670e6a1c72943c68f0d2e1c72942c25d0132034c2005283811a08623dec8910f7905260a4853b0a6e45da0a4d0010a66400a0a2c14503020522940c11108bd0b8e1b482e2874700dc1d1807124ff1d8c3f9524986ca492293ec037074507f60e0806904ae07f293dc2e710690a1601691cf050a0bea93cc09507fd49de0aa815107fd49d62758137005a053c0cc52738fc649c645187b2a4df19740bd526d8e5e137c2e2842324d717bc934d1f5102d499e35886af0a6149960e081fca4c702542004835838220d2930c59b08020ff401286b70a61497e1b68388a4bb1504323857ea4b7150434a857ea4b31acc26986f4a4af171c2f752558b8e077c1265253812a100a928c6b708b612ca927c4df0342492427b924d8fd6213e428884ea4970da4184924983420e0a0bdc36903be171c126817b05c9491e09681ad063a051a922c6ad029a0cea921c36f0d7a49062e8871ca47f139c26b84fea47b15d434c523b8c8e1bca0b8c62502220a320b7c16f02fe05c291cc2a7246f03f408e52358ab201641dd52338f261d8e4498762a4630114917c0f101791a8e35a871c8d3f1a8c384869ea45b21843ca522b8d9a105c2d852298ffa1fc21cfc38d073d489e36785b0a44b1b3431a41cf836e073a911c1b700760752910c1b7243f0adc0ea521d871a0e9a90dc5870b5948660d18142a42f0e8c2d892158fea21864418860a4270adc907c6cf0c691e9e90787a68ea71d4c43e86348e9b086c3d3874d0fe20e9a908c67702720bea403c807241f22443f8520d8a7201041d3520b81fe0472904c53b05760752903c6770272120a902c3930c1603fc2295203823a48063cb878790d21e1a348c68b0d221c72056c417015922163e488a3110947fe35984b2a3f70e648fd45b38ac60bb403281fe8b5f16cc28185aea3fb161420585b0a3f7167c04f8400a3b708dc8ed51f98d7a0d2223ec47d0cf11be627685e108651bde37b87070df14796004800323c91e862a2854f22e91d6e3ad87a090072114401485f90be1e9a8fbc7050bde22848fac8a310d547ce44888068f531d3c3d447fd8e9a1ff28f8c12d033147be11d901a9f8f161c2c28fc6a3db22443d351eb8da616c2003c0070006161c10c51e9825e0662841c5870b0a420a411c75310451f063a987c0a3cf0f5c3ffc3cb1df91d3e3a787fea3cb16141f74e83845a3a0a8f1c3ef23c31d5c3d751df806a00c40198e7ea3bb16c4403885f9122217a8edc2391ded476611c8ee6a3af1c8c2f7480d8a8a15442a591728eaf1d5c406479f8f3e224c3d4479d91221e728eac7bf0f57220c3d551d381ca4746426877b90e61dea09bc133026e00b28e7c135026200b28e6c12b025200b2603c6b302aa12ca59dc0c101c520d603481fe8ebf1f44451889487030d941c0475d8b8e1cbc27080c1033e13dc423884d0ebe1d7441a877b10e21284070840f0bd90c1e183831106060c3c59d4307860e301c1828b52860f0c1c1898b34a39706040c4816ca393068c0968146a38f05440aa8402a383105488951bda37a3b9c2099144a37b10542088ee283a306dc0e851bba37a47048dd51c59d7e3a641528ee8a38347047f98297216d470e386870704460d328ded1bd055a0a541548fdaa3830a6c1588fcea37f12544e651bba37646f68de82a1056e3f328decfe5053a42a28ddcfdd21460a9487a43a1871a0e826f9cdf3237600c401a8e7ea37737cc702803b1be137ce0198039007e37ca8dcc1a106fd) (ReplayFast.packedGroup 6 0x12829cac2210b414e4e8e782fca723031421140b78d7e12da058c0b7016200b29c7c455096d4e36093847aa71704b417d53578b8a4d5a9c4c0c1270f0e049b280e0a70b4d542f65383829a12829acd35902814e060c1819102814dfe2e78be2a6fb04b417e537b80be49929bcd33f09ed4dde2b19264a6eb055425a53738b8a10829b8c6a909414dbe29b9223245a16c29b6c1a302d14dae0af86bf096917c638a84848bd717c437e85eaa6d31cc41c053678e0217b29b2c77d0fd54d8e2758455180d4d863998380a6bf011c0ed535d8f02046a997c733265d4d6e0a29359825a0caa9abc0c308414d563f68876a6a7011c98e41b1836248229a8d34b09f14d3e0d484fea69b17142f7534b909e21d29a4c8170eed4d1e92b8b86a68b173c12652d381c64b4c2f7534390461fda9a0c11d001e02aa99fc6db10fa212299ed33723a2038a99dd32106fd4cbe1c093218fd6213c27b531d8a8a076a984c15517d5017602d805d03314bb63aa878ca5d314fc2bf51d3a3a64cda973c17d10b14b6607085ed25a71dfc43b52cb8a724c7295fc53f25f54af60d18140a55f0efc24252998186038a946c1390cee481c22b82ff02220a3a942c1110c4a0a3a941c1c125d108a60e28228a4fb0e64973428586e20a1290bc38d242d1d7625d875ca4df0704997526183824bb2927c1c125b1492e0de928c87470e341d1524187324a1291ec30d24dd48ee019811a815b00e405652258a664892909c53b242548ae299922aa4730d94927522186de4c82904c4e72611031e27480c6a3c7103c95f51b9882a4af259dc6b1248122ae04691e291530dac96548a786e64b4a452c3652531228e0db92ae874f0e341d348a1871a49f244cc58d2505225e01f9208912714ec91048918e66492a444c39924c1220e020923890e719a491e48518e6a48ea138c1bd04e107360db81cc87070d941c1424b86d6092a10bc1bb042d086e0dd821a843306ec10c43f387220fca422c19d167513de26f84f6876b0e3c1da43bb871e0eea172c36905c907be0dc81ee849b0dac12643ef87220fba170c36905c10b7e1b482de84930dac12441d3836e074a10ac1bb042907560db81d484ef06f413b4273837a09ca41dc36523710dfe1b2837e86fb0d941be47ef80820e82228c39308a10ede1c783b687730e3c1dc43bd871e0ef2226c3930899113e1c9844e89431384250442189ca10823f6c7ef0fd91f3e3f787ce8f771fbc3dd477f8fde1dfa0bec85102f920564288814903b214440e47e190a220ea3bec8510ef900463f080108fbf1f843ef479b8fc21e6a3bac7e10ee91dae3f0876a8f8b1f843e24755908a1d52419c84510651dce4228772904b2114412455b90e6156a438c87310e1206e439881a8f6f21cc3db47c791121f1a415c889105521f644c8896906f226441b48139132204a42bc8a310ad205e45188168fa3228c3e847c991461f22434c86910f9210e4348842906321a441847db90d21f6a420c88310811f6644187d88edf220c3b7482f912620ba42ac89110a91d2e448874a903f224440f4705914e1c1242ec8ab0e09216e452870490b322a4382485791421c122adc85d0ab5144642b851090ab2154288478f90b614423c6c8590a2105f63c7817c8eb31e340be40118eb200423aac75500211d463a880108e971d2c008521f836e14cc90f433b86ce0cea19ec3670679128e27084a2893f138424f447989c611e223dc4e308f5108e272842287db0e441f643f187220fc21f5c39107d5114e1c9845289e7137c27951ff89d247fa27ac1a109e94c161b7930487130db41c452df89ce4b7a96bc1c125ad4b0627592c0a5cb070c97252d186de4b4299cc323259949ee2b6927aa66f067c94b530f8e66492295cc58d257149de1cc9276a4f30e6493c52818c4a4a02929c39924a548361c6920ca44714dc911523f835248fa922c3672489498e1cc9262a46b0e3c91a525189d249428fcc36f23f1301e2698c068f4315443d0425d86e609720edc1bf03b510ce2768432895f13a425743ff87320ffa1fec39907f90be61b882f885fb0dc417e42ff86e20bfa1a7c36f069d0d261b78348868f0dbc1a341ff838207fa0fdc1c103f508060e0820085130714144428d838a0a3222fc39b08bd07e60e081f8890f13ac243448589d61212241c4eb09050bde1b882f685f70dc417d4291838a0a42145c1c505150a3e0e2828e8457070c11543c9872e0f22200c3990801100e1cc840288ff13ac23f448189d6120227fc4e709fd12de27484b6896713a425944b189d212c225ac4e90969471e1cc91c6a6170e5c98752e386424c2a297c52f25c54ace0df92b2a40f13ac9034171838a05c2908c371242116ce0e085b2a66b03f4999c27525174a2c08e533180c24992997c83503fe158c1ee532d825a05020fec56d03f94cae02083a4a6534ab41d2532781fe4bda992c5410afe4c8e28f86568f4b22243d252ed825e4bb40a047cb91121f2a990c21d068d4c7e0a98166a63b18cc98dc3a526331fe443f531781fa4bda98ac78910fd4c4e0d781468b6b16d42dd8530a3ff05748ff531180be01a41ee530f80d215b41e440cf819e032c01643a5871a0e92986c52100424992985c3710cda04b417d44f589be1ccc27a530989aa13fa983c1a3027e4bcc03e802ca387056c8e152ef825e)) (q (ReplayFast.packedGroup 6 0xa2c0b8861b1a76339c4518d40a85f4ccc685943f286234d41b8836f175a06140c6832f1a5a2a8c1178166a66750f4a1d8d2f256634dca188d4119ce513c020942f0c1a4ccaa1dc36f06e20a2c1448517002e076aa17d42f054e34baa1cd441065550c6a21943b1a165114a1c853b286150e6673944f2876342c01f943928a7046c3c3879703a951463068632a89f0dbc1b880fb01fa0a24697544d8a761834319944b910251263cd81d4a88f18041355445832606140a1543ba87a510c38687170d32064c0c285452875510ea1c837106da0bc41958d3306160c3459154418e1a1c5c34c543f8546339aa1ec193030a153ca1dc1db008e0502a1cd42f1a5e50cc67382a3054e342c6a09437808e50d62a781daa85f0dbc1b8942ea867064c0c28140a86334f434a8d40a85f0a2c14485170c36005c67381db1a820aec685542d864e050aa15c37106e650a602f81f8a84f171c2f6542586ae2292a11c3670d56215aa10c731270f06749c3539b80860e7c9cd81d08c3f188c30f46db8d561b6aa0fc03f0399507631f864f1e114f1606293c4a83704bc0a0541986e60662a0bc0752466074aa0ac15f0d7e12caa09c7350c8e1a72a08c4d70e7e4d3a03fc151029e01ee03f807b00594d969b28382a81f1aac19d540d8cea0bfaa05c725097a13da5d9c19f176550260cf84f8a80f199409382e4a80b1e6c3c754038a7a0e9213dd1cf005a09ec17d54018b8a17b29ffc65d05c94ff609c8486a7f71aa49bc46878cb61a1a9fcc14f02cd456677691e322b210548cc410b821e042c0cc53f788ba13728c9d1931e2a10248b54b05898212ec58253f588aa11fa9f9c36f02a606629f8c153069918b698c862ca79b049c9e653efa4e6092a9b0c1a126c14b460a992d0a797215c9e553eda3a203829f5c153165d4fa610e834c8eb31d6407053e788aa120a9f2c5470cad4f8e35486daa7c32c242608aee9037206c426524584de49129efc7d124894f7609c8484a7b704bc24253798e4a4de29ecc39b073212c29ebc15302d54f3633282e2a7870a3c17d53b582b206629a4d34901c54e9e09792ae867b0cf425087e10fa94e8e3c487aea7271e94106534781524c263ba87faa5b31af4112834ca58f0dbc9e14bf9889211aa5fac629089211ba5f8c155099a05b20d8c73903612fae43885ea97c713dc8e893ac97bb20dc4244bcf8346059a5dfc31d25552ece06180e0948f4e6c1d242f185e209a41788443148d2cbe10e92c8948f2fc41788a47034209945e74ab58b8e49543d985ec948f2f745fa8bf10e5e0bc455a81a501e6291c27b884d10e22cbc1784b87829e05440164b2f84c24d1a523c4b909764c22178cab5165e0bc44b8c603247d25be0aa816c85e32ad459781a9148e0bc40ce8bcf0e8e4f6427f42f1965e0bc438f8ab503522fd43918bf909b213fa178cb2f148e0bc4061843517c50bc6597843505e225bc5c3825f179e2f745fa8ab5165e06a45238be30b8a4e8c05192c685e325bc5c3825f179e0dcc5ee8bf5156a2cbc0d484e70972133426c8beb17f216a435493a706a62efc0a99221043a0d3438886b912e202fc0cc825d02120bc41464971965e2ad426c8bf912de2e1c12f8bcf099a2fac35484b917ba2fd42d493a706a62efc0a981a9148e4ed4051816692df2f745fa8ab5165e291c9eb8bcf27b225bc9e647598ef61d624b7c5c701820dac4b8896f014602ec059823b25b203842d487770ef62fe493887e90e72496437a88a907062fac38786a503ba0c04270885705b24e4c5d953cd965e2ad40d48bf517ba2f3c963d2c7177e4f345fc873909fd4e8e96c80e10b521ddc9d18bf8903320dc40c53d9965e135c55a53d797ea291c0608bdd156a2cbc0d48747086a2f8c27f85c7099a13645f58bf9278e16a440b93cb90d617b29bfc74709fd301e0a992c8965f301c5238bf1033e2ad41338263179e2cbc5c3873301822f749e584f72472211c42692710ef6038c10388a9086e4dfa9e8c1a32576059a983c14f02d547c61d68422980f2fc45fa872f148e2ad44b8896f23e22fe49e8837304be2cbc5e78bdd088e13b42f080d3260e05bc051822f017602cc11d825d0dee4f5c25d8beb0c9e301c97d845d08ca4c4401653d78e5e067c91c91d3060201b496e530792e225bc25c923906020c245d981a3025a06640a792b501024c1a9e8d3d104d51d760a686ad0eb94f56384870f0de94f4e3ba8866a7a32e1c5f88bf50e5e291c55a81a7254a4cdc25c8bdd09762fac0aa816aa3e32fc45fa872f156a291c5ee8447098216a42769337109a214c43887ed0bda1c042e3933f170e0dcc12f80d3165e2f3c448835317662efc0a981a323e14f3e3938353270d4f3639885a90d560d4c9d384b9097e4c229e5c4c109762fe45f587370b7a49629e4c66f0e394f1e1f093c58b9e10829e1c6b90696187e30f871ca783173c12553bfa38e10ca9dec7eb109e13e29ddc6bd06994ee622a84b30e1e120a984d30902d94ede0968142a76b03843be88750bd54ece0d993aea7631d2c3c881d4a75f1ce490453ad818203829d5c72509ed47a627591e8a7531c9c9d3c3810db64e9643e87e4a747205c21083df07c22fac3599374a743207442c539f83424cba9a8d3510bd94e7622a92c0a67f1cbc99f9336a7371e6c3fd5399a3a213e29cbc6ad07c2) (ReplayFast.packedGroup 6 0xa7413b8d0f03a9000e0018505039e1e448f687bd0f7d000e13980030f821e5c0e64c8f807e0cbc07e821b0f5a47b43e0879104ee14140ea47bf84e609c4287800f04351656647806f0b2a1efc674829d054633b2674c0430a7a291c0ea47bf8a7a010c6748d51056a07543cc8789023d1eae29e804303a91656647806f198a354c6738cf1240203f4151803f1ade4a2c0ea85030a0a14dc6c885951a8a0cbca0f827703be1efc3d58216a517354c67880fd054634ea900c0fd054600fc11d8d91045e14dc6b78d4503aa0cbc3c887bd04e1343e3de87909a1b101c66e4453820e184c2294ce5880e16142d841e999ce06e41b7837303d2079c3c7874b0b0202141154cb9801e09da65ac7ed111d323e0378d0f1a2a32e465a8ce51a260a7c68a8ce706de0dc41b98c8f1a1a0cbc5bfcb7f24022eb2647cd13053e03f4647520183be2c8265acce51a1e32d416647c584ee1f143c74d258f7a1f5a3eec8030fb9348644787ed070534763968382996b03f41498d250a0a184c68e8cb51a424802692cd13052603f46478d0d065e010468cd28b04ed323ea3c85951a36349420385352401322e20883a68a0f03040ce93ce80df01bc2838c8b1a2a32e464782931a32339466092f719c94806020921d1b9b1fec699c78b023934660378c8b197232d4037945f191634742838cb9191e0a4c68a8ce51a32483c6894d1980824c6a665c74b0f01323ea2f836f06e20a2414580fb0c3634a468e8d1519ca344c6478cb584763492645cc8b2875323e02082b91a65322e6478d190a0e517c6458ccb046e32d2665c293199608dc07f8041198634ce699920e999708dc6654c8f991e34fe1b783710c360b0c1454d19847208dc66e4ca1857e50ea3cec79d03dd141e03785070a723454645c2371989141e037945f06de0dc46458ca10c360a4414582c301f634742838ce4994334a4647c23719c1141e02085350a0a141c67381b906de0dc430d828b05260b0c6918cb91a4a1654686811b0f02207c229849323fa346c046874b00aa016464783d51a31322e1368d1529060b0c6ca406f84da339c037853d0a76520c6ca8293058235846788203007e3304901941e80df52f4037804328be339c0dc8c8b1a7e3714a5f945f1b8a03fc0218ce71bd232a46b48ca1040648026b5c017004602f2650c36f06e20a4c157828b0c3635aa649d21d242a16b2645cd3f19f901be03780f3196901be6738c8b0406035ca5e8043055e074c3cc87890ed201bc6508c92998303ec6e64ca1a8be03bc9058ca09927339c0218203055e074c3cc878928be52d2645d4bd0086517c64580f3199632d46608c9319523382649c2bb2976074a645cce7040a324c65a80ef1915324e673804328be06e46498ccb198232a467094bf857652ec44b4ca986de0dc46544c9399ce081464982bb297d324e0778c929953186c160828a99270dc41b68c93196232a434a82c1065552fe67382050086517c0ea80ef29763282a5ec26d19e252fca5e406f80aa01baa5fc2930576520aa5ec03f28be360c0ea94bb8f3252e63c4920aa41f182c90754b7a4163702a5ad20b199552ce00b8023290303cc05e459586de0dcc2ca9480a96312541f8522da45a16b2a57c37306da09aaa56c5870b0a352ca3c8db0a9570cbc0014c87990e00dc0188cc4990f326c01e8c86a95351543d7877328ad529e919941e9a171b3468554a58da6342aa51c32f1a895286292822a9b9b03fc1b7837128be0a4430d8dcca93f02240458d4528f235faa4ec8030f19526e3fe87f1074951d601b9474a9331e9c90e54979b1614f469154958a3a1702a49c37106da0caaa0bc03f0412505aa48c5250cad523e1518cf0a91b1d2c3b680a6a9170dc41b69438a913010ca44548786de0dc41b9948703f1522652381d2a90f007c148851f03f5521602b807484030a2c144851f003e0802a41c36f06e23654a2c8d52a903024c115547f811202a2a3ec043148e0742a3ad4752439348620884631a4151ee01a8792a8f30dbc1b994778b3e027c11554758ff61dac03a54738b1a0fba673cce7285650caa38d315247551be1dd850d08a151b64118800a8d71ccc25d92388f2701d43b1879303a151a63aa8798a8cf0dc41b992cea8cb15f434c51fd8b26494a685c53703aa48b48fe4ce79a16339aa31c01d0179518690e94490ff54cce0458d3d8f321dcc0554d37884a47ea697c4a524a534b6046858d07e1342e6978d3726660a4c6968d0b1a7700fc9014d379a5a342c01f93330526075429e8d3707ae34f2697c0ff01fa34ec697945f86de0dc4a2ec1110c4a0a42a2dc5930b813506a2280a88007000c002821b23aa09da69fc37306da511a69ac7bb10b934b611b8d2c9a674c5408d463382364c543194d2da6661c4c1b7870d030a063411c822d1a7e34d40b38d2d28ba516c69982c5057e35043788d2f0d9e0cbc569545d9a6a34fc999871306de1c341b68ac5065e34bc1618d410de21b3c571545b9a6a4ccc389836f0e1a51741848a79065e0d4c697945b1515517669a93330e260dbc386837115720cbc1a98d2f1586516e16186f0a8b3186c1455457811202aaa2ac32f289f161c78254458ede1e52a21c167287f2a9c5528353156d50f601f9201823648040e954318086500aa17c613020e1142999c36f06e24ccc685942f1a5e))) (q (q (ReplayFast.packedGroup 6 0xcc70c55779e3e3a341538ec290771ccc9de883aaaeb135c22355738216117a1d7c3af09f155c6ab88ffd08163fdaab8c4070822402aab7c03700e649fc450556da5fe13e2ab5c5e70d12221c43755698812466a76ecedd080e3b62ab3d5671fee103c74d5567882a101c74e556588123b9a665cccb0239467e8bb919f08123c82ab1c109051955862139262aabf183407e8276aabb03f4a8f555b8a2e144c17394b5003e0a42aacc14f02251efe30987bea51700ec9454c8f853e323a142c52b0509485e29a9216a41f0ae490754bd8a6652f2a6ec40729b94fee25e93faa82f0abca0b542b86324eda9c4c19d2711493ea15924eaaaf0a9c925524186e64902aa0c5352a8154f62ae953caa57067ca95555580760742351c36f0d45532e01c94ca99cb14d467253c7818a4f1a9cbc14d272d4eb60ce93aca65f067c997525586d64952aa9c53d2aa52fc60d48bf0a3730e348dc48998376226244bc1b7112d20ee399883aa6731cec99c555380864872aa8c8ef12220d4c47653b58a7a4ed2aa7c0892a9b161c10c554b8a720e92aa4c4a508054f7633b93dcaa8f15742af871ca9a7158ca69553f89a254faaa2c65d05c5550e10e94e0aa7f1154a9f5541880e0e7aa9fc155096554f62c7853f0a61018e0318198aa7754ec7af829d1e5d54ee15a829f1fad54e618d81faaa6f54dc87482bb1ec154de15282a31f61000ea9a8ce71ad2352c6ad832f05a6000aa9acce7040635a2a99c61f051d1a1e2448686a25754cc2088407225554ce88c840b222554c61a88ab0aa5f0d44556552d8bb214c2a95c0c127da4cda91cc7332471108e06185c508454dfe0d9937ea8c302742568402a76b010ca3044e98e6a1a62063c1ab018e01ec27493b4aa5312ec99b5527834e497aa92c64d0d3d548e2e294f4a817067ca0546878e561a1aa90c03f05762fe2a8fc60d04e9547640f8450aa3711d4a17551985820a32a8bc31d0285545630c845eaa27186c32b55118a9e0b140ed550f88c61a62a86c0010749542e0db8897251e2262a84c2e70655531601f94c4aa0f0114049922eaa0b0b14a1b550388be11baa7fc2e7051a007ca5a53c1858a4aca9ccc01f03fd4a063b18782a3cb00fc08d51d38a9e0b0c9af4ded8aaa4b5a3c9c0550f25379e0cf91d29bbf0a341a74dd38526076a6bccd79243913d60d087330706493427a4dc982ce13726dac0c3033e4e640714da580be0b9c12781f89b1f4d2c2f64d798ff61dd40554d5da8ae4c241d34d018ffa207c228844f0a1a0f841da4cdb80b215641dc4bf98c164c54905448f90461d421d7d2ff0d11061e68081871b1e123c6e493c11b6a2fe4203804101fe0eba247cbf9278236d40c38d8f080e13ac274839b25023574680804101fa0ebe5ac83a6830f0ebc6e4848f032a061c6e943af97f254146f68533072a4f046da85850722123c0ca84eb030e13a49408d5d1a0206f430680fd054e11846ef8141081648941e7887910fe36948f988550f120ebc8f2811a97f32fe46f38cda8ea71d4c3fb4bf99af254146c7803d278236d4a7f8ddf081a13ac2748bf91b920e6c9408d5d1a0203f4a814bf9a9fe2fe4a82c48f032a061c2328dc91ba7374c0a08475079e3692a7fd4ff08ce363aa7fcd01007253fc2318dc901fe540e5ac83a0aa031e2c08b4d79a9fe34046bc8deca9ff4f046da8195030e1024a7f4d7980724f046da808b01561dc43c3811f057235e29e0d3c11b9213ac27484ed07fe0ff401194fb8a4a117aa73c7710f0e045a9f7c61b051d4f062478195030e374c0a0847507a636926f3c23b1bcd4e4e08d9315a62a18d2956c0c52781123e0ca8187091e050a924d2a309ed2d66956811694d712343f9c82f0fe5123ea7d8269091d29a63999249018a173c9f7448f832a139c275818709d213b42478c6318e231641f08db514d653fa247c4ed29f606542758187091e3144a738140891f53f427594fb2a0229a4061819f030e063c03683d907a6374c6808b591b1e36943f787f10fee1ff44189235091e1cac9c987791096037427b80a3097205a4573539386024e4aa80d4fd29cf0f646c78a6b1b6a101c2fe8de694d713a4276927929ce336c20a8de694d313b40ca84eb030e13a45308a6914d60f846da927929ce336c6f3841529ff363c1ec8140a9f7139c27694fb088d53f60ca8187028153ee0ca818701060502a7cc06d028153de39885c5033a4a869508382a9eb1cbc9519336a9e71cc41be52a1a5421fa2a78c1a10e661aa425e8357284a53be9d286d8a9db1fec3c58882a9d70e6c94054e98a964d7aa73c4e909da53962c983fca9c71ce426c934ea9c31afc0af834ca9bf14041d254dd8b0a324e29a8c92a9b71cf435046a38e6e1a8aa6cc0fd0c1a0a9c68c54d780b207baa6ac5632969534e1279264a963022c20694b0a9a309dc8ea944ea99f207c3c054cd904a1f0aa65c2b92415532635984aea98f147c0ff54c5856a514aa61c593080153062cf8402820b143c1f940a98116103c054408787260414043874aa97f055425b543b81161614a1d54bd8572483ca5c887ea96b0b9c0ff54798d6a1bc2a1dc40f07dd4ff6173828ca79f34cc413528ba406488a900c4152439477638787090ca319443784d518cee4ff2687c08b0b0a103c8ee83ee8fb31f643ca4ced8446056c1a347bf820e) (ReplayFast.packedGroup 6 0x171c2f687b3049959be2e793c52cde093269ac4e506d6173c69a824cad074d9407056818b8a4da2b3fc61b0521584e0e28129025a584ab3ec59b07f959ee1919526acf31c1c387869ca01f191c2bcc4db0ded15ce2b9857924cd04e609c93dd240e55ec8075677835a0e22b3ac4db2ce7194c37b56718c921bda2bbc64709d115c62bb857124cd4ab695693c52cdf20743dc53858e624e141be411f8a7a03fca1e4119823e001408c566d8a7e14742c892870afd51a60db820500aa51a40e645e787c2171439185a9097e1aa42f388750fc22074250817982f21082b35c0ff01fa42f2b34c35314f1599e2a485c0a31f0e5c8c74b0d86a62c32b0fd61f15b9599639787251899548629d9520a41f14cc9075663807252f2b1fc53d2c7d58ae2d1962aabeb1cacafa55dd8e525772ad1c66f2b4548260d79208a723173c9c85661806e552a13ec67104f94dd63599374a3a319dc8e8557b8ada55eaab0c5972ac11f160de87c4956b0dac55a4ef3ac423bca605c653059d2cde59b8c0b2cc230c2605c309062a302ab30c30d17fd597e02094dca31f15942985167a42a0e7a788d1671e2210248c755c3ab86481ab2ec32f29b1596e09d81988abb15742f15659877e4f72ac5c0f72b15595e02f963aacab06242595647ac8e3a6298dc53900824c6c31b558b84d2562ab29ce75203e081483245678ace07eaaddc2390de1562e388870b2b7608e4329958aa6ab4d54b14558bab160b3a6c7c72f1b1e13daac5c7110e1656ec1308231087203b407c93970ca61c4416683192576562a965c03d25952cde5b08b4706162cdab28c5452a59593e5a3923916b959368339023040a39e2b25c5650856178ab24c1a114f54d569aa85e8a8e70234a3956479fce10247f456459d460814758564380b24bb2919d2330399291e29e8043148d590629c9024a0870b3c17382cc9c8b00d4038923303a938867df8e1b1c8a080c7104fbfa086081c1048fbea0873f841029042ac7f14d4811563d8a6e14f48b9563b8ace4992b1cc56704ae4992b1bc037259558d6305860d1c6958ce3058634ac6339447f7820520a149263979248ab170d34ac550339f960814819562f80824b2ab16c03f1c1958ae29a8148ac531cc41c1539b8a7a4e6a9a5d34b0bd54ef69de930eac4f068439984f9249a4d822f4c7310bd15896324869aac47192434e53698e6217a49aa9368ac430e5c1ca83dcac3f2c2c1a98accac3b0444237558bab160a42b0dc813109157860ac95e0ac332c3c1a98ad0a20f151ca89445788ae441ab0bc4c109ed585639584892ada1a1ab09c28d0a564732b08c189032202848e651e38b2e109c1fe5159899e1bba78bcf17081e4652776ceed22b2478c20b841322b957f61ab95fcac0f581c509560f89924dfa36dc5a90db558360c084feac170d545714a1186a22842afac72d2be91f363db87ccac13011405e560786a62842b02c58f0b81580e25e8adaac033d9c85182a31fb957fe0d084f8abfb0d5460e55fb8b7e14c2328c0dd09ed190638886410b7a194498143af8e56196c24483ae877b01641de4a4d8cb62932afcc019004a02f2a31c01328c557de01e8587242d57d63908c48abe710142098f068fa721c43e9558b8e361c64084958aabe33eac80f82a321c557be11180a0abdb4fbcaf5d28508dd0dfe396837eabd32bc4af3c353158d3b8677091290812445aaf2c5650791578e2048f88abc3117425b53798b524de2aefc61b0519573eae78adeabbb1cac3968c44981f196c32e8c0eabb716a461855d98cba3002aebc4dd08c212da854c29f215156b687a8f67054e428a320c64125e15696ad695a495a70d441ab8ad2ab8b186cae255d58e221c2c26786f49de73bcc2b283dcaba70d5c58755d186a22b42ae7cab306a22b3aae6c3571619572e2cb8400ab9302440478198ab8f09bc9e6446987360e5423455c5ab5611baae1c1392b560bfaae0c12105fd2f5e26084bd17ad56fe15190e6ab7b133c0b055bb8ca61bc2adcc1df280d56de385871528c909f618c827ca72f147c29285e290b713949cb86ad10b556ce26792509a4b34941af52838e361c4438c871526064a0c0e181c52b6556d617d82f9026a4992ad9c2ff03120d3aad8c1c1038a0be242dc83710b554b62ae857e8bbb1774a9655af8c5211baab2c2810695441ead68530a1ef44bcab2911c9da3441c87b84151da156b61cd839708fd56ae0e2839b0c4a14c213ec27d271556a61538fd6ab4f0f2403382feab4b04dc242445788ae4b02ad1c45708fd4c860d0873309824c841879424ab4303540cc481b90364f1a40cd39710324f1a9bac4d326e9567e39584f8ab3b04e417f559b8e161c5434c55998c56447aac7c72b16f154dea9b958f204a0a9c15d8fd8ab2f05fc259559589aa11c2ab5c7292ad5564e0c482fea6771ccc99d55918e5e13e2ac7d5371e6556361d486558caa154aac5c10d0331562673c8e65081e37fa1dec5590779561e20383a6ab0b03fc8d351d182720bf23cec79d0f2103768e880dca9af1564a6b5583a3363c7420491728ca31c443858650ab030aec9da557f80ca07fa807d28505fd3a968008ea50812403aabec489187555c6ab8900f20021014810557b80d24992ab7c0652af51e7e02a956e83df1e7c0f7557b85da07faabcc40f084120ee0d0883a9c33)) (q (ReplayFast.packedGroup 6 0x2f742504bfb8d7255925bfc6b525511b6e39186da8493171c0ef8b7f04912e369a5933697171d04a93416d82aa134c92c823b02d92dfe3e682e096830c5498747198e221c64385954724b52cce2e38b138e5e4a8ca0c4aa5935626a401647c1820e09d2364c5930805162e0e181bf047d162629a8539236d0de601d81d5288a029a1b1c53f05b217021afc539235d0b6628e85150afd0b5e29085190afd0916291851b0afd090e29385190b81079e0e19688839b19b417d4101970e059a043cd6f06f20a4c0808d1506de0dcc0438d4528ee08c41178d7f1b2233142079223293e1e643b9971b19e1021e1bc829302023454673836f06e2021c1978d5328ba01bc6c1803b03ce36546548d6119e2080ca5d81cc83cf0404043832f1aa601bc68a803b06e20dbca2e8d8311261e643c494cb19e1021e0808d1506de0dc42c48d5328ba01bc6c1803b010e32a43e08cf11b2a1e643c494ca810f0dc41b785891aa651746c1839302023454037803b293e0de41498ce7037232141b18d61040607343c887990f2e47b43b987db042a086c12282430b162a940f382d905ae1d5404380fb0522186c6ca835f014e0d64364819d25cd2a960808d1519ce3584101836f06e22cca2c4c589020234543e0803b0b291f061bc829302023454673837306da07340ea82050a6e525c64d8d910bf21846041826a8b130de41498ce70f2247b43de86110b12143c13b8273001e077c10a45898f221624308d1ed02023c142ca45898f221ef41bc829319ce143c2c4858b0b0e09cc16d836d06de2cf46c88c8506c618442fe8b408c231cc49e5437982023454673836f06e20dcc1bc86111ade0a745bf461186f2040468a87c1198a00eca4786108f8308bc5c6461186f2040468a8ce706e218446ca87c11ac2080c1698b1e8f83524c34a8d8a8c230de467880fd02023454901889686f3040468a836f06e2354ca41945d1b06228c678437783ce1d2a138c295175904065c58d5316263214673836f06c60dc41b68aa51ac20b4c11b8cc5047208b4a518d6f1b2235145fd829528aa0ddc1bc824504861eb43e0827104e6040c08086110c1e4b9a552cb8b1aa633c407e8aa505260b146ca860d19412ae6673836f06e229e40ef8ab899432e2c6a98239045a08dca518d911a8a53446624aa599e22e2c6a9836f030a063411b94a31ade059c14f8aa496272c4cb8b8ca11aa55c5e1b78185031a0dcc11b94a32e2d2c4e5898b8b1aa6528e1168b8da94635ba5c5c06f04723644b8c8d6e962735841b7837106e60db45c58b8d06122c4ab8dc03901555c661b7837128ba34fc6c18d952cc633c2b8bc16715214fd632493f4ae2b161c2d85309a6120e82b89c1bb01121d2ab88c11d0f0a5c3e3b780aaac8706e4b21570d85264aca9a3d34711415c2e300925aae131524a2d479d809602f20f7c0890f3a140c28081ef04311e760e8879d0f22142c8f682188f3b1e740e85367a6ce1b5a926d419249a58a241bc32924bd20a641b88288c77192c31d85308c330dcc2ef871c834b069405c816c82bb1864960415982ba0562b68c0452da15c1e09792bcae0b1ff41da57038db24e941bf5701845e5382b7fc5470b81549e18f9526adfb1adc29883f509695bee0af86bf06955be619492ccadef19ac95756f5996a1a12b72c3990a8e5b92b79c6170c3218540c98482ade30ca4135415982b200b2ad1c32702894fd639a83270d390fee22a95a327ea12043878673031204dc29883fb096d5a3eb478530addf062c25b40b782be02da35bc6b70d7614c2b76c45518b55bae29d86d1056e58ca9a1c53926855ba62d48d92adcf157c3378530adcb164c29856e388aa314a65dc239047632eab70c03d07da201c90e56df856e4ed21f9c4e509c202342c683f2adbb139427084e309be31c41df8c64adb7003c05356d98e7a5a821f6c4e509c20fb29a1c3a526865b52b6bc60b08995b5630584e109c61132261c4e109be130ab69c8270f36225ab68c0950059130e36684c2ad9f208cb6456cd89c6137c24696c9103e20b21f5c4e509c216141f556cb847237ba1f6c08b07d95b2627084e301fe113a41fc3ed23e620fab63c66b25815b1602b83b6ad870a4c67456c1846e338a13ac61304e901ce0188072ad7f1cfc96f566f818a59ba99dc1a126755af631c86450bb95aee1b8866d0e39530604f94c0ad73386c7328dff1c4e14ec01d8899251e0752b5bc67309095ad630f828aad673eb47c484051f315ac6310861d0e39121e337871d0c42121ab57c56303fd185e30b86150e39533630681072a3e53342285345a4a61af42cf834c9acf03149a24d659ace35940cc45cf8b9e077c45453bd8e6606849de56ad8cd2199c29855fb8b7257eab55c4cd25bd5a6e0ce969aad5304b40d7832102855a9e0ce80c30e62171496956a586324742b51c32126f95a863358698ad3f12e491c569d8afa536ab4dd36501c55a5e2ba9696a8331cbca044d218e560c44690868689db13b40699418ad330fdc21956978af6499ab4ac7350ddd1ece39480c124ae1ecc92a5693825e050ab48c7030bdd5a3e0128402a62b18e427440798cd6121203bc079000201da441c5391106183498a4d5d882a3572b46c5690e3905a695d8168ad171cfc27f568983820972b43c19d26d15456238951508d50e060ce8380ad0b) (q (ReplayFast.packedGroup 6 0x224c7e8854525f6076c94382ca9573021c6ab90c715721a4497d476b882a2b0c3b590b907a2430a3b5c1dd0eb61054561818303020eb43b5806a8eb72b0c20a875b1c5e1dae1ed90c28eb7105456180f9082e430427e840f21763564223841f084a42e402b875b002a005c3b590371b3a360c3d78803076e11cc85f8475217a1294a7d95489b3b37040fc476b9586105420790bb01f2105c86084fd088e109485c8057084e107c018806d0306028c0ee8cdb100a1dac0278dab1b1708b412e475b9586105420790bb01f2105c86084fd1ab2111c21290b900ae109c20f80310306367466d88050eb61dac6c58dab81f2081c852838504d5081e10380749b170774120825d29ae08146c54d9d9586105420790bb01f2105c86084fd1ab2111c21290b900ae107c81b8d9d03f207fc6c185550f5e200c1dc4d9d9586105420790bb01f2105c86084fd1ab2111c21290b9206e015c0c08d9d1b5637060c0926504d615ac1c282fa9b5707045618415081e42ec21290b900ae0e3c213841f00620e640438d57049e360c83687af037602244018755076e03ec861802d07ee42fc23a90bd08be145cb58861d25f61a5c17d4d9d9586105420790bb01f2105c86084fd088e109485c841f08e648441db8385100a09ac3d88d829b2b2b0c300806d075a0f726c8c47308bd362e1168fd09b072b0c20a8241049e553c8364d7f881e105456190bb003a027c932906d0482553a6b9c59b0956100a6b2c7650ede029a6accac3082a18048614d49813210a41ff4bc1895659f2561c3d71ec2105c561846107ae438a561cd4915862f0420b8d591ac9354e07f80391aa5359607f8039079635946a9c05708ea354c28683bb2a0220126b2d0c908ce43326acc60b07960f5c8658d5381fe00e423a84512a02209a6a4c3d721ad347e15d889719f31e64667c78902313306149811897830f641eb8e3a95a70f5c8744ac387ae437255cc5410a86431a548c2a5056e0aec7ab497392e60a8c15a90b692e73dfc14e8f6490bf06440c18081028120a633696a2846b16c442f92b883d71d04b7c41e9a56e195a0c2cd7303d6021c0c2818d03d208d4233816a846b25cc41482350e260dbc386818506e60db45468aa7152213fc37a8ab10b4616f40d087332b9e171c9a84a9183d6021c23381e892e707a467c82b5053e347c69f8d58905307a40f5808708ce08d41b78185031a0db40b58377a87e08f6569960b158907a667c823506de0dc41b98dd9057220a468f803f0a760ddc0ea87910f2e1e6c434823d1baa1b3c9078bc112e62ed45c48dc128be356407e860d065e07a211eccf91bb20ae41bb823b04790dde4148d1f19f2376415c81eb010e1c4c38686c30de60ddc2308dc090533764389870d2b7633e415c8237047b08d41b78185031a0db4a2141e983d2352211accf9047a08d46ac945f1052347c69f846c905308d46ac945f1b8208f46e78d7301fe0a4c6738193032e06140c6803f023a1e1c3c4879710fe5bac6ec8ca91aca080ca0f423d9ae620a46ec82351ab2517c6e082930326061411e8dd50d9e33e454883778c160dda11ec829157208d46ac945f1b8237641498cf9047a347c01f94bb11252ae64148dd9046a3564a2f8dc1032606146678cf90072532c3c3879711262a4668f82bf02850dde29d803f289618d211acab91a3e35cc67381b90e260dbc3868185031a0dc41b98cf901fa33046e7816b15223524a3b8235046636ac6ea86f5199e0e4404586d3007235bc5618aa106ee1db2548c36f06e60cbc5484cc19572347c11b8185031a059c4148ab91a3e08e46ec8d7319ce1c4c386837106e6375437886cf15162b0c0ef8aa0957309b40e38cc1030a35cc6a98d49065e0dbc0c6837302d62a4655c8a909aa7354c01d822f199d354e1b9836f28ee36ac1188d531ba935be045840d0155354e0e38d7304da0a4ca528dcf19830b34414c1eb08ce021a0f6c0d704d507ae0f58dd5047207b23e2c53f0aaf17dc2e041ed9a3e155c6ac853d19f203f40f64557a8be155c1ce846e8aaf14f43148cf9198207b6a628d7283d70e741b7837103d637640f68d591a7e01bc30d8d1f082a0a2c14993b483db07b46a981ed01460e740e3859484eb0254a4041ed999e07b46a48d73065e1d320f6c1ed007a010c66782331a3d07b66b9837306de51dc6d5839d19f203f414f81ed014608cc2ca41ed880e333c045971083d714d41c6836f06e607ac6a494771b56101c13a8ccf007a46e404587f10ff61e2c67c81ed057235ca0f6c58519ce07b46ac945f296d07b63de81b90c1a03f442a874b03da547a229c5451ba509d61198d732dbe347a0f5ccf904ea46e4a7681eb1ab109d667c85870a6a0e741c68ce7199e01bc6ac860d01fa0a9ca76920d080e10443e28dc104ea21e49078d7284eb06e43de881f10aa09d413b8453285e15642ab8339270620a49c64d61808237323e2c2a701fa18342c38535071a339c20384111b56373c04a84a507fe10946ce85590f8a0cbc6b94d53846e347a0f5c5870a6a0e741c68ce70372517c0378cf91b8200f404491b901fe182c3f8874b23da21540f5954e9a8b09bc8514d1589d64f22678c61f0521331628b85c0994311c4aa4846e8c67182c07f86329937095493240df81be05d40724c8589760f842504bdd81864d2421144a189ee) (ReplayFast.packedGroup 6 0x60c0b545ed833e038221fc43f1afe26ec47884b9097a482221fc5ed11e2038c49f93b709a226ac4db85a9137e50b4464843f135e206ca05542d9afe26ec47893b709a226dc4d580e3127e1c940cf84f7108e205c9e389af0bda16a421b89bea76f17b42d18d7f13761c94071893f1dda028c9db93ed11914ede05c88f08bdb26ac2f689bf276e502e6bf89bb09821c9427b819f088a23229dbcd7f1376130439293b7072a0e6c424887d2b5e1b529f6c0c12707067c8ccd3ed09ed17b66bf89bb233212e4071893f0b8e1c949db85ed10da21f436a862925e946662f28d7f137623c43619383136e12f48cc824301e63bb28ccc0e3127e171ca0588c89aff23c426b89ab11e21b0c96989bf048616a44788d7f136e12fc1cc919907c210d44d753b787320e6c35593b681c709840714eed872a0e6477689aa95232a444b9541385de07faa05c19f1b1d50061cb839b09c6139423489dca7f7168c2f653f3a7e627f43978a04a7e71ca439589faa7b35934b2986d32c610e260d3838881c7097c07153c987320e6ca64538d804e006c05e92d38e864d3a071c26301c548269c189b69aff13349c149c3872e0e6c234c12f0901038e4df8469138e038c27389af072a0e5c4e183dd13560b5c2f3873f136e5aac47849c389ce111a234c0e3137e232427389af072a0e5c4d989bb07ba0b5ca9184b908d126ce39c920881c726fc46484e7135e1714061806d01c6271c4bd89bb29c623c24bdc19f0e5e4b4a257c8750bdd11a6323846881c726fc27389af0b8a13941cb839907361c8c25789b7016e264c1b386ab12f6038c38289c30cb2196c9ed89b292f71c8c4bd44af89ce12bc4d7497b90e226ac2d485ec895f26fc0158021004e006c2f38aa481c71c8c03684e7135e1714272839b095e5b1c07189b3064225ec1b486650e09139e2f0938c81c71c8c1cd96c71366138c03683990b8a038c4dd84e707b626ac6bf92c50d4216a4b5d8659280225ec435887106d2508c38293b793261aa405b89b681c7030c0cf80e30ef6213499b940b097226dc9c188f0895f0e641cd87070e161cfc39a938d1376271c4d7819f0186038c3bd884d266e502c25c84af136d4e361cb839901a610ca2eac39707321754219538382aa4f629a8c1a106a64fea37cc0d30df107360d1816a832b09e40e64135863e19b41b882fb05f2065409a96390e394d2e2be96d8a6930c849db52b78b52363a951c1a327e53a96ab38ea4a53704bca1652039efa3fc415d914ca3c3478415b8972a3c3478479b82a11e49478614f82b91fb54746204912ca19b1bac372871ca1931094a614d1ba9ba346a860c31d260142f618e91d0a177056caf750b99bc6105466b50a389762ca26dcc415081236e26ecc58f0b221c726ead5c92b41374e29e947c9b9f0f1433b95c29b833ea479782a51ebd36ae5a98b4306a62df26cec6e70dd611c26cac66d28252c3656f8acf961a2b3a6c8c5152921360e0188111240d35fe38a870b0d413596b1e963f1ffd35661b980cb013a06626abc73b28f132e62b4866b07912ebe28782769587129426e4ab989ba12942374893abc21372412cf33053e3f62402cc2d091230a2401c04124391f761978cb904351eb6a3991e111311dae29e94888ec31bb4b7f475b8d9e57da3aac21d04b918f61868bae8c5f067cacf44ada5361b5217ac12d2afd081e9948118806319dcace4011882a2b0c8618ac3082a0f6c71790bf07a242e420790bb082e4304008859f013e552485e8d531eb10046561841507a242e41c783db1c5e015c018875b010e355c20b90c1081e42ec83681bb0b0e18043b580d705ea40dc2ac8011094a478c6a4825d021609ac23190c70a6612b485282070ec21ff442a92350c0a3642256c375010e355c1c396b12156117c3678f5908e60ae41dd87dd06c10046561841507a242e483682f5206e156404481bb071e0f6c7178057006242fc85e847507762014008966b1eb10bd63b580d7082a2b0c300808903760f4485c838f07b638bc02b8031217e1d6c0438d57082e430420790bb11261ebc3d68803104a1da43aa886901f612b412b82f50926129425590bd157211d4b6b42f58ac618041e890b907b638bc02b90bf05ea49bcabf801d07fe100c20f852505b20edc03c847508be42f217acd57010e1804256825704aa158c1e890b907b638bc02b839927ba35642d982f5214a01d41048fd10a8a15fc33d8d65002a076c14990ab1afe5a3c302863d218e14cc367862e9aff166c1fc871d09f6111a6b2cd7308061a4429295029ab3066404e94611ae60b6494381cc895b158c9679265003a01940308d73033212b4a3091e305b25aec34b81cc9127158c3b580d7082a2b0c300875b010e355c20b90c1081e42eca278d831afe0cb413592cf24ca007c0328061033212b4a30816117160b623b5c089158610541ed8e2f0062359420a8ac307a242e41ed8e2f00ae00c4038475b882a2b0c85f841515861d6c3b5903700d2017c1ee88930eb62b0c20a876b206e017c03483dd01f2105c86084fd217238bc6ca8447083e007c0288181081e42ec8f687fd1b060edc13592cf08e611d41c282fb217a1874252845e91271054561840f2176105c860875b003a35cc3b5903700d242e402f8e2f1b2a03e427e8447084e2ae431480310026021c6ab87912156))))) (q (q (q (ReplayFast.packedGroup 6 0x4aaa3c6c78d0f8a102441542c3aad23c720f2c1e5056a0b0a1d8c3030761226e8aa8475229d20ae1ca83970736445423a91108f8b0e5c1cd8edb08ea3b7a3c6c39707320e6c8908475224d1d5e323846e8a430e541cd87c4876312e4a7883b111361f2c9e689e909e7135c47e43b18d521c9c36c438b860653c2161c39707363f5423a8fd283cb0e5c1cd8f5d08ea3d6a0c7c18f0e39037633682f880430e6c1ca802122c20e648ab80dd0a32006c0ed829303ca0b0c88b90bf0c260ec4116908483cb03741ca802122da08e40108395222e0e6c8b084f322d6598c7c1402187320e2c89483990716079406e8757232a541487f839b231213cc01e80210a32148400d81db05260b0c7c990cf01fe04743c087bd0f820b4416981ff20b91d5e279803d0a720e941c5839b0732462427987fb0f16532c7c9438b81ba08e41c543b1820e0cbc13b91d525710e2e279808b081200f406e81e507160e5c1cd87570a06142429c8535236245fc8d191ad26a60b0c1d890de8eaf13cc04584090b0700f46bc44f381ba08dc279452f82a60d1a279cf1307b607921f8c1b70076022c9d843e7836e14dc2c2940503a90376225852f014620ac2c181e500da12e41f380b9117a0fbc06e84d712d103760cf80dd09e50fbe061875712c2139c49b43e787ce0fbc2c1839507320fc415a88ad1f063e4c2038fa70dda1e321f8c3e707de160c295802b0a320e541cc911722523ddc20382bb055e0a8c89f914121de42bc37683f10cad14be1ca839907ce11ec41585190a4e14bc2fe85c08a5f0e541cc84db0a5d20ae1ca839b105611ba456c2b7056a3ea2415c3e70b060794013839500360e6c235922f0a32149c1ca839908f61bb42e0882b115a099c21f48ad87320e6c1ba8377016e229e22084dc90570e541cc8ee088f7464c23d9157081e3bc2297cf110a5e455c2068ef08f8b195c23743e787de160c1f38395222e554c3fd879b0fea21841ca91170f5614ac01585190f8a450441586571eee0a8c15790af07e243ba415c39b22660e648948395222e1b0c672913f0dda44ec9e491be8f8b225c7bb478d856a0aa428c953b25ea3da4a8986951f491d5e06080c5117a10e44b0444b872a0e6c23543f186420a321f3c3ef072a0e641f883e722ae554c3fd879b0f560ad47c943f1872a0e6c8b095530ff61e6c3d582b51f390f9e1f7858312be06dc295802b07160e541cb839907360aa415a8f832a763da47c6853d2aa60a3c14687f10ff202dc6a882e70ffa27344e58f3f0896156466d83e70f190fbe47883ef1f920fc41cd9011073240241ca8ffb0a4e1d5c74f808b10561db43ba91f30ff6487428194b10f8a405a415d71b1e5d1d5e1f7822f1f910fc61ca8ffb007a08bc74f43ef91e20e6480485830a5600ac1f887af25720cb41478fd7065e3faa1d8c10707421fc48f9881f0e960fbc1d8942e87e30e64804858d011a0e6c80883951ff6149c3fc875707e2125480b839f0f8b14e43e2901c8b0720ac478882b0b06229c0208f2e914f20ac1cd90110b060a4c79780ff106f37341d047c58a6a406c80c86ed0f8920aeb61858288f7101c23d4583872a07941ed916883df00ec0f7452f880a104c781447b882a3c0a23cc5190036076a198c2b10ed50b8e39a962283cb0e5c1ca83dd0c0222e40f2843f03661d1c41b82d683cb251445c84352802270c297873106ca0dd42218397072a0f74300892105ae09ac4a181e5119e234446085c50cca17bc8fb886f10ee1a943e587ed279a53cc1368331114e23120f2c73107160674a7b9629139222b44ee89830fce1fa4093866510561f2c438847b08f20b9417185ef0bd6336c0f286130b06169ca4e4921924253dc45a48f1872a0e647fd90090812101c8f78e9e8a5f0e5c1ca83dd0c0224bc1cb839507ba180445c802700360b5cb5f852f09ae5202297c397072a0f7430088b913aa24fc478843f05ae250c4c796bf0a5e149c26a87c4928704b419093128a5f0e541cc919305ae1464290801b05a20c242978ed1064e496c0ed896d1e2e559c15b8205209924fe1ca83991cb2398c20384091ce608ec6fe48b9872e0e541ee8601127e0e5c1ca83dd0c0222e44fd87332bfe214c3f6930f06024d8416b892f11220c3c4c7896d0cda4e2c8e493f504f22b3a45cc397072a0f7430088b9128610e4132826113c210fc16b930d1256253c062873124ae21ac93892551052262a4a1c397072a0f7430089430e624fcc4c9c1eb087d250e45c88d912860dd446c8397072a0f74300826b09ce2784a7b8945860205124a1c0e3087e253c2e380c1125617bc435927124aa491c4c548b9872e0e541ee86010e5e22e4aff893f887e23c60f582d691731cbc1cb839507ba1804426877b10e217bc2f585c30b8e171445c843904c2251245cc395072e0e6422384e70866250c45c80bf0b4e16a40cf80e11a1e10548ab48c98e1e1bc22eac4bb103110fe2ea802b0042009c00d8439154a10fc4e388c9136e133c9e448c9919226bc4dd843f138e038c49f84bb07c220644c988f1180e083c95648c98baa10fc0d889c68bab038c1358021003600ac0138aa5087e271c2ea84db11e117562ea85fd1dd9175621f89c70e6e009c00d80bd0b7a136c37a86b513264e344dd843f138e136c1cc9375136e038c49f84bb103226bc2ea881b8316) (ReplayFast.packedGroup 6 0x245246dc8db118a09aa46dc8db037e0704291891501ee4974b1848db918a24f40e281c3260a24ec1a88653126923663a3923e91ab16a44a048d1838a146c29190b3216a17e42bf48c5838a070446290c1127123160f588c5122a254c468830d04ce091487848c5864624d4462826712a12316462893b04de23440e285e5048a42ca468c8c5127607140df88d111aa24d413381eb063a091449c826f1fb20ad47b048d5864623460e281bf11a20b1c49a48d1918a24ec1aa88e307122552467c2c9126923160e281c30a5e238a460c1c5037e25cc7f9434fa0aa3fcc1028e5482bf057c1a748bd838a070c98248b98bb6097245ac72d2d351bee39f950f2d7d1b7e31593668dbb1b7c37d86dc91631784ae544e98036191c387969709d122b60d0889b8b8a12b23a2c0410e89216e15d8d3b112d1f8602080ff0e8b2d641d2437d8e4e53bc1be46f38e665a6a36cc0bd008a506a295c35715e1148626e95148a3358d471f86131cd913ce2ac9642869f07140e186bf069d139e2fe823e895b1cc495044798a7e1702225c3290711111639e9464887f0d3414843ef8e6a58921d8c6b525e10e6e11793f087331c3c3794397a2de3bd4206915a872b467c785915f081e3be216bc3670e520b5a1c5d12b225e4474202914485af171442d424386164c3a0f2c1a11a4105e640f88792c65038e13c82c6805720743f083e102f24dc2010d51d10f1006e00d8020804f0c14adc401b8896038c4e1802b03ca090c1c589fb072a006c07882d72c41006e071838b03ca090c4e1802b13f60e544e893f309ce12e4013801b017a4bd426d84d10c5228044f985a90d5212b21cac027003624ac07988d9017a139c44d84e307320e6c0b1847903d6262c21f86650e62067418483830fce1f8c3e58857279a1a9413694bf069627cc35689a08717090c4e1802b03ca12241c58a0511d225b449780f3004e006c4ea80bd09b607ac4568a068717079405184b9072a0e5c1f783b107ba01b40418de707150fbe07980a30972009c00d80bd08f207ac21f81a124724a5c1808853028a1fb40368de7116a224446043b184860b5a1c5c0e313861464015424381c6009c0f2801b088a02f426d8267087e13cc25c824300da4bd431484d1014610dc1d8867b08f223a41c583ef13c223c4061938687df067427b865110a6030c1f787ed13c6260c18194248717236446f88bd11aa0e2c46043b181c6270c01581e5014612e41d8851991b2122446d44f38e661c9c50043b1833a037c3bd884d0fd213dc1c1892b062a27f2121c6012c41038e26b81e5004e006ca40402b81c600ac21f81e5004e006c13280bc81c7135c0f2802b01c6252421f80a3097227a40f583b12cf60c8c3a2814513d6020ca9588d08057090c01588fd076314ac28c84db0a4100ae27989e90486258c0f284b90a5600ac36c88b1051a26141d8835113364b4447e48b18642365236cc9e912c612e44f783570762261447e847982ca4d221d8c3032675090e27989e911d227b449283152d3d079612189c303ca122447e824303ca122433d89c309de12e426d84d1076227bc35489e683cb079423c86d925ea0b1448788958346059c3f9c18902851b66474847988f20792293c4910fe60e82121c243138627a40f289d104722252121c4d70486270c47e41e583ca1b6444a85190a4e22c42e086ed25e922c636c81e50bfa2252456d321087d226e1b2836b01c6253a3abc7310bdd139e2e285c713c2139c4a741e591621b640f283950736274424489d70eae09b4971897f1136137447481a312be09bc98f89969137134447a4895872a0e5c1cd88ad112a226c20788c51ddd22b61cb839b117222b42048f0f08ea3bfa462c4751dd5226e1ca839707320e6c44d4895882a101c44a48b9872a0e5c1cd916508ea454a458c2430db122561cb839907363bec23a8f008db3270c36c482b881244c23c6c323058d1b6647e81e50972136c26b84d113de27a44f386a9076223a44b186d9087e2e2c4c2826f1336054c0d381668db30d5c9cf43b193de27a4392852b0a321b620f2c4b90a5614644e181e511fa136c4f784d709a227a44f387250d520ec436cc9ed0346059c97a81892576054c31486570286020c4cd83010646234421f819f06a65c0a1d8c4db072a0e6c23789ef0c5223a44b184d113ce068c0f59349087e26141ab83b083cb1e340f288f509b6276a0f2c2430f1a1b640f289071056122448741e584861e3436c86c3119e4bd44eb864d03ca257a36cc4b90db2241c244890f03d64e7c21f46d98972068c26889d1139a4bd40b387250d5218a40a986d9132e4f7c44a478d84861e3445888b9119e14ac28c88f91412068c97a81670cae06240a98143118a269a47cc8b904861e3445888e903ca25d40d181eb02ce10fc0a9835312b10796474852b0056079414681a3269123c64fe8a0111d225a41ab899291d3193497a48cf8a56146433d84891402068c0b392f50312054c32b8143134223161918353087d22e6121878d09b622c61ca839b120e1224487882b0eae244a456c39707320e6c456424389ae13542648243120122b68c6847522f5090e48986a911ea1e3427183991056243c32d87210882242c12185a9088610d445888f9018617141f093731b6e4e82415c395073607ac21f835711d2193423747c58646)) (q (ReplayFast.packedGroup 6 0x23ee07281df11c123e60d0819f11bb23bc13288ae85931ccc395872f137a280c164896a907b20f448248d78b7a068446e80e4907b242c0af80e5048206fc0e188e111ae20f413548e9825a0bfa46bc90b01ca09a446b85a311de068446ec9090b8e4da246bc269037e146c0e08523038608fc0779631105215fa453c8a704ce238448288a7038a070c0af930501ca099446e89a31186171c397929f24e221ac9fd88d691bb057c07281c50382070c0f59339121623a447581df04de40a246bc8a703cf09940df81c303cd229e47781c302be06fc36d88a711ae23841a888e5037e00940e18019121223742d188f7a90208fa46ec0e50b8e24140d09355061223d447548d7838606fc7e181c520d6070481580e50482146c29188c104d6238448382031c4641d483f80ef0afe496c75a867b210200ec152944c9183070c0df86db02bd229e0e281c302be4c14476483d8b7a079a41cc7e910e21fac3be80e5037e070c2f488c12759141e1a885068f7f138c27089e48b9700d4a3445078606351221ec0f72c610c960aa84d126d9057e41e83250882057c2fe81bf038609a411f80a32bf210f44ff85071072172a21ec0a301ca1c9c21e85cb107213049c488ca8b971efc9cf4325864a06fc01281c30032271441e85fd088208fca4089b90e4a172c2ab483d864a039412081bf0a3614a40e1826b0b8203cc11f483989720c94aa888390976130425189f6907327641a989948f7f1ccc0d080e501461efc1a98be311851efe0728be311b9172e26089a88aaf039405180b927da231a283c73301ca02e49c488dc887b039421e899e894705540e6449f897205ba21ec50711ad057e0e281c3068e054c48881c503860d1c0a9890f064a039447088eb03be23bc18484a3038a070c1a4834702a60c944778727087a057c47f890f11d606240bf814b0e0e1a943878921093e11242ab83830fce1f2ca03848311f5155e0ce80f3115d10f60728839107a1edc3f68d67261e0e0c47b8905033a10f445744a380360c940e281c3068e054c47c88e1121e23ac072815f03be05fc0a583490e0e1a94196852d037e146c2948523047e5a3c0e281bf0382070c25189251d25128e477835701ca23fc0e281c10386155c497803b114e40bc81c80891e0a140c2e587bf06f2128c45487bb1079229e01d81c103864ae404589212062229c81687ab081234f2490c92111fd24be0df81c103863ed495c8fbc8aaf23fc2ab88a70a3614a40e085c111e617e425f90648aaf47b43c887af0ee6146c29481c1125e1eac2ab9056925f06fc0e081c31f6a3ef44978fba914f14a44539666925f102401e9456924b3aa47538eaf0b1a02346478e8091f30394497892503be23e2497c1c503860d1c0a9890f11d524960e081bf1f72071481a88f9124a24ae1518f3a91f307140e188f8924b0c940af81c503860d24352834702a606fc0bf870711de239447f830912420df431482cc924312e425e84ff12090c961328324922b09bc81a490f838a07040e18349068e1c3cac948fd81ca03040df81c3047e168c55a88fd121e244e48588ea921f069c4b748fd9216261a460c5a3014608fa192c2670a5a146c0f583251216091432b890f126624c448b862b11fa2302487c51b0a5a195c0e281bf2a6e23a645d80e512d623a4178490b838a07048604907837e07040e1902b040a3f0a480c81d272123f60e281c306aa246c47cc52f11c123a63d9895683cf57e411f40e581ca09840f3478d858e23a2192c1c5037e1e32164c1c5037e0c9416448f5863207140e0930091d3245c184895691c704bc03c458b864e27020f3c58b01ca079c223826301c90b2632682c891bf030cb4d48db8342363a46ac19d2c51233eb5c8e7a918b4e0412e48bd97d6222a3f2c3150959162e07282630fca162a45bd6451bfd1f9628d8529136617022c5c2610b1657e426b81a902d6062c3f248a5833a5a0244fc4650ddd0e061a9838083cf034c2f081e68fcb079c385934e8dbf196c16b40e581ca238a36dc5bd047e09a4afc40e58db61b7c4a680e509724b4a36fc0e509721b6c4a084c1097625544a587370b7a1acc37a40e591d224ec36d88c5127a09a445b819d12e2253436f80a3118a24f40ce873309ee21343bd86db037e070491c80e5122a0c043008fbe8dbf1b6c462893d0b16168c2de895506a61aac9d446db838a06fc44f86db117a24ec47186df0fca22941668934914b1b7c462893d06a2229426c933b129922960e281bf228e3fb415290b08dbf07140df86de8fcb1b6c47187e529c625323f2c6db11c6250425c8951118a24f40d084bb12961acc0aa936310a206944a38953116e122492646db91c6227c0e281bf0db61b7e18088cf118a237c49e46db91aa1fa443887e510fa25444aa88a5126a231449e88e912760d4c39889410b521b6c36f84c112a650444a648d592aa231449e88e912760d4ca798950914b227c0e281bf0599227e462893d11b6255444f835311c623a449d489f92a2236c45289550c52231449e873111c623a449d88d50d561b5c44f87ed29e623c60e281bf06020b1a452c52d0a36195c452894d2822238a452c8c5127a255449a83570c52068447188e912761aac45287e510fa4b0c2608940914b231449e8357038a0704452830106064c0449c48e9838a070c29748df861e) (q (ReplayFast.packedGroup 6 0x246c0ce824701ba1dec4d287e9062a0dfa0bec1c3038a057c98281e7014603940bb88c3018204844d1942102f9079e0e281c302be4c140bb88c3024203940df823f0b4616f44d185c72d0e05f60be899082ef07140e1815f260a05dc221899e82ef07140e1815f260a09944c8801902424e7c25c92fc824700447604121824200640e281c302be4c14132826903ce05dc0d893750492084c4d189bd13ea0d444b588f1024651ac4fc412382be006405c81228427006405c815f03624dd40df81c3047e168c13280e50b8e0b5416e844304250b5607285c70b4607140e0935506020c3c16a424982ee006409080b902be06fc0e1823f0b4609a406b81c5260a03944ca88d713a60d442e3935511e22572109d355137226d425d8d8e8363006c0af80190a5a146c2948523238e5a3c26981a482ef0394090826504d205dc4de85c703ce0b740ba8019017206fc0e1823f0b4607140e081b10e5e2ad44bc8031025a20a417f89b113821964244956a8363048413281b1137105de07281a10426171c0bb42138032048405c826902be048c4fc417786f605d40f38019024202e40af81bf038608fc2d181c5260a039455a94e302ea03942f4886b24e2092c1bd81a102ee0dac0e281c1133e262419a812d05fe19649e541e78032048405c815f037e070c11f85a304d209940e2930501ca24b448d891d0b8e0d4448b88f126aa0684494812389b205ba090c15f01ca07140df81c30246079c1248121042606741a885bd047e245c05193ad0ef61fa41638301064e0e0c396893084270484109891c82430924109815f02461cdc00c80e5037e070c09082df12f2077c2de823f24b226a44da82e129c626e2170c0a301ca03040cf84bb01c2155c3bb86fd24e222a216fc1230032057c0e281c1025a0bfc2de84db27a90b760e281bf03820c049808979060a0b1c4ad412183ce07140e0835102420c0416ad30102970c040e281bf0f19048612480e5024606fc0e18121261e1fac3be93ad0146139a090c24901ca057c09181bf038604840a581df0b7a08fc05181a9a75a06743bb877b24e21fa445486fd0705052e22089888243048c0f38351049200640af80250a520b540d484d9087610049ba8121029605aa16ac15f0e6e00642de9259024205344f84121838a070401887bf033a0394060815f06d606fc0e185bd047e028c16a89670eb207140e0812106320bda16ac0e5018200640af836b038a070426c93d52b821d62124c01b0426079c0af81230e6e0064072852d0a3614a429188c706a222ec2de92592d1e234c459824903be23d445f42c987c24ab2124c8cb038a0704164832f049240e2164c8cb0382070c817824987c210dc46641e78246099c0e281c302be4c140f389a51186048c4c880dd81ca057c39b8019038a070c98285bd048e49644ca87770ef6267440b87e912360374987899f08764f1c4cc40dd838a0704180830901ba25da0f3c1c50386057c98288c3042626440ce812303ce246c18a83830fd61df4123c1c302be03940df85bd047e028c9d6421384ce048a0f3c15f038a070c982872b1366267a091c243024605f607281c50386057c98288c31346246c48589770f6607ac4d2412382be0064121873b2cf6090c0f38123125a05f4485898c82fb03940e281bf038209bc0ef8fb7056a3ce2091c24302be00641c481e701ca07140df81c10a46048c459890b117e09bc0ef8fb7056e40f492d903a8247039400c815f0486069c39d816d03ce048c4858173930e25f43ae94e31311048e00d80e5018214b4291851b0a525a3c0af801907120c04137824702e6048c493891f0eba0496a718928824709bc072836b038a06fc0da81c10386077c92a8d3120523edc81c87b50f72084c1088333039607241c887cb02fa0b8409281230cc61984976417381ca03040af801907120c040b9824903be49543e682de849307ac498424781ca171c1b587290cba0924164824710ba05cc3e795448593039427087b3124d092607286ad066a092449342478cba1ca407280c10b8e0dac0e2885d10ae1f3c3dd877f10d648f448f9427002203820f3c0e5117625ac12189171216255c3d981eb05e106c64d9815e8033039412080191182079c135401982be06c400c424381ca07b6120826a83cf057c9d98019920a00644608908803307b40f3801883db23cc47c801904ca03942e385a31b1e12e411d872f097622bc47e88e0803323bc46081ed0032229c0e281c302be4c14072836b037e241426f8733048608fc2d188ed12120cd41a885c711ca4f2c32c865d27ea2432121c0f3003207140e1815f260a23b41a888e501ca230448485c7120a028c0f688af047620e4a958243097259c448641ed848e07b413388ee83db091c48988dd01ca09040f642478386057c00c81c5260a23b4475835111ea239200cc83d11d607140e1815f260a23b448288f909be229c0af80e506d607140df81c1038623ec81a833704de00642e3824705924d843f5817d05aa40fc36d81c112d60c9c12290508593057c46089bd267225aa00cc1c5038223ec81a826f114e0ce419b80e5120a23e426f836b003223dc12687b905ba05f439582c905aa099c81f858b12b50b763dc87b702fa0b7438248f781ca030446e48d7935209944654019920a06fc01281c3003223dc0af85a311ad) (ReplayFast.packedGroup 6 0x61c02e491f830e2cea48ec18725a9246e0c3924e9233061c9434333830e0cca348c1870d21245e0c392428e3b061c38e4199830e066248ac1872d6255ca34ec4eb0d3922fe58288be8c3b147c30e8913a6f60bfa0c3c18707b653f2488c1df2cdd243e911803b1a8115662ac8854921b184c13b490b849e08fa484c5170afd238629c88e0920f180497d4905862a586247fc00f2e3523f607e883691f74ddc47cc26325f523dea75846e8f2700d4102879291eb00d4a01927f11dd23c620a939a91df00d402a820500e923b601e83a491d74c440ff48e58a9e011c32681da91c30a9c98b48dda502479246bc475119a51b4a1748d3897a2a0a103c041040d234612e826a906f010441b48cd88ea48d2433d44910cd232e31a850f244d231e6b0920c918730ac25e8c3291832d8c25e8b5a917f2bc425e8ae891771f3c5ef485d80ae2172459c2fd05fe0c6414748af898248e2456c4bb252d22a6a9a8d22914f026c09e965a913b020cad1485d88ea03fc246882d0ffa207ca3748578c1a14cc36785870c6a21e441ed1ed0f7a1f72319c2b30c6520e6a7082908c7718ec09984808fab150434a9512816f05c405b47cf97ae2f6425f8be88f9b1fa4438872324ad1f06260939e8f7f1c8c2d494268bdf1cbc2f747bb80da05123dbc0c10c811e362d493548eff1cbc2e3926a8ee3115424041ed8bca07b23aec1af02811d6616e814080c7019c03147578af615d416d46d78e4618ac18886d7274a53ca38dd12d0816450a38cd35b25791b6e8fe84030b361bd236ac1a3256a059a35bc2ef0cf119be7f982a71f9d198e068802c8cc3068c0c48167015e02d416e465189a2128a320c19f267918ee23f93dd0cde0a32000c001001a046a310c5370ff61fd43cd88610f565c5414986c31b2117a639185a927c5177626484ff03024f9a2dac4c1256d15962b2968c8037006cafd458b803618ea2b9c01b2da115c600d96fc8aaf006c35b43fb80360fea298c01b2dcd056600d81588203006c080452980362e1a291c01b2d2d146e00d857089d7006cb5644d980365af221ec01b0ae50e2600d96108703006c320437f803617721bdc01b2505031e00d80c686f3006ca9e436b8036507203dc01b00f501fe00d807e84f7006c13d433980363c22058c01b01610cde00d85b4866b006c9814229803608a2199c01b25110c6e00d927485c3006c93342df8036473a16ec01b239904de00d8136805b006c01642db803614c2015c4bf0b8a16a439186a90056227436a42d586aa4912142c621094e117a056c0ad0d9a1dc43ba886910ce18d4287922a84df081472d42498a6a0e8a123d0331c4d090e2be866b29b5063e0c6818e8053145c0144213833a0e0a108c7270701079e18a88ac83c3171c3ab41b586ea0dda09ac741026906c638d8718832b1024b70417d89d65bca0bbc6b322b105d60d0924c804b14b40124173863606520afc53d2c81052e04a879c824b199c98a41218e665992067c01b0482039406740dd833e1942014c51f2b89009633882848033006421b8028803300a4090801902be03940df80250a52070c200937504d216f4133823f014604940b980dd1196052c4d440dd81ba048407285d509764e7c4d6417381ca26d4469814b8e664e22092c02902be16f400c8529004a10049ba814b02e6049422089f082e700a422089de829700a422089ce824b00640af83e109b604840e290ad037e3fa4014815f0dee11043298f750546259a014c173024a037400c815f01ca0dac0e281bf0382070c0a580b9036208fc9ba85a3005224744968919124e171c398803102fa1384356892302ee24c2014c15f003204940d893750172052c06b80dd0242039429681c5005206fc0e081c3036a40ac81a8fb91d5a084401d80a70eda1ef40ba803108be412c49587c082eb04940da8019017206fc0e1823f0b46052c0b980e512f226344be87312d0a05d410941b582be006409281b126ea052c09081bf036a3fa40f0897d130e0f8421c898083c306fc0908125003202e40e0817d048a10f20dac0e503c2006409280b9037e070c11f85a302be06c49ba814b02e6035c06e81210a5a071401481b50382080c0f3803102fa117c12288d1226e41fc7728393020e084401d948c83cf03944bc898d0b8e4e120bec01902be07140e0866d05fe136c8e5414b81ba03940be8211024a035c090801902be07140df81c10a4602e40a581df206a3ee4756826f06f214ec828925d20a9052e00c8125017206fc0e1823f0b460b440b9812101ca247449685c7270a0c0c0a5417d82e6049406e81210032057c072836b038a07040e1902b20d6350c0ef82db05a6247449694f30362171c39887e326ea215c356892682e70994092c12502be0064121838901ba048407281c5038224b4191896b02e605f44c641739216090a092c2431216057c00c824301ca079c0d3873b02da03740b9801902be090c39d81e7048e59ec072815f0032049448b87b308960bc2092c0dd024200640af80e5038a07041379245206a1f540ef884f123e54a409242478032057c12181a70e7605b41c480dd024203940e281c1124e0c8c0ef891512c9079e06e801902be090c1c4812101ca07140e088b30646242c45d88bf02fb077c48a41778cb64f2a06ec1c50386057c9828177118604840be82671322)))) (q (q (ReplayFast.packedGroup 6 0x5c522f4c4bf0bd11ae601e8d5c8053149401442818d720a024aec72913c117662ec895c9db7186ca8c47d585821f525f1c62317c53b4600c82da923b077448e4eb58ad61c72757c037268d0fc61c883f091b7171446d4dcf8e524d32493cdcf27b904e633b813882d3068c0b4458f8b1e249a13dd5b104f53ab65c98b4703be2ffa754c2b5056e3dba4cbc157132d3a9e2c385ac9d3f068c97989869d271834a55965c9d17445c842916d22d6215c85f4e81a9c253aa19ac019066939cea2e846e9cdb201461848a7812e229a733c46f08e2134422f4e6396162b741ab8ab093df27bc0e082f69cb31064b0d84f69c4f389c72c83110cc22d8272ccb47062630c2713cb250cc22f0a6fec661154e0c4c5704bc987fa0ffc28e801d24c92f1626e84a908dd2ede3958c4e92e312dc230897097032e045db8bc9179617545e24dfba42a16aa6f3cb5d10762d1a4cbc019132e0d326efcb8b03313766086819885030a041a444f38c1a13ca6eac02302b6377a6e0cae1061a2aea6dbd5e915a92b3656e95311599363e545966914f509fe13f83469aff1c84315868493d316544f94997844a265c1a54335866a27a24b6c40f12d9146e00c851b0d2a4bc26bcc51b13e935866ac8dfb080e38026acc4150812399a6a8c09b04553456235810b2a2927e64fc8470937f129c23745bb89822b8a0a3c8e3025e0f540a343378b761cdc19b82e11a290bd64df871c81930bd40d58957019249926a2c7370de9246e0e0870f0ce2246a6a1c4eb13ae1b8438e40b5815e02d40164d41957211c2330c30f062a0bc203fc66101de01fc5e74d3d824a191c2bb870f0cd20cdc4fa46618cc24af269dc6b513e934d6359871c9a631c4437a4d219ce2418c10290189a1f3f9c1248ff099e3385c9da8e46993343c47f782091ca131ee7f790f104064142637ce0b1e7608147944c6d99ce32641028d128b5b14d48b385ac985707740fd891d99ce24721f3c39107cd174e03381408ba3174c2e84c2591c242ca60ac15909610b7e0c480a105bd2fae25d8a8297d313045424be3868604341484bd7869a055c4bb8348974f0dc416f802d0332043417f4b8b82b2258a5c3c0c51a692d660ef8d66890f121cb5b82da93cf010473f41338266279a4ddc67313752cee2eb9656962f0dbc0cc4187860e061a567ca8914ee0c2c53d406780ce04bc1e44ab5821611ba552c34902c118ce01986328f3f14f4102879e94d30b740a14a0980ae01548244a07821e11ba502c37105b619c430f95b489eb2f6427a8bc289e70e3c2794a03968e2d745ab8a69162d27f64fe8edc94032ddcb138b5493f727ec8a649ff93f627f475f8ed911c226d24fec40f238127ee88e8f7d11c242d231ed0f31d9210548764187830e0bc418a863c93f30a1423749f78abe19e24fac7370de127ce30b861f059927c663d8c6d184a20645d249ef8ce20bea4f6c671271527ae0c88183028527a62d082da93cf116424049e588b6137235ec6bd0d721d5a4f1c92324b51a26394868893c31cac3908c8093bf14e429e962b204d277604a843293b7185c494846e93831584b5b491786de1c7448b89c093ab1c3c4ea49d9890219e24ebc4eb0d3127562d0867093a71c3c2d046a18e821a824e8c61727c917462e8858b2b6d273e30b92b0939b245401180d49397255c0fc49c98ce21c724d6cfe3135a3db2449c8930059271e48e81fe938b0bbc38e463b82e218ea4e1c1130059270635c82da937f345433982da92d737044b595a9203926f6204900c93770f142b749b9886e4c2a4dbd5e31f3126d67448e8f080e3a2a338c6750ce20b6a2efc24101ca177c2ed858b2b3526c62cd871c935f119c34f49ad8546429a4d5c68d0d261c724d4c09701a9269e878914b0d0244f21f7c9a10e1e0fba4d2c56b2825268e0ee8ce70c3e0bcc49b82da934319244cfc7350de11a6e38787070d3526765a984891695266e0b281630331266687a82bb1ecd265e14382da866713ac19949958866111a4c9c13d027624aa4c8c13d027606624c7c2b31fe52636a6d869f0a8e13aa4c5c529033126260c5819102251bbe17086ee930f0b7490c49858a5205aa4c1cd3b283d1b4e3698ab6930300e44bfc7890ee64d024bec5370a763eca4bcc33f047d25de30f828c92eb099c19542358b0e08d24b9cba7182a244463749718aae12d21a2c345045525be359816092db022c487496b9b820aec15190e092d3042c016496782b625960ab802c92c7027420149618a7e516a4afc371025a0662064c1ab01920662337ca910cde3ca24aec3f50d765bbc219495b89924f9c38484fe8dff06bcb4946c78e421bfc363868492b3033c12e495780ca01840cc495584c207e24a9c1110c4a4ff24a8d40d0262117a4a7c53926552536153955c910b1ca418693cd110a1a124a5c09b0331252615d8ce8928f10041ff859b09651a8633586a09287056c0cc494187a6121249fc537039d061e1838b1f05e20c2c5914063830e018a2b2c1870ac9229e0c388a6927b061cb5a493b830e356249cc1871ba924de0c38dd8926b061c9514933830e4332497c18719e118660c38618890f061c243492d830e54ca495c1872b9124a60c396b08c2f061c30b4927830e59b2492c1872d75248e0c395468d47061c351461f830e187a085c187021524860c392c680bb) (ReplayFast.packedGroup 6 0x56e2a3837103d234546ce894327b901ee4af8371156a11bc03d861d02b604e42544aa58a8e16e41b58ffa93031f741b88019027604f418e826b088e020403e83d31bbd250e31f86e10aca006a3eec0f70fb924ee00c82cd08de5874014945f0522250c03d47dd92760c8c135813d02760064040807d07a645623e1c2410f861f747ff47c3a76a1f0c80448ff890a1dc455247dd9e2223fc73f88fd1d291f0e9da8f8720523bd44c085030a0a1ebc3e190c30fba421a552c70f154923fe1d087fb0eea35bc47f88369adf515c7914b91a76a45d429d9028927700641188239047604ec09e8b9117fa09ac1b681eb088e0f6c7dc808100fa24ec0b7846b02e2163c1cb8fc11dd63b841d087fb0eea35bc83c8e989adf3f0477083a10ff61dd47988d6e97fb0dcc12f832b0d2645aa5c8c13d0276006411c823b22ce020403e83d30202456413581eb0b1f0bc453a8ab3151a2a8c3d98a0e88f3163c23c4b4597222d140ef8bfca0f3515c055808b20f135be7968d6f1cfd3f0674489e71dc13cc615a829f1dc23a548b08fc09adf35bc798516b8d1a3e728b3c46f02e219ba8b0d30928ad1c5e38787150e2e0bd24b1c59312c52c5e58b828ca2bf435441a86f8a2b30dcc2238ddf8df224ee2c984291bbd22c62c99241127622c28abd59b12ee19ba8aac409082a466a6dbc4dd29c236da2cdc59b24c544ae0b28163127125be0fd891d0d6a077467381fb03f2272c48e801d003e25ba567c209203d12de2ab84b695832b045674dc1899e5302560cdc1062a0c2456050b79e0e101c77a4f578d023c7a490c5870b0a41e2341c72b2ada1cac341429b92420acc14d8f5692433dfc14c90b68dab248489590ce827f04fc36a4d5f85c21bc2688c2dd00d504fe05d80b305ba04fa4a5cd111abd025e04b894aa19f24848674d4f88520662688cd11053a353a86fc66921bd277604789dc9927105401e8c92a29f026420151478ca64bc489d9132a21714d401e921b242a487276bc3f700590b7e0c882de9da702640cc4ecb9d963b4c209841522153b4e76b84111da527d64fa81772cf93b668de8ed9223a105c88c4f5585420ae47aa513b8e1e15ba4c6c5f90b6e263287cc2632af52ece31f864f05b517b62f68bb301822c62765d0fd21f2105c765513380320b8497851318a6e48b40ea512fa24e02f2895c22505b5449e04a82270b414486024931c9bf714d46fd83a4922f08dc167433580320dbc48b870f066a187c1a450c1803e430287fc1090519057609782f5090e1c540ae918ea1eb3bcc86683dca1df04bc9ee96b703fd1e7e204879e85932c6c5ae8b6705922daa86fc70f0cce0cd2593cb2705e2122459540d181a24dda86dc92305b543562f080d304b9433e9dd82da937326e41ee50cd8e3a159433c50c1803a05844ab42f98ce20be285fd5b5259d429e29a910ca10b24cc2384079a7ba01e2171c9a10e1e0b8a831c18b04b9417608482908c6f517423646318c6e14143185055a6160f7203cc8352afe01e22b5d207106a11fc240856b2afd0436086834c933326647ee504d82120a3a825d4e124a541260b8846ca07f0ebc614503d88de1294238503bac520e0caee8c7ea0731af41a4503581fa03fc86a4f018bfa3b7c780826aa0670a8c8555031a982409a817d1fb047d40ae86d8fa30546405a814d3b51ffa511477a8f872e36022c8ad4c378e22097260fc01121892e6661b8b991882206460f50278a3a4b5c45c501d8b8e171454b452b8a562aa27aec5b91eb919be8f0866e8a5714ac56a501b9dd63fba808d61915c1402e674911f1ee241dca859112a013444c7b890771db222644c087ae9ffb3a240ea4ffb8dce1b844e44fd784ba1784af24fd5adfe1d2449b4d5d83123572254c471095211ba7e9c2b50f55275638a89d49bb3144c9914109821237624ddc9bb05c13f26387953e9f7f19b434c49b5936a26de4db840f082a3e027cec9371f393ef6aef861b162f04340848b17051512a6254845e9f731d843768d909f6f11c426a8cc51dd9165e2cb859b12320b627dac047263a4d7c2a7869e9e133c24aa94d358e7634d27cec6472dfd26c62cb89b09113572c4444f939b225bfa7c6c925138d350e09283391a8527964f2846e8b3316742cc89aa9dbf144ca4a45f18d263b7a243c5f1090d3e0e26b816e9d13010c7444f758e024ea27b6c73f0d3127261b889c89ed312d426e4893824a006a25ac159096a0284449488991121c727aec5bf1a853d6eae5840107fe1aec4d54f3b8e7e111a79cc5b90ce2562c4994f17867e52841484eef84423bba33ac67526f53c469da89e7807a279a744c03b007e3a226a8c1531aa13c3e38787070d313c2ea6096fb28ed3c269148cda9213147c4844f0393f2246243dc76f10f53c0600c96e51dff1be42234d438e6a350a77dc1c302225174111802c9de31b0448e4eef83e60b6a662c52519893bb6238846f0992117a775ceeb056a0a747b04eeba1660a8c7bd4ee19fa23cac14f8fe69d4311d474ecd010f0110166749168872f10141cb8ce92be657c2202ce9d080a3ff42068e9a880b10142048ea09d3b3a747fb841320153b7e34689370b153b7623782cd022220e422f4d5d8302059a442c665110922ce09688b290af0a8442b41018032040223ec56908f9246e384891a8c3b189430e49e18a6e)) (q (ReplayFast.packedGroup 6 0x11c448984c909ae08e411d85a3116e240421a94e50d6e09be674826f20ad24062958bdb04be10d41ee85eb17062f4c1d6890110e903d60768067047208ec23884d7099203d453e89bb086a53924ddc9bb137b1adc75149bb856e374c8ba496b9ba63e2a489c4fd2ade050207ac06702b603b42388cc51dbe01ec07a48739cf6081483440f589fa08e407a93588d6f26f47ff40f584be2efc4e480e91a9e244c1508fd881db08e403d80f502b611e407640f598da344a076c06701da01ec11c80f50d1a1cfc35b8d131f391ade346873f18da3e7207ac06701da1cfc11882391e1e566c34c96a1124a199c76e80ed1e1e019c39f959b124a51041188bd7127a19ec11c823b130213bc4dd896b238a03d43fb8831092103b60ad836302b608e466280ed10e64f922b5c56b0d6d03b611c80ed10e70a4c4c040ed80ce056c03d8239047621cc12f898126fe132476f89c92c6203b421a94e51ade591a4e4cbbf03f526067f78ce9223521ce033807b07870cac0d7932c81f310d482a40edac6203b45b0862b16c503b61a7898080ff55ec0fc856700c210ca033c3c3064e0f0c0ad807b13922c1407c8edf198a019c23c81930281019e21c8265003208c411c823b07ba019ca1985f080cf03b407c801900fe0c040338c871cc60ddca7084dd117e21cc152d2391645019ea208f0f0642019c074819906920a9404e90c8854b0a942958cb11b1d2c161e181eb1609321eb188a74981f0d5453c4b8795e20d5456342a5ac620a9453e4b05939208c45c849c98786056c03d81dd19ce11e4415c3dd064220d2152d647238a26ec204882b054a42b2449c42d086521ceb2996310f3e14ac73194e116090f0e0ad83c306c63b7c07c843900f6174e2e983dc8f3f0ddcb1843c382b60d8c1e1466398fe31ac6088c0f12ba077c5c345e392ba1c943978c82885b033433143c380f60f742f1836d070a0f0c2c8879f0ec2111c21683bf10e51e7e1e187110bc60e1c1b6815b08e20c8c4e843c38bc60e1c1b6807b07ba056c662844707860efc3cf4873956a27e23cfc31d21e9178e03d83dd02b608c43a4826b06e6178c5c88edf262207f4ab789a51faa1c7495e862d937e13722f1c26b06e6056c3a484710a8e178c3878fd48bc709ac1b9807b07ba00641188b91262227244d2893682b726cc0ad4333a08e0814723415b82b6006439a864710e6224c2dc85bf0462178c00c832103d60ccc5c845e38032056c39a864710e6006c30284e910a2133c449867b0b721b0c03d82390476035c130843929ca178c48c8087190e18b43cf4333a8ce4b3c12b83329adf374c88d48ef8ed223ba0adc9b31ade1b9c37080190b722ecc48e807b0462397c5c88e9902b5397e3298eae9adf26cc6b74d9da4722baa6b7c4710dd61b941188d6f1b3a4afc974892321aa0db421c826a9adf35bc223826104ca397c1954d9d9ade01ec6ce8eaf84ca3a5607c80ed06564aec4af4d9d88e21bac37285b90b7e01ec00c82311b3a0f740ad836d0856276c00d4d6fab2a11c437586e50b7216fc03d82311ade3a5495f92e917223a661b689229d2b00641918d9c9adf1bac00c8231047203e4ac58d6f2866506c4f98edc9d033a049424e7f97d62a1263bc70b0add0e663848398982f0e240a048e991d20caa607cc0f182e199463b4b198b8e171458c4dbd923a006a6a7d63112264092694d4611a9d32c6b1888b7122626f44dd858f0542377a415c82b1dd118b6aa585390c591e7e6738dbd196233843cf8d289cbf0dc403d80190b7e16e437286eb0ce21c74b25952d07b9389615a82b71f15377e7179037040a3f426cec3dd13922e42689c0871ba6344a6b7c3710b7e3ce261bc0a1026d07be02a81ee97fb02247574be3840a389225bcedf28b612da5c8c26b21aa111a4e4c83503fa27224ddcfe721560a9488f434383320d0c82649819fe64e6c88f49438e2226ea49dcef124c9244e14e82b721d123fe144893d05160424217939691db3fb46e991189163457c13547ddad8e481c19541e9825e120c38481e88f8708148d592fb20c118763e78bf28503006414083470672418a065d4870195184635a893c8b1f400c72f820520b5056e0ad83dc83d31c3c38a82f482b70f0422340e9851a04a40a040cb83f6272c5f1891c80f70064118807b01d204ec0ad84630ec207a47dc83190f8a0b0407b826b204e062c02d80cb10be270a0f4c32103d60c9c5fe861082b701ec4d980e90a8e08c411c823b2d7e07a49bf8293058203dc1ed826b28b60e5c3e140e980f608c411c813b027a26cc2378edf198a056c18c87c51dba0b3422c858f01d224ea2c7d2d704d6020403e8229019e30da0adc07b08e2132426b846f136604f409d8231047208ec040807d0106163c135824102b60c84458866f07a610d43ee94e515520ddc30e48b1803208c411d961d2a124a14067802d116242ea0adc0830b1e09ac120807b136611c426484d708de04ec118823904760cac21a817122ce53941e983db11c61f747db80fb06ee18740ad458f810601ec23884d70472097c18e81eb22ce163a3eec349068e33b40ab88ff13f11876805964682bf3ccc15c902482b7452c88d8b91118e3ca207ac15f11d9031e9cb89f280f71f744c0831906e2006413080f501d204ec19080c700f6151c0ad86ed1b22544c6ec86711225) (q (ReplayFast.packedGroup 6 0x26348838dd927ca2744502817d030a22a40c3894b164d006e1bc823100321a747c986e10dce2d8c2df801b123a2e422dfc6e704d60dcc2df469d86f2191c1bc8547047608c400c945b155a0de4662814507a63c022dfc61704ae2e421bcc5fd003205d44b0874106f216e42df869c86f305d44b0874124be060c9558cc50d3e15eca2d837892c305d400c89610b7216fc39a869c92c305d434f857b28b6258413596bf07a23bfa4b0c175047608c400c869f2cf225840a28895155a27ac040807d1ed12c865908b3106a62c8a316c62d09012c0e56e84bb15b52abe7bc8fed054642c2243c63f0dc21b9c6de4457890e115a2b9d4630ae528ee04d8f1684b7018412d49bd8ce626f22f1c4ef0bc5268e1b68d3492e3155c4b84985838a268a36dc0950db51b5e1ab86d692c7006469e493380fa261246ccb09161e12f4581462d8312064461b410d851a043414542fb82d6053c0aa845e85bf0b7c17d437980320de431646c992c63b4c364471780fa04020bac1750e2e18dc46c817512661c5c03385492c0a5c2411d8343132926664cc898f856228ec4c78f2894770ab41558f36933326647548fe505723c9a499c19302e91c5e0ba80190476068c09f92f327f21bae04085c180fa00b2243c7090e2d065e0cf8a3a832708ec1cb417582ea2abc243819307560e144994193955e152424385c10b225814b848363198a3b7c0cb823902ea097c0c98c0f14ea46ec37583d9248d303e1ec899526623882243c1750326121cb3b4aaf955e019c11d823102ea064c00c81ad028a050c0408d4107112abe033967702e9065e0c98aaf090e33140ba83171dbe0e1c03385490b82581411c819705992abe11c82ce9237303c545462d888e0bce1e8843282eb08e40c98175155e111c8dd891b0e923b7c1678019046209ac86a83730bc20bcc9cc897685e70dcc8dd87491dbe0bcc4d1871d0a9218b42384aaf9236064c0ba82cf05e20d8c0ba89a704620ddc731852b29c229d45578dfd1eed246e135819302ea16fc2dc823106e6051422385e121aa0f6448d90849eef48e45534f5f9fba33a48764f39833e284a798ce5909762c0a158c2af05520ac47bf429b853656b2788c7092c191bae14689970515064e4d98cc51dbe06bc0c9836d25564dfc5df80670a920f64a0d86ea832718dc4d98363035e33147888145010253a400c81430322064c09682dd21fe46ec6768377134e0bc2788c2390c6e0b3a36fcac515b62b5c56c86df15bd350e1ec8144955b4bac0a280810711121e11c848693b3042414444878c6e0c7431b89d904be08c40d6873b0b720db400c80670a922ab46a1812f28360f3c2434d4392de0f5c50e4aad8cde0f6447f92bb259128761788ab114ea0f645568d2093b30c8c31b49bd878a11fa4ced607143918de03383ab0c6e05d40d78933ae1208c411d801907b2305a375c67913791b963758ae28c6f26cc0ba45cb9ef244d47f68e4f209e0e4c07f85ca82eb019c0ba97090796116e22386f904d5065eb8482310b220f2c4ca818b0322065c1a6893728ba27620bac17504d5100e5578aa8873348e44ce417586e616e4118823904760064033854906020f6422383d707962e442f08d430dca0e6431b950906564f6c09681f305b6100c0b7866f02820bc40cd845b12663c440ba8bd597b212245ea4f11a2862ac4557c4bb155d24ce3379305159a0ebc5dd463797220f6482182cd25764b2431b46e58a9224cc17786e506552f1e40d80bc97072a145448489150101fe41a86f900fd27ce5c191408dd712fc56d46e583ba339c37286eb126624744f982f50cf12eee5dd952f178d224e00c83cb1126111a12dc25b03f126561e5899488f311e41954ef186e250e2757c01718734ff428f94b497372e6c9e28c3892d3006445389a912d13a667b882bb223d38161b782888ae700646b585729adf43049324d4f8f160462298c53127b502de05b828a9a270a24311834c9a231af41a54cb18dc2278a636cd1100592ab62448aac97a72e0c8a08fa9053e4382568cb0f06aa2b425c1cb8305720a9c8574b839ebe0a847bb4b81802a076a5b1c6ed25c12c1677291d1223529e639f89d693933fac6749116937b13ec49b85c0842b0cbc10a49518a3e53ac4a849bb806e0104702417597b628f45e1817517b1244e0598901817600b2467c0b30176233a100c2e70401233e0d1875881eb331476f80f4917b2e045e146b78b762b52338c35114f111e633888e88807006c1708626872f136c0b743438316060c0b342ff82e211ba0adcd9d1cd903b6b0e82fe80f75384676840280cf056c03380ed00f507be17482eb0686063c0cc40f58be24f92076c479088652ba03dc0ed00ce056c03d873f282203d4326916b06da0dbc1bb40f580ce01ec076815b04620c9c39f86990cda566c787944128222f5c0f5837680f708e411d807b01ea08c40ad806701da3e4c02782c11f06151c00c85a32dfe516c8fc81ef09fa305a137c729117a1a120f7d37f161a17ac1cb88770fda110c50a8af1158e084456a40f581ea0c8c033823100f603d411d8471047213247c18293086a110c1ee94e504d6090435b826f14fa233c4de8ce920ae421c0f78ef484df09bc812900d2d723f2c7ff88990f4e598235bd043106903d607a806708e2135c53a807b02b6019c0768edf01ea) (ReplayFast.packedGroup 6 0x40441eb91428a5b13bc041854d04d2376446e40af80ee13bc041938103564aec4af814102523b6c1d5846708ca153425b80af0526193416281cd09e21f0a057c083270206ac95d895f028204a476d85690652076c32b82f10a5a49448158759015e23622b4c083257615a40d292bb0b6e4944a0a865706ee1a5489e456981064e040d592bb12be0cac34a91aa896f020c3238e5e80ef06ac041814102564aeca0d83ab0602119c232854d0c5209a433180770912248419182c5039a00643ac8aff003212dc27785b70e5619ec2778569252e068449449218a9a119423380830756198c03b867b09de4aec0d5941b286609a432b8dd90a5a49443ac80af0b6e237699281db0192594c5c140778cf613bc9c081ab2576257c0a081291db650cc13480d711ba0c8c32b8dd9264a076c296925101921d6469080af0b6e40ac03b48dd89de4e040d592bb12be05040948edb025609a446e8293058a073400c8759124216dc25bc4b7182a253604a809f047d248633d87c384d2035c73790170f8601da46ec67b1d29198e33d80831cbd01de7d18e6f202e40d446e80768b5b13bc5818ad4815f02bc9b645699096213444388712d221a122a3c65d1499129e5b98b5d0b522dda109c663174505d60c88113085904e62fa8964821f006c0ba873702ee0ec4133846f086e084c13186010bea3bc44ed8963065604e422f8023003e043c06a895f027a0f742a38569079105d6133846f08e21104109801b0032180430185f51de216b426e8ab902ea129c11b822f28c61c742a994e10b42269486f928508f116b6109860104ce3bc430185f513b6098c23784370b5a4d2c73381a30046007c06a810a8b5b11c42688ef113b611bc195896903460f4c03e93dd139a399a0bac6011de217d43018471097211bc22085e50602137455c93f708aa129c38e81751f7e05c4b7d837713f626e407a9157045a24842d686e1a23e42ac1538f7089eb27cc27a417586020cac16882eb2df60ddc0ba89fb13e619bc11689b90dc2253462e959918bd26e64ff839492d3068cb8393810ba62ad428f8e6692a32f5417847178bfe26c230ec055040a343a23dca5308f628da2d7d60315c5151e1ee94eb13722544ad3447b83be28ba1afc6f12276357a109c46f08e2084c00d80190882180430185f50aa60c6423d80a3045e16544f482cd1dba587449792ef06be054c867447b8632098c109801b08f6068c5e793f9059a28ec11f447b84c6180400d82130aa617d43018437088211c4237835f08f5124e4da8ea519d23a247fe8ef50f321e2408d80fd183d11ee18c832708de006c166823f2c3a517c4fc861d07ba04f403e808112d1084e300846f08e2075c0ec801b088210dc11b86030e2e0d7c10989f515850d7e977845522661372109c263003610dc18c81d7046e1c5c193822d04ce110423884b9057e0c0423d964f06be39b491c8c5d18122e7462a8a630e5a084c93985ce86bf11041498e8b06be0e7c3f887f523e621842a384dd1b6e124c8948d2d20f5151e2f286c30b5e46b223dc263003610dc301831903ae08dc38b8327045a099c2208471057e0a4c180847b072a26d44ff85470de227e407d89770b124bda2a3c4b9178a0d1c2a34717a7a2068c38b45478a8e363a2c6c58d1d2526f691c8e6c8a8f151c4ce498da112022477b494d8b120e7c2d687f10b0e1ef4840906b129a3d224bbc9772235262601e8df0930b38f42088e3892ef45d4861908710ae45ca461c411080e3e5231dce5d1cae103c6fc4131a7ba18ea076c3710e3a27e409880ec8bf7230c26085fa92cb38144bb49618bc2111a4a5cce91f0d24a65708add09122b6245fc46f099e00a4b0e845e8c3b24a486645f38be6187245dc4df09c6139463147cf93ca11c23a0c07d0eb11b9e531848914c11b86577848915cd09c616982708d3b1c2463b46798a52270a316cc3d097e30b22fdc8c30976310a2f9c8bb0f9e12ec5f64197832e2f2a2f8cbe9151516fe23181128b6f22fc5758b0b097e2c0206dc19d26ca036a2b5c34719da25922a4c1fb0ace1b0475a4547ac3e4044244819f0e5613dc423885324e21fb49878ad7172a173c60044f1a7c22c3a243c4c115610dfe0cf8e5882eb2c1407acbc326762f6200dc01b047608c400c854706da099c1c380670a9205d42b583ab08ca03d418b86430ca65bfc76f945b126e19e41e5862c81eb151c00d826700ce05d4233937f047605bc23283ab070e15ac1c2836d003203d42dc84870c7e2ecc4de801901ea32c437085b900ce18a42a4839d060208e411d82310b460f64223837f1ff61c740868a1d0cb2305c3ac83df23fe16dc69096530b7e13c4583826f161113c60cf84f10be212241378afe8be33cc457745bf943209bc50d45b78b6e39fc53e45b7970640aa2b5c36d22d505d62a3826703d605d22a3c5fd0b6e006c11d82310032019c13583ab08ca151c3298647154a0caa2a3c3730a8e331476f960528b603d42f8838905820c640c2856b25ae1d747ea45b7803617f431b401b803608e411d8231059e0b1c32686530bfa0514040854700325bfc76f960528b62ab41c48143030606b41358749204e261412e4379959e39d20c2c25d131225620bec3db0289006e1bc801b04ce07acb3b8f9280370de42a382390032006c2fd82630b7a16dc2f985f90882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x469a0a4c9df0291149e9e79204813b0274200437986f244221c4c04f071103de12b89c4809b03dc02680b90a4d15a63f091028a5b0a9c8a54527a7a2013227ad01b130113ce18e937d0e12497a274c58922ea14cc8b944b79cfa0ae470944b5896a3e2219fc33f13b108d62038234896b0ae48bb44b18a6616c490a920c809b03cc0264493a0663f9a243caa9090e2ada201c40712a1013607b804d02890b5e1019056809b03dc02641ab9dd6209480d41a581fa531204fc09f216e03d68aa840f22b5020e274899e809b01340d58269010610e4221840307ba09940a0812b02524e04a0d81bf01ea0c9c162890908e211bc4fc845f045a075c26784a5096903d62a28141025a04a495d9433283606fc18081a5065608e40ed867b05ae344434a868f0d2e15d400a802f06ee11c444484b906ca13d407a86e10a4e48e456a440384ca020c0d581410872506c09583c90a26147c28e81bf07a20134094826901ae019c1168403058a075c2378389083340f422f4403828204b409492bb2836069419581db068e0b5c00a837708020d948a48ee52236394483f853517f90d964fe90f6858714e43a942499d723c7c42b8ec28427427478e8faf236e439c01c965c818f02d477a8f1d08223c6205ac0b522e6104c8d940b5882e10548b7409f85862032041c301009a06ac13480d7009e0504a0d9433257604a4096806704c209944e5836505260c9c00c823f04261d6404f82230872110c05a8749018e0a44166862901060f441248b0d2022587c80e87290bde21bc43b88870fda1a1c342930f2bb1092605889fd19e22824124861d208d020e6b296311a42124c58690112c3e020c4024365835605040969433257609844e5826504d2013403381292836013c180832b003208fc3ac820f013e088c11382d706ee10e422180b113fa280cb1886950f9e1d5a16bc64713f2267a164c3f70a41084e32982cd117e11c20d2c141025a00a4074415b8d2a3c0a058cff1223a394c47a9052815f06340c581091db5013607b814501ee013405c93d1009902b65e6923917dd020e24481e718a101de2018ab0809b0f5c07b938103564aec4af81410252006409580b104ca013413081f900ee4e0495d895f06563c3cacd92b3003205040949433015a08c47ae80c9069a020a056d3812576257c1958f0f256600640a09433047e267c056822307560b72056c9d901070ddc3378c86809b0f5c193829301ee4e040d581410252006409580b12576257c13081f904ca506c1808077073a09a404181c70aa2013415f8239045a1d641a38389010a0f7c21c83cb0886069405696732b16133c25c835f07fa1c7c2c080af02b60b2457589bd04250b2645d82c913e2106455f836505ad106661a8c0312222e5a1b2c365157e197457b85c5122247dc5c786ad17410b5e63589111745084e84a91af10ae43720add1ad02b610644088815102e21d410982c9a4721b7c5cc42138bd631ac9e28ba2815f3b948a4913d059200441099239173202bcabe4213815e31ac5d18911182102be2d390511ef6452c8918039015d02b613480ad161a587c80e85ef10de21d443b87a5103a20543f6820b261e3ab42dd8b9b0b521062056c26901ae3b948a4913d04263dec8a585330159084e10982c99cda48e46048c5512222e72109c213247224a2109c2130b5225ca109c21318461aac64041a5816a59cc26784b914fa2a1c542923905ad02d66c78b83016a44fa041c1ab028204a400c812b01624e0413282612576257ca0d943300ee09a416683a9075610e42218759010608c41c481a529ca5c24ad98290810702141668019016237cc14981f904d2035c11f820f1df647ec111846d052212e428f8605018e25c43a486c3059222dcb268083204a4034299863510f602a2164ca03059248e45a882d7966a2cf45cc8b49169a2d2c33282d6834b00645fd92c925b23b7c16d40c99a2603a205ac4a71bce280441d85a916a102be07e84f28107488c487896d0f325624477905e80ef01dc07b814480ef119c0d5808325760504094812b00ee4db400c80b480ef119c25b81ab01064aec1d5846504d201dc25984b10d765c2405782c50f8502be13497090a9a076c21c9263205d01de2338443096e01dc041938103564aec4af814102523b6c09583ab08ca09a42db80af0526193419182c50e9200643ac808519da0984b0f893b0b9502be25b8467088616dc03b8083270206ac95d895f028204a476d94330756153413481a506524c940ed8dd91f260324b2980ae834b12dc23384430b6e01dc041938103564aec4af814102523b6ca1983ab0a9a09a419581db0d2a1a4c3468f9d0cc602be59584a720423eb415190e480ef020c95d8467034a12dc057807701064aec1d5846708ca15340d582690ad2505425897090a5a22740ed87c3803225343ac452d84d25c242778083270206ac95d895f028204a476d941b286613c4296829306460b1400c90110eb245147f690b1226a3de404a810725163b8a2b4c4b7015e01dc277808307560c04233854d0c5209a42db8569113a0ca434a81db0cc61f0c5b68b2d16a253c45bd47c3ac924a5c42987ed14ea2a2ca128a7a8cc74e040d592bb12be050409589552ca515a627785b701064e040d592bb12be05040948edb283650cc296832300321d6427785b719da) (ReplayFast.packedGroup 6 0x4ddc00f957b0ac607ec684857f00f20c7c13583d70152056a09ac5a312e63cdc4be83db1c2a00d42b181fb05ce070438889330afe04d413583d70153035c9bb801d137a1fec07984390eea3a44ae580a91f3524ce2a18f8b0b463cdc4be83db1c2a00d449941c18b4625cc79b897d07b6385401a856303f60b9c68481c10a863e2c499c9bd0ff61e6c7bf91e10f55085e2d183db1c2a3424120824f04ae27147a9858712663a4411b8f37006a25f410b91ed0f22075414981c110ee19ba0e0c563038215fc35e89189267028c1ed944f0f5e1fe41eb8f8b0a6a105449949c5849e3d4c12b82411a1217fc4aa89c5049e3d4c748808904823dfc10a87af0ff23a44130801b1f660f5c8dc8f8a938b0f6c70a82371e6e00d4548823b1f6625f42c381d5251e085a2ffc2e729aa556c00f892f0d2e17fc97d47178e2e165a4e1c97d1f6200d43cc87f907ae26f61d28f8a92430824a3d41d7924210540eb468b83ba339ca31806100ca266a2edc5db0d150be697d82d905f126e62088c20932f27549c5448393a6120a4b8c04d04d524e6a568de2867b053419e4901abea099c4ae48cf8a6a25c22e0c019119d0d2e02696f0831b01340d1861d00324bcc0489411029e119c05d951105ba06344cd8447009a0ca41a5414f834600645e793f90dd64aea048c1a3003205ac0b792bb0122053c02285c08c3b00640d18143028a020497982dc8aeb18745ec439ba1aa08bc6ae434b81a609aa0bac1a300320dbc0a9934902ea0d2c1438141126a050c02e857d0af61af42ba80811232265c067802d085a229c9cb8dd48697068c193834a82eb068c0ba834b82860a1e0d18019263e4bcc05d82dc82eb0a1c02681a3137204ec49a815300324c7c9799221017605ac1a5805b1e1e118c0ba4287834626e40a9836f00ba00641cd8287263e4bcc480439b8346054c0b389391e1e0e6a49cc1a302a626e40269349064e0a34194816702d6008c09d893506de01744de810d1ae6270c49c8263009a55d24e1c437116126f61b78341043a26ac217805a918323045bb84bf16b9230625d88c09373068c00c88cf263d268605180de8c3f2f8c81641ef8c3e07ba4c0c99905e1243e4b392c88e7307fc28f905c80a3002c02882190482499234dc3d708e119263878709123a1ce22deca1f16562cb4a958b108a371c24175896487df0f849ab92691b9d079e0f382e3809a28520f3cad50b7a2bb417181e713722baa171c0d700362b5406b83ef13022bc44d0851b05c50fbe4c08af11342192400d96711192270c1f745bd95aa26844c08af10b7a26f45778649133e59c448788c90d36270e25c8f6d060236724decad5033a26843968263152a29f418a83830fd61f8c4279271086e11045728aeb0b9e50246b38489157a0774b528ae6921f00643248d788a372b5406b89a113022bc400d851b15da26e4575890f03cd146e06b89a100362b540ce830113022bc428d8aef0e5a0e0c3f387eb0632221c4278abd0cba1a1431484410dee2bac25c84f6937326044d98af083cf2bbc02681a113022bc453e831503ce0ebc91c8ae515ce12e400d93d5274d268656a8ac706a22aa24c4c26317252606af38ad492e7158c93280130a8a4c74a9c92fa8d230a6447e45918b221a424b8c41123d501ce02b807292ab43a44aa89691fb625b63378ce883af25343fa921c804b06fc0ec81d7043e00947774969847208dc8758ec7002225a486385350b0602244b64969a56625a456990c692db08b483949699eca43ac1498535040d25561eb90c6929b0224b87493b94ea0d5c53d4933a43a22844c44921808200f474849119eaa42a47b747d7884a0f72345c6b1272915e605c912a8a4747b43eb443d887a1366026801a887b00642bc83970176119c96d81a312664af217dc22f180d069e1cb823b087a0e5c05c8579295e538c0d380190d161cd4223852309b21c720d3c43d07ae0e5c05c8579295e150400c82d9121254b42bf92fb11ea157c2b080bb003202ccad281a705f611aa0d3c0b90306069c468c22f11a1232638488c89033006440c490f8032148c4d048f58dd21b8c30b90da91df1cb434246759c4a19d221ec4db087923762de8578887b16f439b8019087a1bd20c6c18d0b2a028c5e745d58baa593a461d6b311863e142058f80917f110c00d403b80764cccaaa489da8ae4f4cb8a48899c7a38b43678e3e90f73f84340902483df07bc58b48778a2e144ca7f410f84d2043a41dc60d01fa4e4a3c6c5c50f1903869aa87eb0efa2074abc80e0904b2094397958e904b2dcc3948b749033148c4cf48118b0e086a406c8cd1d9d201674489e68f9f36e46868cc88f87194c0bb470b8e1634c23abca8515022a2c22a88d28bbb132422a85dd09fe1c3cacb40d5854e557a02dc05b01a90f1e1e384848ea7062c0ba473985de07ea36fc5fd00cd1aee1d5804e8bab1754347cb3f16ce2c6c40c8b6a8bab4ef459e8b15169217545a646879f8e37ea308c7350bde18444cf46759d323f9a09bc47108de2ad4268899b026e117a331cb87155118ee6fa80111c790d7e2f7835e8c3b4e7c5e145ef8e161c4437845cb872a0d9415c89b48b4f04a40a142f785ee19d49c5459d8d6a1ce437843c9806250341e443459ac218ea0c7d2ff0d11026e04d818f0b3a0d122c4c587096116068d28f0d082e)) (q (ReplayFast.packedGroup 6 0xa4c1f183d71f1214e4b3080372c6e1fc43fb867d0cfe1ff442a886907720eec31a85c908ee1a9c1d1885901862074210823707d23a3c3a580d902064b9a1f1cf911efa0f8c1eb8f8887c701641c780790c1a06f47d385392cc2235c3f887f71f421ff442a886907720f8c31a841f1f321b441fe84a51f5916c616280790526184c36785b10dea1c6c390c5330c6a4c648dc471b846e0b1403c8613057e3a1442b8e828deb1bd438d8613058a01e411688571e951c6e16280790c26215c1eb822d1e9d1bd615f86f48b6308dc16280790c261b3c29982bf0a1e183474280110b6221943fc91b90deb3d641eb8f608c2708dc30946d387b63dea309c6130cef3dc41eb8f7a8ab30e3c2ac46139d0e08b47a482c500f2022429984150b0516967098e3d1cfa238472e42ed85da272a2c0d2710f9248f2291c3710cee247a288c51f04fa07fa228c2db05c224dc37a43b381fa00420d4c5811e1a114476181a90766119c7468f1f2aee3c4c2888efd079e148c6ff45118a66041c0de83932a36235c23a88271046207c75894cd0f1621e4168923b2c6637fc2d28ded0a211146228861307670ecc8f3461388ce3c7c3678ee488a311443ff452393a23b92228c5811e1a148c75183b308ce3a3478f8f1301fe14cc305847508a2207c43c96330566277c76a43b38b02168c1ec8dff08da3a3401983b28b03148c751846108ca3a3478c8f1f0d9a14cc1ec8dff006616044ef81448b033c7c7468ec32aee20ea291ce8d007e0f2c77e85370b460ecc78f82bb112e1e443cb87950ffa21a4430890f1e1a118478c8f130d9a4894318850f0a1a1824303867f0b560f2c77e8cd519b247dc2e2840b07b237fa205c05707710ece23384651e3216041ec8f1301fe11d46ff89d310b906a630686131e3e119478640f581ea101c1d9852303520f967c382b5223506a607a84070a460ecc1f29175035214dc7c3803f03aa1e643c491e501fe118c8b143e581ea101c1d985231a3e3e1a1d9c1a90a4603d41d983e508ce118403c91a908ce0f6473d83cb230a270c15a914a87cf118489b43e587ca347c29143e587960f941ec8e1087cb148c0d483b31f1e03d401a805708c23e7c30584750da61e4490f8f7a87673e940d48467235e0ecc23091a08767148c07a89c507ca182c07f82bb007e06dc1c8889707ce1e4440f874b08a20ecc1e5917c835303d420591ab0a4603d42058fab007e101c8b781a9236a11941e591a5230203fc23a8d010f02045a0d4c62908da03d42058fab080e45bc1ec80f50816148c01f89e70a6e0aec41d90e3038e39d40d4800d00aa015ca1e9065230249ec39041a981ea102c2918537081e3c6415d8e75007e279c41d90e3022218940e389f10e422b3cb29820505ce0a44117871b065a42641ad8e450352542a4f8c537057600fc67c81d293cf03d420586cf2285148e29180f50816407c205840f046e3c62369c7fd103e0edc1f0844c8a4703d420784070da6279c7ff435ba572148c1ad49e981ea101c20789e7846e3bd22c6c2b90b19279615f928493a303fc15c9471241d1b4e07a84670da611841ec83cb1c2239a47388e7b1cc203fc23a8d0110f2483c72846d381ea103c36989d1046e3cca4efc2bf2565276e079946293a3103c369846708c20f2c11b90192026409480289c305723fba4e1c0ff006611d474e811a8da73a8c1ec8461079637fc7868e8d1e263bf407f84751a021e04b86923a81eb1b4c7838417232e168c07a8f9707b2399423083cb231646446a991788da71b4c11b900d1f2e456c67482b522591b66097892b0db11b4e7cb86d30122119c230919d13864642369d1910da6119c23089c323391b4e4e8900d07b239948c88033079645e48cb86d3233a11948c580ff10ba11d44e9c1170976533c22746d3a32e168c3148233211e44b437b885705721b4c86882bf028927464e883d91cc9274601f853700960f2c8bc805701e6505c6b59463017a440404280930f26423c82f8587225a323c15a90d103aa52d417387910a3e0a444e6d1ed065a086a4e2d6d32409270e8c5912d01fe182c15c920f10f221fc40f878908a248ec23a8e65079e45e2487c799007e0aeca5c433d8d5a0cf2402c019121d13ce0d684f28a371c5428d467382525562030c06119350f1e33983c684ff0e7440240cd819a5a620abc15704fd02be0bf80ae937b06840268f3892fb0a4c8b34973a61e40ea16fd5b105bd1b5600c86d492d70dbc5eb49338e6e27d236cc04d0db101ee8fc807a8e432b3c8844705803240e20e1c1c31ddd17fe264968a827f01b409f45718146037227fc1af099213fa1b4c3690e42197438242d792762a2a10bc64b0af61a7a0ebc2d71ffd04d601c921d0ff61e2c09a8582838300e40add71b026b003c08b40799f62056c79b83db1c2a01e40ad8f37026a25aa0adc1351f1613647d98535045a3d4c11b81d71d2101e610282091e8a01e47b7413587ae3ec2054d2510ae101e603c8263038101e62b181fb05ce255403c8fb30bf208c4054815b1ea501e62b181fb05ce25549bb801d1efe18040548079026a0cbc28a822b1ea507066848257049e3d4c054832d0bfe25540adc32f1efd02a605484d91f6502a62b185a3042e07ec4b982e700f2150c7c58f3707b638544e1866f0f5501e62d189731e6e25f41ed8e15006a) (ReplayFast.packedGroup 6 0x8407e81bd04720a4c665822d1319035610983d701a90e4601980fd247653643c0832f103e423484d951b08c2424a06ac33d0492045411a80d9004208e4149822d01aa422219ec3b90229092614980d90042092408a42c58d9e0352109c23704250afe11a802104720cbc119908884ef036411a8115024600cc01080fd037a08e414984212496047484482d10f0e34dc41a915d20b20e4404580550ea1084e14980d90042045410982498a66048c01982350d9e20ea109c23504720afc162822d0425046e3d386f4822b0364091811b04ee08d401082c504920f5c019829302290926124811a822b08dc07e8ef9022a1e048f694550d4d092611b80d900420a4c11a82bf058a08b412483e9213d046e13b80d9024600cc01080fd04720b14149917702361e041e59187071e015c116823721425c4c7904277846a03640918033004203f411c82c505260e7419e92f7106e046c28285010f021ff43de8277065e4284119839523f634dc20f840b230d0cf606c8021052614d498b423584720b1411a914d067a447c06c82bf052608dc774841508ed0cf61e582c5046a03640918033004203f40de8293224a0e3c02b811b0f021d2c1eb822d046e42040448ee4846b0a4c06c802107c612c4263823522360f4429383df05260364010812307c612c411c858d098e08d401980fd037a44441c780571076332c366808929b2446419e90770a1a1462293c29301b2008409183e30962131c11a803301fa06f488983910116149c39091108a4f12c414980d90042048c1f182390b1a131c11a911301fa00cc0de8391011634cc407943b0c1a16143c785cd110235c41d691170c6a514499a8ccb0d8a19f41b480550ab514662939114898f12c411c82bf058a27ea258c23907ae45241eb80d9024600cc01080fd04720b141498533096248ec41d87810d9a19fc40f8461226e546c1e5912289630f5c89e43e384720f8c11b8ee687df08dc77243e387720f8c1eb929287c714cc06c81230066008407e829307c60f2c41d811d0d9a1e0440f913d2286448c230951b226d0f8e1dc929285871094931423581fa105446341ed8a6a08d2091c23903da048c16282bf0b4a0f5c73c4123804207b406c82c50526048c72a85330586393c366823707c637da161c12303da394409181ed058639342308e4b0aa20b1472a853300420a4c1e68e492a36235c23a881f1c3e533443c82d128a24b3c33d88f885870b140f681231caa008406c88e11c8d048e01081ed01b20a4c091860d0a661b3c161823707de0f8c6fc43ef8d9e14cc1f183d71bfd0b0e02082c281ab0cbc06a43e3807220ea091c2c503da03640108293046e380c1f4871a804307b411c80d9057e0b1414980210962048c716888907ae25542998e2f0082131c1d2931b05861fd433d850f0a32218490b8dfb19ca0f8c2f287631c65048e01083d707de036401984b1057e0b144aa90ab046e048a3b1c2d91a5d16ae08784468a1b1294a6044b184720afc01083ef07ae43121f7c2bf058a25541dcc53901b20a4c1034021857e08e487383ef07720afc162895503da036425884610796143471a85191c6e38c407f920f08ea0082286c4b10772118415f82c512aa0fbc06c89d121ad12c615f82c512aa0fbc36783b903da03641498e3b218600cc026850d1d861054258450da186356c4aa86cf0a6606fc024823320de16244f48095017a04dc5fc90d6826f059404a84a51a5e35242928136898f1b3c6fa863b0961048e36785331d82048c44e822d20d90fbe15f90b287730afc8598293057e036411c81ed058a0ee44aa43e3930a38ba1dcd0e321ce38ec86e80330a661b4410390c302320f2c3c087850f061e2486587fd108221843b1887f00ae489431880710a1e14341dc83bb09120f8c2d583ef098d035669280d48e43015c665471b845a38aa37ac32f011a2042353c22d211519fe8a191b50d9e46ca309c32f213d149e07f85268b932bec1a98ac88b63362c135458d8a6614e488e447792aa23f488f43e38d9e14cc46541ed87b208dc11683e308ee07b494982bf1d7e238406c41ed847211dc1f180d9057e16340f688e1223907b606c82bf04720f8c23b858d00720a4c0f6907723721fec3c5923683db036407e80390472013415f82c5052607b420a832302361e048f6954f0482511c4bb41ed8a66013406c803905260c8c08d87810f0a47b4430954f03da486a2c6d0ab216a1ae4835447787c6036415f829308ee14cc367858d10ae16c401c8011113916c61ed8ec28b1b1b3c2c68eb711063aca2c6c6cf0a6600e441d906d002212c6390850f096111de1f1823901b20afc23b907111c2422223bc3e30472036415f829308ee476c76280412cb911de21090c50a72081a210c03901fa18341978d1887c70afc11c80d9058a0a4c4b481bd01fa0f8c21090a11e420cbc01c811d0f0247b43de8baf1e09108607e842121163af40208dcd2371108607e83e91df2010408d853526510fa607e803928aa4e8c08e43e39dd2447c8a69081007246e4044838d0fe21fec3a5878b00010e8e42b858d22b90b0e161954a81b316c411c80d91f5d040e1168f5081b308e416280d907ae043a06cc3270b6203641ed8e1281b316c42a292fb1e8615fc2b08f9100b20e3c2aa82d9058a01e415f8f630c1a06f46838d031f4e))) (q (q (ReplayFast.packedGroup 6 0x84e134801a83f7000c4c9960883c7013452b41d18006068c4c541bf825a48620dec6b7185906ee3a184fe8363030c0608a9682b7006474f41018346040209ac02110ee076a08ac5f900061bb42a0811482470b3401082ca823f00849af4073807619da02ac535080e526444c403b80761b4c705403b80e63df429a81231d0e105445087f510c21fec3ba87f123da047c7948037007608b47a4954f243651fcb8a80c10b8e1c8c8fa824c807701cc7be853502463a1c20a88a10fea21843f887fd23da047c794838d19d633bc0dc8f7b007608b47a485872a9e486ca27971507a2078c2e386ab0e463dcc42a91f70cbe48d201dc05500e63df429a812300763a1a091c11f046e3ca208fcf7b038e01b46e9820918de3d9c2b1970b0ac6047c67482e729aa0a4c0fd801f10ee098c12b89650d2e4bea08fc1c712d901ce7bd83db07ae3dc411c8f290a7a08ec13f8e870bf2019c7b38e0b041207443cc876900360f4406b80731ee504563b083632c0a1642081c2a9052a0aac79240fd90f64062076c23f01e609aa06ad04b047d021e2eb896080df0aec685400380060f64a19403b882a51d2001c03b0462035400186df1ad1000e03780d5060222a4a4b80871aee348c02181d10f221ef400180d51aee01bc69182a9060222a4043945f1b8a047c67e40038552352c1808ce71ab6000c169832f0a1e09ca037c239007701bc06a8087007608dc69f90b9045a08dc6a58cd71aee378c6ad803d295100ee03780d5010e0dbc1b98595014600f411f94770f9e00ec0268ca9295e17946918de312723bac898403b810e0354a4b859506e60dbc051823f28ee1f3c4548d23007636c2037c0ed00de165438687130de2339c1b7837106e608dc1168cc3197e33746708cbd0d9e0cbc5a240ed810e028c1b9836f01da51dc3e7822d007a03546f180fd009a52bca4585e505264ed468d40fd810e028c1b9836f28ee1f3c06a8999295a348c6f48d770d9e4dba076c0d5010e378c20a8d4b1bd235dc367858919f903561b683730c0225c2055c6e30dd22472053c563217d02260988e8080e30084959405180424acc890805100e205bc053822d0111029e8b8911d22ee1bdc25a86d1156d022601092b300a24224890807102de447477b808726a63974055931d005e004c2a2869511f6035482c90c500aa03f414f88e72e264d72038c05100424acc04381b1045a014401092b3223a12d48bb91211dee02ac98e802f002e004c2a29353211226340388421218901c684481bb223a12d472e8c3920b20154038928501124aec9dd407180e24592044d28502e21894ad594e105d2270422f4071872603fc66540518156008498e802f002e0054890935300a232b4700822d1c52394c04480711cee029c73e84b70a7210842c18e3d1ab2146c38b9549264e39aa053c05100424d4c98e8017005e4484700822d1c52394c0388e77195a06c2038c0890826515c2c1876d0a0614e48f6821b1cfa0cb419793ef1c790146038805100424d4ca19931d002e4acc2a281bf014e1a54300965101b2496c99282d927aa158423c89a30a625452053c02100e24acc4fd8021045a01c4055931d005e040c4aa80a7214101c6091805100424d4ca1980ab263a00bc00b92b3022a08b406a914d00e2035c30080ed0bde04d42d883871aae24b209ac18b259257aa076c021045a4c7400b92b301da0f44098813506ee5384237802908bd04d6010912126a64f42076c3870c021514010931d002e146c95982ff063e0b64b28892701d90456010931d002e146c055812300424d4ca19931d002a448495985390c52081c3f08135057244e42e581152379048e028802126a650cc055931d005e44848ec822d1d76029c76280d51e42040e29c82b9040d0356010931d002e146c2a2822d01aa4fbc3ea804d0e162dfc96486a3031616c2053c0fd053e045c3a287810a06141441e40518156008498e801322421514a6a80511d8a2384790869511f50146010931d015600bc0288071820601c4005800d29ce029a081c7670eca1e1c3b796db022d01460109353263a004c01780ab0206104c20489a529aa158ca19838d002a02940918745022e140c28485390f021d2c8f6805100424c740098545045a23ec34a90a0824703f407f90e521a6436408ac7172a91040e3f787fb0f161dd40ad40ab845a008498e801301563d0c89092b31f124d4c70985451d1e3d440449377048253547b18f7d042a23ec3d786950ff2598403c40ab8042448474792b31f12341498e802f002e00540818079045a3d440448f7d022a140c0918f050f5e1dcc05584131f5a06c630080d882470cb419793ef1ec5040e010912125663e2498e8017002a14e408181159d1e3e24044820f0b06104c1e88fad022a3e4206cc545004206fc34a80d8822b34144db8d730c02165c7d39461080255241a684271f42246446b8909051e3d8a06cd32503620b6447a40d58a36186c3ea8edb27de1ba4371871d06f6278a010c33d0492045406c81230066008411c81bd01aa454ca6c82bf04ee3bda06ac1bd046a045406a86d10492084c09180d9004208e414983cd22fe08b41c841bd846a045406a86d1049203640918033004203f40de823905260eb41c78057046e0ee4116839119963c540449096877308dc0918057071e0cf412480d90066) (ReplayFast.packedGroup 6 0x138421a844129c622fc6c98bf118ce314c2d48c68820b33cc2728105086a110c2208ae509ca138457a8af90036364c20b85a91b12132c57d410589ca138426f810518ca361c22a96cd1b09041626f8aeb003210dc00584e109be2c0458385491b26105c20785a91b12109c1fa84ab16161ba413b82f51ae2153c8ee8d17056a2ac2078c4e309be03c457e84e509c610d457940f18a16139427084e301e2041421a84cd18c1041627084e309be31c445d84d3087210dc62c8c7500365ba463940f18a16127c6c440b9ad9a366a033c6a709862004b678dc2806f00dc65b40498bee12342809705105900de01b8cd1032a1fda01bc037198e01040248cd31916337ca188cba809300dc66380410016118c66696c910461fdc66c811519be14d41d240378016119466696cd19a1002e2858471009a019c01b8d8719e603c405c84d91b26002c09b8d17009208cc05e8d471ae2021404a810507461b3c15c880f101635543d88869102218c4196868113ca358a09bc067006e361c67984e309be225c3cc88330919041604a80930cbd03c601b8cf300ce00dc6c296d5103e21e426c8d93241e35c205cc03700ce13646c9853309c233cc6b886cf057202e46c28179240902e601b8067001635c467984d91b260ae40788d47058a355405d80b3017200640b18165026e04446c0802d07e61a2c03188091a7235f43a783bc81e30ae436784e509c208cc68b803f243e54843c887990f2e36148f9878910d2143408e92131b02003c08240378016019c0788477194a00dc67d83eb2686253c6e187f1094a1ff493c86a7084a367a245c0370082323223bc0f10016160c3628c9f191a019c0208cab09c6137c4a793430fee328c41884a51a5e122c93c8681192a10dc23b46c58d8a019a2c1c0670d8a13646578583008608dc64845f789ca138c26f848d105a20c43fe87f70bed0fae26c8dd719f636b4020858281e313641f58dd7001603c400c804500ce33ec02093430b06370c3668dac87d71b4c26c8d070db233dc1f588072a811b6600580f1003201142b9813708dd1b4e03384e309be29ac4a746cd826e15ca005c00b00ce331c6688cd90d8a0f6c64446c589c6137c53596608b070fac40395868a7b03bc2b9453989c2138c26f96ed18b10ef627284e30779103e20784151b01022e04584e509c2103441f853c8987139427184c28017136400585831b2600f429c8da709b2019caa58de50fe20f6c3fe86d28b0713641eb8de48017002c285c3cb07ae0f6427284e31b4632ac02b83b7100220c436f400b89ca138c28583db07a2002c6c38c9d1afa130e02b83b71002065641886d88017142c1e880670a66138426f803d0d9a105436281950fee210c0058d990da2130c21a8da1094a316a005c03d0d8a1fc43fe80670a66105427284e3076e002c2c1450b80ce14cc27284e109c6137c6c6803d0d9a14e420a86c5032a368c3f887f51b661ff443083b50a1648ac6ee84a50da210d462d46df9ba21b6627184df09191b4e3538cae8da3139427084e32dc6314229cc6cd00ce14e40ca803d09b2139427083d12a961fdc6f28db31086105426184251bba129462946cd80ce00f49a184d91b961b143f887fd0d92366c1e88dc68d931a9c33ecdc707b6328a33bcc6508aa22ea32fcd4707e636022fbd50d076d14f627084df081a1312247d6c901fe123a033cdeb0cee34ac32f8def07b60f5c1e885f71966365c6d480670a7a015c4908d6c8cef5b2c32fc67d0cee36fc1e58d970cbe34ac11b8ce3007a1b143fa84151a6e25346a646778cbe34ac33b8d970a6a0654b60467d9b5219f427284e300ae0edc400883109be12346ed46c58a6a480232fc6771b2e291c32f46a789ca138cb6243eb880e0faa32fc6771b2e197c6bd467f855e4ed233eccb307b637aa33bc3d71bd5197e7e980788a9310e400d405d82ca058c02e85488c2f06bc097895a8c230c0430e415b8176056a15fd50904ae0afa2fccfdf082a3f8a0b3c22f1aa2059a2ebc013003a1d022e9c03f28a517360ce968289af135c04845cb864e18720a8cbcf02a2053a0b4c5c102d1169695d81a30b82059a2ccc43507a20f4c2e945978c524be21c9c37b072516569ea856f08a1075e0eb90fa8b23408c10190668b1b3cd43f090148007000c36c42ed80060bb2228c00308a1036600180d8826f000c09b4589800626422bcc00320b9159600187388ab7000c4c94549800615e2298c00311e9149e001861083df000c0f7433f80060cfa07bc00301ed146600189d88a1f000c364450980061522281c0031add07a600181e889ff000c47f44c7800634a225bc00313350576001815c896b000c86644b180064132084c003021111de00185968843000c2cc440b800626c21f4c0031eb50f8e0018f8c879b000c68a433780060cda17ac00305e90ee600189ce8727000c4e34391800626aa1c7c00313950dee001895686e7000c48a40638006018a1b8c0030ac90dbe00188a686db000c49e4363800624ba19ec00312590c7e001892a8637000c30b42ff800647a2169c0031245042e001810a80bb000c02e42cd8006247a15fc00312310a56001831a84ef000c38e419980060662139c01b047d09269f384552ca908d646f8b56846320dc88c40978006025c11540e1833a171406180e111a9085614f82a100f1)) (q (ReplayFast.packedGroup 6 0x2b5418088f3066e1c542e883c727b50cde22092ef025e23cc25c93b90b6e0cdc1de86530c8e2ecc291832a878f2bbc396804d142a06741c187eb103a0eb41df8ae527220f161318a94877b1cdc08783a90ddd0ede37f8435009a285418081af025e2b94a7c838c87472bb41d183b591c60eb40268a15025e2bac1da96f715c90ed6061926c87475afc0d796c70cd604bc9a4929b02821bec230846315524d4c4be43a1871a2b94b4d839f8e621ccc576843b15d50e360ce80c311be4a6445a86fd0eee2bbc40b91f111c50e2e2208aea86d3087416890d503ba20d4a0388e315cd0d8e39680c30b990ce619a843f05950cd60bf87f285fb0b3c17842f5835a04b4a8b415b89822daa058c2f502b608bc11d860101621cf413482fd03f60f741d486990296437a17ec43705fa194493c42fd85ea08bc11d86010e7a0bf434c83a921bd0bf617a810f02b50bd60ad8267046e08bc2fa860104c60bf4058873d04d20064323831b072210dc220859b05ea02cc05d8339066a0f7219cc2f508ce024217ac01928c635ac0fd83dd009611942338c150b6e450c16b83772ca64ff42b5415b8c02536c96285f50cd208ec34f80b104d2006417a83dd008a056c897858a85eb10dc300869f29b619a496285f5047609a400c804b08ca119c1d4858b05ea44bc8939277128d0cd602d807d02760742068c4330df2034217ec60105f71934193869e85eb536c11790de858b1a8c459427b8ca616aa109c603046e0f2c1348037014617d405883d307a210dc220827b0036518c6b5826721f2084c131822f25760c64162836302460bd425c865305f658c4808961f133a57d44de81b123310bee6c78a85273e29ea17ac269006e02c41e983d1079610dc220827b0036518c6b582370bea180c13390f904260c6411792bb058a0d8c091865307a60f441e5844104f600dc1348237045e099c87c80b1086e006ca318d6b0bea180c10992bb058a0a4c131830101460bd4b18965303ce4044b0f899d2bea16ec0d885cc85eb363c8a184f108d627243ab848915090b16162834684270cac09683c90a360cf410982770d6a1afc2db84dd2ca629f416b838a858b0b04087427b87a60512124c363024502c601b8441086e0f2c1e985f50c0208ec39e826928c635ac117823704ce43e465c8963042609dc222864d0c9609241e2852129c20ddcb1880b101ea29f2124c019066a155c1bb84dd0b6e58c447642338bea09da109c40b058507fe2df8122838b00d4b1641958852016a0bcca750ce229ea0b2d21513c104de01182830455045648e926480cf136c0b782fb1036186c0e28115051e0a2c00b801f00cd045630d82c10229039612080e5067104560d193d525b6206c9eb92dd063e15e4022827b00be0bf2002c00506d1041600291f681e30014a1140b9aae2230c15a838a814b0dec0ff4067825a0742024c5fb0c5900de1e985c0801707bc3374005800a0f440058dd0800b002c0028d9e8017002c033804109c6137c24688310fee0e9429a8049006e08dc11d8d2680930124005c067000a002c0528d7d08ca02e2052c3cb07a23632045c1ad2835019e0028cf507a233fa024c4e309be29aca184005800a374403384e509c6137c024406780ce3634002c0a507b600146eb84c3195d001600284e509c2137c00d8549088619da002c0a5000a022a052c3db00ce02946c384c3193902960028535014a10441cf87f10ffa1b2429c84350da10296002800b09160e943f887fd0d4e328c2318ca6811700dc11d8dca80cf0f64005800508ca370c2618ca2800b1124045800519f60f640338ca4800b022c0028d868117138c26f808b104220bc246408b800a5b2467983d719fd001627284e109c6022c227844d000a04da045c4e509c62084411874f0fee0ed41db85012a1900de07880a5022a00dc045803d09ca13842718105089e113409bc00d0a0a526c1db41058116029408a8037007a1394271882110461d3c3fb94df076903c60528115001603c42318dc3098619f2052c10501e2029427e84fb01160e742128bc106e2166208acd9f011633d40528037086a110c00d8da72d9a10543688d9a81e3041405284e509c610d4221801b026e1b440788c50820b00dc0828179022a0fb48f987f1011600f41d04115820a05e404584e109be36bc67b84c510861fdc3f74105814a132401b808b020a102420a8dbb001604546d94105814a1394270843518a502960528195020902960ca84df014a035e0268a16814b00dc04584df032a2bac20a84e515ee240c2718afd042600f41c680d7014a059400d83bf094a341c6e58da7091e015c6f283db195d084e026819509be006c09b8aea832b05bc26896dd09be13842718c710016118c2344179811600dc20484131b5d059604580370812105400d8dba81e313942708165084a314c2ee870901e1059623f8f11090104de0458037082a104c6f0410589c2137c58040f18e0e0922045c50b02ca10e400d8d93006e142c0788105026e059421b808b02f2138426f84d109b631f42d48c7882f3138426f84d118b5022e28580f102ca0efc00c8137006e04140058d8923964abc1e384810c2a022c6c096e51b26105c29c4165826e00dc28580f1020a139426f804d18aa137c27284e118ca111c1098d93082e13446c44137806e142c078810509ca) (q (ReplayFast.packedGroup 6 0x4bbc291845717660ea408740eb81d60652077c0ef03f50aae0c482ec837306e42ac427f8556244210cc015043100e613f803887431cc41d043a38c8e0e8a0e2c19300cd010e02181c4893f151497d43898b72176a132c18b04c90d7e00c835e85f304ec1c44245848a0be204fc551013d122e1ba897286af1644886433f8a8214c2012c02100490bde09682f684f300642b5426582fe0cfa101c17b1e66080c7a0416d847645220b5cf7526d100de544803709ae2dd201bc0371511055636a813f87e64ad201bc03716fa04fc5bc815504ca097c5178b1d033e171c2da8b6082ab00dc5be8b5302aa0bc41ab87c116c1055609f804d04d62d4c5bc803716fa2d8426085a90f82236c6d58b6902a60874aa1827922be4d145e7414d89824de209fc269145e067c01b8b7d16c2123c426877b04ce2d4c255893104c62c7409f8844806f05b40d1803716de0554269816a806f4fac5a1814d0d5a13bc131825f16a606844128b61093e321491c84a116d20c041ef86f9006e22520b6c04d034605b45a9826b0bfa122c5b08b43093e4e7c1a8967505e105b658e8a2f033e099c39d8b7902da2d845b792a71159127e25d849f151112ae1808b6104ce2d4c91c84bb093f19445b7448f8e4a585a13cc15304f24882246d3d508c62322245d2d100ce34ea23fc0e52c750aa63738a648433008c049895882930f6401dc0ef03f60aa401d8ce901de518cb04808500360aa46b5857303f600ec87e809321123c6c10c8f89007e447464790c50c4a00140a4847f051e0a4409682f525d6194c231864d1b1e587c8b889050b7511fe844832d0436333c3d74149838e052448b81d5051e27343c842199f1200fc8b2920b01fe1e044c191ed0406086482c917304824dda01dc0ef003611fc157803b1f1111fe0bd82b521e50aa600280ef0ae60f6c07a403b855e0aa401d44778a1e530411f444f833a283a226c377043a08fa224c73d1e7500e67448e9b00723caa169c54505a615fa222cfc92739110e8fd859f098d10fe20b800485bf275416f443b859e269c34f8980853301ccb0082af05323f3a21cc047028910ce0a28019112a01144c3406980d25352207c87725f50d6e197835a8413071c104830119320f5c20782af00e5103e6748e468817252403943f5835a0bd44f58fbc87e701f4040896687db26f456e42ad8c26452a012c1f100490aae15682ab00f10fae17a942887931eec72183db22090f1e10983dc878b010c4dd43bd808200fc70c43b7835e506a1dac6c105a50e8e39a817687431cb43938c82871b08741a5438b807e529c03a415b91822d6c0ad8b7086f303d48d940e781ce023c5e3400b8526002c4cc4371870e1d221b4d6532ade0de2171c2b5056e01e2153c2d306e20f72121c0212639085e1c781550a110836110826a82f71eec70483db1ed505ce12b9656828f1834153962e81531ccc3928bb6804f1b8c3748276800b009c0028ad501522bac0b993bc800b099c00240a988820012013c005028e2b9c0138489071500160b9814715ce009c57680a909122bac02689b3142a2bc40028ad529ee0eda054c02715da05cc0a38ae70cb61a24446888b109e21c40548a15066e090c57540a995da05cc013814715ce196c344888f0fda02a40b988d505c505ce0bd8173157905ee013830d14f905ce0b982f515a905ce1c68026828f08340978147035a0502054c26515a9009e0548301077a2bb41d184ef15de01341908327065229f455e8aa915aa22441da87e715ce1f2c01395c707422a541b48ac681530e8c1de8aed09de2bbc53e83c515aa0ed457383c701522af4332830911221f9c3f187cb24e2501c9e6817b03ba09b454a90d5045a087456381e70a0e31ec1eb8f5e81532bbc1d183c515aa29f40268a15025a02a41878aa902e6079c99784b92a4a193434d40a995de20a41e383bd15da0e8c27783c515aa23cc98792390972085c6ca8af10b6e1f3454a81f303e202a495a808102b10e861de8aed15ca17141d18a15033e0e821e3c04d07460ef42778446878b07ac57743bd84ce0ef421b8ae4877b09a450a83a315aa2bbc53e857d077a01b41e3930f0fc649c40a28321157a173c1e243c786020c24b4e866d15790ef657780c307461bcc180830f2a4a2aa21d1caef15d606bc2208aed07462b5400293af15e10e8e1d183b7886a2b921d1c44115da013450a819d14fa1714b548abd07430c24256439f8e024da219bc4892831090e21a8dcf15c900160f58aef086a2b942e287c5155229f41898dcf10de21c412188870d8e2efc0028abc84871d1c0f58aef25be12e43e28aa90c5621b443e92c30d521324574420d95aa090c1068aef066e0e8a106cad5041a0e3618a8a7c841b1cb433d804d142a06741c187eb103a08341d683bf078e2b942118aec841b1cb40268a15033a0e0c3f488710fd6213c3f38887076e2bac09793db0ee20cdc5769337097216dc32c85eb0d0a168c2cb414784ce01f40a383d321dd051e576814715de29f403690bd157a097c1868a950b02077c3d1820c828f06b419481470d41090e53e838d06020c54577824307450e360268a1500fa01b41c68ae5274e0efc38a90ef009a28540ce838d15ca0e7c1c187eb0efa04bc1d08845017e2a5421990d50ee2530219bc44115d604bc0a2814125760c040d68ad52472) (ReplayFast.packedGroup 6 0xae626c8eca842b1b8410a895505723d6216ec5f91d2d0b362d48b8c84c316a42608b8c8457087c4ac421b8b8e03044bd41a781a60bca0adc17d01b3150434a804d01b2180497d815b034e0b04191857f2a5a118c2b0826b04360614128821f07b64aec079421b809a020442f88d10d75069e30086950a8254b434a8601264a056c34a860100320b6419f415b8d2a1504300857f0ac254b497d80d9009a00641ed815b0faa4c9419192bb270209ac91088d104ba1aec10f875918da03cc0d7845d06e20ed20adc5410c021a54a96857f0abe194c1ed92ef25f60f5c026846b25764e040ad81ad01a9056e1358b2f089503ce00c8c6d05ba044a076c8ef196a347206cc601004250dc9c0869501b2150402692fb2ca216c206cc021286e4e049e086950116099c92381ad01b25944484932513ee03564d183cc81a3030c2e2926b26e502f61de8f2a814f3b2c0024065a7aa0b32030c54500c20b3c03080d12ab6048a030c53f119217bc06885450a2e145403280a700c24ddc00e8601045603b2053c51701a2069c05380bd051d029e2a2853f1192069c0538261049e08fc9c594632d5d01862a2853f049e08fc13082630bde1bdc2a1851500c213f41ed844707a2056c4ee8ca080c316cc2a2853f049e08fc068856300c2069c05e831f033256f437b40658ac6069c12f89a326ee4b3c281801f00ca0e149e140bd8a8a14fc00b8023003e4ddca698261017a08fa068c53f076217bc6ab859d0a8a0f44068804d043503462a2853f0a2a03cc117844701aa0342124c2490655112e94288e8800706bc00144338d7a4b12217c12f2ded101e4df8bc515724e3a201cbd124722fca1f5c61d201e0fac323844b0c6d0fae32388dc873f087486a430986120382080c07d010204021b6d2391509029612a895f01490d860c593be86bb04a4089435b89b605a21a4c2c112a50d0e1c281ee8673030c2e2897a85db2a1c0d192f316be0bb4180843285db01745a8833916f60bb44578b728107191c00dc04d0032006c0414339950e0c1e26d809085db135c54342b7817248e2156c3f9088d0aa6333862685371eaca0f8f8684ff0bdca14427190061fec3ba971b001e4bda121c25f07d608b411b804704de09c408f82430f423c7c35c909e84e306b4116804724be1c24383937d04fe4c740ed8517021a25541a4910f20d2452c156827084ff08b40d685a724be1c249be870706720b2c1ec802884df0f6c8db41618a6e46da031c16100c5086e135824f04e506a60d48f1c826b008409a80131d5d06ee13f829a832721cc812415ba7020bca0a1c3150fca0e0c38196f48173050c02e814302b612e4328843d032659cc37b93d5201e00640dd804d00ce086c474832b03460e5c11b9307122602e40f886db0e6e09aa10dc4b903261bdc807806727aa10f49c58397046e0c1c0bd89ad05320a7c20890a48377050c0ad94e321462caa0adc14309ae050c328815a828701340a18a8b097e2a0c0a185f109722a2c9bf8a0b14f60674b5f81af037600dc54385a9043650ac560878d086a29fa10dca7b14ea24ec1cf86d68287050c4d98a848287136425c84ef17d60134505821b006e067c0a1845517062a0437b865b0c521a0a0a1c4d90dee1acc259817f0312050c18084d9043600dc0268a0b033e18a4b0a8a8127aa4b0210dc6b310a107ee26b800483db087c18f827282c7054400c80bb01660b740b18263086e4af40efc04d00320b7403e805b03a1058e26b8151009a006405980bb05ba09ac22380d303a201f495e414fa48a1d7c2f44133817e15c41a14119abfa07ea075d659088d037e47b812281bb00642eb405d80ba068c9798237029d017612f81a325e6053c30e85a50276024402e831d285202ec00c807d005a058c0cc806d0146136413381eb07b20f6c1e980eb085e04640f6821b09b6359407d81a3033202fc25c831d06460c041ba84d70e8a50c46e980730ff61fdc15b829d0fbe20c41c380790266118c339836d065a0d7406e87250e46257463f40dd89ae013406f826f01ba12445d281df182509be23d8f4081bf037c2a382ed04de29445378a350912077e0ef8f3e84df09bc07a82a91f490bb65368a71110a293a06fc0dd01be1de444382ed18e630343d98b9e85db196c6bf421b83da04642d283db07b20f920f6c1190b4a0f6426c83db1aca187409d81a301224bcc0a781630332017421780eb07a6107c18e94290176006403e802d01f60c8c1c3822f03da0bb410d87451e590bb600c866f08c61d4a10dc17106da16341968745080e22ac79141ed9f8a3fd4770900121063fdc7dd836d011a336c19687a9043504662d283d909b20f6c6b281a325e6187409d8091029e058c0cc80eb07a60c7405d801900fa00b407d832304ce07ac1ba8387045e04643618c0709fe0bb40f68fc51fce3f441ad8ff683db08bc97b8f351e4601cc7928f2d065e07b2176c5d300e63e1c1b087d90f55046625c84d70646013405185bd05e2359418e80fb05da04cc22b8463023233a42e98f868233359408c92f70b1a3cbc2018f2c82333cac8b48ff51ff23fdc08c8ea112a1115e6b2845700f24bdc2e98ffe88af115c42d894a88af3fbc367902285db2ed45248b890f662fda150c2ed00f201cc1508f6085db0bb485982b912a90bb614f852c83f72f341a98bbc832b))))) (q (q (q (ReplayFast.packedGroup 6 0x25d419e88b321f226cc9ee81ab025504e65578acd24722e64b0a8ad8825701dc1789143159a2eec4de961480cb17f437b80b100ca4f5400c81c525b6206c05d8267025625d447481d103ee2eca095c5fd2ce5045e2fe86b51a89031626c92a8811b0f5c037c16d21e213648a4806f011a446c08b8fef11e20314b1883dd24f613d2062c06f014605b487884d92292045c7f780c52286023488d841502ca452c89e91b9276a1fc40d587fd07a6448c2319137119a41446d2823e822f01bc046911b09b2452435c814a818b12e4062408d818a01cc04684672295031603780a309b245248a1816f087d02362309137022e228c7f7406f809a3b9403780c51dca023403984d92292446c29a8411228604ac8a584630fc244da095c0730272446a046c06f012a02346b9816d21e208dc7f78073007e558426c91490302446c117907f074e04acac093b50d86452c1498eeb07221884a899263058621dc20f91231e1241420c0c04d018a01ba046c04d00de0234062c3d9096502360b690f1011a08dc7f7911b08d608bc9da939b05263bac1a4808907a658c2046c06f009a452c0b284b308e101be039808d223608dc7f7806f08ce452c45183e680df023488d83d909b2452472892bb046e3fbc01a804d225a450c0e69463018a01bc8a540c5a286023488d913d009613648a480f5225a006423283cb226e30542349123092a11d462b408d845e08dc7f784d9229203d403980c5008244b483f808d2b02452c1d393b5025653743f8846305461c8c8f691f3226e204444c8d2d093a126c19d87d324ad03168a1907f09b2452407a912d1aea01041d387f10fea47cc43094731a5a126424b91ed011a14d42c294dd19ca204444c85c50d9603148eb810510ea21ac40e92710fa24e44126940f0c1e06e20b6c19702da060488d8073060205140b2914b23a61a44859419780e63fbc157816d03024ed488d416d80e6060488d816d082a3b9411b8fef055e10448a18535060210ec2319327226d05b60c0911b060245242fe819902da3b940cb8409225a164c3b08239087506660c0911b00e6452411c867f1fdd065e8a1818122363b940b78413000906061ec894482d3094410e84b082cb01cc1ec911b02ca05a4878807307b2446c08b8021226e0f4c1168089184905a603983d9223648343fd82b31a9d0596ac08fee822f059408b8e5107b22fd20b2c53302d1045e1f78165022e446c20a816989b2452208bc0ff223648343fd878b0066045a0b2c62900e243c44d38632829708b483f413987de25247f7412b82ca0e9a092c04d0295044e13182f6821b17f41de4103880e137204dc2ab01360662079ca49148612f452040cd8532040c0bd82b5053e3f3205bc04d088d02b66a1807106520c9c26c80b700365afc02683d707b202b4787959b2d2a05a406684d90cde09ac243844d22850336026814b083902b6026801b1a8601c41e583d707b20d2c0798141015a063405b96bf00320eac22385df0eb203342db95f0815b0f2c349868d031a18a41ec83d700e20ca419384d90602006cb5f839d009a0d2c0798487054a0da4056861908b61a941ef814b089a15d420185a906fa1c8c0cb812a81e71a342bb40b780360e4c9a480b701e60c9c82440f387ae1a7a05bd3490c9a3ef200dc39301e602dc210832700360f5c190804d0032043458b8fbd0a4a145c092959b13ae0f6453c84dd083a11240a083ab07ee584a086c10d08ce044a095c0051cb22b72089c421016e05fc1eb8f0f071a0d32086c0f3016e1084193801b07ae01c4190832909b20c0425c82890516516428c801f0a3e049409e81af296a0ddcb1882a50896480a079c421064e006c19081a302ea0e4c28c40b781e604a41ec92bd01e6119c1eb801b0e7a108419384d90d32199c1ec812906421d7421b80b70a4e137205bc421064e006c1eb8f0f064202dc8fd810c81e71cf400d842106420c9c09c401b80321084233801b0e7a13641eb80b100e20c842308f0f07960f641d583a925764e044eb811301e6089c11f411384c630aa00dc3d9089e118421083d71e1e129c038804d00324aec0958181034606bc089844707060e6c00d804d088e0f5c787846105520f2c210801909ba0ea42ec82db03ea0d2a1cdc3e30e6a13741d58ed687073c3c194832709b20c0425c866f09560d2c1cf84ba82571084193832907ae3c3c03884d9060212e402681410706111c33784ab02560d2c1cf839b0977267c3cf412b809a113c09584b38b82052a095c3d71e1e050409584a707c61cd402683cb070612cc22341618a760582259d2bb00320eac3ac80cd1b910e0e21083d700e254dc1c1444f8842129c038841d0cde0e0a20ec04d132a0e4e1ec938087071cfc0d784d70972108418084d9064e0ca41eb8f0f09560c84038839d133e0e0c29583d925760e4cb18438389ae01342598aa715660c04227872707061fac40a84d90b5210740b580a3089a09aa259c4d7156d12ae15284d714e90a961528b2a894f0f5c233959a8457008c00a822a88430f5c4d741678842059a250c979033111ee1748fbc87fb0ff41ff85151701115eaed8c4e88ab2a144698a8a8897593c17685a9094e48e45aa43bd81ea560a067c0cf0a520662083c10712190ed629b81d481970b9c1c2838701950cfe232812285e73aac82284152081) (ReplayFast.packedGroup 6 0xf641e98081253236d413d877b1cda30cc426836b00924eaa0decc2d031e30c43958127086e309c0f1819f037a01b41e992991b6a1dec736884d025e4f7427b8771065618742d641bd831e1c64002418f824e098c093857d086e309c0f18c2d033e2e4c0c78d670f6a1ee43e5877d103a4a649c8806d075a0f744718d4318520c04190940717fd063e0ee88291d59049e05b818f186210bc6148c2d03c630bc397819f05ca13e442587cb037a2e4c1828327064211345ff812704350c162288144831f0b942288c2f03c630b40cf8945031d0b9622882e51cda5c1c00242e5816e11440de8b93185a30bc39781e3033e10bc61495a3089a0b945ff8127060a13dc42587cb04350c1625c83a285cb1144190814484372d1c33283052b8e0b9460c81dd073d06f661781e3185a2ccc61785c703c60904616821b00da02dc23581bd29e911aeb838145069639b210dc21b185e078c616819f0f6e2f7425c8c27074702440decc2d09b206f42d683a31cda04bc1df8770843700140f18c2d185e2ccc10d81a3075a01b4b8382ab1cda02b41ee4451889e020403e8c2f00da30b40f1813b08a2001222dc0990b1111460e880bf0c8212e4048444f8c3a0012226c163154d063e58995910e06063a216d3a7025e0efc2468480826712e421680bb0b8204a40e8806d02650da638184ac844b249413b896b044a0da20a7c355029d077e04081de889717f449943ed89b2206204fc545013d069e2f081a684df09bc73e405189b201421abc357228d06c60d883b480931b0c024409f8a96027a155c3db0b49062e18c81a305560e3c10b818b126908ce3018232817b26f405e83ec889343544b8442183e625c21e2c3bf09690a7676a8f571e250a560468fe685172fec96c8ed084bb56241ec83bc803f0a24145801f298d03ae12b897081af00ec077865313b6000c4b880d90c8e0cac0f983bb24fa0e2205ec19d01ad026e18b825f03f1010e385842080630f1402180bc8007194c01d800312e200c407783852835000e12f8003006208bc077832b11c6191431c9381106a039412e4067853a3d62001c031000600ec075403189b2191c03380bb0166026c12f832b034600c40f882550529026e01d805d12e1016607a91ac8033006402c404d809a026a223c0190dd503ce02680f2887f006433c40cf8032033a21dc04d0f390ab602682ac827f006409f4433803210ca1f5c04d07d507b602681ec832b00640ca40eb809a03aa16fc01905bd10e6026845a82ab00640aa43f380320fca106c04d041909ee026827a885b00644894273809a09ca210c0190b29074600c81d0810f0134043441d80321142209c04d0b61104600c899688170134468405b809a016a17cc01905f1102600c8c14880f01344ca4403809a224a1fdc01908f10fde00c842c87df00644a143e7809a22c21f1c04d13510eee00c8bb282bb00640ae43b5809a26721d3c01913a90e6e00c8ba6873300645c54393803229a21c6c0190d790e0e00c89ec870300643ac437d8032155a1b5c01907f5056600c815886d30064275435f809a28421abc01907010d2600c836a852b006414a42e180320b8219ec04d14710cee0268a4886630134521402d803200b2188c04d14510b6e0268a248567013450f42a9809a282a152c04d14450a7e0268a5485330134510426b809a2832134c04d1465096e0268a26849b013452d4239809a28fa113c04d148908260268a2c8407013451b41f7809a28f20f4c04d141d07360268a30838b013452541b9809a284a0dbc04d14b906660268a5e832f01345334181809a29020b6c04d1455052e0268a58828f219c4f0406182b60182032c2c12a25016624181e8807b01bc02c83d71c8e00f470b80d90816395202cc3d7007a385c720820900ca0cc4723403d8c02016433d803d224237dc03992b31c8e4c7400b83d109b2392472991b90fe21ff40ad8e55028e38b4098814b1c3e04d421c414b9c9a233466d8e4b083e18940a54059807a44846fb92b31c8e4c7400b854507a24bec2bf89091c92387c26c855500b2394c8dc87f10ffa336c1dd841f08e6056c0a5c04d1dda111a01ecc9705260084720814b1c9a056c11b8239045a39546fb8e531c461a042c383d71c8e00f420a91b92596485c3f886070c121c8c8f681050b8e553a0a5c2391ca608dc6fb822d1c46161c64983d71c8d001e2c381b710aa1e3c3c887b1000e0ed204dc24f0c9209ac18b8385070e096c2b3809a80cb056c72a403b8c021cdc2fe843704c6052c03284b9014609a411b803b08ce35aca3183b104ce02c4220818102ee17bc10983a906be05b419e866f05e222f418a92390e5a2b345219389170906062fe873700ca00ec21b821307b202c423382670762098c25c81450602593c0bb88c927b61a3c1cc85d4807710dc131814b00ca12e405182690076110413380b1006e2a144de872b09ee21343bd85ed141500ee1e38045046e1cdc131814b00ca1b0c1348d6b28c603bc2b996090076024c402818104fe2cec0b6833c830317f42f2820303ae0d5c020868682db04540fc86e3208505961878311006d052e26d806580ca18742fe8d450d664f541348d6b0426052c1ec93db2a29052e0a280658bfa1bdc32985fd0e161bdc300826900ca099c6b5823701620c046a286b30c521ad439b831b27aa)) (q (ReplayFast.packedGroup 6 0x2562269239156101fe0069481011e276c40294b309b201fc9f78289187217bc17a840a80ff00343298323063217bc20585110521018e006807f09b21bdc31f864f2ce61c2c02f822f0106018c4b8832b025a025412a842103e201d40e88274812b00349c0840a80c701fc4d984d90dee056c31f864f27aa1c2c02f825f0e762dfc4d18385248e017420e896f283615bc03180230701018e006805d00c60254201951480c7018c016407f828a017e02f805d01de59da02fc00d07b608bc4d98083046e25c402f84db0a7a276ca5980ef02920e244028c0b013a118c1a493ef00fe061204ec99901fa0bc203fc0ab0775017e006897109b21c2c02f822b12b2102ca408183260d017e00684d90dee193cb39805f100a0244a59827501de4fbc208807f016d01d617085a11da1015e56882f0806700ccb26403b80b61622019c6cf0325003600680a90066003401d85fd0c020ef423381268067003401d85fd0c0202740198021077a0f2c149825d01ea06a409391832336408c02b816108c20fc4ac28fae806b00d403a8b6706c62d3a03ac72b24724e0c0618b4880cb05bc02cc467024500ce300806f014e02741338059006601d4058864708ca1f742a6873707b217d418d84670c0218a401d94c90786098c21e8301022e04ac1e585fd0086080421b80bd03ce019409c40b180660f64019807504ce180401d800d0bfa1694233806f024e14aa019c03b001a17f4019809d04ce029c300800d0bfa02c403e843704c602d411f83e30b120fcc0f3806e816b02c400681008163098c03a809d04ce029c01d800d000a4af438c81a302ce0be203ac0b50162180401d800d0bfa562403a809d021a25d416880b1016a029c300803b001a17f407a91df236e593417390e72aae3eba03ac09d04ce02d40868719021e02c41808074821b02c4300803b001a17f4086801b024d0436300803b001a0432087c0b1016a02741338601007600342fe874325be0f0c00d83bc816b0f64087809c814f027403880a72a0a043a053c09d00e2043c04e80710c020f742fa8603007617f418d95110a9e08b487c8017014e25d41dc83a70589029e30085a5016a099c053806e816b003404e8071007617f401940598162180401d85fd00b102c600680a982a20012053c0830a5502760a2861d000a0f6c036803b001a17f412e403b886e00ea03ac0b906da29ea01dc00d23f600ec27340658bfa019420b8faf00ea56fc8038d53202901d600685fd04363872032c00d0bfa06a201dc03b004201d4200851503b6004c28e806500e2043c06c83e91b2249f40ca897480eb00ec01083fd00e20054a88903c80cb047c28a8401013a116a01dc00d0bfa00ec1fe83ff0046098c5e48145088218741ec8065014e1374329844a80cb0f6ca9283db07a6187422081d904ce0d5c29093dd158100ee0a28601001a47ec2fe826329c2099c30e83d907a6180c01d81bd0792429c03281e705722f04252807d022a05ec1798041074a1fc43fe8075082a15a203ac80d1d99019600685fd0bca41d476490f30c7a442a01dc26723f6538413186010076180c1ec861d00ca01d48e98113158101d630e844123f617f40bb89a709e22ae400685fd0bca3b6483e91191d4e4512032c3d90c3a110400685fd03ce01940bb9011053a2ae405a4065808e17f48e994350f8618748088d8f062a0c3413f9301157500ee34f864d1f6900d61529239041100ce30083bc801b02c4133800d006600ec1ec8237001a18740a4853d0bfa05f4ab88e27166e038c0f38034807712e4133800d0066187422084370076028c29e81492a0e1374a70826300ca08dc01a4065ac3e0ed40d880a9270500d62fe85e500e60a547f4965f1fe100ce21b800d0ab648c413181de801b18040068441028a019401d83c7257600ca006c441028a019418c803b001a02441e392bb13b652cc2db804b024a4944117840910720cfa006c00d028a0194010818b2ca500ce18c84670b4a048ca5984dd04f608bc3118838801b00340a2806500420a4c2fe8e791c22386c67c893e801b084c0a28065004200348028f3300ae00cc03a87670f0e00846608f32801b0a4c01a800d24665212006cf8f071600344c14001800201d20c5c603028a019401d82630632062c4ed81f880cb02c40a2826700761c641e1806500de0ddcb8084dc84f70494aeb4065828a099c1e187192576019401d8471011a049495982d706ee4dac2db9653045e54241a34065828a099c01d80b11bb2364438c83c70a9a276c032826324ca0fea119c16315b9086e151863a82630ec4964821d12e1044608883d908dd0446337899904360bac1498111250a53ac35f823303c50446337811105264a14312899904360b9c26c813107aa0f3c2a9827b12e20874072823f008a256213dc999052619bc09883cf021d086e4cc829302e20cac13d821b2c3909ee4cc8293065605c414680290437006c23641e3aa8625c20bec1450c3a05f40a48fe0837b05141ed8d4321f5063ea1d8e56824f03d40d48379081a466a024c1fb185a063c61881e3033e113c180903f037a012495d81e3185a049c227831917fe063c618872b168e10dc613819f025e5c1c10d84f7108e49c45ac8988843712e49dc85ac809306f426c81e3185a049c2278601004256340c78c310e5610dc613819f00da) (q (ReplayFast.packedGroup 6 0x224418582f101062c840ba8a7481630efc234409584be1132048c091089a017408b4091812a0bc407b809110a61fb45a0822681231ccc089819f09ee12e40488116812b03dc08c93610fd6213c04a808301610256089819f091e025208cc375010602c408c8175022d064625c84a301e503de07b83010c3a2ac2096c415276903de59580f7037605f2082c6ab020903de07b8331037a136422688d50fd6207409683ad07a20f2c2118be1084a2f641de85c1156104b619880f7089a23543f4887103c22e140ce84ad1136170c5f080d3025a077455881df02da0d845e7412d81ee113419888d50fce1f2c0de817d03220cac09692bd156106460be832111c606445d841bd82fa06f40dd8b2a837b05f403680f706621134398969b0276020403e80bf03a22ac20ddc0f70662097c194831d170a2ec43d982f08323501c5f3417d808e05120bdc211089905564d986611661047e19492aa821703d481141038856579207ec19108f5028618f9230813f19445704099804a011c4c78025013e03f404c409f808e027c1ec82b101421a04674917481430ac4202409f808e009415880998d3e0bf2023c1bd008250c43fd879b02f63f4c1ed806e808300940bd81bd008213647f18535074a1fec3c5877502fa0e7416e81c11d2d009626c8099004a54140de9437052605ec0ad90a7040d009604c854f2a0a1364081867b0216047c4f5804703e2484403e861d066a0bd417b930112be09f49c58383244207cc01281af08fe1c241d3822b088e0d7423193d508ba027cb0f806e813f19ec04f83150b5e24a48d5409f813e29ec0aa9626813f19ec5c140478132541430e809f255659dc0d685a7008e27ac1c9833505fe08dc11680a1013a0f64164411fa86e0262085d1d30131040e04c91d30132011ca1a86430132541419a804713d608dc081822d035a0e4c050925f04be09fc0ad92ab0a9e042c1e9869c821708ac76841038132011ca1a82370a9e54141ec84d90c3a0cd404f82f725c604b4980827d038627bc9c5922125d60b7c115844706ba040c03a93d4820703ec149901100e611740ff88d91db208c204fc0992a0a187456088e50131015e33d808300ad02661ec809880af0ddc0f58056813301f41168047020604ec010809929c209e447b961d0a36250204cc103023e145411b822d02160264237802107b6054426c9285037601bc08f83db0486093412284e9013e25dc1388ec2849b008412689b517720cbc7a7424d91c225da121c3950486079a122cf63136a3a147a3875b1eb106ee081802108de4a141ed82a081330264650410b823e145c28a807d08de008409e813b09b20f6c0a880470b12042c1f9839909522504464809f0cc601ba081c3db046e054403e822d008e136434f8103059609e49af85130a2e06ec4f582f1134e09149c588eb049a06b41bb85ef03f109364f5833508de0e4cb4985a708320282122c70911924b341bb4103846e5874223815109b211c4237833513d600a4050903d08be1bfc097810311922502110d15119b6415a0b6c221117105ae1208126827f04fc30e8083151504fe30e8a7b0c3a001430e816d017a1b0c11380b90b5205ac6c78127027e10cc9f4415582aa363a0b6d6bf086a5aa430e84c914fe078c11385c5127629ec1228b3902da2d6c070830316510916113929d0009078ead183db05f5003600681e281d70034075404d801a0132056c00d015908ae00682ac844f00341764119801a046210dc00d0871086600682d2842700341d0420d801a0dc2100c00d093d07e60068412831b00340c641f1801a09120efc00d0815076e006855c83b3003420341b1801a100a0d4c00d0bc5065600683e6831700342454189801a57320c2c00d15d905de006890882cf003416c4121801a048209cc00d2ca104c60068b0c82570034ae74127801a25c208bc00d15650456006824c82270034113410f801a2b7a086c00d180904060068c4a81ef00345f740d7801a311205dc00d183902de0068c3e816b00345d440b1801a2fda055c00d1539029e0068c3a813b003405b4095801a2f6a03fc00d189901d626a800d012a02dc03a86ed00fe02746e0800d0891027612f9477000608fa03fc07f1b824b2204ac00d012a02da03fc00d016e056c376817f0312110c03f823f012b056c3298467286e1f5a03fc00d031202dc2148467096e14f43eb40758ca6003437486e3123a01d418d86ed0c8e193c26a846709b64b9405b92fb0fae50dc29e823e80eb003421391e3099602da031c00d081d017e006834a803f0b9c00f4003801a017c0258045002e004c4d984d90106018c327863f028a056c001807f2a2a1b8c3748ef3016e0a9c05387d7077601d417a820c80ff017c0318045009602ec9c0814509b21acc26795d5018a003406b840a80c726cc02f80bb0096011400b8237028a4aec237806306460c64091813128b9018e95d84d900c6355c098406388de136437b84cf097217bcaf6866f028a0c049c080950e760e14045837280bf017c0a2806309b608bc03f809d0153194c091409d801a018c26d9481045e01fc18089db00be020c04e863f08ce1b8c374815b000602a44b8832b069203dc10c40a9a48e029e1ee8ef309690276006806309b652cc13a84b900be26cc26c82370bde232433780950e76022c13b840313f1) (ReplayFast.packedGroup 6 0x193c0ad83bb008658541f783ad07824e445b2402b83f61d1c08f89b3003a135c96f84350f8a12e41138037163201dc1548a8b14fe03043df85a90c5621ac436802b24e221f4541824b0dba083ca70891a803b018405b4015802a0074111880480c302ac03080bb019e02c405a82610405033e09381eb01562e9426b8a9e817702ac09380bb2cee0ca402e8a9e817702ac09381eb175502ae03080ab01760344130812700ba2a8405d80d1033e049cb3b8301075e0174067806d01162a62068c12700ba09aa05dc127017602ac03080cf00da049c4d984d7154216a42f5924710de2a3c443865d061a1f146bf8076815702ac09340cf824e033c055c05d0155033e06784d9024e017454d812700ba09ac030812700ba067c19c8a9704c22a84b3b8301075e10b454c40cf89ae02ac067806109b2135c03b80d10c560c4c09381b30b5209bc0ad910d1cf2583c01280ef027611dc12e40d19366135c55040cf8f8a049a066cf33018f3d041028e1080ff00940d6925f0b4e111c8e1807e8177017454d406180c2001205bc12700ba29ca058c1eb024d02b648082130352311a053c25f071d00ce019963081330da4076408785c6057a03fc0cd0121018602e81268093435404e401980c202c40cf80a70032031c02481e300ee01fc62180b70b6a2b6c3808175029a0d5460d407f80c202c40cf80a70242031c2fd84f7108e1f4400c81e300ee021c03f810f02ea068c05d934905aa0432043c0610162029c09080c70bf6012400c80d101320e7405681270306068c04381d907be045c1bf40998162012403080a7018e17ec00c8099059a2b8a04cc1210346063404c8470818f02c403080a70032012432881e3033e04842dd84f7021e2b8c2d492a50b6a2a4c380933f2a860dda058c0b1029619440dc40b18372029c0cc8019009204542e5807702ea068c14f9349029e0712053c0830031027e010807680eb0bec03b406181a208ca00cc01901a20184623809f036e310403a8c4f097a115c5c6409982a20374099407580c20c1c570406181a208cc05380d109b201841d483d9013a0d6c05e8945075e2b6497793a701620b843848461113d0186053804909b201842678003018e056c37b4061814e033c02484d900ea000c06380d7024e530403090d480eb006405380cf0092034426c84b909b602f492485c70006035c0808075084a35240b383f907ba111c50380988203033c02484d901ae51840538075229e033c21280992982136c03090d5152502661ee858901310186030890681af0ef40d38126819f034404e40a781ae029c0b183db0092006406884d90dca033c26e8c490b5246ca06bc0d10ca22b74067c0d1017a012400c86b7252e213443881170bd5029e06882330032012405385a515c61adc16640a78b4a06e200cc01900da1694087401981a2035c08a81010032029c244862f109a1dec08789a102a1006609780192432043a00cc4d9021e049c0979707088a0aac0d18025010201f406781d100461164069825904a20ffc3ee958d00310336b3f80cc822f16a457141138eaa049a082d291210d034602484d701a226cc21a810f15c62b5c2f38ada81a3185c08981af09ae26cc26492df0bfe1c7c04f8435020a4dac1ef81b901a22b5a082cae315b22b5c562865b0b8a0d9c082411389ae043a07bc0df00ed03ce485812681c30e1c1a140cd858e033403b4095824601da048c999059e01de03b80f30122113403b82f509ae047c17880950226097c546409181ee0384178807701225aa421a8005012202545518aab061229d2070c67b012a01dc4d980f7022e05545ef80e1086a2f9208bc0f700ee024400285a9022e10d45554117812202540ce837500ee26cc2e288a50fca0b5a07bc07701e7135c08b409583d2024626b807781ee01dc04a80a303d20244192805d072e03cc0bd844c8123024403b81e901ee068402e844c812303dc048807703d2046413485c707d6054c19d417ba4721984159409580ee07a403b809101ee02541f5833b023209a42e3805d089a06840a9c5b503ed046607b825f089a068403b83eb067602440ba833d06a6046204ac30701290466355814d03ed025603b833b01ee017422681a10346025404881910ca24a5c0fb8181109216a4409935108360cf41f08153050e13b411c4095812201dc13485c705e203dc02e844d03421f941594077812a01dc093411394ea1ecc55140b98e5e12e4952933680ef025403b805d151901de02e80910b8e03dc39784af012203dc4278077266d025612f809480ef12e424380770d66031204ac0950106044a04ac0f7033e025422682f10226024407b84b90e5e136437b8629028602e459241138232044c04a4119890e0252089c6510be5025604880f7266e214c3f6809504be113499788d50602044c330861d05ad044e07b809104be1134997933710a61fb4089809511aa0c0408c817b27d205fc9a4417ba58a056cb3c4119889a06fc0da409581ee024499b88530fda1364001809504be113499788d5010619841cb8179043a2cbc11f80252569025607b8091266e214c3f6830111aa0252089c25f022603dc08c8bb5089a48e404181868233044c07b8091266e2c7c42987ed01ee04641788b4101290466551817500ba05ec5d6411381ee024499b88530fda097c226932f2472)))) (q (q (ReplayFast.packedGroup 6 0x1c03b8323024e00ec910807700460c8c2d280791366363c046407980ee18a41918019064e00dc1138301017a026201dc007007601da029c0011521010e0008a9101b23baa01ec0d9007700040914033838e359400080030caa010c1408d8e803f1e4c01b947b00a64ffc53b400f8e52050a004c023083e10941a295531cba063c6fc40079dd6000600f8d43000e0e140118009003e012c000831d25764e041c0810901260322003c01f1a86007c0008009000e049c30d854d01ca08bc007802324f60b9cab185a50eba049410d400f80462312004c0010012001c1fa802300020024003838501fa0502004c00100ee007c1eb81c7000e1364093823f12160874233816f019e05e403740078002007c1eb80bf00ed000601e801f006608ec025829307ae008c0938241045e00e416081610632169495d9381024a0654000806f001e02740d783b702120e04052837b010a147c2aa856504520cb48e192df050a024403c8faf0d9e00ec94a81d51c0e383c004860b000d00ee03c81610f221e5c8f68869007658cc7a6409182c200fc0ea87910f3247b43c4803b23ca03fc8484001806608bc01c8319003e008c2d28125032a4e0495d8127000202744d981af0212029428f883901550006149801f006608ec1eb8039058205840e787990ed21e2401193812576169411781df0e2217bc1a68091007e0002007c023038e064c063964d048e00fc44b87910f3247b43c4954d001e0472019c033007b0c8c01c40338526007c1eb8023038e049c01c84d9058203cc11f81611be6094410e81d50f321e5c3c4876910d20c642d280b7136606bc04885790c0a00040c980330c6900066c78001007902de09381c70072136411f821d0632008c16085a5064e37cc149801f07ae05840ea87990f12094c12880f3016e1bdc26794c103b102de1608293003e0f5c106824901f64794048c073018e363a01dc8112572466a00fc0cd0182056c0e380b7003e00ec03180908077030405b80cd01a1007e06680c1007607ac06b801f0182071c0ad809081af033406080d180ee056c01181c705c601cc15d834e816f0334060815b016d007e00f838d057d0336060815b0076008c0e3803909b20c8c18c92bb270239ccaa1821d27d208fc387871103be49ec2d9848501bd030601c8023018249ec1ee40c1819a030403b80cf8046071cb1882b5018f008c06340c18076097c066803900461694060832b01060b5c03740c1819a071c01c84d91aca0b9c03b8dd30182010a066c03b007213640e382c10aa6008c062c31927024aec12f961d08de00a4a2e80e52a860a2c089845f0ada07d487740bb8176081482b40bb8046396a01dc039024e032c05d80770046071c062815b05c600ec0398dd312920d3a062c039024e032c05d807709b2008c0e38d6500860ad406280cd1ba503160118f3d0f263832021c023038e00f4b188dd30085030615a8f86817f0b8c03740bb807202d61918126815f008c72e820520b10116011833280871e4c8234039828a008e1ec803900ee02d401181c7008a010c033cdd3038e019a021c6290c3602bc021825f044e00dc394804300fa020409d813d060201dc0368019065654240f6816905d64354223839b04e60a0c6c180bf0146036c14c831104b60d4432d81e50b8a53cc10487e3136603c40e640af8642017c0c680af1db652cc13940458046011205bc0771ba600ea05ac17d007201dc01180b5004600ae015813e816b010c0b2825f003101166e9803900ee00ee0e38674807300e40118327008601f40408323003200dc396831909b20c0403681c707b20f4c022809d007626cc26b80ef04e647ec10e8d8f06c9011606986f90b1205648188398807708d416d403980724aac0be802309ae06bca15813f158100e61ec802300860a4c1ed817d09b218440a483d305361e443fe8293013a107c0e3876b12160882011c023024e00e400c83d9008a05f426c830f07b633a412081c7016e075a01cc4d9008a071c11f803b052601140e383d90072136405a812302b635946748ffd1f0e3bd48b987990ba60ecc4bf40b58046049c10e803b06320f641608e728077008c093813d008a071c01d808100fa02d4195950905d602ec128836f073502ee0e3804504e502e626b809c816b049c1908273015f09441328588807701dc01d815b1dd500ee01181c70221008e05a8293004605f414b82af0562056c1fa8f60804702d41ec81c7063a008c037815b12f9008e0e383d9035a02d418e8329070e02e40e481cb0526136402282b505c6056c77583e51e823a347d28faf1db602bc0b8861b28b23ef41d280231f3e0cb43f8874d0ffa3d3c466825106823e3c01d8431078902e603e8081052605cc4d2942925ae498412a85130a3e1624005865702b2009c1e640b5816a01da05bc24f22e6041477a40b586460182058c019076a04c4b5385c880cf019c15a849280cf019c0394045816205f4022807d0276052402e84d703a2049c069809c816318440a440ab844e00145458a830bce29fa03fc25f003900ae12f802a80c30bd403f4043824e00ae02e802b003a089c2e3804300c20aa4545819f0b6a0012030c05d1509010e02e802b150a017415481ad00ba1cecb3b831d12de0c0400e822709b202e4113877f033e07ac01b873b018a1bdc35886af0c52) (ReplayFast.packedGroup 6 0x40128004800300040038077000618740378c0b000e01dc00980e31581004e00c89051b1d0006000800300820512007c019061e00aa003c165003100160a28003801e01740078385000e04ec0508001001e0c741c28007004a000c149801312fa005411f836f003e3ef402d84290009007e0038025002a08fc009801e802b097c007401387b2001a007c007024e04f409d80dd0102003c0e880d30171003e003813b027a0284003813b027a049c01281ed088e000c11f8251021206aa003c0070b820544003400b894212c2003c0070652002c003800f000601c41ee8387070a0a4c9c0831d0116050406e8ef303de0a841dc831b08fa009a005c007070e0e14001829327020c74045800b1f7a06aa005c1410252037495d938100060a4c337800b0a320324779822307560e02003c00700060a4c0099381257601bc00d805680270064003800305260c0419583c327024aec05e818b0fd6213c037801b06a24a3409595d1159a0d7c19b8aca801f004c001800f070e0e1403893810652022c06e8ef3002a4f5406a401585260ee42384013801e0e14003800305264e0427981ab02e23ef4236400f824e001c001829327024aec0b68015001e0c84349801b28b206ac03881f9286a153c1ee871100260574081401b824e08741a687110225003e31492bb024e000c14983010786006c0008301003202f40c587e70f8e0a4c9ea8b2f11d209b415e812b2ba2003c0bc401b8002006405e818b0fce1f1c0938293015a006c13682bd2ba606240a182d6803748841bb806e802b000c00a807108e1005600080871fdd001e00a807107ba55ec12f801500e20f740fe856d026a08b40018293000e12e418080192472006c04182a1286a153c1c8801706fa118cb6380f90a41006e001829307864aec1a38acd00dd0056003800300360a4c010866f08ce005200dc0070006008c00d866f08ce20aa011c00101e6049c127824101d6001c00182932a120cac1e1866f25760bbc0118347004e0f740188ee106ee36441618034803749ec00d83dc8043032c12a825701c1001e003807107ba55ec12f800700e20f7441a8321000e04d4116800303ba000400c829306020f0c95d80bd068e062c3f387a500de082c0bc4007800e00840758033005900d60008ff11f8601547f44033ad7e0c8441a802307b900b600182932a1206aa010c00701e500561ee825f2af5001e1c292bb063a029a001c077000e0c8c00a813b027a049c0368021010201f40f6802d006608bc0ab806f006a435405c8003016100d6093825503a2000c6c7403380ee001c1918015027604f4093802103da020403e802d047e054410e8251021201bc0548d8e802b169400a4023a966012c09281b0802b008c051800700ee0c9c01b831900720c04117812713b600ec046843b006a0054019403ba4de012201ac0a3011a04946c78195001a115401a40398032089c3988301086a0aa42e680c314fd008e03b8127000e0084180823f043a087c011806f0067006454282b703cd008e4d981af1b1e0e04046804e803f000478580059d4a0012003c077000e00841ec8d6500023ffc1038f32801339cc091400780ee0c8c0048077000e049c10e804d0c9a0084b1883010b4a194c31480192c3204c41da819d0131002603b832300ee0084003804d2c9a049c10e8077004201340c98123045e58c400080211be60c64a2e8f33297a404a003c00100ee001c18b8387070a097c1ba802100120b0400f8d650046194c01c852f042e3ffcb2682471fb20cbc2c3803306b21f6c43188cf08c6594a01cc001001201dc010823f0ca6001c160801f1aca008c01889db01363ffcb2682471fb20cbc019803901ea403408d921c8073593403d846327b226e4b29403380023ffc01883a50fe21ef40839012800f01dc00f80068047000414a8073262e3f3a003c127004208fc18c85a52702276c1ee926f000e43541db809c803f01dc191800900ee00841608001011a08fc2d292bb024a0d1c08581e680130024008c32300ed002603b8009024e00842a980c50245002603b8009048202d2004c01d04be008411f804b06020c642d28275032a027400e825f047e012c2d28275003202344d98001204640947e5810b201a1b3c0c287ad29ee065a003c8351fad000626c8039002208bc0048043000e007c01980d90002008c0e38ce9008a377c057858f10ae187a019cce90175007e01185a50012010c03b801113b6008c18c926e80230024021800700ee071c11f804d007a008c0e3964d116e04b405d40098086001c03b800100460024117804b0022007c05980590246119407392db087e0f2c035401f838e0f5c0118247024a008c0e383d72c9a14dc03b80010246031c233803f27b203d40a34011801208bc00880230b49004602583d700de01dc00089db04f2048c21d808f024a276c180854d0ca6119c321847f079607644ee937f003204c41da94f70b9100260e3823f00ee0134004800100c9002601181c707ae593445b853707ae01bc00080c7000a069400840078002001c06c80530129001e1808023038e001c0188d65007601dc0e98319064e0c8c3c887990032049c8f987f90b4a0f7441a8009045e00ca004c023006e071c027823f043e0e040cd81af1a3a02743f380090f96007a01dc00100cd001e00080232576)) (q (ReplayFast.packedGroup 3 0x8543828535074a08f43fb8831273e1242004c00101b2001434b80030cde00b4003c0010af60f5c014961d006200741c68026800b000c000938125760014100813903f1001606c866f005605dc06c83d7003658740024003a7024aec00080d9012a001c0b583d700120034009801b01ee1c3c03493da8003000400180610289000e26c80028003000426c8003028a011c007807480031364000400b8526002a004c00900ed00c614995ec805b090402f402b8526018a013c293044900961208136803b039400e40238482025a010c2930111007e12081da802b0a4c0744013a7d20072003c31900ed0016149828e8003) (q (ReplayFast.packedGroup 2 0x3641eb808b13f10016002800300020364337817702ce0e141c3807f002a0ba41758007045e19bc1eb846f07a20082003c00107ae136411f804f0016009401183f70682007c13b40058022000e00083db00020aac0008005001200b40018453005e08b402880d907da1a5c33d801907ae11c400384b917a6) (ReplayFast.packedGroup 1 0x60f6c0004003828a00041ed800303d600040018005013e114c00b83870432)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32807 : (runProg 6 (evenMask 217) (s32807,get4 s32807 0) p32807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h52 h74 h76 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7255,(R u1 Z3 1)⟩,⟨Z969,Z4720,Z969,Z969⟩,⟨(R Z1920 u102 102),Z5602,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6729,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3849,(R Z7443 u94 94),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1268,(R (R Z5067 u14 14) u84 84),Z1268,Z1268⟩,⟨(R Z2237 u108 108),Z5870,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R Z6885 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z420 1),(R Z4172 u14 14),(R Z7664 u52 52),(R u1 Z420 1)⟩,⟨Z1394,(R Z5183 u14 14),Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R (R Z6160 u52 52) u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z7010,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4438,(R Z7791 u52 52),(R u79 Z743 79)⟩,⟨(R Z1630 u24 24),Z5420,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,Z6539,Z2700,Z2700⟩,⟨Z3412,(R Z7129 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3699,Z7288,(R u65 Z27 65)⟩,⟨(R u86 Z1053 86),(R Z4772 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2001 u40 40),(R Z5679 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),(R Z6776 u52 52),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,Z3880,Z7488,Z244⟩,⟨Z1295,(R Z5101 u14 14),Z1295,Z1295⟩,⟨Z2319,Z6006,Z2319,Z2319⟩,⟨(R Z3122 u108 108),Z6913,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z512,(R Z4224 u84 84),(R Z7697 u94 94),Z512⟩,⟨(R u76 Z1430 76),(R Z5223 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2532 113),Z6218,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),Z7036,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4500,(R (R Z7834 u52 52) u108 108),(R u15 Z768 15)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5499,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2750,Z6587,Z2750,Z2750⟩,⟨Z3506,(R Z7161 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,Z7333,(R u1 Z44 1)⟩,⟨Z1129,Z4821,Z1129,Z1129⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5745,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2998,(R Z6818 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),Z4000,Z7593,(R u15 Z308 15)⟩,⟨Z1318,(R Z5125 u14 14),Z1318,Z1318⟩,⟨Z2362,Z6054,Z2362,Z2362⟩,⟨Z3175,Z6961,Z3175,Z3175⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R Z4334 u102 102),(R (R Z7726 u94 94) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1491,(R Z5255 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2569 113),Z6290,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R (R Z7065 u52 52) u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4546,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1797 100),Z5531,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2800 u102 102),(R Z6654 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3559,Z7189,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R Z7388 u108 108),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4870 u102 102),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2167 106),Z5823,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3031 63),(R Z6853 u52 52),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4122 u14 14) u84 84),(R Z7626 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1363,(R Z5146 u14 14),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6098,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,(R (R Z6987 u94 94) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z669,Z4392,(R Z7754 u108 108),Z669⟩,⟨(R (R Z1526 u14 14) u22 22),(R (R Z5283 u84 84) u102 102),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u113 Z2623 113),Z6454,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,(R (R Z7104 u52 52) u74 74),Z3351,Z3351⟩⟩,⟨⟨Z923,Z4636,Z923,Z923⟩,⟨Z1873,Z5562,Z1873,Z1873⟩,⟨(R u127 Z2852 127),Z6695,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3613,(R Z7235 u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R Z7267 u108 108),(R u1 Z7 1)⟩,⟨Z984,Z4732,Z984,Z984⟩,⟨Z1931,(R Z5621 u102 102),Z1931,Z1931⟩,⟨(R u49 Z2917 49),(R Z6736 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,Z7451,(R u1 Z200 1)⟩,⟨Z1282,(R (R Z5071 u14 14) u84 84),Z1282,Z1282⟩,⟨Z2248,Z5955,Z2248,Z2248⟩,⟨(R Z3096 u52 52),(R Z6891 u74 74),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4178 u14 14),(R Z7682 u52 52),(R u65 Z446 65)⟩,⟨Z1399,(R Z5188 u14 14),Z1399,Z1399⟩,⟨(R u49 Z2513 49),(R Z6166 u74 74),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3249 127),Z7014,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4454,(R Z7803 u108 108),(R u79 Z747 79)⟩,⟨(R Z1655 u94 94),Z5430,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2713 49),Z6555,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3418,(R Z7135 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z7294,(R u65 Z31 65)⟩,⟨Z1063,(R Z4778 u84 84),Z1063,Z1063⟩,⟨(R u104 Z2007 104),(R Z5719 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,Z6791,Z2965,Z2965⟩⟩,⟨⟨(R Z270 u22 22),Z3885,Z7577,(R Z270 u22 22)⟩,⟨Z1299,(R (R Z5106 u14 14) u102 102),Z1299,Z1299⟩,⟨Z2328,(R Z6018 u52 52),Z2328,Z2328⟩,⟨(R u63 Z3127 63),Z6919,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4238 u84 84),(R (R Z7707 u94 94) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5230 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2536 113),Z6230,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),(R (R Z7042 u74 74) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4518 u102 102),(R Z7841 u52 52),(R u79 Z788 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5506,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2767,Z6599,Z2767,Z2767⟩,⟨Z3519,(R (R Z7166 u74 74) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7344 u94 94),(R u65 Z67 65)⟩,⟨(R Z1151 u24 24),Z4825,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨Z3004,(R Z6830 u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z334 79),Z4008,Z7601,(R u79 Z334 79)⟩,⟨(R Z1336 u94 94),(R Z5130 u14 14),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2375 106),Z6070,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3190,(R Z6971 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4348,(R (R Z7730 u52 52) u94 94),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R Z1495 u94 94),(R Z5260 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2573 113),(R Z6330 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3316,(R (R Z7071 u74 74) u94 94),Z3316,Z3316⟩⟩,⟨⟨Z878,(R Z4592 u102 102),Z878,Z878⟩,⟨Z1817,Z5537,Z1817,Z1817⟩,⟨(R u63 Z2820 63),(R Z6664 u52 52),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3572,(R Z7197 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7396 u52 52),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4877,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5831,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3049 127),(R Z6871 u52 52),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4136 u14 14),(R Z7631 u52 52),(R u88 Z385 88)⟩,⟨Z1370,(R (R Z5160 u14 14) u102 102),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6118 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R Z6991 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z719 u74 74),Z4408,(R (R Z7760 u52 52) u108 108),(R Z719 u74 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5290 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6482 u52 52),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3357,(R (R Z7113 u74 74) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z935,Z4680,Z935,Z935⟩,⟨Z1887,Z5577,Z1887,Z1887⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6706 u52 52),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3617,(R Z7240 u94 94),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7278 u108 108),(R u1 Z18 1)⟩,⟨Z1037,(R Z4756 u14 14),Z1037,Z1037⟩,⟨Z1941,Z5647,Z1941,Z1941⟩,⟨(R u49 Z2930 49),(R (R Z6745 u52 52) u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R Z7476 u52 52),(R u65 Z225 65)⟩,⟨Z1287,(R Z5090 u14 14),Z1287,Z1287⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z5963,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3108,(R Z6900 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),(R Z4186 u14 14),(R Z7688 u94 94),(R u65 Z452 65)⟩,⟨Z1407,(R Z5208 u84 84),Z1407,Z1407⟩,⟨(R u49 Z2524 49),Z6186,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z7027 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4470,(R (R Z7809 u52 52) u108 108),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5453,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z6562,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,(R Z7143 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,Z7303,(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4783 u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2022,(R Z5723 u102 102),Z2022,Z2022⟩,⟨(R Z2988 u42 42),Z6809,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3980 u14 14),(R Z7584 u94 94),(R u86 Z276 86)⟩,⟨Z1303,(R Z5111 u14 14),Z1303,Z1303⟩,⟨Z2343,Z6026,Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z6929 u52 52),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4246 u84 84),(R Z7711 u94 94),(R u79 Z550 79)⟩,⟨Z1454,(R Z5234 u84 84),Z1454,Z1454⟩,⟨(R u113 Z2540 113),Z6243,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R Z7049 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4530,(R Z7848 u108 108),(R u79 Z793 79)⟩,⟨Z1783,Z5517,Z1783,Z1783⟩,⟨(R Z2778 u22 22),(R Z6618 u52 52),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3525,(R (R Z7171 u52 52) u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R (R Z7350 u52 52) u94 94),Z88⟩,⟨(R u88 Z1158 88),Z4835,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u42 42),(R Z5790 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3009,(R (R Z6836 u52 52) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z344 79),Z4028,(R Z7609 u52 52),(R u79 Z344 79)⟩,⟨Z1341,(R Z5136 u14 14),Z1341,Z1341⟩,⟨(R u106 Z2381 106),(R Z6083 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3196,(R Z6977 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),Z4358,(R Z7738 u52 52),(R u79 Z646 79)⟩,⟨Z1501,(R Z5265 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2577 113),(R Z6406 u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3323,(R Z7080 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R Z887 u22 22),(R Z4608 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5541,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u127 Z2834 127),(R (R Z6679 u52 52) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3589,Z7217,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3829,Z7421,(R (R Z163 u12 12) u36 36)⟩,⟨Z1256,Z4898,Z1256,Z1256⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5853,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z6875 u52 52) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4148 u14 14),(R (R Z7640 u52 52) u94 94),(R u104 Z392 104)⟩,⟨Z1381,(R (R Z5164 u14 14) u102 102),Z1381,Z1381⟩,⟨Z2466,(R Z6130 u74 74),Z2466,Z2466⟩,⟨(R Z3225 u94 94),(R Z6996 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4416,Z7764,(R (R Z723 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5306 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2678,(R Z6495 u94 94),Z2678,Z2678⟩,⟨Z3376,(R (R Z7118 u74 74) u94 94),Z3376,Z3376⟩⟩,⟨⟨Z960,Z4694,Z960,Z960⟩,⟨Z1896,Z5582,Z1896,Z1896⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6713 u74 74),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3632,(R Z7246 u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R (R Z7284 u52 52) u108 108),(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),(R Z4765 u14 14),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1945 u40 40),(R Z5654 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2946 113),Z6754,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R Z7483 u52 52),(R u65 Z233 65)⟩,⟨Z1291,(R Z5096 u14 14),Z1291,Z1291⟩,⟨Z2304,(R Z5986 u94 94),Z2304,Z2304⟩,⟨(R Z3118 u108 108),(R Z6906 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u42 42),(R Z4202 u84 84),(R Z7693 u94 94),(R (R (R Z482 u12 12) u14 14) u42 42)⟩,⟨(R u76 Z1423 76),(R Z5214 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2528 113),Z6198,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z7031 u52 52),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4482,Z7813,(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z6571,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,(R Z7150 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,Z7324,(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4814,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5731,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2992,Z6814,Z2992,Z2992⟩⟩,⟨⟨(R u86 Z287 86),Z3992,Z7588,(R u86 Z287 86)⟩,⟨Z1307,(R Z5115 u14 14),Z1307,Z1307⟩,⟨Z2348,Z6034,Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R Z6943 u52 52),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4318,(R Z7721 u94 94),(R u79 Z557 79)⟩,⟨Z1465,(R Z5242 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2549 49),Z6255,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3293 127),(R Z7055 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4538,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5523 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2788 86),Z6622,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3542,(R Z7177 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z7360,(R u1 Z104 1)⟩,⟨(R u88 Z1165 88),Z4854,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2113 106),(R Z5803 u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3018,(R Z6843 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z364,Z4036,Z7621,Z364⟩,⟨Z1350,(R Z5142 u14 14),Z1350,Z1350⟩,⟨Z2390,(R Z6091 u52 52),Z2390,Z2390⟩,⟨Z3200,(R Z6982 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),Z4376,Z7744,(R u79 Z657 79)⟩,⟨(R (R Z1521 u14 14) u22 22),(R (R Z5279 u84 84) u102 102),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R u49 Z2610 49),(R Z6430 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R Z7097 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u86 Z908 86),(R Z4618 u102 102),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5555 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2846 127),(R Z6686 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3601,(R Z7224 u52 52),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3842,(R Z7436 u94 94),(R (R Z167 u12 12) u36 36)⟩,⟨Z1262,(R (R Z5061 u14 14) u84 84),Z1262,Z1262⟩,⟨Z2212,Z5863,Z2212,Z2212⟩,⟨Z3068,(R Z6881 u52 52),Z3068,Z3068⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4160 u14 14),Z7648,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1389,(R Z5169 u14 14),Z1389,Z1389⟩,⟨(R Z2479 u40 40),(R (R Z6150 u74 74) u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3229 u94 94),Z7000,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4426,(R Z7773 u52 52),(R u15 Z732 15)⟩,⟨Z1619,(R Z5310 u84 84),Z1619,Z1619⟩,⟨(R u100 Z2685 100),(R (R Z6524 u52 52) u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3394,(R (R Z7124 u74 74) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R Z964 u84 84),Z4710,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1913,Z5586,Z1913,Z1913⟩,⟨(R u88 Z2898 88),Z6721,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3639,Z7251,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7256,(R u1 Z4 1)⟩,⟨Z972,Z4722,Z972,Z972⟩,⟨(R Z1922 u102 102),Z5604,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6730,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3854,Z7445,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1273,(R (R Z5068 u14 14) u84 84),Z1273,Z1273⟩,⟨(R Z2238 u108 108),Z5872,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3092 u52 52),(R Z6886 u74 74),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4173 u14 14),Z7676,(R u1 Z423 1)⟩,⟨Z1395,(R Z5185 u14 14),Z1395,Z1395⟩,⟨(R u49 Z2510 49),(R Z6161 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R Z7011 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4440,(R Z7794 u52 52),(R u79 Z744 79)⟩,⟨(R Z1631 u24 24),(R Z5422 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2701 49),Z6546,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3413,(R (R Z7132 u74 74) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,(R Z7290 u52 52),(R u65 Z28 65)⟩,⟨(R u86 Z1057 86),(R Z4773 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2002 u40 40),Z5702,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),(R Z6782 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z3881,(R Z7567 u94 94),Z247⟩,⟨Z1296,(R Z5102 u14 14),Z1296,Z1296⟩,⟨Z2321,Z6007,Z2321,Z2321⟩,⟨(R Z3123 u108 108),(R Z6914 u52 52),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4230 u84 84),(R (R Z7702 u52 52) u94 94),(R u15 Z524 15)⟩,⟨(R u76 Z1432 76),(R Z5224 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2533 113),(R Z6222 u52 52),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R Z7038 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4502,(R Z7835 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1735 u36 36),Z5503,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2753,(R Z6591 u52 52),Z2753,Z2753⟩,⟨Z3508,(R (R Z7163 u74 74) u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R Z7340 u52 52),(R u1 Z45 1)⟩,⟨Z1141,Z4822,Z1141,Z1141⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5746,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u106 Z3001 106),(R Z6824 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4002,(R Z7594 u52 52),(R u15 Z309 15)⟩,⟨Z1323,(R Z5126 u14 14),Z1323,Z1323⟩,⟨(R Z2369 u42 42),(R Z6058 u94 94),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3177,(R Z6968 u52 52),Z3177,Z3177⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z4336 u102 102),(R (R Z7727 u52 52) u94 94),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1492,(R Z5256 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2570 113),(R Z6307 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3298 127),(R Z7066 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4548,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1798 100),(R Z5533 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,(R Z6655 u108 108),Z2806,Z2806⟩,⟨Z3560,(R Z7191 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R (R Z7389 u52 52) u108 108),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4872 u102 102),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2168 106),Z5824,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3036 63),(R Z6858 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4130 u14 14),(R Z7627 u52 52),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,(R Z5147 u14 14),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6099,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R Z6988 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z706,Z4400,(R Z7756 u52 52),Z706⟩,⟨Z1553,(R (R Z5284 u84 84) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2624 113),Z6455,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R Z7105 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z924,Z4648,Z924,Z924⟩,⟨Z1874,Z5564,Z1874,Z1874⟩,⟨Z2855,(R Z6702 u52 52),Z2855,Z2855⟩,⟨Z3614,Z7236,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3666,Z7268,(R u1 Z8 1)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z4751 u14 14) u84 84),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1932,(R Z5623 u102 102),Z1932,Z1932⟩,⟨(R u49 Z2920 49),(R (R Z6737 u74 74) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3862,Z7452,(R u1 Z201 1)⟩,⟨Z1283,(R (R Z5072 u14 14) u84 84),Z1283,Z1283⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5958 u74 74),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3099,(R Z6893 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),(R Z4180 u14 14),Z7683,(R u65 Z447 65)⟩,⟨Z1401,(R Z5189 u14 14),Z1401,Z1401⟩,⟨(R u49 Z2514 49),Z6170,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),Z7015,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4456,(R Z7805 u52 52),(R u79 Z748 79)⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨(R u49 Z2718 49),(R Z6558 u52 52),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3420,(R Z7136 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7296 u94 94),(R u65 Z32 65)⟩,⟨Z1075,(R Z4779 u84 84),Z1075,Z1075⟩,⟨(R u104 Z2009 104),(R Z5720 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2978,Z6792,Z2978,Z2978⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3886,(R Z7578 u94 94),(R (R Z272 u14 14) u22 22)⟩,⟨Z1300,(R Z5107 u14 14),Z1300,Z1300⟩,⟨Z2329,(R Z6019 u52 52),Z2329,Z2329⟩,⟨(R u63 Z3128 63),Z6920,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4240 u84 84),(R Z7708 u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1442 u84 84),(R Z5231 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2537 113),Z6231,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R Z7043 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4520 u102 102),(R (R Z7843 u52 52) u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5508,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R Z2775 u22 22),(R Z6610 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3521,(R (R Z7167 u52 52) u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7347 u94 94),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),Z4827,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,Z5750,Z2095,Z2095⟩,⟨(R u106 Z3005 106),(R Z6833 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4014 u102 102),(R Z7602 u52 52),(R u79 Z340 79)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5132 u14 14),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2377,Z6078,Z2377,Z2377⟩,⟨Z3191,Z6972,Z3191,Z3191⟩⟩,⟨⟨Z618,Z4350,(R (R Z7731 u52 52) u94 94),Z618⟩,⟨(R Z1496 u94 94),(R Z5262 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2574 113),(R Z6338 u52 52),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3317,(R Z7072 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z879,(R Z4600 u102 102),Z879,Z879⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5538,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2821 63),Z6667,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3575,(R Z7199 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R Z7412 u94 94),Z139⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4889,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5832,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u127 Z3050 127),Z6872,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4138 u14 14),Z7632,(R u104 Z386 104)⟩,⟨Z1371,(R (R Z5161 u14 14) u102 102),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6125 u74 74) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3217,Z6992,Z3217,Z3217⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4410,(R Z7761 u108 108),(R (R Z720 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5303 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6490,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3359,(R (R Z7115 u52 52) u74 74),Z3359,Z3359⟩⟩,⟨⟨Z936,Z4684,Z936,Z936⟩,⟨Z1892,Z5579,Z1892,Z1892⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6707 u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3618,(R (R Z7243 u94 94) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7280 u52 52),(R u65 Z19 65)⟩,⟨Z1038,(R Z4757 u14 14),Z1038,Z1038⟩,⟨Z1942,Z5648,Z1942,Z1942⟩,⟨(R u49 Z2932 49),(R Z6746 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,Z7477,(R u65 Z226 65)⟩,⟨Z1288,(R Z5091 u14 14),Z1288,Z1288⟩,⟨Z2295,Z5982,Z2295,Z2295⟩,⟨Z3110,Z6901,Z3110,Z3110⟩⟩,⟨⟨(R Z455 u74 74),(R Z4188 u14 14),(R Z7689 u94 94),(R Z455 u74 74)⟩,⟨Z1409,(R Z5210 u84 84),Z1409,Z1409⟩,⟨(R u113 Z2525 113),(R Z6190 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R (R Z7028 u52 52) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4472,(R Z7810 u108 108),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z6563,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,(R (R Z7147 u74 74) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3730,(R Z7304 u52 52),(R u1 Z37 1)⟩,⟨(R u86 Z1108 86),Z4799,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2029,(R Z5724 u102 102),Z2029,Z2029⟩,⟨(R Z2989 u42 42),Z6810,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3982 u84 84),(R (R Z7585 u52 52) u94 94),(R u86 Z281 86)⟩,⟨Z1304,(R Z5112 u14 14),Z1304,Z1304⟩,⟨Z2344,Z6027,Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z6933,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4250 u84 84),(R (R Z7718 u94 94) u108 108),(R u79 Z551 79)⟩,⟨Z1455,(R Z5235 u84 84),Z1455,Z1455⟩,⟨(R u49 Z2546 49),Z6246,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R (R Z7050 u52 52) u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4532,(R Z7849 u52 52),(R u79 Z794 79)⟩,⟨Z1785,Z5519,Z1785,Z1785⟩,⟨(R Z2779 u22 22),(R Z6619 u52 52),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3536,(R Z7172 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R Z7351 u94 94),(R u1 Z90 1)⟩,⟨(R u88 Z1159 88),Z4836,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u42 42),(R Z5791 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3010 106),(R Z6837 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4030,Z7610,(R u79 Z346 79)⟩,⟨Z1343,(R Z5137 u14 14),Z1343,Z1343⟩,⟨Z2384,Z6087,Z2384,Z2384⟩,⟨Z3197,Z6978,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),Z4362,Z7739,(R u79 Z647 79)⟩,⟨Z1504,(R Z5266 u84 84),Z1504,Z1504⟩,⟨Z2593,Z6410,Z2593,Z2593⟩,⟨Z3324,(R Z7081 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z888,(R Z4610 u102 102),Z888,Z888⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5551 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2837 127),(R (R Z6680 u52 52) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3594,Z7218,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3830,Z7422,(R Z164 u36 36)⟩,⟨Z1257,(R (R Z5058 u14 14) u84 84),Z1257,Z1257⟩,⟨Z2189,Z5857,Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z6876 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4154 u14 14) u102 102),(R Z7641 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1382,(R Z5166 u14 14),Z1382,Z1382⟩,⟨(R Z2476 u40 40),(R Z6131 u74 74),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3226 u94 94),Z6997,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4419,(R Z7766 u52 52),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5307 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2679 100),(R (R Z6514 u94 94) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3378,(R (R Z7119 u74 74) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z961,Z4696,Z961,Z961⟩,⟨Z1897,Z5583,Z1897,Z1897⟩,⟨(R u88 Z2889 88),Z6714,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3633,(R Z7247 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7285 u108 108),(R u65 Z23 65)⟩,⟨(R Z1048 u22 22),(R Z4766 u14 14),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1948 u40 40),Z5658,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6761 u52 52),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,Z7484,(R u65 Z237 65)⟩,⟨Z1292,(R Z5098 u14 14),Z1292,Z1292⟩,⟨Z2312,Z5990,Z2312,Z2312⟩,⟨Z3119,Z6907,Z3119,Z3119⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4206 u84 84),(R (R Z7694 u52 52) u94 94),(R (R Z483 u12 12) u42 42)⟩,⟨Z1424,(R Z5218 u84 84),Z1424,Z1424⟩,⟨(R u113 Z2529 113),Z6202,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),Z7032,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,Z4492,(R Z7815 u52 52),Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5463,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6579,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,(R Z7151 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z7329 u52 52),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4815,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 Z2064 104),Z5740,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z2994 106),(R Z6815 u52 52),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u86 Z290 86),Z3994,Z7589,(R u86 Z290 86)⟩,⟨Z1308,(R Z5116 u14 14),Z1308,Z1308⟩,⟨Z2350,Z6035,Z2350,Z2350⟩,⟨(R u127 Z3164 127),Z6944,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4322,(R (R Z7723 u94 94) u108 108),(R u76 Z599 76)⟩,⟨Z1470,(R Z5245 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2550 49),Z6270,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),(R (R Z7057 u74 74) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4540,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1789 u36 36),Z5526,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2790,Z6623,Z2790,Z2790⟩,⟨Z3543,Z7178,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z7361,(R u65 Z115 65)⟩,⟨Z1167,Z4856,Z1167,Z1167⟩,⟨(R u106 Z2115 106),(R Z5807 u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3024 63),(R Z6845 u52 52),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4044,(R Z7623 u108 108),(R Z374 u24 24)⟩,⟨Z1356,(R Z5143 u14 14),Z1356,Z1356⟩,⟨(R u106 Z2393 106),(R Z6092 u52 52),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3201,(R Z6983 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),Z4378,(R Z7745 u52 52),(R u79 Z658 79)⟩,⟨(R Z1522 u22 22),(R (R Z5280 u84 84) u102 102),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2619 u52 52),(R Z6438 u52 52),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3328,(R Z7098 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z914 u84 84),(R Z4620 u102 102),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5556 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z2847 127),(R Z6687 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3602,Z7226,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3845,(R (R Z7439 u94 94) u108 108),(R u76 Z172 76)⟩,⟨Z1264,(R (R Z5062 u14 14) u84 84),Z1264,Z1264⟩,⟨Z2214,Z5864,Z2214,Z2214⟩,⟨Z3071,(R Z6882 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z406,(R Z4166 u14 14),(R Z7649 u52 52),Z406⟩,⟨Z1390,(R Z5171 u14 14),Z1390,Z1390⟩,⟨(R u104 Z2494 104),(R (R Z6151 u74 74) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3232 63),Z7001,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4428,Z7774,(R u15 Z735 15)⟩,⟨Z1622,(R Z5311 u84 84),Z1622,Z1622⟩,⟨(R u100 Z2687 100),(R Z6531 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3395,(R (R (R Z7125 u52 52) u74 74) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z965 u84 84),Z4712,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1917,Z5587,Z1917,Z1917⟩,⟨(R u88 Z2900 88),Z6723,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3641,(R Z7252 u108 108),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7262 u52 52),(R u1 Z5 1)⟩,⟨Z973,Z4724,Z973,Z973⟩,⟨Z1929,Z5605,Z1929,Z1929⟩,⟨Z2912,(R Z6731 u74 74),Z2912,Z2912⟩⟩,⟨⟨Z194,Z3858,(R Z7448 u108 108),Z194⟩,⟨Z1277,(R (R Z5069 u14 14) u84 84),Z1277,Z1277⟩,⟨(R Z2240 u108 108),Z5915,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3093 u52 52),(R Z6888 u74 74),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4174 u14 14),(R (R Z7679 u52 52) u108 108),(R u1 Z424 1)⟩,⟨Z1396,(R Z5186 u14 14),Z1396,Z1396⟩,⟨(R u49 Z2511 49),(R Z6162 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z7012,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4448,(R Z7795 u52 52),(R u79 Z745 79)⟩,⟨(R u88 Z1649 88),Z5427,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2706 49),Z6547,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3415,(R Z7133 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,(R Z7291 u52 52),(R u65 Z29 65)⟩,⟨(R u86 Z1058 86),(R (R Z4775 u84 84) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 Z2004 104),Z5703,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),Z6783,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z251,Z3882,Z7568,Z251⟩,⟨Z1297,(R Z5103 u14 14),Z1297,Z1297⟩,⟨Z2326,(R Z6011 u108 108),Z2326,Z2326⟩,⟨Z3124,Z6915,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z529 15),(R Z4232 u84 84),(R Z7704 u94 94),(R u15 Z529 15)⟩,⟨Z1433,(R (R Z5226 u84 84) u102 102),Z1433,Z1433⟩,⟨(R u113 Z2534 113),Z6226,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z7040 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4506,(R Z7837 u52 52),(R u79 Z786 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5504,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2761,(R Z6592 u52 52),Z2761,Z2761⟩,⟨Z3510,(R (R (R Z7164 u52 52) u74 74) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7341,(R u65 Z62 65)⟩,⟨Z1142,Z4823,Z1142,Z1142⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5747,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3002,(R Z6826 u52 52),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z320 15),Z4004,Z7595,(R u15 Z320 15)⟩,⟨Z1329,(R Z5127 u14 14),Z1329,Z1329⟩,⟨(R (R Z2370 u14 14) u42 42),Z6062,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3182,Z6969,Z3182,Z3182⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4340,(R Z7728 u94 94),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1493,(R Z5257 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2571 113),Z6310,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3299 127),(R Z7067 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4550,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1799 100),Z5534,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),(R Z6662 u52 52),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3561,Z7192,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R Z7392 u52 52),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4874 u102 102),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2170 106),Z5828,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3037 63),(R Z6860 u52 52),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4134 u14 14),Z7628,(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,(R (R Z5157 u14 14) u102 102),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6102 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3211,(R (R Z6989 u52 52) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z712,Z4402,Z7757,Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5286 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6474 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3353,(R Z7106 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z926,Z4674,Z926,Z926⟩,⟨Z1880,Z5565,Z1880,Z1880⟩,⟨Z2859,(R Z6703 u52 52),Z2859,Z2859⟩,⟨Z3615,Z7237,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R Z7269 u52 52),(R u1 Z9 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4753 u14 14),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1933,Z5639,Z1933,Z1933⟩,⟨(R u49 Z2921 49),(R Z6738 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,Z7459,(R u1 Z213 1)⟩,⟨Z1285,(R Z5088 u14 14),Z1285,Z1285⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z5959 u74 74),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3101,(R (R Z6898 u52 52) u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z449 65),(R Z4182 u14 14),(R Z7685 u52 52),(R u65 Z449 65)⟩,⟨Z1403,(R Z5191 u14 14),Z1403,Z1403⟩,⟨(R u49 Z2515 49),Z6174,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z7024 u52 52),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4458,Z7806,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6559 u52 52),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,(R (R Z7140 u74 74) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z7297,(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4780 u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 Z2010 104),(R Z5721 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2986 u42 42),(R Z6807 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3942,(R Z7580 u94 94),(R (R Z273 u14 14) u22 22)⟩,⟨Z1301,(R Z5109 u14 14),Z1301,Z1301⟩,⟨Z2330,Z6022,Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R Z6921 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4242 u84 84),(R (R Z7709 u52 52) u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,(R Z5232 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z6234,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),(R Z7045 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4522,(R (R Z7846 u52 52) u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨(R Z2776 u22 22),(R Z6611 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3522,(R Z7168 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R (R Z7348 u94 94) u108 108),(R u65 Z71 65)⟩,⟨(R Z1154 u24 24),Z4832,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),Z5751,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3007 106),(R (R Z6834 u94 94) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4018,Z7604,(R u79 Z341 79)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5134 u14 14),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2378,Z6079,Z2378,Z2378⟩,⟨Z3194,Z6973,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4354,(R Z7732 u94 94),(R u15 Z634 15)⟩,⟨(R Z1497 u94 94),(R Z5263 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2575 113),Z6347,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,(R Z7076 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R Z885 u22 22),(R Z4604 u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u100 Z1847 100),Z5539,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2823 63),Z6670,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3577,Z7215,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z7413,Z141⟩,⟨Z1235,Z4890,Z1235,Z1235⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5833,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u127 Z3051 127),Z6873,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4142 u14 14),(R Z7633 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1375,(R (R Z5162 u14 14) u102 102),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6126 u74 74) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,Z6993,Z3220,Z3220⟩⟩,⟨⟨(R Z721 u94 94),Z4412,(R Z7762 u108 108),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5304 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6491,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3372,(R Z7116 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z937,Z4688,Z937,Z937⟩,⟨Z1893,Z5580,Z1893,Z1893⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6708 u52 52),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3619,(R Z7244 u94 94),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7281,(R u65 Z20 65)⟩,⟨(R Z1044 u22 22),(R (R Z4759 u14 14) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1943,Z5649,Z1943,Z1943⟩,⟨(R u113 Z2940 113),(R Z6747 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R (R Z7480 u52 52) u108 108),(R u65 Z227 65)⟩,⟨Z1289,(R (R Z5093 u14 14) u102 102),Z1289,Z1289⟩,⟨Z2300,Z5983,Z2300,Z2300⟩,⟨Z3112,Z6904,Z3112,Z3112⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4194 u84 84),(R Z7691 u94 94),(R (R Z480 u12 12) u14 14)⟩,⟨Z1412,(R Z5211 u84 84),Z1412,Z1412⟩,⟨(R u113 Z2526 113),Z6194,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R Z7029 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4478 u102 102),(R Z7811 u108 108),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z6566,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,(R Z7148 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R Z7321 u94 94),(R u1 Z38 1)⟩,⟨(R u86 Z1109 86),Z4810,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5728,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2990 u42 42),Z6812,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z284,(R Z3984 u84 84),(R Z7586 u94 94),Z284⟩,⟨Z1305,(R Z5113 u14 14),Z1305,Z1305⟩,⟨Z2345,(R Z6030 u74 74),Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R Z6935 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4314,(R Z7719 u94 94),(R u79 Z555 79)⟩,⟨Z1456,(R Z5236 u84 84),Z1456,Z1456⟩,⟨(R u49 Z2547 49),(R Z6250 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R Z7051 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z811,Z4534,(R Z7850 u52 52),Z811⟩,⟨(R Z1786 u36 36),Z5520,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2781,(R Z6620 u52 52),Z2781,Z2781⟩,⟨Z3539,Z7173,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7352 u94 94),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),Z4838,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2110 106),(R Z5792 u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3011 106),(R Z6838 u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z349,Z4032,(R Z7618 u108 108),Z349⟩,⟨Z1344,(R (R Z5139 u14 14) u102 102),Z1344,Z1344⟩,⟨(R u106 Z2386 106),(R Z6089 u52 52),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3198,(R Z6979 u52 52),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),Z4366,Z7742,(R u79 Z648 79)⟩,⟨Z1507,(R Z5267 u84 84),Z1507,Z1507⟩,⟨Z2594,Z6411,Z2594,Z2594⟩,⟨Z3325,(R Z7095 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R Z889 u22 22),(R Z4612 u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u100 Z1854 100),(R Z5553 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2840 127),(R Z6682 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3595,Z7221,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3831,(R Z7423 u94 94),(R (R Z165 u12 12) u36 36)⟩,⟨Z1259,(R (R Z5059 u14 14) u84 84),Z1259,Z1259⟩,⟨Z2191,Z5859,Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R Z6878 u52 52),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4156 u14 14) u102 102),(R Z7642 u94 94),(R u88 Z396 88)⟩,⟨Z1387,(R Z5167 u14 14),Z1387,Z1387⟩,⟨Z2477,(R Z6135 u74 74),Z2477,Z2477⟩,⟨(R Z3227 u94 94),(R Z6998 u52 52),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4420,(R Z7767 u52 52),(R u15 Z728 15)⟩,⟨Z1606,(R Z5308 u84 84),Z1606,Z1606⟩,⟨(R u100 Z2681 100),(R (R Z6521 u52 52) u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3380,(R (R Z7120 u74 74) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z962,Z4698,Z962,Z962⟩,⟨Z1911,Z5584,Z1911,Z1911⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6718,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3635,Z7248,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7286 u108 108),(R u65 Z24 65)⟩,⟨(R u86 Z1051 86),(R Z4767 u14 14),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1950 u40 40),Z5660,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2952 113),Z6762,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R Z7486 u52 52),(R u65 Z238 65)⟩,⟨Z1293,(R Z5099 u14 14),Z1293,Z1293⟩,⟨Z2313,Z5991,Z2313,Z2313⟩,⟨(R Z3120 u108 108),Z6909,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4210 u84 84),(R Z7695 u94 94),(R (R Z484 u14 14) u42 42)⟩,⟨(R u76 Z1426 76),(R Z5220 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2530 113),Z6210,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R Z7034 u52 52),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4494,(R Z7816 u52 52),(R u15 Z766 15)⟩,⟨Z1712,(R Z5477 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R Z6582 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,(R (R Z7158 u74 74) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z7331,(R u1 Z42 1)⟩,⟨(R u86 Z1121 86),(R Z4817 u102 102),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u104 Z2065 104),Z5743,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2995,Z6816,Z2995,Z2995⟩⟩,⟨⟨(R Z295 u102 102),Z3996,Z7591,(R Z295 u102 102)⟩,⟨Z1310,(R (R Z5118 u14 14) u102 102),Z1310,Z1310⟩,⟨Z2351,Z6042,Z2351,Z2351⟩,⟨(R u127 Z3165 127),Z6945,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4326,(R (R (R Z7724 u52 52) u94 94) u108 108),(R u76 Z608 76)⟩,⟨Z1471,(R Z5247 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2551 49),(R Z6282 u52 52),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),(R Z7058 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4542,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1791,Z5529,Z1791,Z1791⟩,⟨(R u86 Z2794 86),Z6626,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3553,Z7180,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3789,(R Z7372 u108 108),(R u65 Z116 65)⟩,⟨Z1181,Z4857,Z1181,Z1181⟩,⟨(R u106 Z2116 106),(R Z5812 u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3025 63),Z6846,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4046,(R (R Z7624 u52 52) u108 108),(R Z375 u40 40)⟩,⟨Z1357,(R Z5144 u14 14),Z1357,Z1357⟩,⟨(R Z2398 u102 102),Z6094,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3202,(R Z6984 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z659 79),(R Z4386 u102 102),Z7746,(R u79 Z659 79)⟩,⟨(R (R Z1524 u14 14) u22 22),(R (R Z5281 u84 84) u102 102),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R u113 Z2621 113),(R Z6440 u52 52),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3335,(R Z7101 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z917,Z4628,Z917,Z917⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5557 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u127 Z2849 127),(R Z6691 u52 52),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3603,(R Z7227 u94 94),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3847,(R Z7440 u94 94),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1265,(R (R (R Z5064 u14 14) u84 84) u102 102),Z1265,Z1265⟩,⟨Z2235,Z5865,Z2235,Z2235⟩,⟨Z3074,Z6883,Z3074,Z3074⟩⟩,⟨⟨(R u1 Z414 1),(R Z4168 u14 14),Z7650,(R u1 Z414 1)⟩,⟨Z1392,(R Z5179 u14 14),Z1392,Z1392⟩,⟨(R u104 Z2495 104),(R (R Z6158 u52 52) u74 74),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3234 63),(R Z7006 u52 52),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4434 u102 102),(R (R Z7788 u52 52) u108 108),(R u15 Z741 15)⟩,⟨(R Z1628 u24 24),(R Z5312 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u100 Z2690 100),Z6535,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3397,(R (R Z7126 u74 74) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z966 u84 84),Z4716,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1918 u102 102),Z5597,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6726 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3642,Z7253,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7263,(R u1 Z6 1)⟩,⟨Z978,Z4728,Z978,Z978⟩,⟨Z1930,Z5606,Z1930,Z1930⟩,⟨(R u49 Z2914 49),(R Z6733 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3860,(R Z7450 u52 52),(R u1 Z199 1)⟩,⟨Z1280,(R (R Z5070 u14 14) u84 84),Z1280,Z1280⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨Z3094,(R (R Z6890 u74 74) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z426 1),(R Z4176 u14 14),(R Z7680 u108 108),(R u1 Z426 1)⟩,⟨Z1398,(R Z5187 u14 14),Z1398,Z1398⟩,⟨(R u49 Z2512 49),(R Z6163 u74 74),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3248 127),(R Z7013 u52 52),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4450,Z7796,(R u79 Z746 79)⟩,⟨(R u88 Z1650 88),Z5429,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2707 49),(R Z6551 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3417,(R (R Z7134 u52 52) u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,Z7292,(R u65 Z30 65)⟩,⟨(R u86 Z1059 86),(R Z4776 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u104 Z2006 104),(R Z5717 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2961,(R Z6790 u52 52),Z2961,Z2961⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3884,Z7576,(R (R Z268 u14 14) u22 22)⟩,⟨Z1298,(R Z5104 u14 14),Z1298,Z1298⟩,⟨Z2327,Z6015,Z2327,Z2327⟩,⟨(R u63 Z3126 63),Z6917,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4234 u84 84),(R Z7706 u94 94),(R u15 Z531 15)⟩,⟨(R u76 Z1436 76),(R Z5229 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2535 113),Z6227,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),(R Z7041 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4508,(R Z7840 u52 52),(R u79 Z787 79)⟩,⟨(R Z1737 u42 42),Z5505,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2765,Z6595,Z2765,Z2765⟩,⟨Z3517,(R (R Z7165 u74 74) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R Z7343 u94 94),(R u65 Z64 65)⟩,⟨Z1145,Z4824,Z1145,Z1145⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5748,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u106 Z3003 106),(R Z6829 u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4006,Z7596,(R u79 Z328 79)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z5129 u14 14) u102 102),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R (R Z2371 u14 14) u42 42),Z6063,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3184,Z6970,Z3184,Z3184⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4346,(R Z7729 u94 94),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1494 u94 94),(R (R Z5259 u84 84) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2572 113),Z6311,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3300 127),(R Z7069 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z864,Z4552,Z864,Z864⟩,⟨Z1808,Z5536,Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R Z6663 u52 52),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3566,Z7194,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7395 u52 52),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4875 u102 102),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2179 106),Z5829,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3045 127),Z6861,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4135 u14 14),(R Z7630 u52 52),(R u88 Z382 88)⟩,⟨Z1369,(R (R Z5159 u14 14) u102 102),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6106 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,(R Z6990 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4406,(R Z7759 u108 108),(R (R Z718 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5288 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6476 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3355,(R (R Z7107 u74 74) u94 94),Z3355,Z3355⟩⟩,⟨⟨Z934,Z4676,Z934,Z934⟩,⟨Z1885,Z5573,Z1885,Z1885⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6704 u52 52),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3616,(R Z7238 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,Z7270,(R u1 Z12 1)⟩,⟨Z1023,(R Z4754 u14 14),Z1023,Z1023⟩,⟨Z1934,Z5640,Z1934,Z1934⟩,⟨(R u49 Z2927 49),(R Z6742 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R Z7465 u52 52),(R u65 Z221 65)⟩,⟨Z1286,(R Z5089 u14 14),Z1286,Z1286⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z5962,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3106,(R Z6899 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),(R Z4184 u14 14),(R Z7686 u52 52),(R u65 Z450 65)⟩,⟨Z1405,(R Z5192 u14 14),Z1405,Z1405⟩,⟨(R u49 Z2518 49),Z6182,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z7025,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4460,(R Z7808 u108 108),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5450,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6560 u52 52),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R (R Z7142 u52 52) u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3726,Z7299,Z35⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4782 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z2013 104),(R Z5722 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2987,Z6808,Z2987,Z2987⟩⟩,⟨⟨Z275,(R Z3978 u14 14),(R (R Z7583 u94 94) u108 108),Z275⟩,⟨Z1302,(R Z5110 u14 14),Z1302,Z1302⟩,⟨Z2342,Z6023,Z2342,Z2342⟩,⟨(R u127 Z3151 127),Z6924,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4244 u84 84),(R Z7710 u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,(R Z5233 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2539 113),Z6242,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3272 63),(R (R Z7048 u74 74) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4524,(R (R Z7847 u52 52) u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1782,Z5510,Z1782,Z1782⟩,⟨(R Z2777 u22 22),Z6615,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3524,(R (R Z7170 u52 52) u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3762,(R Z7349 u94 94),(R Z87 u74 74)⟩,⟨(R u88 Z1156 88),Z4834,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2105 u42 42),Z5752,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3008 106),(R Z6835 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4020,(R Z7607 u108 108),(R u79 Z343 79)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5135 u14 14),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u106 Z2380 106),(R Z6082 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3195,Z6976,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),Z4356,Z7733,(R u79 Z645 79)⟩,⟨Z1499,(R Z5264 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2576 113),Z6402,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3320,(R (R Z7079 u52 52) u74 74),Z3320,Z3320⟩⟩,⟨⟨(R Z886 u22 22),(R Z4606 u102 102),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u100 Z1848 100),Z5540,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),(R Z6674 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,(R Z7216 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3828,(R Z7420 u52 52),(R Z162 u12 12)⟩,⟨Z1236,Z4891,Z1236,Z1236⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5834,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3056 127),(R Z6874 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4146 u14 14),(R (R Z7638 u94 94) u108 108),(R u88 Z391 88)⟩,⟨Z1376,(R (R Z5163 u14 14) u102 102),Z1376,Z1376⟩,⟨Z2454,(R (R Z6127 u74 74) u94 94),Z2454,Z2454⟩,⟨Z3224,Z6995,Z3224,Z3224⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4414,(R Z7763 u52 52),(R (R Z722 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5305 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R Z6494 u94 94),Z2645,Z2645⟩,⟨Z3375,(R Z7117 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z940,Z4692,Z940,Z940⟩,⟨Z1894,Z5581,Z1894,Z1894⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6711,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3620,(R (R Z7245 u52 52) u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R Z7283 u108 108),(R u65 Z21 65)⟩,⟨(R Z1045 u22 22),(R Z4764 u14 14),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1944,Z5650,Z1944,Z1944⟩,⟨(R u113 Z2943 113),(R Z6753 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z7481 u108 108),(R u65 Z232 65)⟩,⟨Z1290,(R Z5094 u14 14),Z1290,Z1290⟩,⟨Z2303,(R Z5985 u94 94),Z2303,Z2303⟩,⟨Z3115,Z6905,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z481 u12 12) u14 14) u42 42),(R Z4198 u84 84),(R (R Z7692 u94 94) u108 108),(R (R (R Z481 u12 12) u14 14) u42 42)⟩,⟨Z1421,(R (R Z5213 u84 84) u102 102),Z1421,Z1421⟩,⟨(R u113 Z2527 113),Z6195,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z7030 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4480 u102 102),(R Z7812 u52 52),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5460,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6567,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R (R Z7149 u52 52) u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7322,(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4811,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5730,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2991 u42 42),(R Z6813 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u86 Z285 86),Z3990,(R Z7587 u94 94),(R u86 Z285 86)⟩,⟨Z1306,(R Z5114 u14 14),Z1306,Z1306⟩,⟨Z2347,(R Z6031 u74 74),Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z6936,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4316,(R (R Z7720 u52 52) u94 94),(R u79 Z556 79)⟩,⟨Z1464,(R (R Z5238 u84 84) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2548 49),Z6254,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),(R Z7052 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4536,(R Z7852 u52 52),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1787 u36 36),Z5521,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2783 86),Z6621,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3540,Z7175,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R Z7359 u52 52),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R Z4850 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2112 106),(R Z5802 u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3013,Z6840,Z3013,Z3013⟩⟩,⟨⟨Z353,Z4034,(R Z7620 u52 52),Z353⟩,⟨Z1349,(R Z5140 u14 14),Z1349,Z1349⟩,⟨(R u106 Z2387 106),(R Z6090 u52 52),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3199,Z6980,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),Z4370,(R Z7743 u108 108),(R u79 Z656 79)⟩,⟨Z1513,(R (R Z5277 u84 84) u102 102),Z1513,Z1513⟩,⟨(R u49 Z2609 49),Z6412,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,(R (R Z7096 u74 74) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u86 Z907 86),(R Z4616 u102 102),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5554 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u127 Z2841 127),(R Z6683 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3598,(R Z7222 u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3832,(R Z7434 u94 94),(R (R Z166 u12 12) u36 36)⟩,⟨Z1260,(R (R Z5060 u14 14) u84 84),Z1260,Z1260⟩,⟨Z2198,Z5860,Z2198,Z2198⟩,⟨(R u127 Z3063 127),Z6879,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4158 u14 14),(R Z7647 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1388,(R Z5168 u14 14),Z1388,Z1388⟩,⟨(R Z2478 u40 40),(R Z6139 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3228 u94 94),Z6999,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),Z4422,Z7768,(R u15 Z730 15)⟩,⟨Z1618,(R Z5309 u84 84),Z1618,Z1618⟩,⟨Z2684,(R (R Z6522 u52 52) u94 94),Z2684,Z2684⟩,⟨Z3392,(R (R (R Z7123 u74 74) u94 94) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z963,Z4706,Z963,Z963⟩,⟨Z1912,Z5585,Z1912,Z1912⟩,⟨(R u104 Z2897 104),(R Z6720 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3637,Z7249,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z7287 u52 52),(R u65 Z25 65)⟩,⟨(R u86 Z1052 86),(R Z4770 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6768 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R Z7487 u52 52),(R u65 Z239 65)⟩,⟨Z1294,(R Z5100 u14 14),Z1294,Z1294⟩,⟨Z2318,Z5999,Z2318,Z2318⟩,⟨(R Z3121 u108 108),(R Z6912 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u42 42),(R (R Z4218 u84 84) u102 102),(R Z7696 u94 94),(R (R (R Z485 u12 12) u14 14) u42 42)⟩,⟨Z1427,(R Z5222 u84 84),Z1427,Z1427⟩,⟨(R u113 Z2531 113),(R Z6214 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z7035 u52 52),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z767 15),Z4498,Z7817,(R u15 Z767 15)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5495,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2745 113),(R Z6583 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3500,(R (R Z7160 u52 52) u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,(R Z7332 u94 94),(R u1 Z43 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4818,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u104 Z2066 104),Z5744,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u106 Z2997 106),Z6817,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z300,Z3998,(R Z7592 u108 108),Z300⟩,⟨Z1316,(R Z5123 u14 14),Z1316,Z1316⟩,⟨Z2356,Z6050,Z2356,Z2356⟩,⟨(R u127 Z3166 127),(R Z6960 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4328,(R (R Z7725 u94 94) u108 108),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1490,(R Z5254 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2568 113),Z6286,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),(R (R Z7063 u74 74) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4544,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1796 100),Z5530,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u86 Z2797 86),Z6627,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3557,(R Z7185 u52 52),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R Z7374 u52 52),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4858,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2135,(R Z5813 u102 102),Z2135,Z2135⟩,⟨(R u63 Z3030 63),Z6847,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4048,(R Z7625 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1362,(R Z5145 u14 14),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6095,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3203,(R Z6986 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),(R Z4388 u102 102),Z7747,(R u79 Z660 79)⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z5282 u84 84) u102 102),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u113 Z2622 113),(R Z6450 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3341,(R (R Z7102 u74 74) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z922,Z4634,Z922,Z922⟩,⟨Z1871,(R Z5558 u102 102),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6692 u52 52),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3604,Z7228,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3848,(R (R Z7441 u52 52) u94 94),(R u76 Z178 76)⟩,⟨Z1267,(R (R Z5065 u14 14) u84 84),Z1267,Z1267⟩,⟨(R Z2236 u108 108),Z5869,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3083,(R Z6884 u74 74),Z3083,Z3083⟩⟩,⟨⟨(R u1 Z415 1),(R Z4170 u14 14),(R Z7662 u108 108),(R u1 Z415 1)⟩,⟨Z1393,(R Z5180 u14 14),Z1393,Z1393⟩,⟨(R Z2503 u108 108),(R (R Z6159 u52 52) u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3237 63),Z7007,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4436 u102 102),(R Z7789 u108 108),(R u79 Z742 79)⟩,⟨Z1629,Z5419,Z1629,Z1629⟩,⟨(R Z2695 u84 84),Z6538,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3399,(R (R Z7127 u74 74) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R Z967 u84 84),Z4718,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5599 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2903 88),(R Z6728 u52 52),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3644,(R Z7254 u52 52),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32807 ok32807)
