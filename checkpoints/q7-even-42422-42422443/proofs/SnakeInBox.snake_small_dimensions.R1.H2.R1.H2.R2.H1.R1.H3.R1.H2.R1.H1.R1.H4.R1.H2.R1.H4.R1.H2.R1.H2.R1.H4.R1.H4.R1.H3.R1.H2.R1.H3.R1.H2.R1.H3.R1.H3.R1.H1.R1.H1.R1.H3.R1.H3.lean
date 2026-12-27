import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s10225 : Store4 := (node (node (node (node (node (lf 1106053) (lf 7315693637) (lf 136347495825452) (lf 1106053)) (node (lf 1237139) (lf 16712130803) (lf 882786895388934164) (lf 1237139)) (node (lf 24741897609229) (lf 3424567) (lf 1098993765584617528) (lf 24741897609229)) (node (lf 1663173) (lf 102260219002896) (lf 1663173) (lf 1663173))) (node (node (lf 11074084997) (lf 1884388) (lf 136347495825460) (lf 11074084997)) (node (lf 6107144219) (lf 8389615675) (lf 1098999265290518548) (lf 6107144219)) (node (lf 64324987412501) (lf 3391835) (lf 134155184308340) (lf 64324987412501)) (node (lf 102158438020455122562727954) (lf 1116978477548273692) (lf 102158438020455122562727954) (lf 102158438020455122562727954))) (node (node (lf 2885787659) (lf 138554371817700) (lf 666607515399782408) (lf 2885787659)) (node (lf 188431) (lf 1139548161054703836) (lf 7748515306650433257508) (lf 188431)) (node (lf 12550824091) (lf 3441009) (lf 12550824091) (lf 12550824091)) (node (lf 1108004270019068054) (lf 119852807585832) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 1224996691971768328) (lf 16309182643) (lf 118756651499532) (lf 1224996691971768328)) (node (lf 88255274414891845003001860) (lf 3326221) (lf 891810587452309554) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 85764859985936) (lf 1614019) (lf 1614019)) (node (lf 193522637217886) (lf 119852807651372) (lf 193522637217886) (lf 193522637217886)))) (node (node (node (lf 1204359) (lf 6778560549) (lf 102262098051124) (lf 1204359)) (node (lf 14429905047) (lf 16577650871) (lf 118757188370452) (lf 14429905047)) (node (lf 1400999) (lf 3547567) (lf 134155183489080) (lf 1400999)) (node (lf 14832722061) (lf 85764860084252) (lf 14832722061) (lf 14832722061))) (node (node (lf 11074183301) (lf 7315742795) (lf 100063075008566) (lf 11074183301)) (node (lf 14698373275) (lf 16980599003) (lf 801730897383931940) (lf 14698373275)) (node (lf 64324987297813) (lf 3440993) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 85768349843484) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 11476770955) (lf 1657395039200723052) (lf 972867688592605192) (lf 11476770955)) (node (lf 6509830173) (lf 974959) (lf 9002902910864219226148) (lf 6509830173)) (node (lf 16845856923) (lf 3539313) (lf 16845856923) (lf 16845856923)) (node (lf 1794139) (lf 7516618792) (lf 1794139) (lf 1794139))) (node (node (lf 12013707411) (lf 68727597867093) (lf 6567779561946705330196) (lf 12013707411)) (node (lf 125355399856260) (lf 3391773) (lf 9002893911361545863218) (lf 125355399856260)) (node (lf 1613893) (lf 7516520464) (lf 1613893) (lf 1613893)) (node (lf 1585337444088922144) (lf 138546787024940) (lf 1585337444088922144) (lf 1585337444088922144)))) (node (node (node (lf 4630585349) (lf 1876133) (lf 6443139124) (lf 4630585349)) (node (lf 14563844233) (lf 16712130805) (lf 972885281584218132) (lf 14563844233)) (node (lf 837769598262853778) (lf 3342661) (lf 120960776175684) (lf 837769598262853778)) (node (lf 1941725) (lf 85765396987932) (lf 1941725) (lf 1941725))) (node (node (lf 11208302727) (lf 15906726059) (lf 1135009369000935482) (lf 11208302727)) (node (lf 1279039888305635340) (lf 2072701) (lf 9002812838871671652388) (lf 1279039888305635340)) (node (lf 135252212596886) (lf 3539297) (lf 135252212596886) (lf 135252212596886)) (node (lf 1531287650685304852) (lf 819740899725983772) (lf 1531287650685304852) (lf 1531287650685304852))) (node (node (lf 9887652990688889487364) (lf 16577896691) (lf 9002812823478508863496) (lf 9887652990688889487364)) (node (lf 417827) (lf 8658067569) (lf 1098999266364260388) (lf 417827)) (node (lf 2072763) (lf 3187075) (lf 2072763) (lf 2072763)) (node (lf 990912328639266970) (lf 7516880936) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 12013756563) (lf 68727329169461) (lf 972867689397911572) (lf 12013756563)) (node (lf 22542605918217) (lf 3178789) (lf 9003074055346641010738) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 102258474123280) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990885) (lf 102262098051116) (lf 1990885) (lf 1990885)))) (node (node (node (lf 4630683653) (lf 1892519) (lf 119854284357684) (lf 4630683653)) (node (lf 14496727176) (lf 2056315) (lf 9002920916466635718676) (lf 14496727176)) (node (lf 31339638579221) (lf 3391829) (lf 1062968272603676742) (lf 31339638579221)) (node (lf 1663175) (lf 963856087935975452) (lf 1663175) (lf 1663175))) (node (node (lf 13356032135) (lf 68727060930661) (lf 136347495825492) (lf 13356032135)) (node (lf 14832345237) (lf 1711438235534524524) (lf 118758262112292) (lf 14832345237)) (node (lf 1531963) (lf 3244397) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248573974) (lf 85769423847452) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 85771370446980) (lf 16577880275) (lf 666609714423037964) (lf 85771370446980)) (node (lf 1466531) (lf 8657969249) (lf 1098969576328593446) (lf 1466531)) (node (lf 516151) (lf 3490021411) (lf 516151) (lf 516151)) (node (lf 138553297944732) (lf 100059182432300) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 29139004465171) (lf 138554908754148) (lf 765693304271880212) (lf 29139004465171)) (node (lf 1400875) (lf 3424553) (lf 1098986069003108408) (lf 1400875)) (node (lf 1663051) (lf 7516618768) (lf 1663051) (lf 1663051)) (node (lf 1990887) (lf 138546787287084) (lf 1990887) (lf 1990887))))) (node (node (node (node (lf 1138821) (lf 7315693605) (lf 138546787516460) (lf 1138821)) (node (lf 1237127) (lf 16712130791) (lf 891794094777892884) (lf 1237127)) (node (lf 59926403964965) (lf 3359035) (lf 14765719608) (lf 59926403964965)) (node (lf 1810635) (lf 6443139088) (lf 1810635) (lf 1810635))) (node (node (lf 13221568645) (lf 16644882660) (lf 138546787516468) (lf 13221568645)) (node (lf 6107389979) (lf 8255135803) (lf 9003074038853966594068) (lf 6107389979)) (node (lf 31339638464533) (lf 3318163) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438020456222074355730) (lf 1134992876326191132) (lf 102158438020456222074355730) (lf 102158438020456222074355730))) (node (node (lf 5033271307) (lf 7584211051) (lf 9002677715489687502856) (lf 5033271307)) (node (lf 1269911) (lf 1056891) (lf 972885282657959972) (lf 1269911)) (node (lf 16845856947) (lf 3457393) (lf 16845856947) (lf 16845856947)) (node (lf 1108004270018969750) (lf 6442811432) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 5570453523) (lf 2007157) (lf 1098955282677432332) (lf 5570453523)) (node (lf 88255274414894044026257412) (lf 3457297) (lf 118759201636402) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 85765396856848) (lf 1630403) (lf 1630403)) (node (lf 193520556818464) (lf 6442876972) (lf 193520556818464) (lf 193520556818464)))) (node (node (node (lf 1204363) (lf 1941733) (lf 1116994970222805044) (lf 1204363)) (node (lf 10134659209) (lf 1693423836756623476) (lf 120956211626004) (lf 10134659209)) (node (lf 1392806) (lf 3178821) (lf 1099008059235991608) (lf 1392806)) (node (lf 1810629) (lf 85765396955164) (lf 1810629) (lf 1810629))) (node (node (lf 13221666949) (lf 7315742763) (lf 1135007169977679926) (lf 13221666949)) (node (lf 1286173) (lf 16980598971) (lf 7231925407792333471780) (lf 1286173)) (node (lf 11363716797751741530148) (lf 3473761) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 46734814781461) (lf 85769423585308) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 11476885643) (lf 202318730371182) (lf 9002749773083725561864) (lf 11476885643)) (node (lf 6509830161) (lf 2056439) (lf 9002956954059747770404) (lf 6509830161)) (node (lf 138001260109979) (lf 3252619) (lf 138001260109979) (lf 138001260109979)) (node (lf 12765696389844703002650) (lf 138546787024936) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 14161191059) (lf 68727597867061) (lf 738671706507608084) (lf 14161191059)) (node (lf 1368103) (lf 3473693) (lf 9002902918560800620594) (lf 1368103)) (node (lf 11953940565910645915652) (lf 3490021392) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 100061195714604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)))) (node (node (node (lf 2483134469) (lf 15369543845) (lf 7516880948) (lf 2483134469)) (node (lf 10067542152) (lf 16712130777) (lf 990899680093700116) (lf 10067542152)) (node (lf 1089971177395601554) (lf 3424585) (lf 1062968272469459012) (lf 1089971177395601554)) (node (lf 1810573) (lf 819740897712635932) (lf 1810573) (lf 1810573))) (node (node (lf 13355786375) (lf 16846250155) (lf 119854284357716) (lf 13355786375)) (node (lf 10537361557) (lf 14020102025499227619436) (lf 882795691481956388) (lf 10537361557)) (node (lf 31339772813353) (lf 3162467) (lf 31339772813353) (lf 31339772813353)) (node (lf 1531287650685190164) (lf 837755298235498524) (lf 1531287650685190164) (lf 1531287650685190164))) (node (node (lf 9887652997285959254020) (lf 16846332147) (lf 118756383064072) (lf 9887652997285959254020)) (node (lf 1351843) (lf 8658067553) (lf 9003074047650059616292) (lf 1351843)) (node (lf 2072733) (lf 3391869) (lf 2072733) (lf 2072733)) (node (lf 1126020317460381850) (lf 138546787287080) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 14161240211) (lf 139104933028083) (lf 8707601874500905631764) (lf 14161240211)) (node (lf 31338833174537) (lf 3227941) (lf 945863679390810168) (lf 31338833174537)) (node (lf 4765294601) (lf 5637570576) (lf 4765294601) (lf 4765294601)) (node (lf 1876163) (lf 117653516222508) (lf 1876163) (lf 1876163)))) (node (node (node (lf 4630814725) (lf 16577781959) (lf 7516979252) (lf 4630814725)) (node (lf 1269787) (lf 8389615731) (lf 972892978165727252) (lf 1269787)) (node (lf 64325255864371) (lf 3424597) (lf 120960776290386) (lf 64325255864371)) (node (lf 1654982) (lf 981870486713892892) (lf 1654982) (lf 1654982))) (node (node (lf 1122313) (lf 68727060930605) (lf 138546787516500) (lf 1122313)) (node (lf 990878240020267148) (lf 139105067245789) (lf 120957285367844) (lf 990878240020267148)) (node (lf 11585104751532957909018) (lf 3309933) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 119311441748167) (lf 1134992876326518812) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1224988445433233416) (lf 16577880243) (lf 9002677717688710758412) (lf 1224988445433233416)) (node (lf 1351717) (lf 3187075) (lf 9002812842170206535722) (lf 1351717)) (node (lf 565315) (lf 4496719916) (lf 565315) (lf 565315)) (node (lf 794719) (lf 102258474123308) (lf 794719) (lf 794719))) (node (node (lf 46732801187861) (lf 2023543) (lf 9002776801278559600660) (lf 46732801187861)) (node (lf 10994736873683535806474) (lf 3162411) (lf 1098987168514752568) (lf 10994736873683535806474)) (node (lf 1486246156182241290) (lf 136347495333904) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1990891) (lf 117655261069356) (lf 1990891) (lf 1990891))))) (node (node (node (node (lf 1204357) (lf 7852564549) (lf 100062001020980) (lf 1204357)) (node (lf 1499287) (lf 16712130775) (lf 909808493555810324) (lf 1499287)) (node (lf 59926403964941) (lf 3506491) (lf 129756868476984) (lf 59926403964941)) (node (lf 1941707) (lf 7516880912) (lf 1941707) (lf 1941707))) (node (node (lf 10000375941) (lf 2031846) (lf 1135043453861691444) (lf 10000375941)) (node (lf 12550643867) (lf 16980599027) (lf 972868789983297572) (lf 12550643867)) (node (lf 64325255864357) (lf 3375457) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771729391762) (lf 837755296490618908) (lf 1089988771729391762) (lf 1089988771729391762))) (node (node (lf 5033517067) (lf 7584211047) (lf 6567779555349635563528) (lf 5033517067)) (node (lf 1261718) (lf 1056879) (lf 9002893903664964468772) (lf 1261718)) (node (lf 12550758555) (lf 3482023) (lf 12550758555) (lf 12550758555)) (node (lf 16711885015) (lf 7516553256) (lf 16711885015) (lf 16711885015))) (node (node (lf 10134659219) (lf 66528306159701) (lf 972885281047347212) (lf 10134659219)) (node (lf 11074289796) (lf 3490065) (lf 120958224891954) (lf 11074289796)) (node (lf 1663171) (lf 85767544340496) (lf 1663171) (lf 1663171)) (node (lf 1585337444088922144) (lf 7516618796) (lf 1585337444088922144) (lf 1585337444088922144)))) (node (node (node (lf 7158066364012550996100) (lf 2007269) (lf 1135009369000722484) (lf 7158066364012550996100)) (node (lf 14563860629) (lf 13872528070710259515448) (lf 1062930883168108564) (lf 14563860629)) (node (lf 1466419) (lf 3227973) (lf 972892981386952772) (lf 1466419)) (node (lf 1941701) (lf 85767544438812) (lf 1941701) (lf 1941701))) (node (node (lf 13221798021) (lf 7181262891) (lf 102261024522298) (lf 13221798021)) (node (lf 10477894764999764770828) (lf 16846119099) (lf 7305712384087305895972) (lf 10477894764999764770828)) (node (lf 93696104730989123407855638) (lf 3490145) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158293) (lf 1116978477548339228) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 13624500363) (lf 202318730371180) (lf 972868788104249352) (lf 13624500363)) (node (lf 303139) (lf 2048246) (lf 1098997067341004836) (lf 303139)) (node (lf 138001260044443) (lf 3424633) (lf 138001260044443) (lf 138001260044443)) (node (lf 12765696389844702937114) (lf 102262098051112) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 12013723795) (lf 66528306045013) (lf 7231862348601457147924) (lf 12013723795)) (node (lf 1035927981061849222) (lf 3490077) (lf 9002920932959310135346) (lf 1035927981061849222)) (node (lf 125357547602052) (lf 5637505040) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892581) (lf 100063074762796) (lf 1892581) (lf 1892581)))) (node (node (node (lf 4630618117) (lf 2023655) (lf 138546787287092) (lf 4630618117)) (node (lf 14496743572) (lf 16712114393) (lf 9002893894868871446548) (lf 14496743572)) (node (lf 1089973376418857106) (lf 3162443) (lf 1098997069488488516) (lf 1089973376418857106)) (node (lf 1941645) (lf 837755296490553372) (lf 1941645) (lf 1941645))) (node (node (lf 11208417415) (lf 15772246187) (lf 7516979284) (lf 11208417415)) (node (lf 10537361549) (lf 1711438235534573684) (lf 891802890870915108) (lf 10537361549)) (node (lf 66524279136309) (lf 3309923) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 963856087936303132) (lf 1761367) (lf 1761367))) (node (node (lf 10537246859) (lf 16443662547) (lf 1098953083654176776) (lf 10537246859)) (node (lf 1368227) (lf 8658034801) (lf 9002812839971183280166) (lf 1368227)) (node (lf 16912957596) (lf 3416479) (lf 16912957596) (lf 16912957596)) (node (lf 16980353243) (lf 7516979240) (lf 16980353243) (lf 16980353243))) (node (node (lf 14161436819) (lf 139104933028069) (lf 9002749779680795328532) (lf 14161436819)) (node (lf 31338833158153) (lf 3309861) (lf 118760409694264) (lf 31338833158153)) (node (lf 22012280840) (lf 119852807651344) (lf 22012280840) (lf 22012280840)) (node (lf 1876131) (lf 6443139116) (lf 1876131) (lf 1876131)))) (node (node (node (lf 9463472261) (lf 15503777959) (lf 136347495694388) (lf 9463472261)) (node (lf 1946378259) (lf 8389615723) (lf 990907376675209236) (lf 1946378259)) (node (lf 29140480991253) (lf 3424599) (lf 1098997070428012626) (lf 29140480991253)) (node (lf 1728595) (lf 85768349777948) (lf 1728595) (lf 1728595))) (node (node (lf 2751602697) (lf 13429734148749317144620) (lf 972854494452875272) (lf 2751602697)) (node (lf 270351) (lf 16980599029) (lf 1062939679261130788) (lf 270351)) (node (lf 11585104751532957843482) (lf 3342701) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 119311441649815) (lf 3490021416) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1224996691971784716) (lf 16846315731) (lf 990882087370522636) (lf 1224996691971784716)) (node (lf 29140078370853) (lf 3318163) (lf 118758664765482) (lf 29140078370853)) (node (lf 614467) (lf 5637505059) (lf 614467) (lf 614467)) (node (lf 778331) (lf 5637570604) (lf 778331) (lf 778331))) (node (node (lf 85771907383428) (lf 8121147479) (lf 801722101290909716) (lf 85771907383428)) (node (lf 90068884532266470469812234) (lf 3309867) (lf 118760812396600) (lf 90068884532266470469812234)) (node (lf 12175328519691862294538) (lf 138546787024912) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8929278100447367282850) (lf 119854284357676) (lf 8929278100447367282850) (lf 8929278100447367282850))))) (node (node (node (node (lf 1138823) (lf 7852564517) (lf 102261024309300) (lf 1138823)) (node (lf 1761431) (lf 16712130743) (lf 945837291111645204) (lf 1761431)) (node (lf 59926403915789) (lf 3350935) (lf 134154915053624) (lf 59926403915789)) (node (lf 1663117) (lf 138546787287056) (lf 1663117) (lf 1663117))) (node (node (lf 11074117765) (lf 2031844) (lf 100062001266742) (lf 11074117765)) (node (lf 14698127515) (lf 16980599019) (lf 990885387516067876) (lf 14698127515)) (node (lf 64325255864341) (lf 3408225) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089990970752647314) (lf 85767544537116) (lf 1089990970752647314) (lf 1089990970752647314))) (node (node (lf 10403029131) (lf 202317723713644) (lf 738665109437841416) (lf 10403029131)) (node (lf 2214830097) (lf 1007727) (lf 972886382169604132) (lf 2214830097)) (node (lf 16845856939) (lf 3506545) (lf 16845856939) (lf 16845856939)) (node (lf 16644776150) (lf 6442876968) (lf 16644776150) (lf 16644776150))) (node (node (lf 10403094675) (lf 68727329415221) (lf 972886380558991372) (lf 10403094675)) (node (lf 15302172834) (lf 3522833) (lf 1098976173398360114) (lf 15302172834)) (node (lf 1728707) (lf 5637472272) (lf 1728707) (lf 1728707)) (node (lf 1585337444088922144) (lf 136347495333932) (lf 1585337444088922144) (lf 1585337444088922144)))) (node (node (node (lf 2483101701) (lf 1876165) (lf 119852807913524) (lf 2483101701)) (node (lf 14563860617) (lf 13872528070710259515448) (lf 1098959680723943444) (lf 14563860617)) (node (lf 32439284441139) (lf 3293509) (lf 990907379896434756) (lf 32439284441139)) (node (lf 1613965) (lf 85769423487004) (lf 1613965) (lf 1613965))) (node (node (lf 10134560903) (lf 16846266603) (lf 102262098264122) (lf 10134560903)) (node (lf 1279039888305635348) (lf 9298289549712696230074) (lf 990889785562644516) (lf 1279039888305635348)) (node (lf 135801968418983) (lf 3514795) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 1134992876326256668) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 24740957921293) (lf 7718199347) (lf 801715504221143048) (lf 24740957921293)) (node (lf 352291) (lf 8658067577) (lf 1062970469345230884) (lf 352291)) (node (lf 1532061) (lf 3449251) (lf 1532061) (lf 1532061)) (node (lf 121510733439179) (lf 6443139112) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 14161207443) (lf 66528305913909) (lf 7748371182666264117268) (lf 14161207443)) (node (lf 31338833174565) (lf 3522845) (lf 1098999267303784498) (lf 31338833174565)) (node (lf 1630279) (lf 7516553232) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 102260219002924) (lf 1925349) (lf 1925349)))) (node (node (node (lf 2483200005) (lf 1892551) (lf 117654187327540) (lf 2483200005)) (node (lf 14496743560) (lf 136905708437720) (lf 9002902902068126203924) (lf 14496743560)) (node (lf 31339638579237) (lf 3293523) (lf 1098999268511744068) (lf 31339638579237)) (node (lf 1062970471896088716) (lf 85767544471580) (lf 1062970471896088716) (lf 1062970471896088716))) (node (node (lf 13355901063) (lf 1941613) (lf 138546787385428) (lf 13355901063)) (node (lf 10537312397) (lf 1711438235534573676) (lf 945846087204667428) (lf 10537312397)) (node (lf 66524279119913) (lf 3178861) (lf 66524279119913) (lf 66524279119913)) (node (lf 12618104422856248672278) (lf 85768350105628) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 10537246853) (lf 16443662515) (lf 1062968268442927112) (lf 10537246853)) (node (lf 1400995) (lf 8658034785) (lf 118758396330022) (lf 1400995)) (node (lf 516155) (lf 3383707) (lf 516155) (lf 516155)) (node (lf 14832853149) (lf 138546787516456) (lf 14832853149) (lf 14832853149))) (node (node (lf 1220629) (lf 1135043461982863588) (lf 747678905762365460) (lf 1220629)) (node (lf 1333088032240467976) (lf 3326245) (lf 120959432949816) (lf 1333088032240467976)) (node (lf 22012264456) (lf 6442876944) (lf 22012264456) (lf 22012264456)) (node (lf 1925351) (lf 7516880940) (lf 1925351) (lf 1925351)))) (node (node (node (lf 10000343173) (lf 16644882660) (lf 138546787385396) (lf 10000343173)) (node (lf 3959660571) (lf 8389615707) (lf 1098997066267262996) (lf 3959660571)) (node (lf 64324987412517) (lf 3359067) (lf 1098999269451268178) (lf 64324987412517)) (node (lf 50033618231379) (lf 85769423519772) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 9195012228) (lf 13429788191944845590572) (lf 6051198663690790535176) (lf 9195012228)) (node (lf 221199) (lf 16980599021) (lf 1098968476816965668) (lf 221199)) (node (lf 12550824107) (lf 3408241) (lf 12550824107) (lf 12550824107)) (node (lf 118211661586583) (lf 5637505064) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1224996691971784712) (lf 16846315699) (lf 9002812825677532119052) (lf 1224996691971784712)) (node (lf 88255274378863047984037892) (lf 3293453) (lf 882803388063350834) (lf 88255274378863047984037892)) (node (lf 680003) (lf 5637693484) (lf 680003) (lf 680003)) (node (lf 778327) (lf 117653515960364) (lf 778327) (lf 778327))) (node (node (lf 5838921751) (lf 7986667575) (lf 9002812830075578630164) (lf 5838921751)) (node (lf 1053944578863022218) (lf 3424565) (lf 118761349333048) (lf 1053944578863022218)) (node (lf 1794251) (lf 100061195714576) (lf 1794251) (lf 1794251)) (node (lf 1876069) (lf 7516979244) (lf 1876069) (lf 1876069))))))
set_option maxRecDepth 524288 in
private def p10225 : Prog := (q (q (ReplayFast.packedGroup 6 0xc52067c0cf02b113d6020822b01f50196032807c89c7085416644dd8246049c22540c3818602ea24dc25b0229038e00d80e28923012407f4293819607a2058c0c9016102de05b8292819b048c0664425803a00c401f437b827e0552012c0b700490ab600f803e846308c4120409d881602740bd40e382d60ab4071430780360dec0b542b981920c1a127c2d901ce087609c824a83430b4c15c403980720872039c07304690386021822901c1038e00d80e280c7018c12781a08843041c06f42f580820142029c04305ea0b7c029441d806605c2116c045045a05f2205c04100a50f9e0dd83ad842e05c2011c20f00450dee15680de84b7097c12d42b785420ada1abc0bf00bd0c1616980c906090d56194816c86a70b4c182434f813e04ee150813a8693032c0b64345819202841754227853e0812039c07300de0312052c0a5018904b603f812c844b08940f68226868707a4292805c867b08cc07f42ed819207a2057c2ed015d01a60878068866f021c0e1430582da07fe0ff82b4840b0b4c102412d84fe04b2176c2ed0609093611d824c804b009402c409d85c20c4203cc07901390cd60ff816c859f021404a41eb83d60c9a12ac255059d039601e824701ca0182174c2e10679096e12d82cc84930ba412442ad85ee0c420e9c2ad03a5027604e80ae865f032402780e706120cac05f82e300b906e613f807f03710c8e05182a302790c860bf81d0843b08740b8431f853e0732162c2c502a60c7a179c2f3047d0c7e1d68421058a05441f3840b013e10741bd804f0613032418442c58842109420e83e704760dec126c2d1063e039a123c24d058a091a18fc32706560c0c18e82b7058e0922184c0e705ba02c2183c2e904950bae05882dd02d9072e017803e833f028414f819f03950ba60b6813982720d1a088c21902210b9e058806105c60baa102c16d056e07fe1818326805f00bc06240e585ce0d22010c02101c907a6169816c80030004004807c815b031c05641e585ae07920eec1dd03d1068e06a81fe82f7056c102415d820e0ba20acc22d02b103ee06780fa81c305740bd40cd819a0382071c0cd01c505ae0ad816a82bf057c0d141cd83ba0732173c30905cd0bb619782ec85cb0cbc17242f7860e0bda170c30705c10b7e19182de862f0c8c18b431d868a0d0a18dc34f06350bfe1a782fe86330d3c18e4313869e0c4a181c35506a507ae1aa832083c70d5418c41e186ae0c7a0efc3570605055e19a81ea8277055c09d413d82ae04f20e5c1dd039506de0ef81b68373077c0dc417d82ba05f20d0c15f0341069e0ed81e082c3076c0f1402382c2008a088c0d5066d039e06581e680d3055c03440d381a6039a014c02901c903b606a80ec81ff035c07f40d981b20442089c0d9022505c60b18170822b036408a416782ce069a026c0d7009909de106827685f30d3c17c4301869e0c02230c287010a04c21a8c351035a06a42484351893606bc28641a582ce0692198c1ad0a1d0bbe105822283e7084c0648331015e0c2417741e981460a8c0cf81ca815b013c0f980ac82db076c0f44023804605b21a6c34f0699084e0ed80c903c900b6109802c8697128428b81ab0a3d0696130807503490a4e01282928673030c0494337806203b2167c16700d6069211ac1670349013611a804d01fd09ae167826b056903f608280fc86670b4415a432d810e070218ac015040b08040b540fd840208ac0ad80cf0082005407e820502d503a60618096805b00b407441f5843a07d2187c07b015d07fe105821903fd0bee1a98355067d079e0ed82d903cd0ba6101822b019e010419c80fb0a520bc20acc04501f504b60ac812c85bb0c9c153c35505d10a96043809683ff0a9c15281fc83eb035429141f3817e017209cc32f0659009e108802701d10346042809680d30a8c051813a803307ac199823e800f07fc108820f097213d4066801b0032001c03480e2800f084425c820b0a0a083410784f5003204e4068846103ea07cc0818007066e0bec26e84d7028a03c4229801d0102031200cc2f505ba0c3c10784f504220834105850501a211840ad84b90036141c0ff80190912009405b831500f901a610784f504220834105850501a2118425c85070252047c24484e300d2009405b807c8273083c27a82110972006c066820d0a0e082c28281ff03ea07bc06f80e10206001c09c43378206042426e42f385b60bca199c33706a20cca17dc1f503de040c17d4339819a004c08380e2862b056c00c816b091206a403584fe85f703fc26e42db86960ce209cc11f02721372102c20505f504e607f813f09c5034625c81070026141c06681ff03ea07c40ad831501a214b407184e3091201a408a8139027e1374020822b01fa0bec16d830b066e05ac138823e862b056c0ff81f303e20bc417a82db05ba0c54187816b003206a4244850309fe01ac0d381c9039e13f4021822902f9034606881ff0422083425c8507020e047c071452f85120224098420586a20c2a003c103020e137402484608007001c001803e8033081400c81af02d514b6103812901c5039e10880e68527012402c406785260b32032c06700ca0312295c351062914a61a882fa8a4f0c541a8833681cb034c07240e981a603a2292c32b05c70d141714081810602040064523807203b206fc0cd01bd) (ReplayFast.packedGroup 6 0xfc0e584b1003a007c22f847f02460572020c1cb096208fc2788107001e042410784db05fa14a402082df05e2014401e80cc841f0424107423f843212e20e5c1cb047e13ac010817308a108fe10884c0841f056c26d41ff832213ba0e5c02d09d1011e00e8047039500d601a80ec83fb083414a8277057607fc0fe405384161192009c01300a60a3a0eec40b05d208fa0e0c36b007a0ef20aac23504e904de12c82c082630e741cf8131026e0e82098c3610196079c19281df03c204c41c98329060205540a88391072a01a41cd8467050a0e642618133071105561b080cb03ce0c940f0813107260c9c181832906320e8c0ee8285073209fc0ce81550722070414f839b015305fc05441dd87460d8406581e7064e0c0c1668299072207061a58396826302140e0825d026205520e0c46104ba0aac1548397072a0e6c03a81dd03820e6209bc389072204dc16b8361019605b41cf820f04de0e5a175c25905990b26292805a851f004c06f428d800a002401f425584060bcc0664249852a0892107c32906560d3418e82c9051907d627c811f09bd036602783a880db01b406c414182820cc406c402f816600ba0e8c2d7051d052e1668147818a052c0fb40f3830a066a074c10b03ea066a025c04b01fd035e0658342810302fc175400b800a002a02bc47d077d015602b8055010102e611a81ac816f1294245409988aa04a422040978956046c26240838106049408d84448107114408b844a80ef137c259811f09f1016611d8248809b085402680d1012e020c076810a809b0a941128099005203cc07480b7006e035c1078059029e02e4026819680b301dc02c83c3078a0e2416c819b03e605fc1e04059816e108421e810700b1035e0f881ef01ae0a041668297028e0af412a804d03a103ce04c80d1012e020c0794037842e00da079c02901da03ca23ec3eb02660f720e8c2af02aa02e40e8444d89b2066a0fec4e303f903ce24e844d01e511be26484be88db07fc13c44498476091a120c20f098103ce0798448842b07bc10582410442085424941f780da0452038c46f08d901b6038806d018906ae11a81aa83df07dc0f7822086970b4c15a42dd84060b7204ec01501390cc600281ca835f0d2c0d7833108f9119e15482cc889b03d4077844c828b012c0a2446589c6088221ec43d08ca119a165c52f00710946128823482e3013c1d54037806e05c2098c2cb028604c2253c4bf0952048423541f983f208d20d7c47d035e0d2a039c25100e5129627b81af0a11124e15f82cc811f023c062425b8246049c266414d84b6044a07fc14d01fd1176253845d020a133a0b5c20902d500d601a80c4890f0a140e2829688fb124c250430580960312117c2a10609068e10581a3045d10760a884068187030c04a435185020a5a0f8c1f903e2088204ec10501390b76081823e84ff09fc16e4343809e0d0a19dc12908f9075615481d4866f0a1414b422d847e149c1164279841a09e201bc0370189059e06581668143028406481cc843f0c5c19d416382c6087a006c16300190a060b182808347058c0d1408182c602020fec16303f90ad613882b485d7032417542b780360ada079c0f30949070e04381c285ab071416a428385a20a0a16ac285066e021c16a82a4867b0b5c10941f3814207ca057c0c7015d0c1e104830685d70b4c17542b78412037a143c2cb052d06ae1a88515093e06ac28e41eb81920b4c0cf81eb02d90a0e11d82b682cb1344257811b0975058e0b18165033509d628d851103521482139c0c90409086e10d82850839087e139827503f9076e050829f039907060438285038a07020bac1e706520c4c0ba41cf8196076a05ec1cf00e901860fc81f1043d003600f800c80b7016c05e806083c705b40d981e3064d07360b681eb039904e609c80e6835b06b424340d581ae035211fc22b047d068616981a083a7085c20e40a98152074a035c00904690036035800c82fb08a40be41c3838a070a12ec287059909660a3833c844707dc0f7822284a3097412c82cc81db086407641ff84a6094416641a785a609c415081ff034d0a06141828103f90b5604a801f09950a2e16a834906520cac1a6831d05160b26164824a89e706fc01b817083870a140e144c7898e13ea06ac0d502151366026810a89af0b5412544cb806600fa117c22f0481130610b822085730b6415c40cd8406033210ec21d03cd11be23784c108e911be0d481af08dd132607a80f109b1121e240848f0352121a0d6c1ad035e06ac28041ad89f206b427944c18356132a236c4c108da06b426240b1819202c225cc20b0441127622984b901e2135a179c10705e501d61308074843b0b6410e4493893a06a424941398272091a124c2d9049111960b9846482cf09a41a9407580ea059a263c45502e613e20a0c07102820362261c10f0259115e0a883f0869f027c18740af869e027c0574335814e02ea0d8c27100f606c2058c0b102c1068619a81a085bb01fc0db40b185ba02c20b5c01b02d5016622b851302e61462023c04700b107560ea82c0837b00dc0de8170862b12cc18a844680b302d402c44b5889605cc26444218892130c0b984c6862b05cc25a4145828a03fa005c00b00b10796036811281c7082407140cd8026108200bc0170199076e0ed81e482b7041427a415982b6)) (q (ReplayFast.packedGroup 6 0x240f98029002d00b60168055087500b6016804b0771015601683b9001a0e140408434805b10d40a9843b05a60e1406580550872104c016814f0092075c217816d085210cc19281df00d101560a9843b05a60e141a483270606054c21d802d03ae10cc14f826b082500b602a843502a610ec169808b029e10bc150800d070a032c19a80bb0866026c0f48227039a0c9411b817903be065c191802d0165015606a80b500aa0312025c43508260e14006804f02a210bc0258439009210a4087800d008600f406e8133019e01b4227404b870a040401e8042808b0b0c163824a8077098401d404380860e3c0a983d707a2010c1c783d506d2032c0a783cd07920a84138835280870f241b480c707a20f540b0832b05c60c9c153807b015a0f1201dc1bb00d60f9a017c2330095000e0238002801b0fdc006813107fe053c0a983e507e2069c201400d801a100c1b780c707ee0ffc0b08327054e01641f2400d86de031c00683fb07fe0bb4194832b06320b8c0218401005e030403f805f07da00ec0e380d080870bb419582e3064e0a9c194831b063200341fd83f706de031c02483ed07ca06e403d8271061e06cc05f817300bd00be00683fb07ee0ffc0f583fd04fa09a40db822f033a02a41f8400d87fe0fdc0218131008a00bc20081c5001900be01783e506de032c19e8327054e01661a78456808b09ec144828507da100419e8329069a0f9409a826f03a1010e0a9802f87ee100c017813106de06d41f282d3019605b41938303054e0ca418d82b500f609c40d88079034207cc14d829d03c6057c10080f0801b00340e1402f810e0fdc05283f1034e0f92009c0f500260494017403f80060892011c06f004500ce08281dc806300440fa4025829a04bc012402f8236049c2344017808a12a2009c013002e046407a4023837e07e42794021819208ec02c82c704e5007e0ae80f68037049c09284728007000c04682bd01fd000e00f801b0042000c0f7828d01aa0d44143829703da082c12e814d0436066c0bc818302fe030c021803106e61044209840f074e105406382d903b5007e146801f007e00bc03e401b800607c41468023003600cc19b818302a9006e24381aa8007019c0018149011d000e03381c503a60a340f8829503de000c08a84610222018c157801b021603cc09b406383a60332019c01f006600fa018c03101bd00ce019819a80c3041c1834051810a0792018c01102c9001e00380510062114a003c05108a6001c06a822503de000c14082eb0215014601d804c803b0074223404580c612da020c1810482066a007c129015e003a012c2cd0286126a008c1250081003e0c585088013122c004818b09010026004800f09190026245800903261162004c011088205a400480d308d50046008822503a607142444011844a070c24481f1051a03540b4848b0022018429580b90139006e0c1819a8023122c0c180e10909003e0c8848a801312040b98483042e002425c848c80130094240848902e6120c004820901b600440bd831105ee0114071800f003611dc0848478808b040c0228478801300240d64045890205cc2448483042e06f4077806704460514062402580760924026401b88d6040c009820701ea006c0d680b7004a02f4242401b88d61204081801b01ea04340b58311061a0b8416d82dd0916014422c8189090a004c2358481022e11e41158103040e03d4022802502d60c2c29480fa804b09c40d680250459045e07a813f092207ec0fb4099822e02bc04c4117888e137421f400987ce06ec0048250806300c41678110806300c41564095864a0cac0ef82e306ae04f2006c0d5010e0a9419680950066000c00641018592073a078c21f047902be09180ae80c30a54111806103f902ce07c823702061172046c20d08c9022e05980c50116023402640df8a1212ec08f84e4801f003c07880de81af12d42624081809e020406b40ff852209e412982cc81fb0af416640f5894e03d4009811d002d03d608f833a81df0c1412c40cf8282008425440cd82fe066a057c1250025012612e80850092118204ec30b02b101d617d824680a303f404e80af05e9012612f81468087058c1604013802611d40288443009212541088221042e0332009c0cf0932004c22d81930941004e03a84a3045201442218049092a08040838043091e03d414782550026128417882b1015614ac0ec81c902f9033e0288443009212540b98199092d03360b9849680eb06442504053838a00e2028c05100461252028c49f03de08940f88003051a05a40e2823503a6066c0c281870306023c03384a308b606bc0ac830b0a52056c07f847a8093062c2504041822e005a012c1c900e9007622a811f089d0066132826d0031005e0e584b1003a135400b80ef09cd005e00b82f10a5607fc278802509da13bc0c980e108bd00960c184ee802f072c258801708be03342788025056e06342744025839612c400b845f019a13c4105810109b608c415f8052802f072c258818f09d2082415b819509e2040c26d8049004a11fc00b84e6803b086408484db003a117c0208451009a014427882ef0346019a028c1cb0962139c07a800f0406040c06f82f10a52033c0c384ec80830074212845e803b139c08484db008211440188051003a13c2028c11104320bbc0d1825c803b) (q (ReplayFast.packedGroup 5 0x77c19180f90336042c07480330071008e00a80ab005a0de401e80810162108c04f81510811005600a83ab00aa029c0eb817f06420314011819a80ab00541bc803d0756054c211814f081210640518293064a077c0f0813b06460c7c08680f902f2042c07482cb0335005602b801506c6054c1be401580ae01640a983cb00ae01640a78153081a00f402a801480b3015402b83af02a20e9401e838b002b00540f34057807a093402a803d04760d8c0a783710542081202ac03d01960de41b18153029e0df41b8823b00ea0a0a027c01703a900f611283e30836015420f837700b2101c0a7804f007a015a02cc3e30836015420f803d054208ec168824705aa01241a0833f082e1014208831306320c0c0bb827f03520aca02bc05b05ca0d1c2244055883a0f8c1e3837702a60ea4063804f00a900f61bb803d078d013e06c8376808b131c08f84e0803702bc00d84d2807f011c01f404382520022019c52f01120a24019825f029500ce14482cc802b0cac18e82e306520c4c01e824700b605dc0228201002a00cc04a401f82a2007c0a9821500860ea41bb8407078e031c0278055813e00f4173404382a6005c021837906c60dc416c80c9013e05b410e832506560b1c0ea81df063a04f41ba8247020a0d12021c1530196010c1d2838b075600f40f3832b049e0b8c18e82c700b6091c08280948087032c027816106560b8c02d805d007a02fc1848042803f054c1f1836b026207041de80c902a200341ed81e702ea027c19483250656093c0b782f903be0b8c18e82c7089a04f402d824701d6007a025c37b00250076041801c806f0694038403584b602bc238402f896604a427c402d86f205c4006400f801e002200bc46d044a0a4407e40038092005c0a7802d06da0fbc1f583dd021e0efc02b803d00da000c227402d802e054c0a7802d005e10c4216824d070100be00b8153005a01240178427085609341bf402f802e054c016802f07a60f3c1268366805f005c0a9802d005e10541b9824d082100be0a7804901ba04cc087806d01a612a200bc02d002e01241b2813107620edc16c80cb071a00bc0a883a7076603740998355021e0bfc180812b0986098c24383b4805f0edc098824d0775005e017801707f20e1c016832f086d00be055815100960714024800300ce00d40178339021600040764035806e00d4226404b8006013200bc017005a0efc01083ce802f00b400b838307ea031c11d804f01c9005e016804905a20bb40108329064e0cac1ae835f07d60db41808303063a0f7409982b902720114121824504720ccc1318267090e055c1f98073062e04b4086811f0242) (ReplayFast.packedGroup 4 0x225000e034c001800100820b5400b8005006e0052002c03f009a0034000800501b6005c0094005802e0034002803f001e00040264005800a00040034005800a095c01f80510125001600281f1001607da002c03f01b6003404c80af042a002400c8129005e118c002803f01b60044237822500a6131a008c03f00c2131c01d81ac800f00fc0264005806a001a000c029000a022c0008225038a0eb2002c021005602440068005002e007400d8173003e00440224005844a008400280490226097c03340218116019200fc0d7062a046c256400f815e003a00dc0770062025a00cc01b097a010c285401580260032005c027002a0924006814f02a2012c0058013004a042a00ac04700990036006801507b9003600a803d001a0dac073832706060ca418c8313003204c40a9814f07d20f6c150816706660b1402482d507b207041ef8177035209fa00cc01f00320b1401e80c9001a079c19281e106520c6400a83e905aa01241ef83d9033e06e41f0816f0199006601e80c9001a079c195831d002a0dac1ad8359048e135c1458245048609a400c400d801a005601e801500460084016832f06f900b610a804f02a200f401182d9002a0cbc1b883750546084c050832502f2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10225 : (runProg 5 (evenMask 217) (s10225,get4 s10225 0) p10225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h72 h76 h84 h86 h88 h90 h94 h100 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88) u120 120)
  have u96 := (R (R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88) u120 120)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u103 := (R (R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112) u120 120)
  have u102 := (R (R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112) u120 120)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have u119 := (R u127 (R u103 (R u87 Z2852 87) 103) 127)
  have u71 := (R u103 (R u87 (R u79 Z346 79) 87) 103)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have good : Claims4 f s10225 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2547 49),(R (R Z5415 u86 86) u120 120),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u127 Z3045 127),(R Z7108 u92 92),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1082,Z3575,(R Z7677 u92 92),Z1082⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z4842 u72 72) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩⟩,⟨⟨(R u65 Z64 65),(R (R u116 (R (R Z2696 u84 84) u100 100) 116) u120 120),(R (R Z5584 u90 90) u120 120),(R u65 Z64 65)⟩,⟨(R u15 Z622 15),(R u63 Z3128 63),(R Z7169 u46 46),(R u15 Z622 15)⟩,⟨Z1298,Z3735,(R (R Z7845 u44 44) u46 46),Z1298⟩,⟨Z2108,(R Z5086 u86 86),Z2108,Z2108⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z2801 u86 86) u120 120),(R Z6736 u92 92),(R u1 Z200 1)⟩,⟨(R u15 Z735 15),(R Z3224 u128 128),Z7251,(R u15 Z735 15)⟩,⟨(R u94 Z1479 94),Z3828,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2238 u111 111),(R (R Z5203 u84 84) u86 86),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R u113 Z2958 113),(R (R Z6977 u44 44) u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨Z888,Z3380,(R Z7569 u92 92),Z888⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4752 u72 72) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z5335 u86 86) u90 90),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u49 Z2551 49),(R (R Z5529 u90 90) u120 120),(R u65 Z25 65)⟩,⟨(R u79 Z557 79),(R u127 Z3063 127),(R (R Z7113 u44 44) u92 92),(R u79 Z557 79)⟩,⟨(R u88 (R u87 Z1156 87) 88),Z3620,(R (R Z7684 u46 46) u92 92),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R u102 Z1959 102),(R (R Z5057 u84 84) u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩⟩,⟨⟨(R u65 Z69 65),(R u49 Z2706 49),(R (R Z5635 u106 106) u120 120),(R u65 Z69 65)⟩,⟨(R u79 Z660 79),(R u127 Z3153 127),(R Z7215 u92 92),(R u79 Z660 79)⟩,⟨Z1308,Z3760,Z1308,Z1308⟩,⟨Z2144,(R (R Z5111 u90 90) u112 112),Z2144,Z2144⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z2883 u24 24) u40 40),(R Z6759 u44 44),(R u65 Z226 65)⟩,⟨(R u15 Z762 15),(R u63 Z3241 63),Z7264,(R u15 Z762 15)⟩,⟨(R u94 Z1483 94),Z3832,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2295,(R (R (R Z5232 u84 84) u90 90) u120 120),Z2295,Z2295⟩⟩,⟨⟨(R u65 Z440 65),Z2977,Z7040,(R u65 Z440 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z3452,Z7596,(R (R Z915 u86 86) u90 90)⟩,⟨Z1712,(R (R (R Z4781 u72 72) u84 84) u120 120),Z1712,Z1712⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5339 u86 86) u90 90),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u116 (R u113 Z2571 113) 116),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u1 Z39 1)⟩,⟨(R u76 Z606 76),(R u116 Z3099 116),(R Z7132 u44 44),(R u76 Z606 76)⟩,⟨(R Z1282 u90 90),Z3641,(R (R Z7759 u44 44) u46 46),(R Z1282 u90 90)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5074 u86 86) u90 90),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩⟩,⟨⟨(R u65 Z117 65),(R u113 Z2733 113),(R Z5692 u106 106),(R u65 Z117 65)⟩,⟨(R (R Z695 u30 30) u46 46),Z3177,Z7226,(R (R Z695 u30 30) u46 46)⟩,⟨(R (R Z1390 u92 92) u95 95),Z3764,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5120 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩⟩,⟨⟨(R Z270 u38 38),(R u113 Z2940 113),Z6817,(R Z270 u38 38)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u63 Z3266 63),(R Z7289 u46 46),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z3866,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R Z2343 u111 111),(R (R (R Z5295 u84 84) u106 106) u120 120),(R Z2343 u111 111),(R Z2343 u111 111)⟩⟩,⟨⟨(R u65 Z449 65),Z2984,(R Z7048 u44 44),(R u65 Z449 65)⟩,⟨Z973,Z3488,Z7632,Z973⟩,⟨(R Z1815 u100 100),(R (R Z4814 u72 72) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2527 113),(R (R Z5360 u86 86) u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u116 (R u113 Z2624 113) 116),(R (R Z5578 u90 90) u120 120),(R u1 Z44 1)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z3124,Z7151,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1291,Z3708,(R Z7789 u44 44),Z1291⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5082 u86 86),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩⟩,⟨⟨(R u65 Z130 65),Z2764,(R (R Z5850 u106 106) u120 120),(R u65 Z130 65)⟩,⟨(R u94 Z716 94),(R (R Z3203 u30 30) u46 46),(R (R Z7233 u44 44) u92 92),(R u94 Z716 94)⟩,⟨Z1447,Z3813,Z1447,Z1447⟩,⟨(R Z2214 u44 44),(R (R Z5175 u106 106) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R u113 Z2952 113),(R Z6889 u92 92),(R (R Z294 u72 72) u86 86)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u63 Z3272 63),(R Z7342 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4257 u86 86) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z5327 u86 86) u90 90),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩⟩,⟨⟨Z465,(R (R Z3016 u90 90) u106 106),(R Z7070 u92 92),Z465⟩,⟨Z1023,Z3510,(R Z7651 u92 92),Z1023⟩,⟨Z1871,(R (R (R Z4823 u72 72) u90 90) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2531 113),(R (R Z5402 u86 86) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2548 49),(R (R Z5416 u86 86) u120 120),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u127 Z3049 127),(R Z7109 u92 92),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1083,Z3589,(R (R (R Z7678 u44 44) u46 46) u92 92),Z1083⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩⟩,⟨⟨(R u65 Z65 65),(R u116 (R (R Z2697 u84 84) u100 100) 116),(R (R Z5585 u90 90) u120 120),(R u65 Z65 65)⟩,⟨(R u15 Z634 15),(R u63 Z3140 63),Z7172,(R u15 Z634 15)⟩,⟨Z1302,Z3756,Z1302,Z1302⟩,⟨Z2109,(R Z5087 u86 86),Z2109,Z2109⟩⟩,⟨⟨(R u1 Z201 1),(R u63 Z2808 63),Z6747,(R u1 Z201 1)⟩,⟨(R u79 Z747 79),(R u63 Z3232 63),(R Z7252 u44 44),(R u79 Z747 79)⟩,⟨(R u94 Z1480 94),Z3829,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2240 u111 111),(R (R (R Z5204 u84 84) u86 86) u112 112),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨(R u1 Z426 1),Z2965,(R Z6981 u92 92),(R u1 Z426 1)⟩,⟨Z889,Z3395,(R (R Z7573 u44 44) u92 92),Z889⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4754 u72 72) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z5336 u86 86) u90 90) u112 112),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u116 (R u113 Z2568 113) 116),(R Z5530 u90 90),(R u65 Z28 65)⟩,⟨(R u76 Z593 76),(R (R Z3092 u44 44) u52 52),(R (R Z7114 u46 46) u92 92),(R u76 Z593 76)⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),Z3632,(R Z7687 u92 92),(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5059 u84 84) u90 90),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩⟩,⟨⟨(R u65 Z70 65),(R u49 Z2707 49),(R Z5637 u106 106),(R u65 Z70 65)⟩,⟨Z671,(R u127 Z3154 127),Z7217,Z671⟩,⟨(R Z1310 u30 30),Z3761,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2145,(R (R Z5112 u90 90) u120 120),Z2145,Z2145⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z2884 u24 24) u40 40) u52 52),Z6763,(R u65 Z237 65)⟩,⟨(R u15 Z767 15),(R u127 Z3253 127),Z7282,(R u15 Z767 15)⟩,⟨Z1492,Z3854,Z1492,Z1492⟩,⟨(R Z2318 u46 46),(R (R Z5234 u84 84) u90 90),(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R u65 Z441 65),Z2978,(R Z7041 u92 92),(R u65 Z441 65)⟩,⟨Z917,Z3455,Z7604,Z917⟩,⟨(R Z1737 u38 38),(R (R (R Z4785 u72 72) u86 86) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2524 49),(R (R Z5345 u86 86) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2577 113),(R (R (R Z5569 u90 90) u106 106) u120 120),(R u1 Z41 1)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u116 Z3105 116),(R Z7133 u46 46),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R Z1285 u90 90),Z3654,(R Z7761 u44 44),(R Z1285 u90 90)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5075 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩⟩,⟨⟨(R u65 Z118 65),(R u113 Z2744 113),(R (R Z5844 u106 106) u120 120),(R u65 Z118 65)⟩,⟨(R u94 Z703 94),(R Z3199 u30 30),(R Z7228 u92 92),(R u94 Z703 94)⟩,⟨Z1396,Z3765,Z1396,Z1396⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5131 u106 106),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩⟩,⟨⟨(R Z272 u38 38),(R u113 Z2943 113),(R (R Z6824 u44 44) u92 92),(R Z272 u38 38)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u63 Z3267 63),Z7292,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z3874,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R Z2347 u111 111),(R (R Z5297 u84 84) u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R u65 Z450 65),Z2992,Z7051,(R u65 Z450 65)⟩,⟨Z978,Z3491,(R Z7646 u92 92),Z978⟩,⟨(R u36 Z1822 36),(R (R (R Z4819 u72 72) u90 90) u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2528 113),(R (R Z5397 u86 86) u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2634 113),(R (R (R Z5581 u90 90) u112 112) u120 120),(R u1 Z45 1)⟩,⟨Z618,(R u63 Z3125 63),(R Z7158 u44 44),Z618⟩,⟨Z1292,Z3710,(R (R Z7833 u44 44) u46 46),Z1292⟩,⟨(R (R (R u103 (R Z2029 u71 71) 103) u111 111) u119 119),(R Z5083 u86 86),(R (R (R u103 (R Z2029 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2029 u71 71) 103) u111 111) u119 119)⟩⟩,⟨⟨Z141,Z2768,(R (R Z5851 u106 106) u120 120),Z141⟩,⟨(R Z719 u80 80),Z3209,(R (R Z7234 u46 46) u92 92),(R Z719 u80 80)⟩,⟨(R Z1470 u30 30),Z3816,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2217,(R Z5177 u106 106),Z2217,Z2217⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R u113 Z2953 113),Z6900,(R (R Z376 u24 24) u40 40)⟩,⟨Z864,Z3318,Z7422,Z864⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4259 u86 86) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5328 u86 86) u90 90),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z478,Z3018,Z7081,Z478⟩,⟨(R Z1046 u23 23),Z3517,(R Z7659 u92 92),(R Z1046 u23 23)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z4824 u72 72) u90 90),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u113 Z2534 113),(R (R Z5405 u86 86) u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u49 Z2549 49),(R (R Z5517 u90 90) u112 112),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u127 Z3050 127),(R Z7110 u92 92),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1086,Z3595,(R (R Z7680 u44 44) u92 92),Z1086⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩⟩,⟨⟨(R u65 Z66 65),(R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120),(R Z5586 u90 90),(R u65 Z66 65)⟩,⟨(R u79 Z647 79),(R u127 Z3151 127),(R Z7183 u44 44),(R u79 Z647 79)⟩,⟨Z1303,Z3758,Z1303,Z1303⟩,⟨(R Z2133 u106 106),(R Z5103 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z2811 63),Z6751,(R u1 Z213 1)⟩,⟨(R (R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95) u111 111),(R u63 Z3234 63),Z7256,(R (R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95) u111 111)⟩,⟨(R u94 Z1481 94),Z3830,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u76 Z2278 76),(R (R (R Z5205 u84 84) u86 86) u120 120),(R u76 Z2278 76),(R u76 Z2278 76)⟩⟩,⟨⟨(R u65 Z434 65),Z2968,(R Z6996 u44 44),(R u65 Z434 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z3397,(R (R Z7574 u46 46) u92 92),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4761 u72 72) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R (R Z5337 u86 86) u90 90) u120 120),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u116 (R u113 Z2569 113) 116),(R Z5531 u90 90),(R u65 Z34 65)⟩,⟨(R u76 Z595 76),(R Z3093 u52 52),(R Z7116 u92 92),(R u76 Z595 76)⟩,⟨Z1235,Z3635,(R Z7754 u44 44),Z1235⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5066 u84 84) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩⟩,⟨⟨(R u65 Z71 65),(R u49 Z2719 49),(R (R Z5689 u106 106) u112 112),(R u65 Z71 65)⟩,⟨(R Z693 u46 46),(R u127 Z3166 127),Z7218,(R Z693 u46 46)⟩,⟨Z1364,Z3762,Z1364,Z1364⟩,⟨Z2146,(R Z5113 u90 90),Z2146,Z2146⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6774 u44 44),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),(R Z7286 u44 44),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1493,Z3860,Z1493,Z1493⟩,⟨(R Z2319 u46 46),(R (R Z5255 u84 84) u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u65 Z446 65),Z2979,Z7043,(R u65 Z446 65)⟩,⟨(R Z967 u84 84),Z3456,Z7611,(R Z967 u84 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z4792 u72 72) u86 86) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2525 113),(R (R Z5349 u86 86) u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u116 (R u113 Z2622 113) 116),(R (R Z5571 u90 90) u106 106),(R u1 Z42 1)⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R u116 Z3111 116),Z7136,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R Z1286 u90 90),Z3661,(R Z7762 u44 44),(R Z1286 u90 90)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5076 u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩⟩,⟨⟨(R u65 Z128 65),(R u113 Z2745 113),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u65 Z128 65)⟩,⟨(R u94 Z705 94),(R (R Z3200 u30 30) u46 46),(R Z7229 u92 92),(R u94 Z705 94)⟩,⟨Z1398,Z3773,Z1398,Z1398⟩,⟨Z2189,(R Z5172 u106 106),Z2189,Z2189⟩⟩,⟨⟨(R u102 Z282 102),(R u113 Z2946 113),(R Z6828 u92 92),(R u102 Z282 102)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u63 Z3269 63),Z7331,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z3875,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u102 Z2382 102),(R (R (R Z5307 u84 84) u112 112) u120 120),(R u102 Z2382 102),(R u102 Z2382 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3002,Z7052,(R u65 Z452 65)⟩,⟨Z984,Z3495,(R (R Z7647 u44 44) u92 92),Z984⟩,⟨(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R Z4821 u72 72) u90 90),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52)⟩,⟨(R u113 Z2529 113),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2636 113),(R (R Z5582 u90 90) u112 112),(R u65 Z62 65)⟩,⟨(R u15 Z619 15),(R u63 Z3126 63),(R Z7159 u46 46),(R u15 Z619 15)⟩,⟨Z1296,Z3719,(R Z7836 u44 44),Z1296⟩,⟨Z2083,(R (R Z5084 u86 86) u112 112),Z2083,Z2083⟩⟩,⟨⟨(R u36 Z160 36),(R Z2776 u38 38),(R Z6726 u44 44),(R u36 Z160 36)⟩,⟨(R u15 Z728 15),(R u94 Z3210 94),(R Z7236 u92 92),(R u15 Z728 15)⟩,⟨(R Z1471 u30 30),Z3817,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2224,(R (R (R Z5194 u84 84) u86 86) u90 90),Z2224,Z2224⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R u113 Z2955 113),(R Z6913 u46 46),(R (R Z377 u24 24) u40 40)⟩,⟨Z875,Z3326,(R (R Z7429 u44 44) u92 92),Z875⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4285 u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R u63 Z3024 63),(R Z7095 u92 92),(R (R Z510 u90 90) u106 106)⟩,⟨Z1048,Z3524,(R (R Z7662 u44 44) u92 92),Z1048⟩,⟨(R Z1896 u38 38),(R (R Z4825 u72 72) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2540 113),(R (R Z5409 u86 86) u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2550 49),(R (R Z5528 u90 90) u112 112),(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u127 Z3051 127),(R Z7112 u92 92),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1095,Z3613,(R (R Z7681 u44 44) u92 92),Z1095⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z4888 u72 72) u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩⟩,⟨⟨(R u65 Z67 65),(R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120),(R (R Z5634 u106 106) u112 112),(R u65 Z67 65)⟩,⟨(R u79 Z648 79),(R u127 Z3152 127),(R Z7198 u46 46),(R u79 Z648 79)⟩,⟨Z1304,Z3759,Z1304,Z1304⟩,⟨(R Z2134 u106 106),(R (R Z5108 u90 90) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6752 u92 92),(R u65 Z225 65)⟩,⟨(R u15 Z760 15),(R u63 Z3238 63),(R Z7260 u44 44),(R u15 Z760 15)⟩,⟨(R u94 Z1482 94),Z3831,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z5231 u84 84) u90 90) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z437 65),Z2972,(R Z7004 u44 44),(R u65 Z437 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z3399,(R Z7577 u92 92),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z5338 u86 86) u90 90),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u116 (R u113 Z2570 113) 116),(R (R Z5567 u90 90) u106 106),(R u1 Z38 1)⟩,⟨(R u76 Z600 76),(R Z3094 u44 44),(R Z7117 u92 92),(R u76 Z600 76)⟩,⟨Z1236,Z3639,(R Z7755 u46 46),Z1236⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5070 u84 84) u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩⟩,⟨⟨(R u65 Z116 65),(R u113 Z2731 113),(R (R Z5690 u106 106) u120 120),(R u65 Z116 65)⟩,⟨(R (R Z694 u30 30) u46 46),Z3175,(R Z7223 u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1382,Z3763,Z1382,Z1382⟩,⟨Z2156,(R Z5114 u90 90),Z2156,Z2156⟩⟩,⟨⟨Z261,(R u49 Z2932 49),(R Z6806 u92 92),Z261⟩,⟨(R u49 (R u1 Z830 1) 49),(R u63 Z3265 63),(R Z7288 u46 46),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z3861,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2326,(R (R (R Z5294 u84 84) u106 106) u112 112),Z2326,Z2326⟩⟩,⟨⟨(R u65 Z447 65),Z2981,Z7047,(R u65 Z447 65)⟩,⟨Z972,Z3458,(R Z7629 u46 46),Z972⟩,⟨Z1765,(R (R (R Z4796 u72 72) u86 86) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2526 113),(R (R Z5356 u86 86) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u116 (R u113 Z2623 113) 116),(R (R Z5573 u90 90) u112 112),(R u1 Z43 1)⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R (R Z3120 u92 92) u128 128),Z7144,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1290,Z3704,(R Z7765 u46 46),Z1290⟩,⟨(R u102 Z1975 102),(R (R Z5081 u86 86) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩⟩,⟨⟨(R u65 Z129 65),Z2753,(R (R Z5849 u106 106) u112 112),(R u65 Z129 65)⟩,⟨(R u94 Z714 94),(R (R Z3201 u30 30) u46 46),(R Z7232 u92 92),(R u94 Z714 94)⟩,⟨Z1409,Z3810,Z1409,Z1409⟩,⟨(R Z2212 u44 44),(R (R Z5174 u106 106) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u102 Z291 102),(R u113 Z2947 113),(R Z6876 u44 44),(R u102 Z291 102)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u63 Z3270 63),(R (R Z7338 u44 44) u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3881,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2383 102),(R (R Z5311 u84 84) u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩⟩,⟨⟨Z459,(R Z3013 u90 90),(R Z7056 u92 92),Z459⟩,⟨(R (R Z993 u24 24) u52 52),Z3496,(R (R Z7648 u46 46) u92 92),(R (R Z993 u24 24) u52 52)⟩,⟨(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R (R Z4822 u72 72) u90 90) u112 112),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52)⟩,⟨(R u113 Z2530 113),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R Z5583 u90 90) u112 112),(R u65 Z63 65)⟩,⟨(R u15 Z621 15),(R u63 Z3127 63),(R Z7166 u44 44),(R u15 Z621 15)⟩,⟨Z1297,Z3733,(R Z7839 u46 46),Z1297⟩,⟨Z2084,(R (R Z5085 u86 86) u120 120),Z2084,Z2084⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z2778 u38 38),Z6731,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u15 Z732 15),(R u94 Z3212 94),(R Z7237 u92 92),(R u15 Z732 15)⟩,⟨(R u94 Z1478 94),Z3827,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2230,(R (R (R Z5201 u84 84) u86 86) u106 106),Z2230,Z2230⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R u113 Z2956 113),Z6970,(R (R Z378 u24 24) u40 40)⟩,⟨Z887,Z3378,(R Z7568 u92 92),Z887⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4287 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5334 u86 86) u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u15 Z531 15),(R u63 Z3037 63),Z7106,(R u15 Z531 15)⟩,⟨(R Z1074 u86 86),Z3566,(R (R Z7673 u44 44) u92 92),(R Z1074 u86 86)⟩,⟨(R u103 (R u102 Z1899 102) 103),(R (R Z4831 u72 72) u106 106),(R u103 (R u102 Z1899 102) 103),(R u103 (R u102 Z1899 102) 103)⟩,⟨Z2541,(R (R (R Z5412 u86 86) u112 112) u120 120),Z2541,Z2541⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10225 ok10225)
