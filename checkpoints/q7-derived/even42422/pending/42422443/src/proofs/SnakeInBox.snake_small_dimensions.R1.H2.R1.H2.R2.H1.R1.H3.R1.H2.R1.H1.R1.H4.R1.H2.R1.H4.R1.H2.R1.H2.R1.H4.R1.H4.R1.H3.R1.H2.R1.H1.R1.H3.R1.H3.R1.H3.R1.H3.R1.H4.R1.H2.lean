import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s30992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 936856480001851448) (lf 57349)) (node (lf 26940786663433) (lf 9297942731852075089960) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605092909203) (lf 936853735786283028) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 9002749775282748817420) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2885787659) (lf 107214061436974) (lf 9003074071839315427408) (lf 2885787659)) (node (lf 4362477609) (lf 1080959575597350958) (lf 4362477609) (lf 4362477609)) (node (lf 990912328639266970) (lf 111057050353712) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067245789) (lf 8117306064141126238228) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10268893331) (lf 702645109854011416) (lf 10268893331) (lf 10268893331)) (node (lf 1581243) (lf 1135012667535753280) (lf 1581243) (lf 1581243)) (node (lf 8929278100447367282850) (lf 1062960569982378058) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 990882084149395492) (lf 3178765) (lf 3178765))) (node (node (lf 778273) (lf 7084306414808068325404) (lf 778273) (lf 778273)) (node (lf 1477237857751433224) (lf 630578720997998600) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 1135039063399416036) (lf 7231889363602151653384) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424585) (lf 936842186350592042) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1204363) (lf 107214597963811) (lf 115455700910136) (lf 1204363)) (node (lf 92919941079177) (lf 7822284270745919422504) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327135043605) (lf 891817740586237988) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147507) (lf 1062926485121531916) (lf 8121147507) (lf 8121147507))) (node (node (lf 85771370446980) (lf 963877535123947578) (lf 85771370446980) (lf 85771370446980)) (node (lf 2007219) (lf 9150422830154240180278) (lf 2007219) (lf 2007219)) (node (lf 53332555767837) (lf 909832140035276850) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 882786895388934164) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598996) (lf 6715398552731947221016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564859) (lf 981901273039798348) (lf 1564859) (lf 1564859)) (node (lf 16443547813) (lf 1098999268176199772) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 8707755005684329529380) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 6863008536317934354460) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710789) (lf 945830694914506760) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958063) (lf 9002812823478508863496) (lf 1958063) (lf 1958063)) (node (lf 3227987) (lf 936846584397054000) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630814725) (lf 878294296783290396) (lf 936856481612562500) (lf 4630814725)) (node (lf 1053944578863022218) (lf 9298113868637915480104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9003002017000365523092) (lf 860280998456541222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440295481) (lf 8707745985290935238668) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659219) (lf 13087014988) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 8855401025763917086774) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510666338460) (lf 6980100152) (lf 121510666338460) (lf 121510666338460)) (node (lf 2023615) (lf 8117504222524730900500) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 837753098675372056) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 963886874932985940) (lf 1663171) (lf 1663171)) (node (lf 8121032807) (lf 630578721601978376) (lf 8121032807) (lf 8121032807)) (node (lf 3359023) (lf 990882084955062308) (lf 3359023) (lf 3359023))) (node (node (lf 1351843) (lf 9150449837458353291292) (lf 1351843) (lf 1351843)) (node (lf 100344827885064449117683724) (lf 76972189679628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140753663541484) (lf 936823496263729160) (lf 140753663541484) (lf 140753663541484)) (node (lf 3318163) (lf 990899676335603760) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 864783498371137576) (lf 1062958370959196230) (lf 10134560903)) (node (lf 61026049777679) (lf 8855256906177794457646) (lf 61026049777679) (lf 61026049777679)) (node (lf 16644751572) (lf 882810541734133802) (lf 16644751572) (lf 16644751572)) (node (lf 16980599003) (lf 8117513225325939146764) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981046451145187332) (lf 1117012567442522202) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279021593) (lf 1135009369000869946) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 909835989198389318) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 747687705076613156) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164980977407000588) (lf 954846690329395224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503909063) (lf 9298276025712291807322) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 738665109437841416) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 91266444886054) (lf 3522875) (lf 3522875))) (node (node (lf 127005338443943) (lf 9150566931048665137180) (lf 127005338443943) (lf 127005338443943)) (node (lf 7584096337) (lf 76972794044428) (lf 7584096337) (lf 7584096337)) (node (lf 16577880243) (lf 7748299120674179547148) (lf 16577880243) (lf 16577880243)) (node (lf 3260781) (lf 990906273405468720) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 1062957271447273528) (lf 155655)) (node (lf 57727112241161) (lf 7896026211044618059816) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206032956583854226) (lf 990873288258060308) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028069) (lf 7305676342096147333132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476770955) (lf 878304194132918326) (lf 1062964968028962898) (lf 11476770955)) (node (lf 1466419) (lf 9150539919346505515054) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 115455096930352) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 747678905225494548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 9150287705672744402968) (lf 12282159251) (lf 12282159251)) (node (lf 2072763) (lf 9298113881832055013440) (lf 2072763) (lf 2072763)) (node (lf 7047258181) (lf 114362027933776) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 891802890870915108) (lf 3195157) (lf 3195157))) (node (node (lf 188431) (lf 8043537106642709839900) (lf 188431) (lf 188431)) (node (lf 12175256454401242972170) (lf 738665112055087112) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 138554573168868) (lf 8707628889501600137224) (lf 138554573168868) (lf 138554573168868)) (node (lf 3244363) (lf 9002893906963499352106) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 819744752580083736) (lf 1062970465587003448) (lf 1597587)) (node (lf 92919873962120) (lf 8855301938875533361192) (lf 92919873962120) (lf 92919873962120)) (node (lf 14295916693) (lf 936853736860024868) (lf 14295916693) (lf 14295916693)) (node (lf 7986667575) (lf 891789696731381772) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071629) (lf 105564055633984) (lf 14027071629) (lf 14027071629)) (node (lf 1351829) (lf 8043645207327418089526) (lf 1351829) (lf 1351829)) (node (lf 68725718556749) (lf 97863514972210) (lf 68725718556749) (lf 68725718556749)) (node (lf 974959) (lf 1098959680723943444) (lf 974959) (lf 974959))) (node (node (lf 10268893321) (lf 783709904489005080) (lf 10268893321) (lf 10268893321)) (node (lf 11806208975238511067168) (lf 1135023662652096588) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449944167) (lf 1099008064269221996) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 909817291662245924) (lf 3195173) (lf 3195173))) (node (node (lf 6509830169) (lf 819740900531290140) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710733) (lf 1062954524547579912) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722499121) (lf 74773770469384) (lf 62129722499121) (lf 62129722499121)) (node (lf 3359063) (lf 108856349229104) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 878307490923020316) (lf 9002956971651933814852) (lf 13221568645)) (node (lf 7315267627) (lf 8855419032465845207080) (lf 7315267627) (lf 7315267627)) (node (lf 14430134471) (lf 882810541465698342) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259417144) (lf 9002902897670079692812) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013723795) (lf 138551552344140) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 1135007169977778230) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138553297895580) (lf 909834883244310596) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658067577) (lf 8707809040083765051412) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 9150422813661565763608) (lf 12550627475) (lf 12550627475)) (node (lf 5167947781) (lf 1135023662652194900) (lf 5167947781) (lf 5167947781)) (node (lf 8121098345) (lf 6272559592575707807752) (lf 8121098345) (lf 8121098345)) (node (lf 3326259) (lf 1098968476817358884) (lf 3326259) (lf 3326259))) (node (node (lf 1351717) (lf 85768350040092) (lf 1351717) (lf 1351717)) (node (lf 16040730827) (lf 882782499154460684) (lf 16040730827) (lf 16040730827)) (node (lf 140753663525072) (lf 8707809033486695284744) (lf 140753663525072) (lf 140753663525072)) (node (lf 3473761) (lf 936857579513495600) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355901063) (lf 981891932425502760) (lf 8707854105766852788298) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 9150422825756193669166) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16644751512) (lf 945860936517435434) (lf 16644751512) (lf 16644751512)) (node (lf 16846250203) (lf 990868890815528972) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657349) (lf 136350381572192) (lf 86321931657349) (lf 86321931657349)) (node (lf 1531963) (lf 981886979791339578) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 990900776048754758) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 7231889378995314442276) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14832345243) (lf 963853889584152600) (lf 14832345243) (lf 14832345243)) (node (lf 7047012421) (lf 9298276037806919712880) (lf 7047012421) (lf 7047012421)) (node (lf 9224444023324234301610) (lf 7674584199774221926408) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 1062940778773151782) (lf 3440961) (lf 3440961))) (node (node (lf 127005875364007) (lf 1134992876326617116) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 738671709124853780) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 9002677717688710758412) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3441009) (lf 990907372917112880) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 108858631045176) (lf 1138821)) (node (lf 31338833158153) (lf 7084387486198430908456) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045651) (lf 860278799299035172) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114405) (lf 9002776796880513089548) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624500363) (lf 963877534855512118) (lf 1098999263142936668) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 1135002771931267118) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 6980100144) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050845) (lf 891794094777827348) (lf 17249050845) (lf 17249050845))) (node (node (lf 14429905047) (lf 6862945483724127797272) (lf 14429905047) (lf 14429905047)) (node (lf 16980123805) (lf 8855419045659984740416) (lf 16980123805) (lf 16980123805)) (node (lf 7315693605) (lf 990907373118521426) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 1062939679261130788) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614215221262) (lf 9297915703657241051164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772377291) (lf 74773166424072) (lf 15772377291) (lf 15772377291)) (node (lf 16175194347) (lf 891787497708060680) (lf 16175194347) (lf 16175194347)) (node (lf 3391821) (lf 936842187961401386) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 107212584878104) (lf 7674737355146901635140) (lf 1409359877)) (node (lf 3959808043) (lf 981877083783921704) (lf 3959808043) (lf 3959808043)) (node (lf 117112149942421) (lf 990896932388569124) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 76972793724940) (lf 16712130743) (lf 16712130743))) (node (node (lf 13959954572) (lf 107215269396544) (lf 13959954572) (lf 13959954572)) (node (lf 134152365310100) (lf 954863182198439990) (lf 134152365310100) (lf 134152365310100)) (node (lf 105181121531399715726983244) (lf 107758515421240) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105595) (lf 882786897804951572) (lf 2105595) (lf 2105595))) (node (node (lf 720660063086346376) (lf 6863008534118911098904) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140750441922720) (lf 1080983764853276748) (lf 140750441922720) (lf 140750441922720)) (node (lf 6912794663) (lf 6272523563778688778248) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 8117504231320823922724) (lf 3162407) (lf 3162407))) (node (node (lf 12953329821) (lf 837755299040804892) (lf 12953329821) (lf 12953329821)) (node (lf 59929625501773) (lf 860268902083624972) (lf 59929625501773) (lf 59929625501773)) (node (lf 111225898279995991999184944) (lf 882780300735184904) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3391835) (lf 120952453529648) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 107212853477404) (lf 1062957271447568452) (lf 11074183301)) (node (lf 3288637453) (lf 1134999473396383784) (lf 3288637453) (lf 3288637453)) (node (lf 14430036119) (lf 105014501376038) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 909804097522712588) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 1080980471888609364) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 864793388137316410) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695248) (lf 990899682979577924) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034801) (lf 9003001981259928535060) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 864774697781821464) (lf 14698373275) (lf 14698373275)) (node (lf 116561454579844) (lf 981902372954128470) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807751488355205487820840) (lf 7305577260705321746440) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522871) (lf 882796790993518630) (lf 3522871) (lf 3522871))) (node (node (lf 1026913085091496068) (lf 8043735265026314502172) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13960298694) (lf 909804096918732812) (lf 13960298694) (lf 13960298694)) (node (lf 7852679219) (lf 9003001974662858768392) (lf 7852679219) (lf 7852679219)) (node (lf 3162467) (lf 1062958370958917680) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2751668233) (lf 1080971124227833896) (lf 945870277937086544) (lf 2751668233)) (node (lf 130854635823270) (lf 7896071250339426730030) (lf 130854635823270) (lf 130854635823270)) (node (lf 104576584825608357357961242) (lf 1098983323848310826) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 1098955282677825548) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14295441557) (lf 1117024662070427760) (lf 14295441557) (lf 14295441557)) (node (lf 11585104751532957843482) (lf 9150666026733141884986) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 1062958370959122502) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 765702103586127908) (lf 3285391) (lf 3285391))) (node (node (lf 14832378013) (lf 1116976278525444120) (lf 14832378013) (lf 14832378013)) (node (lf 7047012361) (lf 105015306608690) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930637) (lf 8707601867903835865096) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 891806189405732906) (lf 3547567) (lf 3547567))) (node (node (lf 8486322021408760414342) (lf 6715398561528040243240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222074355730) (lf 81370236190740) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 7231862344203410636812) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539313) (lf 120953259130928) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 945870276460675128) (lf 1138823)) (node (lf 57728186064937) (lf 8855274917277769089064) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135158293) (lf 860285396368900132) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549845) (lf 936825693676109836) (lf 16980549845) (lf 16980549845))) (node (node (lf 5167620109) (lf 1116999922186387510) (lf 5167620109) (lf 5167620109)) (node (lf 16308986035) (lf 7084387493895012302902) (lf 16308986035) (lf 16308986035)) (node (lf 51133398229021) (lf 134148203995184) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980484317) (lf 990873288056373268) (lf 16980484317) (lf 16980484317))) (node (node (lf 31337759301653) (lf 756688306724732952) (lf 31337759301653) (lf 31337759301653)) (node (lf 516155) (lf 1135012667535917120) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 1062964968028889170) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 882795693897973796) (lf 3522841) (lf 3522841))) (node (node (lf 1269911) (lf 783712103512260636) (lf 1269911) (lf 1269911)) (node (lf 51132727140427) (lf 891817738707189768) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958123) (lf 74773770403848) (lf 1958123) (lf 1958123)) (node (lf 3178833) (lf 1098971775352242218) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 1116982327987077144) (lf 7674755369545411149892) (lf 2483134469)) (node (lf 129204361715851) (lf 1134999473396219944) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443416773) (lf 1062954526426628132) (lf 16443416773) (lf 16443416773)) (node (lf 16577781943) (lf 7453367388276404027404) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 1135014321366990912) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 954863183003811894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733455517) (lf 115461539381304) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 891794097059708948) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 819738701508034584) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 138546787385420) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 7453115184498247565320) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 8117513238520078680100) (lf 3424553) (lf 3424553))) (node (node (lf 303139) (lf 864776895462899740) (lf 303139) (lf 303139)) (node (lf 51132458639373) (lf 860278797688422412) (lf 51132458639373) (lf 51132458639373)) (node (lf 111225898279994892218925104) (lf 8707754990291166740488) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3195229) (lf 891820483057057840) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1006706695) (lf 783718705078321192) (lf 8117513257211776352326) (lf 1006706695)) (node (lf 1351139265060618252) (lf 6863008546213539004462) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 16711868629) (lf 105014769352746) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 8117504218126684389388) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190542357) (lf 117660831187030) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 9150449853951027707962) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450596896) (lf 1062957277017636932) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969217) (lf 747687701318516772) (lf 8657969217) (lf 8657969217))) (node (node (lf 10477894764999764770828) (lf 83569326784536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630279) (lf 1080983764853325914) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 9002677715489687502856) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 990883183661023270) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 963856088607408156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 945832893937762316) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 666609713886167052) (lf 16846332147) (lf 16846332147)) (node (lf 3178857) (lf 111057654333488) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10268778629) (lf 878301994572759086) (lf 8707854109065387671632) (lf 10268778629)) (node (lf 7583703087) (lf 9150449847353957941294) (lf 7583703087) (lf 7583703087)) (node (lf 138003542139083) (lf 107758515421232) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227553884) (lf 7305649324896429572116) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1677910035) (lf 6420169582758764707864) (lf 1677910035) (lf 1677910035)) (node (lf 12550758555) (lf 981890277923455040) (lf 12550758555) (lf 12550758555)) (node (lf 1925315) (lf 945866978798223434) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 891802890870849572) (lf 3350935) (lf 3350935))) (node (node (lf 14832345229) (lf 9298275989428408090648) (lf 14832345229) (lf 14832345229)) (node (lf 7047094281) (lf 120959097626716) (lf 7047094281) (lf 7047094281)) (node (lf 110016824881924623630630988) (lf 8117315064743311228936) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260741) (lf 1062942977795948586) (lf 3260741) (lf 3260741))) (node (node (lf 31338833174565) (lf 7895990182247599030312) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410819158163) (lf 882786897200971796) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724918087124272316500) (lf 7748371178268217606156) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3342709) (lf 134148204068912) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 945863679390810168) (lf 90117)) (node (lf 57727649128487) (lf 7084369471799921393704) (lf 57727649128487) (lf 57727649128487)) (node (lf 133605361344659) (lf 936830092729516052) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114419) (lf 765688905688498188) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033271307) (lf 1080959579020197934) (lf 990907373722501202) (lf 5033271307)) (node (lf 7583703081) (lf 1135002771931103278) (lf 7583703081) (lf 7583703081)) (node (lf 1126020867820241050) (lf 114362027737136) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139105067180253) (lf 738671709728833556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268893319) (lf 7822122132363240767512) (lf 10268893319) (lf 10268893319)) (node (lf 12953542813) (lf 954868680561950784) (lf 12953542813) (lf 12953542813)) (node (lf 1876069) (lf 945870283775557712) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 90166933192740) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 756690504405811228) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 860268901815189512) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 7305676339897124077576) (lf 131957302051044) (lf 131957302051044)) (node (lf 3457353) (lf 93465468141610) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 878287699444989976) (lf 1062964968028782648) (lf 1335435)) (node (lf 92919873962120) (lf 7896071247040891846696) (lf 92919873962120) (lf 92919873962120)) (node (lf 14832804051) (lf 891802892548751396) (lf 14832804051) (lf 14832804051)) (node (lf 8121147479) (lf 1098955282677366796) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154239495) (lf 981891933633462330) (lf 3154239495) (lf 3154239495)) (node (lf 12013838485) (lf 9297996782744185028662) (lf 12013838485) (lf 12013838485)) (node (lf 68725987057741) (lf 936846585403932722) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 945837291111645204) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598984) (lf 6862972505321892069400) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564855) (lf 116554675683404) (lf 1564855) (lf 1564855)) (node (lf 15369543845) (lf 129755190755432) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 9002902910864219226148) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 7084369465202851627036) (lf 4362346525) (lf 4362346525)) (node (lf 42336231399437) (lf 990866691188293640) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 882780298319167496) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 97863514603568) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9463472261) (lf 878297595318222876) (lf 8707800059272789360708) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 963862685677174824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 105014500917286) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 9002893890470824935436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 131952334995532) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 981884780768084022) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135028616763703452) (lf 129755190755384) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1958079) (lf 936830093333495828) (lf 1958079) (lf 1958079))) (node (node (lf 10537361547) (lf 7822257240352062128152) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 981901273442500692) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 8707493781512778776584) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162419) (lf 8707854084876131860516) (lf 3162419) (lf 3162419))) (node (node (lf 1368227) (lf 9298023790048298139676) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 860285394758287372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507124990160) (lf 9002947931467330224136) (lf 132507124990160) (lf 132507124990160)) (node (lf 3375457) (lf 107759119401008) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 878307491728326696) (lf 8707800062571324244042) (lf 11208302727)) (node (lf 91277957943850287122169894) (lf 9150404811357684154414) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14363033752) (lf 882798991828877354) (lf 14363033752) (lf 14363033752)) (node (lf 16980598971) (lf 945832894541742092) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321931657363) (lf 1135026965952036954) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511056563710617518104) (lf 9150539925943575281722) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 106994141370981130044981282) (lf 909835982755938374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 8707610890496253411364) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164982626875768844) (lf 8855392002071987912728) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14430036103) (lf 1117024657037197408) (lf 14430036103) (lf 14430036103)) (node (lf 16846250187) (lf 7231862342004387381256) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 936839988938145830) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 9298140883638609985564) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756684) (lf 1062926485121916940) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16846315731) (lf 8117234002149041668108) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 114356189265968) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3375485) (lf 1098986069003108408) (lf 155659)) (node (lf 31339370061861) (lf 819747497601056808) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056095482002) (lf 81370840555540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 7674611223571009454092) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624254603) (lf 878307492667850806) (lf 1098993765584797778) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 963865984212058158) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332555817045) (lf 120959097602096) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719069) (lf 765693303735009300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 9297861658262689251352) (lf 14429642899) (lf 14429642899)) (node (lf 16980074653) (lf 963875879816708160) (lf 16980074653) (lf 16980074653)) (node (lf 7047258149) (lf 1062963868517261392) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 936838887815708708) (lf 3277077) (lf 3277077))) (node (node (lf 516119) (lf 756690505747988508) (lf 516119) (lf 516119)) (node (lf 12175328511995280900106) (lf 860278797419986952) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1957999) (lf 9002776794681489833992) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 891806191687614506) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7158066364012550996100) (lf 878301993096364056) (lf 129749620686904) (lf 7158066364012550996100)) (node (lf 11342758024) (lf 9150449844055423057960) (lf 11342758024) (lf 11342758024)) (node (lf 121510330785989) (lf 936838888822538276) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130803) (lf 909804095509299212) (lf 16712130803) (lf 16712130803))) (node (node (lf 14027071625) (lf 107215269232704) (lf 14027071625) (lf 14027071625)) (node (lf 2007205) (lf 864791190456238134) (lf 2007205) (lf 2007205)) (node (lf 51132995575837) (lf 1062954527366152242) (lf 51132995575837) (lf 51132995575837)) (node (lf 974943) (lf 7305793440084505690132) (lf 974943) (lf 974943))) (node (node (lf 88520954912905) (lf 8855220865286147522584) (lf 88520954912905) (lf 88520954912905)) (node (lf 11806492703664705568800) (lf 981902372551442508) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 1099008059235991647) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 8707773020082839044132) (lf 3260709) (lf 3260709))) (node (node (lf 6510092321) (lf 8855256896282189807644) (lf 6510092321) (lf 6510092321)) (node (lf 51132727140421) (lf 1062924286098661384) (lf 51132727140421) (lf 51132727140421)) (node (lf 70926084153393) (lf 1062924286098341896) (lf 70926084153393) (lf 70926084153393)) (node (lf 3424599) (lf 111055640920112) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 963877533110681628) (lf 990899677141106756) (lf 10000375941)) (node (lf 2885984269) (lf 9298140890235679752232) (lf 2885984269) (lf 2885984269)) (node (lf 16577650899) (lf 882796792805621798) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 7674755338759085572108) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161207443) (lf 116554675683363) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 9150666024534118629430) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794719) (lf 936856481008582724) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 9002956945263654748180) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 9297996766251510611992) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115943859833552900) (lf 9150666041026793046100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642281) (lf 666607514862911496) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 9003074047650059616292) (lf 3359031) (lf 3359031))) (node (node (lf 10773348921001831055364) (lf 1080949679992700956) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16040730823) (lf 891817738975625228) (lf 16040730823) (lf 16040730823)) (node (lf 1990771) (lf 9002956938666584981512) (lf 1990771) (lf 1990771)) (node (lf 3490145) (lf 945864778902454320) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13356032135) (lf 92369916264488) (lf 1062960569982451786) (lf 13356032135)) (node (lf 131403384971431) (lf 9297996778346138517550) (lf 131403384971431) (lf 131403384971431)) (node (lf 16644735128) (lf 990896932791222314) (lf 16644735128) (lf 16644735128)) (node (lf 16846119099) (lf 8707854071681992327180) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537345173) (lf 136352529055840) (lf 10537345173) (lf 10537345173)) (node (lf 11584834533905444192282) (lf 1080966172667281466) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876163) (lf 108864469794886) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 7305676355290286866468) (lf 3162371) (lf 3162371))) (node (node (lf 10805813397) (lf 981868288093667352) (lf 10805813397) (lf 10805813397)) (node (lf 4765294601) (lf 105012488036360) (lf 4765294601) (lf 4765294601)) (node (lf 1941613) (lf 7748371176069194350600) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 1098969576328986662) (lf 3473729) (lf 3473729))) (node (node (lf 6715398561535624495238) (lf 9150666010240467468316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102157552558725185994768402) (lf 860278798225293332) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 6272631652368769122316) (lf 2007157) (lf 2007157)) (node (lf 3457393) (lf 115455700910128) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 990902974870536248) (lf 1204357)) (node (lf 57728185999397) (lf 837761894768394280) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995624981) (lf 860280998322323492) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114389) (lf 76969572433932) (lf 16712114389) (lf 16712114389))) (node (node (lf 909820593553113227) (lf 981891933365026870) (lf 9003074078436385194076) (lf 909820593553113227)) (node (lf 12550856883) (lf 9150666020136072118318) (lf 12550856883) (lf 12550856883)) (node (lf 51133398294605) (lf 129755190755376) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664527069) (lf 909808493555744788) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7896026202252887867526) (lf 7084306412609045069848) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072733) (lf 9150566950839874437184) (lf 2072733) (lf 2072733)) (node (lf 7852564549) (lf 115461539561554) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 7305793448880598712356) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 6715398554930970476572) (lf 1319067) (lf 1319067)) (node (lf 14698504331) (lf 105012487716872) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 936823494652854280) (lf 16175194343) (lf 16175194343)) (node (lf 3457357) (lf 8707800044979138199594) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 981891931351760920) (lf 7748524331441874059332) (lf 2483101701)) (node (lf 32438747488267) (lf 92365419806760) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832804037) (lf 990882084351082532) (lf 14832804037) (lf 14832804037)) (node (lf 16577880279) (lf 1062926485121597452) (lf 16577880279) (lf 16577880279))) (node (node (lf 13959954568) (lf 1080969474624847936) (lf 13959954568) (lf 13959954568)) (node (lf 1499191) (lf 100062001201206) (lf 1499191) (lf 1499191)) (node (lf 105180088500219139439820828) (lf 108864469516344) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105591) (lf 9002893894868871446548) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 7084369463003828371480) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1135026961187029068) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 630578718380752904) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 936838889426518052) (lf 3211559) (lf 3211559))) (node (node (lf 1319065) (lf 8855274910680699322396) (lf 1319065) (lf 1319065)) (node (lf 51132727140365) (lf 666609717040283660) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225344864161882050265136) (lf 8707745983091911983112) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3490139) (lf 6979780656) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 1080971123422527516) (lf 1098986069003403332) (lf 13221666949)) (node (lf 7315267621) (lf 9150666016837537234984) (lf 7315267621) (lf 7315267621)) (node (lf 16577650839) (lf 91266445205542) (lf 16577650839) (lf 16577650839)) (node (lf 8389615731) (lf 8707773006888699510796) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 1135023667417153620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 7822284280641524072506) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600452128) (lf 990899676537126980) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034785) (lf 1062930883168501780) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 8855301930079440338968) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 1080981565830070358) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 7674512142180183867400) (lf 1925227) (lf 1925227)) (node (lf 3211577) (lf 891803990382477350) (lf 3211577) (lf 3211577))) (node (node (lf 1368103) (lf 954848889352650780) (lf 1368103) (lf 1368103)) (node (lf 15973613770) (lf 936853735249412108) (lf 15973613770) (lf 15973613770)) (node (lf 7986896979) (lf 1062924286098735112) (lf 7986896979) (lf 7986896979)) (node (lf 3260771) (lf 1098987168514752560) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9740061028098481635332) (lf 1116985077504344104) (lf 8707809073069113884752) (lf 9740061028098481635332)) (node (lf 1071961176664260774) (lf 8043645202929371578414) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 105015306240048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 9003074034455920082956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295474325) (lf 1135039060579942512) (lf 14295474325) (lf 14295474325)) (node (lf 12550824107) (lf 9298239979323086733370) (lf 12550824107) (lf 12550824107)) (node (lf 1892547) (lf 1098987173548294214) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 8707628904894762926116) (lf 3293443) (lf 3293443))) (node (node (lf 10537312397) (lf 1134990677303361560) (lf 10537312397) (lf 10537312397)) (node (lf 7047094341) (lf 12818571320) (lf 7047094341) (lf 7047094341)) (node (lf 8389533805) (lf 9002749773083725561864) (lf 8389533805) (lf 8389533805)) (node (lf 3178821) (lf 936842186350526506) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707295297670) (lf 6862972514117985091624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953392339) (lf 860285395295158292) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 7305649320498383061004) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3178869) (lf 1062970465587003440) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 114356189265976) (lf 1204359)) (node (lf 57727649128457) (lf 9150422822457658785832) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672045637) (lf 105014366765092) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547861) (lf 945832893065068556) (lf 16443547861) (lf 16443547861))) (node (node (lf 9887797112474035109892) (lf 1135014320695902262) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273685835922) (lf 7822257256844736544822) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 105015306289202) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 81370840170516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31338296188949) (lf 8855193843688383250456) (lf 31338296188949) (lf 31338296188949)) (node (lf 516151) (lf 9150666030031676768320) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 120953259155548) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 8707745998485074772004) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 8855220867485170778140) (lf 1564827) (lf 1564827)) (node (lf 59928820162635) (lf 891787499385962504) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943791) (lf 1062924286098276360) (lf 16040943791) (lf 16040943791)) (node (lf 3211601) (lf 97860293378096) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 1116999920173121560) (lf 8117477227315245695044) (lf 4630618117)) (node (lf 837765199679471754) (lf 954855486422417448) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295802005) (lf 1062939679261450276) (lf 14295802005) (lf 14295802005)) (node (lf 16577650871) (lf 7674728317161321299980) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 116553870311459) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 9150539923744552026166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 120959097602104) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 8707754996888236507156) (lf 2056431) (lf 2056431))) (node (node (lf 3959644171) (lf 8855256894083166552088) (lf 3959644171) (lf 3959644171)) (node (lf 680003) (lf 1117024657037197388) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 7674476113383164837896) (lf 15503777959) (lf 15503777959)) (node (lf 3375405) (lf 945846088681275428) (lf 3375405) (lf 3375405))) (node (node (lf 319523) (lf 7822284264148849655836) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 860280996711710732) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107217) (lf 8707773004689676255240) (lf 132507192107217) (lf 132507192107217)) (node (lf 3244381) (lf 909834881834975280) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2617319431) (lf 878297596123529256) (lf 945864780378947654) (lf 2617319431)) (node (lf 1351139265060569100) (lf 7084369475098456277038) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 14430150809) (lf 93464864096298) (lf 14430150809) (lf 14430150809)) (node (lf 8255135803) (lf 936825695286984716) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046451145187346) (lf 1135024766928781398) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953443865) (lf 102261024456762) (lf 35737953443865) (lf 35737953443865)) (node (lf 843877) (lf 1062957271447494724) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 747687701855387684) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127537679366701088780) (lf 1080947480969445400) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6912925767) (lf 1117012562409160794) (lf 6912925767) (lf 6912925767)) (node (lf 16846266603) (lf 6125057697579801018376) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 91266444820518) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120682653817520134) (lf 9298122869240100470812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223437) (lf 990868890009985036) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 7305577262904345001996) (lf 16443662547) (lf 16443662547)) (node (lf 3211625) (lf 1062960569982206000) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11342520453) (lf 878307492130979886) (lf 9003002014245277368400) (lf 11342520453)) (node (lf 35737416622121) (lf 9298023799943902789678) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510733373595) (lf 108864469516336) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020088513050675347548) (lf 7453223277486374420500) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3691192343) (lf 6715317487938654404632) (lf 3691192343) (lf 3691192343)) (node (lf 16845856939) (lf 105559559340096) (lf 16845856939) (lf 16845856939)) (node (lf 1925283) (lf 990902975072010314) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 909817289648767012) (lf 3178761) (lf 3178761))) (node (node (lf 8117288054694580748428) (lf 6420223628153316507676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1477237857751449668) (lf 12818645087) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 139104396091627) (lf 747672311913824264) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 1098971775351783466) (lf 3293509) (lf 3293509))) (node (node (lf 22542605918217) (lf 783718700582027304) (lf 22542605918217) (lf 22542605918217)) (node (lf 133604958691475) (lf 891794096455729172) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936101522781798484) (lf 8117306059743079727116) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3252619) (lf 1099008059235991600) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 990899676335603768) (lf 155653)) (node (lf 31338833174537) (lf 819747496258879528) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056162730178) (lf 945837291984273428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 765688906225369100) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5033517067) (lf 1080971124630487086) (lf 8707854110164899299410) (lf 5033517067)) (node (lf 7583834161) (lf 954858784957300782) (lf 7583834161) (lf 7583834161)) (node (lf 1126020867820175514) (lf 114355585286192) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16980599021) (lf 8707601874500905631764) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282175639) (lf 702645111196188696) (lf 12282175639) (lf 12282175639)) (node (lf 16980123835) (lf 8855392024062220468288) (lf 16980123835) (lf 16980123835)) (node (lf 7315726437) (lf 945870277333106768) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 1062939679261065252) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 7822176177757792567324) (lf 221199) (lf 221199)) (node (lf 58829979623499) (lf 666607518017028104) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554573168874) (lf 8117333079141820743688) (lf 138554573168874) (lf 138554573168874)) (node (lf 3162443) (lf 7305793452179133595690) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 756694357796782104) (lf 1098993765584617528) (lf 1597579)) (node (lf 11342758052) (lf 8043645199630836695080) (lf 11342758052) (lf 11342758052)) (node (lf 14295916741) (lf 909832139095752740) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 9002812825677532119052) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805682313) (lf 107214866743354) (lf 10805682313) (lf 10805682313)) (node (lf 16443138213) (lf 864791189114060854) (lf 16443138213) (lf 16443138213)) (node (lf 53332555702301) (lf 945860937054306354) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 81370840236052) (lf 1007727) (lf 1007727))) (node (node (lf 84122774184073) (lf 7084333434206809341976) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564847) (lf 1080980466318344268) (lf 1564847) (lf 1564847)) (node (lf 1099008066820014244) (lf 129749620686943) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522847) (lf 7748542328248197529636) (lf 3522847) (lf 3522847))) (node (node (lf 6509830173) (lf 819740899189112860) (lf 6509830173) (lf 6509830173)) (node (lf 59929625469003) (lf 105012488110088) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722695761) (lf 945830694041878536) (lf 62129722695761) (lf 62129722695761)) (node (lf 3293523) (lf 1062947375842476080) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10000343173) (lf 878301993364799516) (lf 8117513256112264724548) (lf 10000343173)) (node (lf 3288686629) (lf 8855401018067335692328) (lf 3288686629) (lf 3288686629)) (node (lf 12618104422856248672278) (lf 860285396503117862) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515496) (lf 891789699013197836) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013707411) (lf 131954482479180) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 1080963973644025910) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138553297944732) (lf 891820491177246788) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153058960071049406) (lf 8707800032884510294036) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12550643867) (lf 837753100017549336) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 1080980466318442580) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 9002641686692668473352) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 9003001990056021557284) (lf 3195187) (lf 3195187))) (node (node (lf 1400995) (lf 954848888547278876) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114897932) (lf 105012756152332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153054011731837136) (lf 8117513223126915891208) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3408225) (lf 1062957271447273520) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 954855490918711336) (lf 8117513259410799607882) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 9297978763947629002798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136353804877976) (lf 891817740988891178) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846315739) (lf 8707809035685718540300) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876947) (lf 131952334995552) (lf 10268876947) (lf 10268876947)) (node (lf 11511308769138242404392) (lf 963872581281824826) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1892581) (lf 945864779774967878) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 765702099828031524) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 9150539907251877609496) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575395639430) (lf 1135039055815114848) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 7305649318299359805448) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 990883184466690086) (lf 3375425) (lf 3375425))) (node (node (lf 127005875314855) (lf 1080949679992864796) (lf 127005875314855) (lf 127005875314855)) (node (lf 1974481) (lf 1098983321835044876) (lf 1974481) (lf 1974481)) (node (lf 16846315699) (lf 666609717644263436) (lf 16846315699) (lf 16846315699)) (node (lf 3375473) (lf 1062963868517138480) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 936857579513495608) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 8855256902879259574312) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 1062954525352886292) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 765688909446594572) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476885643) (lf 107214598144054) (lf 9003074072938827055186) (lf 11476885643)) (node (lf 11289920815357227327522) (lf 1080959575597514798) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53332555817037) (lf 120952655151152) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224653533) (lf 81367618945044) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159239) (lf 6420223625954293252120) (lf 12282159239) (lf 12282159239)) (node (lf 1581213) (lf 8855401031261475225664) (lf 1581213) (lf 1581213)) (node (lf 7852630117) (lf 1098992671106433104) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 990882084149461028) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 8855193845887406506012) (lf 778263) (lf 778263)) (node (lf 99740291233316286277107722) (lf 860280996443275272) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 74770549178376) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 8707755008982864412714) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 878307490654584856) (lf 134148204068920) (lf 1089541)) (node (lf 11342741640) (lf 9298023796645367906344) (lf 11342741640) (lf 11342741640)) (node (lf 134705007206611) (lf 945860936114782244) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130791) (lf 945832893065134092) (lf 16712130791) (lf 16712130791))) (node (node (lf 10738565256) (lf 981891934036115520) (lf 10738565256) (lf 10738565256)) (node (lf 2007189) (lf 8855301946572114755638) (lf 2007189) (lf 2007189)) (node (lf 68725718556701) (lf 1098983324385181746) (lf 68725718556701) (lf 68725718556701)) (node (lf 909407) (lf 7748515297854340235284) (lf 909407) (lf 909407))) (node (node (lf 10268876937) (lf 9150368770466037219352) (lf 10268876937) (lf 10268876937)) (node (lf 11806492703664705503264) (lf 117654187327564) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7047274567) (lf 5460866824533992112136) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 9002920925262728740900) (lf 3309861) (lf 3309861))) (node (node (lf 10805813401) (lf 9150404801462079504412) (lf 10805813401) (lf 10805813401)) (node (lf 59928820162629) (lf 1098983321566609416) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454063665) (lf 7305793433487435923464) (lf 62129454063665) (lf 62129454063665)) (node (lf 3490135) (lf 114354578456624) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 981891931620196380) (lf 8707854102468317904964) (lf 11074117765)) (node (lf 7315218469) (lf 1080956277062631464) (lf 7315218469) (lf 7315218469)) (node (lf 14430134423) (lf 936853736994242598) (lf 14430134423) (lf 14430134423)) (node (lf 17249018101) (lf 7748542315054057996300) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013756563) (lf 116559172075604) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9298239977124063477814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 945863686705791044) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 990873288862040084) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627467) (lf 864774696439644184) (lf 12550627467) (lf 12550627467)) (node (lf 125908377182341) (lf 9298239993616737894484) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584161833) (lf 6567707497755597504520) (lf 7584161833) (lf 7584161833)) (node (lf 3424567) (lf 801731996492890150) (lf 3424567) (lf 3424567))) (node (node (lf 11342749829) (lf 1116978477548535836) (lf 11342749829) (lf 11342749829)) (node (lf 16040681671) (lf 891789698409218060) (lf 16040681671) (lf 16040681671)) (node (lf 8255348851) (lf 990866691792273416) (lf 8255348851) (lf 8255348851)) (node (lf 3514795) (lf 990900775847247920) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 107213658783784) (lf 9003074068540780544074) (lf 1122313)) (node (lf 104465350082726) (lf 864786791067549742) (lf 104465350082726) (lf 104465350082726)) (node (lf 1794139) (lf 105014769811498) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 9003001976861882023948) (lf 2072701) (lf 2072701))) (node (node (lf 117108525703317) (lf 138549404860512) (lf 117108525703317) (lf 117108525703317)) (node (lf 11585104751532957909034) (lf 1116994970223116346) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876131) (lf 108858631249990) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 7674611236765148987428) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682645) (lf 9150566928849641881624) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047094343) (lf 105012756471820) (lf 7047094343) (lf 7047094343)) (node (lf 7584194667) (lf 8117306057544056471560) (lf 7584194667) (lf 7584194667)) (node (lf 3506497) (lf 93462246850602) (lf 3506497) (lf 3506497))) (node (node (lf 8486322024707362447522) (lf 9298239962830412316700) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438002440724053245970) (lf 860280997248581652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 738667307924226060) (lf 68727597867123) (lf 68727597867123)) (node (lf 3482023) (lf 1062964968028782640) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 111057654333496) (lf 1335429)) (node (lf 57727112224777) (lf 7822257249148155150376) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 105014366699556) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 882782497342357516) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1155085) (lf 107214598307894) (lf 1099008059235991656) (lf 1155085)) (node (lf 12282388627) (lf 9298239972726016966702) (lf 12282388627) (lf 12282388627)) (node (lf 51133398294557) (lf 129749620613168) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549869) (lf 936830091722620948) (lf 16980549869) (lf 16980549869))) (node (node (lf 1253401) (lf 756688305382555672) (lf 1253401) (lf 1253401)) (node (lf 138551351525532) (lf 1080969471202164800) (lf 138551351525532) (lf 138551351525532)) (node (lf 7852564517) (lf 115455701016658) (lf 7852564517) (lf 7852564517)) (node (lf 3473689) (lf 7748515306650433257508) (lf 3473689) (lf 3473689))) (node (node (lf 1319063) (lf 7084333436405832597532) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 882810539452432392) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974511) (lf 945830694041813000) (lf 1974511) (lf 1974511)) (node (lf 3490125) (lf 8707854088174666743850) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 107212585041944) (lf 891820485338775620) (lf 4630585349)) (node (lf 102816082649227) (lf 1080956277062467624) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482325) (lf 105014367158308) (lf 16443482325) (lf 16443482325)) (node (lf 16577880247) (lf 1098955282677432332) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 1080971125838446656) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1080963973643862070) (lf 31339772796967) (lf 31339772796967)) (node (lf 105181121517887267174711324) (lf 111063492804664) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2105583) (lf 7748524305053594992660) (lf 2105583) (lf 2105583))) (node (node (lf 1946378251) (lf 819738700165857304) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 131948912312396) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 7231754255613330292744) (lf 16040911015) (lf 16040911015)) (node (lf 3260711) (lf 8707800041680603316260) (lf 3260711) (lf 3260711))) (node (node (lf 12953329817) (lf 9150422815860589019164) (lf 12953329817) (lf 12953329817)) (node (lf 59928820162573) (lf 860277698176778252) (lf 59928820162573) (lf 59928820162573)) (node (lf 111225898279995991998988336) (lf 7674737322161552801800) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539291) (lf 129749620293680) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 1116999920441557020) (lf 9003074065242245660740) (lf 13221798021)) (node (lf 7315267597) (lf 9298239969427482083368) (lf 7315267597) (lf 7315267597)) (node (lf 118211661586583) (lf 1062954526560845862) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615723) (lf 9002920912068589207564) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 981902379597906006) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 864793389479493690) (lf 31339772715033) (lf 31339772715033)) (node (lf 12987084341976450695200) (lf 107764958167108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 1098959680724336660) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286173) (lf 9150449835259330035736) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 1117010363385905238) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 666607518621007880) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 936839987327270950) (lf 3277113) (lf 3277113))) (node (node (lf 88858040197222780681601030) (lf 8855392004271011168284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15973613766) (lf 936825694683004940) (lf 15973613766) (lf 15973613766)) (node (lf 7718199347) (lf 9003074032256896827400) (lf 7718199347) (lf 7718199347)) (node (lf 3309923) (lf 936859778536783920) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10268778631) (lf 1116999921246863400) (lf 9002956978249003581520) (lf 10268778631)) (node (lf 3288719401) (lf 864786792409727022) (lf 3288719401) (lf 3288719401)) (node (lf 121510733439179) (lf 12818251824) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619436) (lf 738671705970737172) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7822122132367603810436) (lf 1135043458626453624) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824091) (lf 9298276008120105762874) (lf 12550824091) (lf 12550824091)) (node (lf 1892515) (lf 936859779543466058) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 90163711967268) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 9150666008041444212760) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436383241) (lf 107764958093380) (lf 5436383241) (lf 5436383241)) (node (lf 7584194637) (lf 747672308155727880) (lf 7584194637) (lf 7584194637)) (node (lf 3195205) (lf 990885382684278826) (lf 3195205) (lf 3195205))) (node (node (lf 1384489) (lf 7084333443002902364200) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 105013293023252) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 7453223273088327909388) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3277173) (lf 1098999263142838320) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1062963868517138488) (lf 1335431)) (node (lf 57728185999369) (lf 9297996775047603634216) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995510293) (lf 882810541331480612) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618513108) (lf 990868890009862156) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537246859) (lf 878307492936286266) (lf 10537246859) (lf 10537246859)) (node (lf 1466533) (lf 837769592691966006) (lf 1466533) (lf 1466533)) (node (lf 53332555767885) (lf 882810542271004722) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056891) (lf 1062930883168043028) (lf 1056891) (lf 1056891))) (node (node (lf 31337759285257) (lf 9150341748868272947224) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 9298239982621621616704) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 1062970471157170268) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 7748524313849688014884) (lf 3391773) (lf 3391773))) (node (node (lf 1564823) (lf 9150368772665060474908) (lf 1564823) (lf 1564823)) (node (lf 44535388921869) (lf 909801897895477256) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958119) (lf 1098953083654111240) (lf 1958119) (lf 1958119)) (node (lf 3162451) (lf 882803388063301680) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483200005) (lf 1135014318682636312) (lf 8707773037675025088580) (lf 2483200005)) (node (lf 1053944579064422562) (lf 8855392010868080934952) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443416725) (lf 1098983323445657636) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 8117450174931155845132) (lf 2039929) (lf 2039929))) (node (node (lf 5570224147) (lf 119859854393420) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 9298113876334496874550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103053717661) (lf 120952655151160) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056383) (lf 8707773011286746021908) (lf 2056383) (lf 2056383))) (node (node (lf 6107127819) (lf 9150404799263056248856) (lf 6107127819) (lf 6107127819)) (node (lf 1614019) (lf 1135039055815114828) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 7748263089678137262088) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391789) (lf 8707809048879858073636) (lf 3391789) (lf 3391789))) (node (node (lf 352291) (lf 864776896805077020) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 765688908842614796) (lf 59929625468941) (lf 59929625468941)) (node (lf 141303419347153) (lf 9002920909869565952008) (lf 141303419347153) (lf 141303419347153)) (node (lf 3277149) (lf 936856480001851440) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4764803079) (lf 819747502097350696) (lf 990900776652734534) (lf 4764803079)) (node (lf 1433647) (lf 7822239238048180518958) (lf 1433647) (lf 1433647)) (node (lf 16711868569) (lf 860285396771553322) (lf 16711868569) (lf 16711868569)) (node (lf 16980599027) (lf 8707800028486463782924) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981044251920580612) (lf 119857706958938) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023593) (lf 1080966172667117626) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 1098986074036666436) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 7674593222366639472676) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875818004) (lf 1116976278525280280) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5839052807) (lf 1135026961187078234) (lf 5839052807) (lf 5839052807)) (node (lf 15906726091) (lf 6272631650169745866760) (lf 15906726091) (lf 15906726091)) (node (lf 3440955) (lf 1062940778772693030) (lf 3440955) (lf 3440955))) (node (node (lf 100617059377319) (lf 981870487116922908) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965261) (lf 990896930777956364) (lf 7583965261) (lf 7583965261)) (node (lf 16443662515) (lf 7453151215494289850380) (lf 16443662515) (lf 16443662515)) (node (lf 3260777) (lf 1098989367538040880) (lf 3260777) (lf 3260777)))) (node (node (node (lf 11342651529) (lf 107214061273134) (lf 1062963868517335120) (lf 11342651529)) (node (lf 62125695688745) (lf 954858784151928878) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003407855819) (lf 108858027065392) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025498824900700) (lf 7674584206371291693076) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5838675991) (lf 6862891440528599253016) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 1080969471202000960) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 111057654505546) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 936838887815643172) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 6715371533333206204444) (lf 270363) (lf 270363)) (node (lf 1477224662940811272) (lf 129755190755423) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 139104396091621) (lf 8707610875103090622472) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 882798990016839722) (lf 3342661) (lf 3342661))) (node (node (lf 57727112241189) (lf 8855220874082240544808) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 909832138022010900) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 738667311682322444) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3375481) (lf 891820483057057848) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 107759119401016) (lf 286725)) (node (lf 57728185999399) (lf 7822239234749645635624) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929188018558074372242) (lf 990896931314827284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 7231889365801174908940) (lf 16443662549) (lf 16443662549))) (node (node (lf 10403029131) (lf 1116999921649516590) (lf 9003002015344788996178) (lf 10403029131)) (node (lf 62126769446953) (lf 8855392014166615818286) (lf 62126769446953) (lf 62126769446953)) (node (lf 1126020317460381850) (lf 115461539381296) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980599005) (lf 9002749779680795328532) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429659287) (lf 8855139800492854706200) (lf 14429659287) (lf 14429659287)) (node (lf 1532061) (lf 9150539929242110165056) (lf 1532061) (lf 1532061)) (node (lf 7852597349) (lf 990906273606893648) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 1098968476816900132) (lf 3178773) (lf 3178773))) (node (node (lf 778267) (lf 7895963154052764991516) (lf 778267) (lf 778267)) (node (lf 12175328519691929477186) (lf 860277697908342792) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 138554371817700) (lf 765686710423339016) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195211) (lf 882798992432857130) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 878297595049787416) (lf 120953259130936) (lf 1335443)) (node (lf 92919873962120) (lf 864783493874843688) (lf 92919873962120) (lf 92919873962120)) (node (lf 16443416787) (lf 909817291058266148) (lf 16443416787) (lf 16443416787)) (node (lf 7986798647) (lf 882782497342423052) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026907785) (lf 1135014320964337722) (lf 14026907785) (lf 14026907785)) (node (lf 16443138197) (lf 7822284278442500816950) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057693) (lf 990896933328093234) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 1062930883168108564) (lf 1007711) (lf 1007711))) (node (node (lf 10268893333) (lf 7822203197156533583896) (lf 10268893333) (lf 10268893333)) (node (lf 1581121) (lf 1117009263874179148) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 134148204068959) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8117477209723059650596) (lf 3178789) (lf 3178789))) (node (node (lf 4362346521) (lf 7822239228152575868956) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688525) (lf 74773770788872) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722695729) (lf 990866690986672136) (lf 62129722695729) (lf 62129722695729)) (node (lf 3342675) (lf 107756703383600) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074084997) (lf 878304192388087836) (lf 945863680867319876) (lf 11074084997)) (node (lf 3288686605) (lf 981877084186689576) (lf 3288686605) (lf 3288686605)) (node (lf 12618104422856248573974) (lf 105014500982822) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 8707754992490189996044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161191059) (lf 136352529055820) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 1116992771199860790) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1135028616763703452) (lf 891820484734795844) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105473) (lf 8117513229723985657876) (lf 2105473) (lf 2105473))) (node (node (lf 14698127515) (lf 8855274908481676066840) (lf 14698127515) (lf 14698127515)) (node (lf 5704884293) (lf 1117009263874277460) (lf 5704884293) (lf 5704884293)) (node (lf 8121032805) (lf 6051198663690790535176) (lf 8121032805) (lf 8121032805)) (node (lf 3309875) (lf 1062939679261524004) (lf 3309875) (lf 3309875))) (node (node (lf 1466531) (lf 981870486714155036) (lf 1466531) (lf 1466531)) (node (lf 14027415751) (lf 882810539720867852) (lf 14027415751) (lf 14027415751)) (node (lf 140753663541456) (lf 945830695518486536) (lf 140753663541456) (lf 140753663541456)) (node (lf 3440993) (lf 1098986069003108400) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208417415) (lf 963877533915988008) (lf 8707809069770579001418) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 7084387489496965791790) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 136353804877976) (lf 936842187357421610) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846315707) (lf 9002956940865608237068) (lf 16846315707) (lf 16846315707))) (node (node (lf 14295408787) (lf 131954482479200) (lf 14295408787) (lf 14295408787)) (node (lf 11511308765289750265880) (lf 9298122885732774887482) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925349) (lf 990900782491205702) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 765702100364902436) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537361549) (lf 9298113859841822457880) (lf 10537361549) (lf 10537361549)) (node (lf 5436399685) (lf 1135043453861691488) (lf 5436399685) (lf 5436399685)) (node (lf 15772246187) (lf 7453223270889304653832) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 8707854085975643488294) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360903) (lf 1116978477548699676) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 860277698713649172) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 8707529812508821061644) (lf 16309182643) (lf 16309182643)) (node (lf 3408241) (lf 1098992666072973360) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 990900775847247928) (lf 1106053)) (node (lf 57727649128485) (lf 9150404808059149271080) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995625029) (lf 1062930883168428052) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205973) (lf 8707628891700623392780) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13624369291) (lf 954870335600754742) (lf 1062970465587101788) (lf 13624369291)) (node (lf 11289920813158002606098) (lf 1116988373153349678) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 12818645040) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050861) (lf 882786895388868628) (lf 17249050861) (lf 17249050861))) (node (node (lf 14429642887) (lf 6715371531134182948888) (lf 14429642887) (lf 14429642887)) (node (lf 2072769) (lf 981890278326222912) (lf 2072769) (lf 2072769)) (node (lf 7315693637) (lf 990907379560972370) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 90166933258276) (lf 3326229) (lf 3326229))) (node (node (lf 516111) (lf 9150341751067296202780) (lf 516111) (lf 516111)) (node (lf 12175328519691862294538) (lf 105012487651336) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960495) (lf 882780298319101960) (lf 7449960495) (lf 7449960495)) (node (lf 3342667) (lf 9002902914162754109482) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 89620398833688) (lf 1099008059235991608) (lf 872488965)) (node (lf 1400875) (lf 954855485617045544) (lf 1400875) (lf 1400875)) (node (lf 121510330785941) (lf 945846088077295652) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 990868890009927692) (lf 16712130775) (lf 16712130775))) (node (node (lf 13959790728) (lf 105564055797824) (lf 13959790728) (lf 13959790728)) (node (lf 16443023509) (lf 9150449851752004452406) (lf 16443023509) (lf 16443023509)) (node (lf 68725718491165) (lf 107764957872184) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 8117450179329202356244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805780617) (lf 9297942723055982067736) (lf 10805780617) (lf 10805780617)) (node (lf 96718788228421268019740704) (lf 119853210615884) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274535) (lf 6051162634893771505672) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 7748569349845961801764) (lf 3326245) (lf 3326245))) (node (node (lf 1319069) (lf 9297978754052024352796) (lf 1319069) (lf 1319069)) (node (lf 44535388872717) (lf 1098953083654496264) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991999184976) (lf 7674728314962298044424) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3359067) (lf 115454224302128) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 89620667432988) (lf 9003002007648207601732) (lf 13221601413)) (node (lf 7315218445) (lf 1116985074618466344) (lf 7315218445) (lf 7315218445)) (node (lf 16577650887) (lf 945847187588923430) (lf 16577650887) (lf 16577650887)) (node (lf 140754200477940) (lf 8117477196528920117260) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161240211) (lf 116554675683395) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 9298276005921082507318) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 945863680263340100) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 8707854076080038838292) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 7822284261949826400280) (lf 14698111115) (lf 14698111115)) (node (lf 125358554259650) (lf 9298276022413756923988) (lf 125358554259650) (lf 125358554259650)) (node (lf 8121032745) (lf 7231790284410349322248) (lf 8121032745) (lf 8121032745)) (node (lf 3506487) (lf 91263223595046) (lf 3506487) (lf 3506487))) (node (node (lf 15369314469) (lf 1134992876326453276) (lf 15369314469) (lf 15369314469)) (node (lf 130855844004038) (lf 909832137485139980) (lf 130855844004038) (lf 130855844004038)) (node (lf 7852679251) (lf 8707854069482969071624) (lf 7852679251) (lf 7852679251)) (node (lf 3539297) (lf 108858631045168) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1677795335) (lf 1080956280485314600) (lf 8117513262709334491216) (lf 1677795335)) (node (lf 130854635823274) (lf 7822284274044454305838) (lf 130854635823274) (lf 130854635823274)) (node (lf 51133398278219) (lf 93465468461098) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 1062926485121990668) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876933) (lf 138551552344160) (lf 10268876933) (lf 10268876933)) (node (lf 11585104751532957909018) (lf 1135009369001033786) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 1062958376529264710) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 7748398213060121411620) (lf 3260675) (lf 3260675))) (node (node (lf 10805813389) (lf 1080947480969609240) (lf 10805813389) (lf 10805813389)) (node (lf 5436399625) (lf 105013293342740) (lf 5436399625) (lf 5436399625)) (node (lf 8389501035) (lf 738665112659066888) (lf 8389501035) (lf 8389501035)) (node (lf 3522881) (lf 882798990016774186) (lf 3522881) (lf 3522881))) (node (node (lf 8486285992611741450374) (lf 9298275991627431346204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020455122562727954) (lf 105013292957716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867109) (lf 738667308461096972) (lf 68727597867109) (lf 68727597867109)) (node (lf 3506545) (lf 1098993765584617520) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1062960569982206008) (lf 1597573)) (node (lf 31339370061833) (lf 837761896110571560) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734814781461) (lf 90166329212964) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 909804095509233676) (lf 16980549861) (lf 16980549861))) (node (node (lf 42333143932939) (lf 1080971125167358006) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308953267) (lf 9298276001523035996206) (lf 16308953267) (lf 16308953267)) (node (lf 68725718605901) (lf 134153237332016) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980549853) (lf 945837291111579668) (lf 16980549853) (lf 16980549853))) (node (node (lf 13745439023113) (lf 7822176175558769311768) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 1116998268757999680) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1062964973599031378) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 8117450188125295378468) (lf 3490073) (lf 3490073))) (node (node (lf 1564833) (lf 783712102170083356) (lf 1564833) (lf 1564833)) (node (lf 44535388921925) (lf 882780300131205128) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 990866690986606600) (lf 16175194287) (lf 16175194287)) (node (lf 3539277) (lf 1062942977796407338) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409392645) (lf 1080971123154092056) (lf 8707755023276515573828) (lf 1409392645)) (node (lf 129205167055019) (lf 1116985074618302504) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832803989) (lf 90166933577764) (lf 14832803989) (lf 14832803989)) (node (lf 16577781975) (lf 7305793435686459179020) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 1116999922857476160) (lf 1812111379) (lf 1812111379)) (node (lf 93694038668630720082395158) (lf 1116992771199696950) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766869) (lf 114362027737144) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 8117459186528457113620) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 7822239225953552613400) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 136347495694412) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 7305541231908302716936) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 9002947946860493013028) (lf 3309863) (lf 3309863))) (node (node (lf 1581217) (lf 9297996768450533867548) (lf 1581217) (lf 1581217)) (node (lf 59929625468997) (lf 738667311078342668) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279995991730552880) (lf 891787499989942280) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178845) (lf 134148203675696) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1105927) (lf 1135014318951071772) (lf 936857581124190278) (lf 1105927)) (node (lf 7315169293) (lf 9298275998224501112872) (lf 7315169293) (lf 7315169293)) (node (lf 1108003719927611542) (lf 1098983323579875366) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615707) (lf 7748569336651822268428) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944596496403) (lf 117658683703382) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136297) (lf 8855301948771138011194) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095471648) (lf 107759119622212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 9003074038853966594068) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237020685) (lf 954846689524023320) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 1135024762163822678) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 8707529810309797806088) (lf 7181262891) (lf 7181262891)) (node (lf 3326265) (lf 945847186716229670) (lf 3326265) (lf 3326265))) (node (node (lf 88859811120685952419553314) (lf 9298113862040845713436) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15973564614) (lf 945860934504169484) (lf 15973564614) (lf 15973564614)) (node (lf 16577896691) (lf 6051198665889813790732) (lf 16577896691) (lf 16577896691)) (node (lf 3342691) (lf 990902974870536240) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11342520455) (lf 1135014319756378152) (lf 990906274210873424) (lf 11342520455)) (node (lf 4362477615) (lf 8855301942174068244526) (lf 4362477615) (lf 4362477615)) (node (lf 138003542139091) (lf 107764957872176) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227619420) (lf 7231862348601457147924) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1237015) (lf 6198808653873847435288) (lf 1237015) (lf 1237015)) (node (lf 16845856947) (lf 954868679756578880) (lf 16845856947) (lf 16845856947)) (node (lf 1990891) (lf 945866985240674378) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 882795691481890852) (lf 3326211) (lf 3326211))) (node (node (lf 14832345237) (lf 9298239960631389061144) (lf 14832345237) (lf 14832345237)) (node (lf 7046995977) (lf 115461539487826) (lf 7046995977) (lf 7046995977)) (node (lf 8389501005) (lf 747672308692598792) (lf 8389501005) (lf 8389501005)) (node (lf 3227973) (lf 93465468076074) (lf 3227973) (lf 3227973))) (node (node (lf 26940786663461) (lf 783718699239850024) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211795902611) (lf 882810540257738772) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681428) (lf 7674584201973245181964) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3309941) (lf 129749620686896) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597575) (lf 107212852977692) (lf 1098992666072973368) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 864783492532666408) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 64327672045589) (lf 882795693293994020) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 76972793659404) (lf 2023543) (lf 2023543))) (node (node (lf 10537246853) (lf 107214866579514) (lf 10537246853) (lf 10537246853)) (node (lf 1466517) (lf 8855274924974350483510) (lf 1466517) (lf 1466517)) (node (lf 68725987057749) (lf 882803389875388466) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 1098959680723877908) (lf 1056879) (lf 1056879))) (node (node (lf 10330320810210796666888) (lf 9297915701458217795608) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581247) (lf 9298276011418640646208) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 1062970465587028060) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 891802893152731172) (lf 3440925) (lf 3440925))) (node (node (lf 104464343318678) (lf 9297942725255005323292) (lf 104464343318678) (lf 104464343318678)) (node (lf 51132458688581) (lf 945860934235734024) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 8117369107938839773192) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 891810587452260400) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630683653) (lf 756694358065217564) (lf 9002920942854914785348) (lf 4630683653)) (node (lf 1053937981793255562) (lf 9150539916047970631720) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134704470204565) (lf 1098968476817285156) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393785) (lf 882782499758440460) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570453523) (lf 10939531340) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 963870382258569270) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944788) (lf 12818645048) (lf 138553297944788) (lf 138553297944788)) (node (lf 2023663) (lf 7748569341049868779540) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 7084387477402337886232) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 1135043453861691468) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 8117197971152999383048) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 9002956954059747770404) (lf 3457325) (lf 3457325))) (node (node (lf 417827) (lf 8855301932278463594524) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947140) (lf 105012756086796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153054011731837136) (lf 8117504215927661133832) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3293533) (lf 945863679390810160) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4765048839) (lf 878301994170105896) (lf 9003002008747719229510) (lf 4765048839)) (node (lf 26941189349415) (lf 819750796135940142) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711852185) (lf 105014769418282) (lf 16711852185) (lf 16711852185)) (node (lf 16980599019) (lf 9002947933666353479692) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046450943836164) (lf 119859854442586) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023577) (lf 1116994970222952506) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 1098986069003329604) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 8117315080136474017828) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164982626875817996) (lf 1134990677303197720) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736550504384708614) (lf 9298239996915272777818) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 738665108900970504) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 1098969576328527910) (lf 3506491) (lf 3506491))) (node (node (lf 96218610196615) (lf 8855419025868775440412) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192781) (lf 990868890211549196) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880275) (lf 7674512144379207122956) (lf 16577880275) (lf 16577880275)) (node (lf 3178861) (lf 945870276460675120) (lf 3178861) (lf 3178861)))) (node (node (node (lf 756688309476966532) (lf 963877534318641198) (lf 1098992666073170000) (lf 756688309476966532)) (node (lf 62126769446959) (lf 95663954690094) (lf 62126769446959) (lf 62126769446959)) (node (lf 1126020867820241098) (lf 111063492804656) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067245805) (lf 7748371182666264117268) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838921751) (lf 7084252369413516525592) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 1116998268757835840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 1062960575552520266) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 945846087204601892) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 6862945485923151052828) (lf 270351) (lf 270351)) (node (lf 1477237857751449608) (lf 860264503768612872) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1135039063399416036) (lf 765686706665242632) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260743) (lf 891806189405798442) (lf 3260743) (lf 3260743))) (node (node (lf 31339370061863) (lf 9150368779262130241576) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410953375891) (lf 909808494965243924) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 8707601870102859120652) (lf 139104933028083) (lf 139104933028083)) (node (lf 3424633) (lf 909834881834975288) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p30992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138e3e984e28fa31f4427147258fae138a37bc7d509c506463928190801b1bdc00646f38de60032377c6ef00191bae375800c85d70c6417542ef86320bba178c31905e111c62668470888b133c2224447899e111a1c4c33907110e3619c838c870f0ce41c343ef86760fba8c0c4cb09a9134626584d089a7132c2694357867a0d5a8aec1ab22b94566110915886ab0cf41aa51478386451a84cc33d2131442e36d910aa2ff06dc05847758bce1dd2888c3412221439619a90e486a70cf41a9517d809e42ea861c053218509ce19282728477071411d423f838a08fa11ec1c5047945ee1a0909886a30cf41a8434f867a0d3a163c323058d0b2e19182ca859b0c8c16644058686101217fc32105fd07c60e181f083db070c0f641f3838607ca120c1c50481102e1a1840a83d7070c0f54365867e0d92162c32305890b2619182c88537071c14d4243838a090a1cac341072910261a18408a2f3147488f5137838a44da873c32321cd10fe029843ea2ef165c2e35125851e449406f471d899613543e2880f0e3a04dc0af9175812a02b28b9c12122e31f1c389c8010e2509be0f581f10a6a09ba39cc8010e711eb63e687ac8e9b20043a6516f8b2e17028b6c1b3016545ae38687f6a2d314e432743578a360d5a8b3c57b0afa14028b2c14f218d056e25081a50d8e4274099815b223245428b1c01709d607428b0c4f3003e07ba8afc3230c620414164515d89961b6c26a44078686101a8adc4a11e2d435619290d4a2b30704023914709ca0742822c4192089411e2108419208d455e0a7819ea29b1b4c2509151227f06943e7815d0e471dc43914f178356453278ac1b3026139de89f8f151cee104c78b44d9899613621aac04906a916462c985910a01455619181050589454e3e387ff90021ffa8a8c4cb034a128426a49339266454448982d3121d454616f82d9140524ce17082d705ba24ca896c3a107763952843c5232259413e768904f082e421a557c6b30d721a6a203c5e7080d24f6557893ca29f3f1c74f84171fdd101e0688406a29b132c36d84d5221a42ba8a5c193033204c2557caaf05b60b445074aaf94560b54557493d927a24741678954a29345148a3c06303e1451629c85350d890a3e0df828ea28706b409851418686031c203513fa27e39fc2078e80a27f107420b8f38a20f1b7c883513d8686101a37fc7c10dfd44ee022812d00fd44de2b38091048109c61928270a26b167c2cd85009c7b44d489b8e3d074239aa89bd135226e0e7c720513983820b240f95137874a44d67298e4f076e38e2598cb31167a123c59a504d874e0e8c82651338a1e0d2a3bdc7c10ef51c363e0870ca2630b842fc512f866a0ee40ab90e522021df4387c7630e1d44b602a81d0a07314ec81c512b901a203c3f3432d8d9a0c5c0d5832ca25316342b985b4a24f1b3c19551258e861c1a891c65d0dba1b123a1c8070e8544862b9857516711dd6068840a85730c6c15c46fd8dfa1dd2885c3172215447e02681d0a23b043c0158141033d1d0640c8740a237132c26b815b22331f14859c80f0e39197632f865d0a01418e0db80b283a307040e841ef838607ba81cc1c32165392e7f283a11fa90cc618f86e5066138ee72590431c7640e2725ce4b07460e8472e4e4ba0c60eec7255117863e0cc288ac13908e538ee1d483a11c75444e2c6827d0b6d44460458394a21f132c0d5910b09ae44363b687cb8f9a1f2a885c1ab065d442602590d30055441e2c886c4a20b0c8433586c486a7014c1a95103836e02b2880c4210172037a87fc2db05aa2a9287ec50b039543ee0a4802a8dfb202437e50f982aa131a87bc1b90e4e072a87ac179014143ce36f869a8e231ea440c8710a1e31a642c250ef8ce6107c2fd50ed82aa037a875c11501b943a617c819ea1cf18ec08882c88f0b1e14403877282571e144038726824b04ac092819ea1cb144c01f84210695438e20c80bb01bd438619d85cf01760fba86fc0df21bb1cac385c7e30e15436e091864910071c5c3e68802a1b316542e250d7832a09c435f82caa1ab165c13847fd863603ec31282bb0c921d2e3a588190ff9431e33084828b93172412982511a85172669782551ae1170e2e186b50b91001e0038005218d434e06180c1033d43463a188070fe5433e2d083d2a19b0c9413750cb8b420f5a864c0690055431e2e8828ea18b041409847dba16e067a3d1c8070f091e4e3f68792887f0cf421f4757820e067a37cc6f90ead1bc637887a28ddb1bb43ed50c3867a10ec1a850c1867a148c1a950bf8f121fec3d047338e6620243a2478d90121cca21fc51f087e0d52136c32504d91bd637a878ca17b0cf41aa45898b1237f2398c8070e6142ee19e83528b13148c71f410f8216043c01545858b12139c2c250b9821a042401550b78206040401550b5828e120a859c06b03e1063e0c781850cb20bc433c90b18eb2206440550af862e0cb2856c07700f600aa701ce0f1c06095c7bc4e0f84a609441228e0e9dcb37b4782824f1dc942ae7a58f0704aa3802854c25704a6388a853c5ad0b5240aa852c6b521470cfc1a083d6a143428480b83bb1ffd42861d483a32011427e0e1801f09e607ca84ec6b72137019c0cf5099809e0d5a017d099213600bc0198dd6a13742646a380391a5942660188037007a34ba84bc1ab0655) (ReplayFast.packedGroup 6 0x49b493bd2770aea25da936ce6b1fe6423c814821924d9250693d890124fa2502940d13724ff40e41eb527d92be069432c9277236949be12a8f4295bf161493789cd167e129c56f522fa26e0904010808d22ae48bc243527ba4f6128c2538900a4f7257c252890aa4f3152c1418ff6a4ef15dc2b9895a95bf2cec56f895d167e15cc32c81a9236949d60db925f24ea0c0489b5275a20649c435a827100c61b940db925f038a0c7c230846b020e0f5c8528079033e40e4873808d052a00aa939c04501e9284e51c8a1323e2260a4ebc4a3094a12744eb5271836e445a937ce3d23ee49bc9388283131d49c604c8e3ca4df02644f5526d813223da935c011003201fa934c80920d1499e36991dd83524772930d261061e2d9c1808aed0cb20c344f38137045e022417892630eb22d8c40585730d96499691c8678a4c71b9c18082410abe45ba930c1b724bf433435a9116a4bb003c00c80a0828b0c840a2819e96c3196c32c8b60a4b71ac42e352598dae15cc32b848f0cf1484e11f85992425495e2d083d4a4ab092c60a5253846247020b5c16b21a54686118865b027e4684178875b0ecd494659d83e1166d493e044924d8abe08fa925c3d90b8549260d591a0a48f196c09f92458eb20bc2921c1370cb61244920c2f12447488c0af4933895e15c436581a507be47cc49991b4a47f0d941eb41e783ce09c291ec5a104e148ee2b282408e9f195c33c471782461c5c3a75239a472279c2578b36a473129c25189cca46f04241624185830a0bba91ac49f035248ce8c091270ced063e118818ea36b1b348da523186860d04240522f87e6044a916d0cf226e4612915c14b033d48a635a83d2a44f445c35a921aa44b1c8c0af52238e421d7a8e1c1370cb2470c0af49338f921a94499522180b614bc379521f8e4619da90ec1dd04d9486e0ee8270a4330114887802aa42f449c8c0521580920d42909c56707a548461ec80aea41f051c0cf519d8356467287dc14d21f5392e7258fbca41b1eac3e3520ba15e057c390876ca41305040a190aca40f0274902c09f2239480e0a081430055480607d8122a3ff387470a839f1c2d47f61d18fc4a3f718cc36245e18bc21b128fcc6f50ded47de8fb83b9074e3eea8fbcfc107463f5a8fac6cf215d47ce25386cd09ad47c609b91ef8cb20bc28f6c55f047947ae28f90bc9c17094470551e983561b6c26c51e78d9e478a8f2c6e70b8d478e857867923c31f8c3b340e98f061f22071c0e901c600aa8efc7cb09a1477626c91710245476e0278350a38b1b648e251d984da09c42cd8240a3af04dc0af90b30f8a134a8eac72f0ef94636195918d0245474e85c82caa3a319ac24351cf81fe111a8e6c07d239706cc05651c9820a0b228e3cdf71c16091470c51c5a35646442da51c38cf21c8e3918814a38304fc8dfc65b05e146f608282caa377018c0f751b9847e0bfa8dbc6cd094615dc8dad12909ad46ce28d834ea36303f409151af828e12128d6c53b06c9463e09c849b2317195c239480fa31e16d23dac659101e163411887e50e821d648c58264831f196433c818f10161c663a082648d3f03640ae45b98e321ed22d9c5b90d3e16ca8d5c1a3234546a68d091a78eda46963e584d8a3471b6485751a18db642ba8cfd11902bd467636d90af221a135a8cdc13702bd46660219197811602828cac3ad1c29464e3308484a3231dbc3f8518fa31213628c6c7170ed9462e0c282f0a3131f2c3f751878b2e43328c2c5a12199460e2c385c0a2931bc43bc51338cae11c2895d12b0cf144be8c091298cf2449e3f187c4a2371db488ac7cb22b906c60d89116a21f01840cf46f38de61bda883c1b5222d44062ca83d4a1fb1f5c27150f78b2a171a877c4a72301435e20a8e8ea12f351c20c8d72a09b387c7fb893d849e3dda499c7eb0b691d863b087ce8e3b069438e481d8a2643da40dc325033d09be0e1826e9033070c8a44817834a446a26ac6d309a9203e3659128901b14348774317862e443a3fec2d90ff920261d4904c8cbf197c8834807926624f2400c317224d1fee19a91328feb00fc89747ed899a44523e6c19721ad1f060dc90fc8f6700fc880428b837e0a2a197c317065d099618e8264871f0ce41c744d78996135a15dc31b0575076e0dd81da83af06ec0eb41d9837607620eac1bb03a9099e18e826687170ce41c542bd86360af215bc31b056d0bb618c82ec84d30c741344263863a098a0e5c1b903950a460df8290851b06fc1464771862e425a195c31706550ca618b832886970cd41a543ed86760fb21afc33706bd0fa619d83e887e30cec1f843eb86760faa239c4cd08e506463b881908edf1dc43b747618ee21d823a8c7710ea11c663b887188e431f3439047958f9a1e523b1c7cd0f651c5e3e68716801b1d8c006472f8ec61cba382c7630e091d263b187488de71f0437947bf8f821efa381c7c10e051e963e087a48fd71fb43f547838fda1e0a39fc7ed0e7d1eae40087aa8f0320043c047e3901e20323d8c80f0f611e4640787908eb7203c3ad473d901e1cf23e9c8190fa51ebe40c87ae8f5320643d4475990321d623ebc7e30fe91ef63f187bc8eab1f8c3aa47bb8ff61eea3c4c7fb0f111e6e404879a8ea720243a947d1900e1f42375c8070dd51e76403879c8d5f206c35747d5903a1aba3e9c8170d5d)) (q (ReplayFast.packedGroup 6 0x445c36383310a7e250415e8095061e26a448f8911094e470a4d4c2bd038a02244a081b713ce445c3598301048213bc27c89b5061a26a438ec31f129643140f84545857a07140448941036e279c88b86b30602090427784f9136a0cc44f084e7223e157c186853f0a8a1c74329881d11ed26d60218063153a451a40ec301226e0c340db82bd0112279c135894107ae028481c804b21891c768158fb51e22083c2a4898c8a8b263c3298aa28a7f27844da853f0e3a06a415e8089128208bc04a89db061a0c04120855f0a8a284c40e4aa393d6263c509c2831f69276e4f0853f0e3a15cc2bb8b3a936b14fc38e81a9036e0af40448941045e025488b86e50dce0c34180824109ce157c88f85450ca615cc40ec9eb15e2129c8f881372445194e329821904163d1a329cf0504263fda2a2c6cd1436263c52984a70ae6470a29fc71d0d9a06a40db82bd0112279c1358941045e0714187830d13c2445c3598301226e09042a984ef09ce13e42af911f136a079c54e802d0086013c83183d909b21f0c3e287c90eb21f8c3f5853f05c2284c93e84a30ae246d433e86a50c8616ba29fc6cd09b21f143f187c30eb22874509927d094615c44ed901720123c448da867d0a8a14fc19c881d0372194c3e84a1d943a2a8c787820d1f652a8e10d82151de928766c68da9041e35824f0c2bd0112498a4edc6cd09460f7c2b891810f8e1f243ff87eb0c921aa42d7471d93b60c3438e47518ea21f3a4edc1b70d8e445a38ec1a9036e0af404489e704d6250411781c5012a0c3c18f89e10662079c88b86b30d621b9c18091370482139c27c911f12962a74021906307b22a8c16490e7056206642f584d90f8e1f0c3ff8759159228744ed871d0912121493449db93222b3c4ed4a1d943a2b9c567c2e123bd2b264f78b3f15ea129438e4aa383520a2415f819f026613643e187c50eb242cc1758ae1136e12940af4a9da17200ac14a82c893cf0c048ec49e192820af4044830123b2090427789b583e226a600780a0929702240e2910892830af418689411295268685b813092970224050804d0459250615e8301014e48b23aec1a502721244351d19f23010bc60d29242857b0c3c0db831f22fe440c1ec806d24be08bc4a09227239a445c36386b10d6a1b94373830d060209c48ac81d3057a1a8c3ae89a1121625dc4a581a50a9204dc26c928b0f861f243ac87eb05e126860d48a9d09b226bc5518acd0f861f242a481370eb21fac94582f185e21a942d7475d96ca25cc9438ac88d4747341ec86a30eba26a4482928713c91d768e6806d07b21d7432c89a1120e15242b98585251d26861ec81a9153a46dc4d2475d93422a7447e46a3a39a01b43ae86a3136a069426b87c50f921f8c3f589e10d4a279c5678a9d0a92251a567c549153d2a7616c903a93cf4a2c2d789470ffa2a7a4dacaeb128a4a1c54e46a38912129c24d86a315d11d768e6822f0cb247c43ae87590e26202c4f084a71369278633c867724fe190c94549b580da122424d86a312d62b0c0d082d924011a8e89b807b00ee071494284850686032c04690ac857b08bc15e8aed16c62d9c4f3865923e215cc3ac880b24c90af615e8949121225d44bc8659034a129c94042bda26e01ec03b822f038a01b40d482bd13de2b3c57a88f501f604dc26c87c70f861c4c3ac811f05e203645b08b4f250a48bc1fc823921590af60d482bd136a27ac32c857309b246d43e18489091e1d644f082f10266121215ec1a9094e47cc3e387c30f8a1c4c3a687590fc647c45788aa10ae649ec07d811f236a17ac06a86a305620a2415e528d8eb247c291fc2d901f6189415d4941836e440c92f830f063e49c435986b50dca1b9c1388941061a0c0491f528ba516095c12a8f02a517387c1298dfca4ff49fc70982531bdd49fe12b82551de949e671982511e2148fe9458585226e018c0e2927f048213bc27c81f1247e06641648295053a00ac03c912124f24a342a4928f9e8e3fdc1288e6ea51b2794526896f0132153c1708e30a47f067c088923ea4ff018c008808d033e01fc082927ea24344845b28577166949e659a927914654a2e2c28a4f16c6279c59b82832242026471052898a922932943c5490ff94a1689b81c5090e02340a5824109f200aa941c54914ad4a062b991b4a4f715cc33e52758222115a8f7c1a90245477e3118646a07703ec9334b5f9c7a202481d83bb20d1032e06780cb033d250688192710d6a09c403186e70dca1ac436381b724be45fc1879275061a0c0489b894107ae14ec22d8364928344dc1388063045e0f6494081e924da25045af848923de477c3af51ef87b249b44a0806d250649ec0be81a511fa47bc485528387b249b44a0806d035249ea93eca1914aa47c44c6527b87b2135c3e3878107ae0d641b283f321ce121c144813305d649f450d927b15e149f626b87c70f0249f494292831426152c1bf52859432153c1bf528389ae1f243f58571236a1a942a485aea4fb2874579927b8a9a0dfa5afc47f15bf0fcc2344941898a25040d48adf16be13643e1875924d349a44f1c4a3094a12344f1526994262cc4170854b05063eca5afc1a90b0a135c3e1875916be284c17090291c5e09547d84b5f96be49a471e526d809201fa5afc5770aea2d7c4f68af30132490a8dfc139237d25062c2927b1282) (ReplayFast.packedGroup 6 0x30840208cf303961ca4376929706460c9495492ab00c607cc27284ef19a21544321836919654aae94b92aa99e707d410a92ac99cf2e349328ce198c2091463b4cd18b46160a666d297198a14b4959857f0e52168c376855095532e2c5c68c2119de4a5c35e819b06460c9418f8ce1198a337429683710a322e54574806303ea07cc65784ef09e21a5430e92b30afe103421e8427086a1cb439485a317ee33342418cd10e1a1bb42a8803d0176037406f82d905be2a9424c8aa899c34a5c191832500820da41bb8cf317321464574806303ea07cc0e584f10e5a1dec67086950c39338635e819b081a109c21a834b0906339c1dc839f17964a3467052b386460c940e5803325662e5295ec5190c3a13dc2bf52bb89ca13bc2c140c586420c8c062829a9007200c0904c21a52e30746108c34a5730b3c55d52b78a321a4c30e52b58fae17e2959c06303e64ac62778586a54f2eb43218b92a54b0dc45ca4d238b4e31da677ccef1a4630d2951c0890485348e6918253191d33be95192a519de33641298c7699df4a5c953836919dd4a9e94b92ab06460c9403181f309de4a9a957c36918f54ab694b8ae925570da45cc52a9a52e0c8c19285270a5a07cc0318b98a54f0c841928253049a08f462c52a5a52e3074610c36918414a8e94b837106ee3312950c321064a4a762b380910485319639787c0975300cc3e04b8d97164a5c94e85230a360c9419184e503e6018c19084e70032090c5c68ba906e23084677824d18c92ea661a8d23049a31b25c6cba9170e09345c6529f92ba4a6e94d8ab6a53b2e2c94b86c306460c9485d834f001e004494c81f309de0e541eb529b85a20b6457f50dd8172437294cc6bd033610942198482a52f0c8c19292958a7601ac0f95293807a047486e529189de00640f9528d8aba4442943c44906c94a160ba80a0a503112493ec06506c9498e28f834ea4bf10d4264503b8d32315e0bc831498a305e4190831f189b1a5c18a4c4988660d5a620c323064a0c7c608ca5b05b224925c5cb8b182231045c58c1118aa499481d4c4786420c8c06885e7053531162ae857e988719b418a4c41988209146214beb96360b645564bb987ca02ca5c5cb8b05522faa5c5c2ab189a03546288bb918aa3104623819d06421adc0cb86c1064a315c32785070c8631246228b8b026204744968231129131160e78bb9009a311c192925f18860a7462285d124c617e43f98743000e0b4413b807d1259312662b8c47210e312401f842124c60a746224c4da4fa31445dc8c470d861adc360831f1886029c1558c4d0b8e315c32785ad0c862c6a93ec0d5177231546208c47033a0c840cb8325063e2e2c098811d127e08c44924c5586420c949194bb9988e0c8435b86c1064a0c7c5dc82ab18ae49f4628864f0c862b6453c82311882499462a8255188549f66288bb905522fac01b82ab18ae0a746228c470a0e498c2068421189249ee02a92698a4642f2932c321064a47b2931c5d10172498c14787470e861c343f980dd05be17e2931c2d305a24982898c5d10172498c14787470e861c343f9913101b9498e16a82d724c303748b585f8a4bf103421090bd1891490e206834ea467022411d50dd81ba43743e0522f8a3e0d52911c03d01ba467e86e81caa21311248a050c98baa02fc1f6509d8a3e10e41aa50638fae1caa81dcc5504ae2ee25b0c04921752bd62e885f895d30c8c1928ae780c607aa567c3e522010c6618c86590fa509ce0e281c304e5179637185c08bc317942f04ac98cb219e2551c51f22f9191631186449427157c2bf49e78de2138a4f0c62301fa111a4edc19f01964322335c1510cd6120a0a1c6cd246505060a18141136b01e403a802a826b025c09a815e935f04dc4a0c65905dd207631480ff0575205e0db83308e3b08c48f8415b836e056c92f4653894e057a15ec0fd0c4611120adc2bd02b627841879120857b056c0db89e1057a02244f38941038a1c7488b86b3149a239c180824109de139c2af89b5223e194a39dc1a1095e470a38ec1b7057a02244f38941038a1c7488b86b30602090427784f9136a207238ec71d0e761b2c40b49118eb61aba40bc15b036e0cc415e808913ce25040e28095222e1acc186830124c2090427784e709f226d488f88171316285c0d091c3095e28ca40bc2e114391cee38e815b12820af404481b706620c3c5b38a5106020b8414182410abe3ed238ec15b061e25cc0ad822f057a025438e830d06020a0c12c8905128a4a3439d471d82b6250448c45459f9e0dac7e1453f9fee374c1068f4682b706dc198853f13c20af404489e71282071404a830f222e1acc1868301048213bc27c89b520c60f642a28911102e1c740ad89910ae6263240bc91f0ae6246a0add09d0266003c36389a101aa03c40ad8817094e2902488c545057a07140448941036e279c88b86b30602090427784f9136a418c1ec833113c2139c88f830d0d8e14fc135822f012a0c3c50e89110e3a003c0f3909d134204cc06a89af034a056488c84d8935f276c2b989ef05ae26ba4edc9eb05ae26aa488c9db0ae6244448349db92f225dc2a582831b3226a61088f02922306948f985730f864a344a34545857a07140448941036e279c88b86b30602090427784f9136a139c88f855f0a8a194e3298a1c8a8b15140d281b70602))) (q (q (ReplayFast.packedGroup 6 0x30f2171c46f07dd001e190831f0d2a0c54156815517ce02e401f9124800330642d182b5176a0c8c18f833517ce000408a8007154e0b7c1568c190b460ad40258c3d0ba217e40b987f301ea1d0c05a828e800f306419a8be7000210f461e8007085230b2003c5d10b460ad4191831f017e0a3c3a387430f4a1fcc1f785fb0bf20b7c07984371346126c618400197ce168c15a8bb5000202fc616890f08522e7c1ba8b8680032f9c5da8b8300022ad42d182b50ba20a3c3a387430f4a1dec3f9834b098e0eac1d6839707de30c461c8c25185a11d494640018b460ad40008b8b173e10f461e80070e8a1e343a98c1503fe075413b82e2973f0c8c096893697072f9c2d182b5176a243e61485a303a60c8c0538c15044607fc48780f1140d2ad61568c3c898f11b42fd866d092e30c40ba8437098d0cd65da80d51832168c15a81d3033a065c1918335014e30545c38131044607fc554c11d121d0cd660c803f0172168c15a8c1503fe0cd40aa80df18aa1c1c60987310e86097c2e2c1d709be0a3a19acc15185230642d182b50d861adc1918335187217141d685a915690cd660c80d50b460ad41908323064a0c7c9488c1304be2974158811b8c320c52062c11b053a03141508c3c818b046c14e8bb5018a315460940c58236311c14e8c2d0b9e2e0c5da8c1d082a2aa40628be706420c8c14d8013016a008401f8335175a30e4946846d07de1e9c3878b9e975b046c623829d185a173c5c18bb5183a105455480c517ce0c84191829b002602d40108bad0bf619b418f880d17490cd661684150b9e2eb42fd86bd033630942438557066a19b401f870b0de2037c1f78155093613146184335866a168c0dd84e30a5e30d25d6c03f082a1fdc3868b9f81be05540504aa9988e30b420a85cf09ee13a45cf8c3915522eb42fd87f30f3a0fbc2369111184a11bc6868c30975b13dc274866d0b0d2e7e5cf8aa995522eb25cfcb9f175b0a7c5f34b9f89ee311c61684150b9e2e7c3fb85fb0cda2eb25cfc5cf173d2eb6190831f0ce62e9662b8c30973f105c3d2877b07de439423683a1222230925c1c11b1706144c14e8c1c9707046c5c18b9f053a30f25cfc509054a30d25c1cc1d054a337208dc11b0a2e145495249218082072c37fc9210b4516e68a483ec82370a7c08d8bb117de31541228bec8237168c65b81f91706010414f85b9188e072c396872b0e1a1bfc3bd87d7175a338408d8b9f082e344a5cfc5a3008207e40e5872d0dfe2eb4386804106420c8c5d28c4305362e7c05a90ec988713dc2ee8729192e09146384b9f80860c84191829b135f0084050411b988e10848728c43173e02ec2e790e301ba17e408d89ae9887108462380a71886172c2fc863d19ee04545c68d12988710841908323053602d46878c4301b933de05380430842311c0e3832106460c7c40380771a1e310c06e80b501760a6c68184fd072e00ac0458cf69887108408d8c429a1f108462383210646438c06f8d03016a0eb41d5829b1a2e343c27b84e91a1b1a642c34c4386420c7c0aa89af188617f24d7c5eb188e0a241908323063e0b6416f8a99154e04dc220848902be1c6c3ac82ef135e17342fd4ce18b4601040fc81cb0e5a1cac3eb870d0e4e1e746238bd70176105c06e811505422f942e783ed0bf2110c31e8468996f16e465f4b8397062f1a600c1f718ed2eb602d811d00e52e0e63b8c55048a3182490c1f703f231d23f6c2d305be2482394c321064a4a8a2dcc1c9188e168c0fe8729008216e415380c50b961f0439587d717061fb41bb8b9f175a4a9c5e9c4150bf12e0e5eb8be517062f123f6c3730d6e1b0432785a303a608943f64b83882a2dfe32185f88fdb0c8c18f80a7196e04b440345b98e5216e45d887ed06ee2e0a3f6c373014e30022dcc72900820cd42d1852f03fa311c0dd87c10e4e1cb4395870d0ef61f5c5bf842121ca0ddc1b9836917a616e46868b9e8b731e7405d85cf21c603743e883ed07de17e42fd81a101fa0e1432b84990fda190c2dc812297a71e742d181bb17ae2f4c5e580bb0b9e1f441f78385078e2f3a5bfc0410b4607f43e0872d0e1a072462381d306420c8c6708bd717ca02ec20b85dd06ee037414d8b7f022a004c00d822500fd34360538d0299c30ddc1b982a1175a029c68647298b4607f439487c1007a0a7c5fb4729978e1ca43768ce119b2348c2d1852f03fa15448d092a585423372670d29119c14a5e12f8c76a5230c84192855f254546863218cae99df11bc1c64ceb80420a6a668c277234133162ed913c971b02ec06e4b8b808200d45c34aa9817202ec60c8c471859168e5c68b8b1552168a5cac42722792aa65ca8cd1252e331455492a499a32aa46684ce7855204c2666c00f03a132ce1908323064a308611e929104752e5666a929719d62e54554c22115d1168e5c685a31552142c2848c1c9553335428b8c348b472e345c58cef1842168c5544b9586d62e92554cc8f24ca091463645a397162e346108cef252e1adc19186c1064a2aa431e864f0a32183467385a3198a33341b884ef172a2e6603181f28b47339c94b804103960da439486ed0b4601b465945a3a52e0c8c19292a91732154403185a303e633ce277857e99cf07d4109821515d22e4a668d29719670da41bb8b9895532e2c5c68c2119de2aa4673837719de) (ReplayFast.packedGroup 6 0xde412b8e871cfa173c1b88e7906ca0f1c2218e7b0aaa0ea427188bb0f161bd43eb86f10dee0fa42a0846d08de17cc740866d097d150e25f83130981138e04185550e650d7623683e88467355c6a382571a590376273850309ca00b4008800f01761d4c2e780dd046635c4697835d0f4e1e7438787f31ae2173c87185fb101a055433684c91ad90d7619d83ed07de110c2368365072a35946b3852d010615541d488bb06ba1bca119c5cf01760cec0dc82331a86150c1f683ef088611b41b283951a6e34e4296855508de138c69f87d70e1617ec871866d21f1150e0dc87a70de21e7439787f30f8217ec2fc85430ade138a119c5cf04661e9c3ce872f0fe6119e3e0854f0bf108ce12b85cf01760fb41f7844308da0d941ca8db91b76020c1ae86fe81bb139428184670b9e02ec11987f30fee1e7438683ed01ba110c08e836506e23c22119c5030b9e02ec2fc863d04661e9c38780dd022a11aa119c5cf017608cc1f6490f86e23c82233c5cf017608540e587270e5a1cac3ce870d0fae119a3a9c7531a8a02ec7008215252638d23a9c0bb0ea63d2c6ea8215252640ba3bdc37921011d4e3a982571ae51d4e1bc802d04ae3cdc3a983a91e5a0f1c1b88f228ea70de479b80bb067622ec1b88f23078e3cb4041855507161e3c387800d00de0372399c3a907150cd6145833506b742547a482571ce10cd605d84e70a0613940168011001e0cd47a38dd31cde1ccc2e780bb005a004400783ed07de110c2368365072a4184835805d01061bfa19ac5cf0176139c28184e506760cd42c48d4103721ccc1f683ef088611b41b283951c8a39441ad84610c7a155495a84e28e671e9c387872f01ba01c40e546ff8372173c05d833b0dd6003438387f30f4e119e06e85f907da0454233433584ae35bc2e780bb066a0fb43d3879d0e1e1fcc87185fb101a055433684c91e810cd612b85cf01760cec22183651e3e017437f88bb06b60cd41f7846d072a3ca404185550de50cd63d3879d0e1e1fcc06e85f9022a0cd237fc0bb07523ca41ca846d08c60fbc08a86fb8f4e136e38780dc88cf110c19ac63d08cd0a2e7698e8304ae3792119c44308c1075e31d927483ab45241a5411b89b6072a003c1d5000e000406282b10a2e010437d851700821034145872d0ef60d2c08d8c51180e08cc1cf833517f9046e020828b0e5a1c3462a8321063e075c37f815502351bfe20680df0176109c652428b8a2e24820ebc0b90a2e010420685a30e4e1cb43a1879d0e1a1dec06f834b05160ad40fc81d7051d0a2e2068427086a32e465d84990df1075e2ea80b90b46075c1458427046231a237dc5a317862ec45e280b9056a07e40e587270e860a3c2ea842717ad1716190831f207508ce60383b71819075600080c503aa168a003c001018a168c00381d5993a2f1c5fb8c55007a02e463081d504664a5c0eb44df8a2a17440e5828f09b71d0c39342339802168a0ebc2330e4e072c26e84db051e1ccc0eb42338e621d0c2e241d5818a32742d182b5195d001e00080c50b46010428b800717862ec405c81d517762f1415a81f903961c9c3988743051e137c2e585d503b62f5c02b805f17960c84192844906ca44f42778021048507560ea8bc50b460ad448741d58172145c0208417083a10845eb8bdd17ca176c5e285a3056a07e40e587270e621d0c3d1828f0516138426f81d703b608cc02f8bcb089210142368475071e2f3a003c321063e001c0ea8bf3083a10846538753195907560038a5d03aa297437f85a303a60c8c1928c8f04be32fc11282b513e1075637d85a30a5e07f428b804117ea0ad40e587270e6207540eb46fb8b4607f428b8041083a10840e587270e622a6c0bc85a30a5e32ec15a86fb03ad2a6e190831f062a2a6c34b8695049a347255ac1a324152a6e18f8321062a348434c824d1a51297662a8321063e2fb420e842118d631c43a9c1791899001e0038c5518ba317c2d18323064a0c7c15a8a5d154e09dc62c400785621d4c0038bf30b46243c15a8bf4800f145c02085a306420c7c12680070172243c15a8cc30d2a0c540aa817901be32ec385839f0ef20d2a487c32106460c9454d823114b9001e28b80410b460c8418f8cab0d2a0c540bc8c9b194e07e41cf800703951d4e4878ca117fa02e43a9824d19fd1d4e28b80410b460c8418f8695062a05543a98cb4921f093419a8cab0b460c8c1928c9304be297415a8cc28ea7037c0fc919e866b1a5419a46f9817e1be237dc25f19151be62ea83ee898f315463042e7856a0b9a19ac519051b15742c341d584be2fba003c72d0ef60d2a000c0c5183a306c5da8001000e0c8418f81d517ce10745d241d586420c7c0b98314800f19b41468c2d06260754156860d000d07560ea840d1832168c15a8c3d0562144c2e885f50096031c3fc80f50df2045409682e7040a2e1a146c415081e30f434b8c3083ab30642d182b503aa045416f8c4106460c7c1908a9918aa08c460941d58c7a001c025840d1832168c1568c3d0ba2105420d8c2d1862031c0ba80f5025a2e1c5c5805b040a315460980730b460ad437d87310e860754118828c800f10345f38417084210746168c3d18621a5c2ed8c190b460ad40e98323064a18742738c350e52081c6098c15044a097c4f840019832168c15a800109ba143c2898c39000e)) (q (ReplayFast.packedGroup 6 0xddc6d55055963609dc549503b86d23c6a81ac1af016540c60c980aca05f415483683a31ce53cde51a857714a93cb60d780ac9e4702e465a4f0984d608f2618c41918613b5e35d925a96ff141c5bf45f38a1a17ca75dc03d21b93a9e10e92929cfb4a2c9474653834a194a73dc6cd2469206657488189a9306946a44cf7892233da73cc03d03952fde01d8bf685c7104c1714bdd80762f7226ac4cb09a9389637391169b4304346d04e11885244226f4c1a323e937960d291f28ee31b6c3b84ddb838607146ebcf9104be3d8a6e8c193016136f613b827510c136ee0279196996f106465b4db7943a082c10c8d6e9b6b11d41ca42e783f20b9a15cc625057136c604490cc9b5f01c416a91ee9b5b06640ca817a9b43078c1654d9f943a362e10b89a9843a26a26b3c1af033d356620d84211d9935366c58d4d1ace0dc46ac4d4d9b1635346d7836d1b61362e6cf8d671b1635626cfcd4d1b59362e6b38379206135666ac90409acf0dd46b34d858a5e07626b3c37706d6415a6acc37906de40d26a6cd4d1b820da46da4d4d86e60d9c6db4d49892246026a3c7bb0f4134b60d581a712e134a626584cf16a9348e2cc8500862f1b6c18b4d218ae61b2c2da4d1d850a46aa68bc0890481344e35a86bb0d35343e0d99157245626d2686c6e5220d340e0d691cd00fa027c04e89a099ef04e467b4cff834a057267bc1a502bd33be0d1919a99c30b4c168897099771b4c8ef4cb98ede442a65bc03d186132d62e8828e85c702ec1714cad8f3a0fb2655c03d21be072a653c43509813296277823c99430bcc1644c9b8da61d725d6c521223d2e1e2378b87175931c628f90988bf3173c05d8509007e105c2fc87f700fe1c348754c6b883217e2634d0cd03e5317683181ca98af184c2314c5189ee13a42c34c4d811208fa399c40f073e1cca2f9c6730be5310e05f82909883157c1204c3d83561b6c88d832e9873018c03f435780a60d5a61ad1890b691be623786f89863173c5eb90e2985b139c5b046ef8de21bba614c64f08d130968a98648871b03f40d486cd22e64602001c3a10aaa1e8437887890ef20e3400187fa9837139c1204c1980b61baa606c555074a11bc1c34c078b8e15fa600c4e525612ff628d917c97ef0e8c1a54bf58a362fce219834e8efb10941aa44db89b61df25f6c05521812f9e3ff86488ceb478433a4bdd87720d2a5ebd16b0bf52f3e16482cb052e2f2e0f28500976b46242db4bb1a3c219da5d4c00f09ca42ea3bac3430ee92e96366867c972b1b3c32b91e2971747dc8ff4b83838607041124a9b80d646b252ec0cb172908ce4068a5d170608cc02a804900a6351c05d85cf081a00b40088b8b1ace0e5423683ef0f4e1c3c54d4b8b80aa01240298d47081a00b45c54a9ba1c6055c54d423384962ed40168ba514ba20342068bb1170603740248011046622ec5d44bb5805a2e9452e8515101a10345d88b830b9e0374024801104ae092c5da823384ae14542e781570466037c2c3870d0cda1fdc2fd4bb5881a2ed45d4824105d20a443a187f30bf619b42c384331b9d2ed62198d9e9763012402982511a952e965c1801100a6012405d80bf1a9a092c45d8d489707012402a80531706351c12b8d570496157c6a44b83901a2e0c206804900aa00b45d282570092092c1288d9b0092157c6bf4bad81060e9c6774ba59ace2e2e5c58a9a97072e0c024855d0ace2e925d4c4331b092e9612b8b9f849636225c1c0550092159c2ae8d71049e357254dc4331ad9297602480551ae6297412b8dd494bb012454d8dbd00aa35cc406840d002215741ca846d17061e7437c8a5d1b412e0e406804900a6356405d802d0e0e10345c180de953701240298d59101a10340168a9b1717020c05d8157074e11bc06f87070f461e741c68b8789c20fba5c1c157153710cc6e84a5d84ae092c6ea8d8b0abe22ea490c2f3226d1e963ce87068e8f1e943a348bb85e60902406c0dd069d1d4e330847e8e6711bc590470b8abe161a37fc30904810d6e2af8582869b18dc280428b847e13bc0f742338832173c05d815721c61c1c3ce83ef08da11bc1258dbb1b12046e2b3839481bb013c024805500a6003c1a2851f0a360d3406e82330832046c6ea909704ae351208dc00f002200b4119841906b60a2c73984190a06380410a84e701760934708824105d20bcc08d8e248517003c11984192156003c11982570515046e2ea811b05210a2e20c82511ff508ce119828a86bb11ac2fa83358dc61b12119c2330a0613941ae83348def12fc0a384c88deb12fc26486f3828e121a2fac46b0c5e118a2a1c6dd08d50d761ae8ed71d0a150439587d708223b3c2e78c0d0a860dc475d836508a215be25f84c9035e483a2a1ced70cda17d43218ea68a8308545d4435d84ae095473a43359bce15bc6eb40dd89ce140c272802d0022003c19d833501ba08cc1ae8de71bae37a40dc85cf0a821c9c3ce86f31bba15543e8852d1bb60d9422183e908da11bc2a18de28de70e5423683e906e2110c1b28dda8adf094c6ec4541842a1f021aec4e70a0613942a08ed71d0a0d741b88eba86bb08542e7836508861f042b787271d7a1e741ae83948adf020c10a85cf0f821c9c39587a30f3a1f5c37983e9074e11b42b746f38b9e0e24236846f0adf3b3c25f866d0bf5150628184e50676) (ReplayFast.packedGroup 6 0x69426987c5013242cc67b53218132058298fd31f04ee09d4516531f94f60a04500531d890e066422b4f9384a63e4a6d7c0fb1b5d1c8e3e280992166466a0aec72302b93e4e7c982451e694c660d780a0a4cf4c6413a9266a63329d414089fa85db1964176531585be200290bd21715914b5e96b828104ea249296bc90d04ee244a933c277144d481e903828104ea29e2903c9ff04ee28aa892c469224a11aa806c2930629400680d900d06d240028b2c0bb19553d8e21284569dbb3b747b1512587e6075a7b1cf3303ee3d8a88cd1bb01653b7610782031db9383e3f1874e9bd7383c6f544bb897646ba784c2f304793b9e36984d89a930a4c8734ca182220b32614c487084613225d2c1a10d92129c565d2171749244688c91808eb71b4c52946af8d5e37bc1228e048d5f09441238ee68c83091c6f841899852062418785848c7f0f846504189a5624b5c0c485a100fa36220c4cc2926320622134c2df05a22b2a0c4c5a103124c5492d827715260b7c13b912507b62a020c4cc290a321ad435f864f0b424c5458a92d7022a30a423584690c7e2c6c28e8a770b1609a411281d3031109a61ed8afc83131b4c0d4806d24ce13640c487c30e8209a412282471e16029c6f7463fa62a29dc18e84e716361b4c96b807b00ee06a42658c290a3a146427684eb0d86162c35f82d9044a2ab408890e7153a0a241498f0915ae08c431f864108ae0f2c90389bf026e0bac3af875b0f961abc8c08d490cb212245889165163919061f98b110cb62444176463f8c8218fc7cc47118e22048a98dc4a70ee14c5698a92b0a40f06bc90380b0a62b4b5c61493152633146498bc6bf0d6a193a98ac07d0ad61684719509783ba0892719d0971c6535a604c84a523350836106821b041e35a215cc0fb0571466e0d2919a9b83121423f814b22790836799820d1b814c4e2528b3aa61b188c22353078dae136284cc6d12131453606c914ca1831b44860520789da13ac9034f1386ee0dc4789509784f20a14983930d14e932862a49096985316849738c2900fa3284988c6b524e236266c48e3384f20a144924d8992a609dc4954c299c6613b461492e71b1207241134d8984a609146c452ef80820d2a6c4c26b1b1138ce2768c2904a2091412984e71b12313405783cb25e136266c48f9706e24bbc7c683cb1f2532862d086b509da045461481c925ce139435f822d00ee08940f98e331c1e3284088846908c6183c3274e33814e0294719530f85fa067a986c1a90b160f8484b530b850a09e453a53098c4a0b643245307850a09e42a48a78a12f1b5c84b84d8a60b1b6c8ee4e3380f601dc27684eb09ca1b0c35f81f31c6642b485c82c9260703340cf50a19bae16a47b4825f1f2d38ce043808b033e49d41e84e2ba14238cc71383a11c554c0636d918c95bf2b7c23549a189da13ac4d052ff8a620d7a97ec3a10ff54bee21990c3084a3b3405d9082a5f310cc82e52f782220b2a97ac42506a14bce02081caa5d739bc9758e40a5e339bc6a183711c8d4bbe1bc8f96a183152486050619ba641441b59060a5db41ac73783a320a11ec63d88766a44b04e4912874e9b5740740538daa82c305840be8162a5d70da4723514d826e453296ec4a71bca44640b152918b424a92650c4e709ca1afc031826b1e1232840f94c29a5ce4b7494881cf00ee01f461452c787c22bea614cdeb09ce139435a86bf044a09ac78481f305e6439c1b2903b0a3e30a2949c46b08d2108c22b5291a5ba029405392e700ee073c02184eb09ce139436186bf044a4a442d08c4d03e64a4c1b692c724ea067c0438a9ca5d3052485652e78d6a49c495852e585e60ac2971ca2905a62832970c21903fe3b8296fc6d523194b7696b92db8d6a49c296cd01d04923e0296bd2b125ab073c11650a7a14e40742d3901aa5a70b844a952d180ce07c2967d2cf1b52080c6bb52cf843608047b052a3923628a41688a0ca0af3d1c9518d709de7415c8154deb9bd63bca8c6c1a723194b3692d83db25972bf413b8a80a59310cc1a852c79dd6092479052c5a5863c6a960c06108ad40ee9608e7d06d240ec961c2551be14b066f982551e414afe03f92b5a3c6443a959c04323c54ac62d09234a55b3cd412a8df6a4170a1413c920aa5572c94954c57316514a9e2b98b00a46b48d41428279050627d2949d2931e8d48d691a8a2904ee27f2952c06b03dd4a8e1bb8f1aa52f15cc2ba8a389de73bcc1238dfea52709247784deb84aa09246f552919e6a4a3c12a826b189a37da947cf3504923bb2560c0fd01f62b028b5d16b04d949d6034845106c9496e58a8277151948d6140827514ed47fe52690f91451410e2d390429da73b4c8ff520b8aea29b26acceb11ab23b52769c5ad0b523b4a8ffcec50b4e3b0a8fbc6d323eb06a426c503b9e8e40ec79051dfa3ea16a48ef51f59e8e16b479a51f38866476a8f1c08702ce02828efc5a71e6546b60888468a3430a7c873519f884a075a8b9c6b50d7e184432740e981d213628b5c2f9011a47628a9c2f9048143ae36990ea97cf0cac5f38768a24b069c87c511b835643aa88bc08904d944260d590f8a06f0dc41bb90368ee345748868770a1f31b6c8d38770a1db032c20550eb984a136286fc1dd237943763128648a183189484cc5af0c921ffc3f450978f921fac2d75057a012)))) (q (q (q (ReplayFast.packedGroup 6 0x25ba31fc3130c7d36868d3910a8c7f18fc35a92710ab215ac2c586bf0b0613ac27681cf22e6062428d83c907964e2411683091b4201ec053823d153a381404993b103324a4c5c58afb26fe2bf231fc3130ab218fc7c8d1730b0518fe31f86b524e215642b5858b061208f47c8463f8ab2160c0e7851b02c61ad4938856b0b1624149d182250612074c9d2876d0eca1dac3e587410fd64d5431f86d509b24ea416f93ad9f660dcc7d35355a6aa2a3457593a18462098a9aac549274139161b58e448e472bf44df93ad0e462b5a7c8cf9112aa2c6c4e08aff162e2b640d491d787c24d527c8cf9126d218fc57e89bf27564eb456b809923ad3e4658a8a7515f62b541ee854904623e429d8c95516362c5c0d483e1275f1b5c40753ad95fa12944df4c35986a134a9d5cafd07b62c5238fc7ab0e3d20a616f82d310514ea61ed895aa74f06ac8d4c6db235138162ac83d90ad6162c48293a30daa0c2411e8e05234e4e9636a90ae9c0b1b5470287f18b6a1fc43b790ae9c0b2cd44f2896f151a2bac04c82df046238129d1c58b26264e729d0c6d90b614e7e35a86bf273718343275399a322468a5e7d33d179d2f2e99e811125ee4cb45e540ef82624d4c07753138ed61fac9cd93990db64c4c1f085b4a6274c4c4f5539d920a49248d18b62a7371db43b587cb0fd645749cccb63166e1b641ee85b4920b4da40d381a312090fde23583f708d1057632c813702b911c632b8139093611c20aec15d0cf14e5e4d682d112114de69bc829a8ec337943b091f0a72b33845634aa192920b445504899913220ea9c9c43324f54e4625184d684871b0c121819e9c7b12dc34d48099c7a2d7c40483bd077240f202fc05f03b54e3e21b846a8d3f12b434f50ef8d9243ba445c1050252222a9c6c35903ad4e2e1fd840108c94e26116822500c64d6a9c3d37900554dae361936b033d4e162578a7e984b1b4c612538381a210229c0c10526d5450e0759142a63b18941698be6a5ff017c97f511b8daa446a621c5d1188524fe35d86bf263923ee47f82d311f524c649f82d3126122de41682d31055226645b82d111314dfe9b4863ea6fb11042355217894e485a9bdc5190afd4de6361937781924c0a974c14d25d1090e0468242a5bf477496f8b1481d303a41bf5375838e033485653738daa0caa9b6c33f26d94dc606380f4856f03ec15b536f8ae246d29b6c34107a12fae36986d516292f9e36a8be6927724ec169895284d309a45f5536b80ce4d6a4efc4a5091a277a9b4c1ab034a06a447f53679b422a72121c56104854d9658a81a912a54d8e0ca80ac81b303645825139a27208aa9b0c19501654d7e4a881a113794b760d292dca6bb12bc24d8b2e8c2b1854689488b8206222a9adc6c30d761ad4673535996c6442458d488b91164d029abc4c508814d4e361934f810e067a988c6c321d24d32973c54f145145462528a2e82c7058c2ca92e6a29b02340cf4ce7a28a07ca0b1c16300fa06cc35f93490b42339a072d0b701ca00aa893c2ab0d35339e0b1807d111606cc115822d03e6040c6734e33853a0bfa445c535045512f6097819e82cb059405041638b42058c2ca931082c7058c18981630b2a12f413b8e330d6a49c458d8b1d0d920c1c56b8b1503522bf4251857726a6449c56441638b2a12f413b8e330d6a49c458d9323137e2c540b18b0511162c7430c830915ae08c48b88afd1a26026425b82f116212e960c980b2911709dc35f8b1502c62c1436981a1116a22cc99186bb094e42c48c08ad70f8e1f143d587e3269e2c448a68afd0aee2e942f5888b1a4545361f383f3057a2c320b1c163163a0c248a68ad682c71b4c8a887c52166128406c81a10be22e9412a8162a6ab026425291d6a5b7012c050802101e9220e45883db11551dc68be8440897b38cc2d093230b2a2a4c96d899b22e22a049aa831124b622144418771150e12f46914771862229dc16f849d0ee14d562d085951c662a0496d899b15262a541868a77034e4c543b687cb24b64d4e36484a323014b6e71985a10b2a2a4c96d8a9515020c3c53b925b05be12943b852db9c6616842ca8a9325b62a3453b82df26354d460ca80b0a163129c38e90b10ebe0954390919aa1631c748588ac8a69f129c3698c9b04aa1d3a391c7232301244625389110ca54bae1248e0c9c671684975920b1c654bae18792eaa69b158411e52eb8b4209e414292db14f615cc719480390061922860c2d9218140ee81d825125d54d2e142895485d7069409b93070ec20baa93fc07f008602c293cd27f24f13b9e14e822c91170a642f4482d905a0b644454c259dce188c6125349820a472409882a3045946961ec91a481df03bc05053478d26161a072c0e50261088e0e181c104454d1688f81d1008e02ba9a1c1f304454d060f9822a8c0b041c23044bd8d761ad425e86050d354cfe2ac85809cf7196473d533d8386071c163533b863219644058676a67304cc24351718ab2160a691c59d1a45047e8b8811ea66f005c01280a0a66b054418a429783ba0a5a999c1dd25ed4cc602580f4a65f1dbc1954297852e0b1a994c6b50d7e4ca2913d2270f9b07743e6532d852e0b22995c04300fd4ca6301864ea64f0a5c8e44f1f9e3e0dac78c528f8c4619226dbcdb7042e28727c9cf93251d4c9636684a309a14c8e2ca818899ef) (ReplayFast.packedGroup 6 0x4fae9d68faca6d70a1c13f89f69ca73ed47d383bb1c2538ee71d8e399ca60eb41da839b1c713aa675493eb26d62bfa9f5c2dd05c2253208fc1a9023d4dae16d895ca56b004c00d807e8e730124964421f843e1ce43b4503d9e8e4dac7374e539ca60e741d7903c9ca739041cb8e529dbb3b7495a401d802a007403f53e98db628aa9efc04727bd4f9e1ee8a4c950309ec54053e58a362d829b8c06326e14efe2248fcea29f12c43bbc7bb0eed422e24c84a516853b5684584171da9002e0ab80df0016026a86bd3bf21ae453a9efc51d03a14f6e1d983b91f794f361258f6ea7674ecc74f841b1d1d4ece20f841d1f8d4e9613d8287150d4ad677e8fe303fa3d527abc18901de010c03f80a50d864ad22fccf5b1ebe3a247a885f91ead06262ca8188a56316ec0574ea39bd6380e7018ea29ecb0b744b84d7985a6281a563d3df059e0b7456341fb9af24f3410a81fb1ec930d655582d512a128369d9827b050e2a32489c6d71869218e4318a26921b246c489827f121927c650189f104fe28324d4cd8d1f6608247a7418983120c3c14e82a901de421c95886bf273e058c9b18f150592201c9eb418983124e7c0b189a883134e7c95881891cfa058c187818901de4f6c24493a50a9228ac78b8a4ea7b71aec35a869b0c320ab49a44a05922a287c1688a049ed34f6c7b491bd0aea4f8e51b8a1f05a628127b4c5751d513b96140828315f9380e772824d1c053a8e7108f0504963de26aecd9b042a3c12698cd5d1a610c5e50f83171465357612782571ab935f66be8f691e8e07ec6e94d7d9d4635c40fe8d7c9d47085475151a7a34e468a9f0cd3306ee389a9efcb1705ae2aaa9eeca2714160b4c52753d983564f629edca531452239416f91bd12354f660d28980a7af3ecc7d383771b1947fe03881229b9b37348ff53d59a6a34de69b83691a814f4e2a7854d1695469e8c891a69b9b37349d7898a9b9b4ebc8e28a269af335e46b681fd1b994f466f68e7502ae3c029e7c51b22e14f367a082091dbd4f2e79c8e8108323d129e4d0b71e293b862898f489d53245451b82df143d3a8e77182091e8d3a867508ea9082a3a8a6b0c5151ff5356e7708d771ade356c1038d609aef35dc10981f91af535de6bb8da89dc34f2410e820504223b829e4d3c71db6082478753c7842a07ec7b0450f8a1e14247a353c58a16144428b9050a6e314d40f750259ff6108474e4d7783fa35da805c42926e1400e8018421082e4092801d00b0832400a217c04b085e4dc24d4ca1d13524f0e6cc82131abd4f068848b22a77f4efc8a747339d263a6474787331d2d4efe20c84211f7d26be00989aea77b173c2fd53bb9b364ede6af824d1afd4ac62ca93b7061e03bc95853a98c324ea29dbd3b7277a1aec35a83cb277615129decd8f276e1aec35a93bb9546476c219869aa76f16540c4d1710312146c9db93b9879615129dbc1891b1d4ed60828f14924b09f449253b3962a09f453a4863949a09fc4fd485b90b6218c45a827d10f5218e143827b1109216e438885b04fe218a9d8c1d708d1363e6c793ab9b263f8c1bb8fbc9b1f4eac1b983791b1d4eae6cc83751f854ea6306846a9b234d845d2819e8a8b15146cc8d9106d2363a2a2c54506e20ddc7dc52e388d61184083845691cb4b8c52948c391ca0f6c1f088c291cb22fc1ee88e490cb2194435886122b620fa9d2ca4d1e2e28a29cbc30902a54e1e43583e110dd4e0e2a7854d167534c6698824d1a5d4dae1258f96973f350c5cf8d70a6d3071c9c35365849e384a9a4c46b03661812989c5e7270503be2ca80eea55b029c2e1488b834a2be22d8cfc51fa20dac6cd40ef8b4216c403e81b30d7e08ac4459349228603bc818936a9cbb4ab41298e5d04a24ab2929cefd04ae38627b8cfc51fb60e8c7104ef98c2e14922d8c5a10b6133867818f77049a3fda2d8d39f0b612ad61cd83ad1f751fc67b7824d1ded1c8e77c824d1ee118fe7f28f73049a3bf22d8c31302c61ad4938863f120a1aec35a858b08d6186434d8309091212dc3918ce11e2e1fc43b2876b26262ad43ac87eb0daa152492985b09f9f3f3c9afcfbd1f920da47f14905920a4d7a963c2df12b1449e35d86b5224d2ed636b8bb4a4834eac1ee92c6956b2cd404c8ab4964312445904ab596c62bac36a8137156946fe0e081cd0055181630281308fe34ea44f283dd0db215d43f84f6388d63d8c234502ba056095c7874ec7a0020dcc1b68ffc91f723ec9cb4af98dae4e92391c30906264d7c9208ec70e461b448c087c30eb24e9453689b915a22be411891bea4832c3c56a89bd15f629d409c865b013208c492052538aea2cbc56d925314fd4d7e9b4935e8e472c549b28beb0e454ea678b89c891f70b7c47d53a587be15d4407539da60e15245da53958a9216da989d313166e15d45b14ec795fe2c5c58d8b1313820f7c67b4ce1920a4e949ce489999c24e5416f8938905b20b444c4eaf9d8e105475740d992a603644df4cff8272124467f4cb78a2a055c65b53a384ee0b44530463f8b4218fa9bfc1cf0b054d5636c832ea5ab0b4c16f8934a527387c3218e22916f384c7b6824b1de920b645b82df1059469e36c85b48c7f165431f4fcfa34e3f3a86bd0d71d2d469e1b683731f713f3e7e183671f9d18fe2ac863f00fa4b542c15189a31216ca702cac505a2)) (q (ReplayFast.packedGroup 6 0x4feaa07c40d0b9e1e943d3879d0e5e1fcc9ff8467281b10ec6044467807a119aa05d2c9084a30cc61793ff8762351a9fbc06500fd0e661cc8bae825704ac1c7527384a231e28a4c04b27ed30fe2668c3e97672f645d98e11179932d615a8cb4971b133426593fe8f4b133426785cf07d10e6627684eb09ce140c27284cd099e0e641ba837306ce2e9c5bd8ced24ea019493e84491a2a10542e783e90de21de43d2834b21ca00b401d8c0b17c250048a447a596f60ebc1d5839717c2346ca048cfc8f3f133c2e784cd082a0fa43d3870f022a04b4605803f17190e6666b836d198e0de45cb83991792139493e8449199e2d1c2e7806524ea132c3d28c790b5a49cc3cf879b04a20f8c60f83b50a3a336a939c4cd099e0fc41f480b5017610349398bf88f4b173c5ba84ed09d613342678155035e067c901802d008a2fe420c83e90f4a438a5a3c4cb025a117422d8bf9196210643218b468733010c272927d0892333c2e7806524ea2dd427684eb09ce133426784cb2816334c20883e90f3e1e6c052940718f24d3c2d6802b07c6052c1cc91111991502e02184e500ca49d45ba84ed09d6139c26684cb07b25024052940707a631e49a785950b5a00ac0a58b58a813444423d9407814a067a6a3c4cd099e173c20894071a8e0fa2a03c4cd099619cc20884b0a80b46645cb5403811600aaa00c0a5269d34ae044802a8ff7133426784150b9e34ac3fd53ff8ce612c29fec25717b14fee26583e30b5232228a4c02b014a434a695d14907d1349e04583d2870f13342aa838699bf084c73c4c3f81060e225d7cbaf1a4e337a5d7cbaf00924fbc69590bb0a4630fc1298c98a7f3055c25953f587121ede3d187b686af10ec1ab4bafa7ea2eba9fbc173232d349e1b98d26a7eb0de4693428f8baa0a3a906d307241a111a9f9c6d709ad3e1e2ff86091a453e1619186310d893c7e2cb80e08237024408d4f138c5e193a6c0d3230b8d35be84d81f29acb3e147c383711b01358e6b18f131e3d358e6b78d6306d235922f1cff31fae0ea470e45df8bc6177c36253f18c661b142f18456a4770bec91d53ef8a3642ea9f6c5d90bae1b129f5c5d1017e32d43a383eca7c7414c35486489b431b640d583e11b414f3e316862b0a014ece37281b0a1bf18c486f539f8dba1a6a885c2df22154e762ca86df0b8d1ee63cd87b8a72b05ec04a8006a71f11540348364a6db1b9c7a7c5951db30f942e347b38a261ecc2e88bd683f33d3c0fc8213040e3b62823c5370d893d8654d923c9dab09cc015806304e1356676a90471ab107de0fb820b1ec1414e36893949dab3b548295369a7663f047fa84211d314d6620e8fbe99e713946794f4f9f663d3c77a53539f820ddc6cb534d947e152451e52af98ee4abc64753339fd63f0c20b8e9aa65b3f047f484171d314c9e0298350a623156c2c052f78d761ac42e052c18da20f849ce46d58daa4a960d58da081c31b8c2e340db8a2e105c05d9222800b038400280daa52325ec4c6827f130124e616d82cf1271283636b86cd1639218e5068862a24f15342d95001a16e343a70fcfc31c3e0e8c7ec4f71a0023b1c803836720213da64ff827f145533460d58cd08f6b09e43da4f578b764f3a287c5170a1d10be0ba842e97d71b445f54e038c6a4cb214bc635052d3736318933285730b6415c4bb58c6a4c9a25dc6610975276e31d92f6927b14ec952481b867e276a30bc065258117e69f186170bf22bfa30bc2cf05ba2ada2fcc2d71549179e7d98fa906d23e9a2dccbb5260d062693c8fb51dea095c70940ef8bce062435d86b50b7201e46e6881b031216e403a812d00f204a40d9939f0bce0c3c07786c30d761ad435f8f571c06070414e912703a2458c164861710320c4c058819f1a1e45ac98885950d761ad440c81631ed2130494884230bf224f470f4e038b7206240948f570bce4e7c0b18e0283f33d6c0fc8f029c071684184934d1c053da60b186bf1ed24f8c1e48f709eaf06cc3618f57033d17e6103854f0bf14a467fb82071eb93d5e0c4807923c5206e0c485b900f2179c35d86b51036373684e92c90d35206e9cf81631f4e3ecc9f5836907963ea22dcd39f02c6179c18780ef0d761ad435f93a908d611a434d840d08864e3c21184331eae16e440392f703ae14d629a92908b733ecc7098fa71f6e3ed47468faf0a0a00ec1dd834b0b9e02ec2dc45e783124f940778dcd273e06249ef830f0d861afc9a980ab103604a4096819f0d324de406681c707964d641a185e71a1e102422d877490371afc93592b5100e11ac234830925ee04441898535252246ec40d845707e6054a9acd2e30c3211029a9c0ef03120c3c6e69359025206cc36193531ba2067a9a9c0ef03124f7c1878dcd26b204b49bc807500f204a40d9935326da4da29bcc69505614d669cf81630d7e201c23492f70a6a4a447e74dcd81de06249ef8dcd025a1a649f7939f02c619b477a8fb31c263a349ac8fb10a1600e40ab851b213a0d547db842518623eba9acc1891b9a04b40d9939f02c603bc9ef8fb31f4e4fac9bc853525224d629bcc5bb0ab21afc8de858309d2185c158830926f137360c493e501de4e7c0b1856b061e4fb41ec85bb1b9a3eca9acc3691f5137360b1858b062624146e6854f0a9a4d629f7c189014e2ff49f6d39f02c64faa7a7c1fd1e9d) (ReplayFast.packedGroup 6 0x14c1b784cb0d7611fc21984b710062ce219ac05306de133426784cb07b22d445a1845907a6058c648400380a60dbc06e84cd09960f645cd80031686116c22c896b16b60cd452383d10892132c26688dd11be1a841e883d3089e1aec2cc8d23179617a4561828926121d2c15c400387b2014c1e980dd00a62e6c336836f175e133435d8595179e0fcc23f8cfd1a2a10cc3d28cd7267e000c6924bcf8b2a132c5d3cb4507ba2c8a1fec3fd1a452e6e1ec805307a6133c265859516db2d4c1ee8b2c900733f41cb8cd68f33113c3624665927e0f3a1b3c6650cd214021a6c59507a505b62b88d1e80a72e6c0b6834106de03745d784cd0996346c0298cd70756106c45f8b2f16460e441c9845b08b20fcc2208959166e03543cc833510060d9c0878a3305b233b4559844f179d014e1b780dd16da05b41b78d1b01ba2ebc26583b3069a34542128b23217a107c0298c0a869b132c0b6836f1a360ecc2668b2f072222fc5bd8b9b068203745d793ff06992e6e26584cf165a05b41b780dd1a360eac1d98cd716db45f45f048038d5606040c686a110050cd6038833496d711245fd479f80a642f219ac2e116d905b60b6833509c3133c2658b2d07ba2b3c5a943e399da0d9c66b433582da133c2658b2d02da0d041b784cf09960f8c23a847907220f342708d15066a17161ee8b52866b133c26588d701ba17149e783348b8b0dbc5d7846108d210cc66b879f0f0d13861b780dd0d6e13845f9927d0b8a2dd2270c53716f61b121f1c16d099a133c2658b5082db0dbc06e83e309c205b41ca80112176335a3f0c4cd09961efe2ca879b965e0f745ac416d89c20f8c0b687bf032b023c1ca416d89c20d0406e8baf099a132c1ec8195032e23743f08b2b07aa113c1b083750f362d0c210841517423014096816d16d51e6e27087e107c610dc3cd4b6d8d5606040c686a121b52dae261912308d52cae35f83cd08ad1f862708423035e13023dfc7bf08920f643f086c307a91f863df844d033d1f76228819e8f7f2ebc27083e3099a132c88887bf17b20ebc59747bf8a2610543d286f10ef21efc1d7803b06951efe5b6819f08a20d9c5e6479b86de2ebc68a8c0b082a1e94378877921ca0ebc8888be08f330dbc022878786ea2e9a2e2c37516d513865d785c5081a1e1c3d286f10ef210dc1b783e309c22dec60590e5075e0d9c1ba8be119da2e9c22894088f0f11d41b78d148b8b2ebc1b784e108ea171420a8d148b8b03741b783e309c20d042658b23119a0eb41d785c5069b0d3469245c596da17145be465f87ba2d12270c36f09c210cc66b44e186de03741a78cd687c70e442ae836f1a4a0f8c26684cb0aea2cba1f1c0dd099a132c5ac8b2f075a0ed45f98b7517922b3c0bc844f0cbe13121b7c36f06e613843df83e307360ed46648bc906e605e41bc940487c71efc2708b9b175e0dbc1b984cd099e1e1c66483e30f321e743cd8ccf0b9e1e941f88419017e2fe414f8c9e8f37112459543e38b4a132c1f147878b4a132c1c387870f360f8a3dfc7dd09c30dbc06e928522824a145d784e10f7e10342128d110b9e1e943ce87f316fe32f23dfd28509c203741aa8379174513861bc80dd175e1384206841f06aa42f40298b8489c32ebc283836f0b4a19cc5c687bd0f7e1f843fb857909c217ea942cb9b175e0dbc1b984cf0996334c1d88d47199e49ce2248b2c9c230ec41da8e11217945061d883b5217638460278bde973738445d7836f06e603741b68379198e33a45cd83b11a8e504c1aa4e1186e603741b68379198e2e6c21983549657133426784751655119e2338e10896730fc0ab878b0f7a12ca65ac541186531962ae8500976710948d94b4787662f8a3eec0dd17e51f665ec8bb3179a2e04233c4f125010e6626680850aae0e3a1a6c5830b0e165436f86610d8a18cc1a6436f81ba2ebc1b9836d06f20dbc66d8cc7172e119c3ec8c1f0fba333c1cc84110832334c5fc812d008a2d1c07a817524e62f225a3c045004249cc9428bc88fbb4a0422484f10a76101c8a0913d1896327c5fc80b503fa00f426f82b519611f662838c790b5a32c432182190fba2d1c2a887d90e861e746328ccf25021124278853b080e44f46258c9f016a32d2632c4cd099e173c20c83f117f202fc1518c9e968f011c03285270a5e0d949408c4b199e08845a3807e8fbb32c43ee8ccf0b9e1e943ce87f316fd1f7626784cb0f7311245a0446786e60db406e837906de331c5cb8baf0a0e10342338ccf2502149c29d8c4b1962190c1038c790b5a15443ee87d70bfa19b46004467881a173c3d2879d0fe62dfc65843998f4a1e743f987a70e5e173c032833f16ea141c2338bf924e62f240528c7912960914631436fa17645f45b0834f170208cca0840dd975e13941cc85230a3603746928c3b06da0de46788bab25020124032927d1a324854206843b08b61e94607807f0f4e00f40fa8c6481bb1ee4274836f1a2a03749ff92c91a350dbe2128351242a004c5d3913d06de112467647b7870e1edc5c647b986f20db429184e50f724feca0593fd281d504e2128ce4a7fb10949fe5411884a2e82a07c351242a003c5cd92871741502e5c48c23250230ba9fdc5230a0603741a893fb28151ee62918503009e476ca0587b927f74b24a0747b9a3b61094206804f259234441d88b8d0f72))) (q (q (ReplayFast.packedGroup 6 0x1a8426784cb06de2cb42e28b57168217ac37186e716aa2c2c3c388150ede4dcc16f82d312d22ed455f436f81c6000c35a83d907aa0f4c23d816d8d161adc32684c90fba06b423540e380060dbc21a800302da038c2658b2309c2165432f44e18bba132c9f683230b462dc45b98ab882db0dbc0b680e30006132c1ec84e10b7e10d446685d71a460f4c1c88c630a01175e26580e300060dbc21a83d90a3243645d345bf86860d0419f866489c30dbc0718003099a132c1f1c43516850dbe0b680e30006133426583d906de2d0c46e84e107c60d8430387bf175d0f8e26680e309960dbc5a180030c0e0dbc26684cb07c6237446f83d91a460f521f1c0030a3e0f8a270c36f099a038c2658b430006181c1b784e10996133446e88df1a462f3a270c4cd09961384597436f82da0f642df874b06dd16fe1c8816d01c6000c26583d918c616fc35c86bb0bb219842eb801509da22fc85d85871979175e1a08003099614043df851f197a186c59145bf800605b42eb83d918c60e441a080e309961a7c34b85010a3e16fc1fe8b228d2f038c26586968d3f000c0b685d707b2318c07184cb0f7e1a5e2df88cc8baf176c241819903362cac9f645bf82da0f641f984830332066c59586c5089e0f52177c1550cda061e9b6831482db05b41ec90f682db133c2658b6c81c7061c31e80e3081a000c26684cf09960f645a882ef0bae05b44ec85bf0c3a147c28c83fd165916fe2ec85db216905b626784cb16ae10342568b7902da16549f685bf0c3905b626784cb16ae2d4c59692bd02d9175e17781870c7a103400185d7256e13dc28c85868baf038c26784cb05de2d5c46b88d9099a2d440c3863d081a000c1ec85d70a3e43645a98b2d09921bdc2708b7d0ae20e4c23a86968baf038c26784cb165a000c20682ef030e18f430e848909921bdc1a784cd0996133c0718b510006176c2ec86f30726175c1778b5711ae23640c3863d081a2df43f0859516a615c434bcc6f035e1f6c23242ef81c6103426684cb099e2d44330800307b21a5c34a82ef165a0ff428f917b1c22172e5a38d1e85df37042ed836e830f133c07184cb0b96276417789691a52000c3068b57095a133c26580030c1a2d5c2f586a7030e060435082a10cee457c409880b102a2afc39087590ede057c34f8b0b06022b9438e815b15151a7e04a81810d42133c265832b059e473452145cb8996038c2678d29000617ac35381810d420f643068b5727662c2c3c388150ede42bc183922d04ee2a2a177c0e31a52000c26784cb0b96276446b88d9099a2d442f586a7030e060435086110c1a180c9d98b571a462c2c34f910515ca1e1c40588150eb21dbc177880105120b6c1688a43157e3e1416381e506cd1e1e33b84a916591a7e3188abf165a0b442548bb10655172e26784cb0bd61a9c0c381810d42183434f8b568b7f14642df439b8f321e1c66b40e381c6172c1ec8c63081a000c265839b0892113c5bb83d3117e498c5bd8b7519ae4fb43df85bf19b6169459a4b7b86e634545bd840f0d8a11e468d4b77881a172c1cd844907b21aec1e686f317360dba5b7ce0516291e661b98379172d0e6e00183d907a22dbc1ea40e387b2038c1e88b7707a9038e3cc8003081a498c2e580e30cc20f6419f8449089e0d8c5ec83cd0736121c1b7814f02961a4c637802a97b3198400183d907a632f436286930336120a3ccc003081a498c2e580e30cc20f644618595068e0f545ba879887fb31945ec40e38b960f64206800324c60ff41c880e30c962ddc65e8519180d2f6666983ad1a3d2dde001840d16df498c5ec40e38006103493183fd08d62f642e583fd07260d04206800307b20f54224844f06c632f428c861d09fe17649f6819b16ee2dd424184170992038c5b74cbd98ca1f845becb75075a2df2637cd1919b6105c1d78c0f00962f8a1fec3d907a60e6c2708595267e0ff234fc4ad243e1a7a632c3ab0762336a3f0c6c508f2346c1b98cd28b970f642e587e107a5172e206800324c6172c22483e298c716741b083d497b30f341f1c3e306e60db466345cb881a172c5ec846b0006172c26584cd11ba0f640838b2b18c52f6600184cd09960f6446e8bd918c70f541b087bf0b7e1e6a5ecc8dd0682184469145cb8006172c3018003081a11ac2ed85dd099a132c0838b2b27da0c8c2d18b7115862dce15a8b728b970f6486783d30b2a13342658b590006176c2ee85cb07ba2f642d283730b5a0de46378cbd193e318c6324cbd89d2490a632c4cd099e33246678bc9017e0fc485f8c3e98c713342678c6517fa33246678c63017e0fc485f839898df336c84e8baa98cb493c64a4bd9899a133c67e8ca91a2a02fc1f887a10f120e1c1cc8c3f1a4a31bc9278be0975f2cbc1ee90d916b11efe1a0851918c9138600185190a3e0e6c1fecd01072e336a1cdc39b075a332206ec14b0055014e5b080ae80070f6402983d30996000c26687be8007014c5d78bcf0b2a0d0c06e800309c2230c1fe400380a62ebc5e7859d0d86000c20683d908924a0423181b31b212f3e1ec83d2975f014c1ec83d300a61aec37983d906de000c2068b9b81de1322401c6b90d62193a3a5c44907a10dbe23f86bb07a50cd60a891d080072e6c02984cb066a116c22c8002866b0f641e98595174d000e1ec805307a60cd456f846b0006) (ReplayFast.packedGroup 6 0xdf43e290b30f5e1eac03c81b300ca0cfc32d84730eae067c4fc8c0781ee4c32239c32716f204cc06e9203029a277c52484732521196e1938b7900f206cc307802b216e2ed4948819f13be2924099814908e72864677865b074611ca5eecf6914a52f6636d81ab050e09ec5498bc78a9e03a25cdc327040624f45e38b7095970c9c43183db035613643e3878106fe2e6c565934c93a31234252849d13a12f1e5e38bcf87ca170a5e3cbc7036616f40584bc78dbe1adc03c81b3067e4ab45e3809d0e96183a5e3c97900f2465a5dac07920012ec625381a523692ebe36e864f0c16118a5bdc5370c5e49f2101cbaf16f602ac198923483ef07dc9708202975f0f945bd4ba7894612745204b9b868e0df25bdcb7b16fb1b8c87b4b7b80ca48d468681b724fd2de6437885904fe21825bbc5590ab61b125b8cb7124692dd607d82d923dd038e24f8a388047008401180e296e7128c51b4b7182c609c25a3d135168e14025b6c2bf261d2d6690181af033e02c404e90b896ab15645a3c55f21992d06140828514992cae30885248b370e541e942398472166c86647118c5203f438891ce81c7019419f80e307a52c3e84483ad20e1143e9e2850f1e36141478c45ff8bfe18242804b0b961616b48214b0ba08216a48284a2381962c2c05849f9948a27e413f8a2296170714032833f008634aa572c2ab1ed607fc8164acba74a29bc13e8b049503157c54042918ba20a4255fc44307d9276619f81c30a76276481c420383ee3b6c1018f0e83ef083c0fb494f9b6202820c7c18f129d2a2e35986bf0b8d2a06138823c93b3380c280480d901a0d424bcc59507ca0f4a4bacf870c12448a4b8c54925cd25b608292d092d318ec650495d9ff6388c1278f7a92ab06d486245218a4207424a4c5dd08d1250e3d383ec921311d420448ed8c6246f246ec49b244923361689200917f106c5ee475f91ba0f943af88398dbe45da38dd2450e351d7e4b8895d07b625744bc8971119a15dc3af890912e2056c4aa8d2d12f246d432c830712911d7e3af88bf12f11d7e4bc815b12aa25c425381550b4243341178d2d0d9a0c9441d883912d2194c4a48235050a0a044ba891d0ebe02cc856894312da02c404a92ad0ad648923afc3d911d9194e8f881370ec21d7c1ec87210162025432949698b4243340ad895512f20c9441d88390cb2195c4a4896d046a0a141408975123a250c8568bb89287004c0658335232e249e1f280b091db46dc4ae48e98bc20a6a46ec97502b64d2a2bfc4e90afd235e2b98912919b128c4ae48bf836e25540d7890912e2129c45f919d1bca0a1413b87c512ea24b43c883e5219e0e0c4ae80990aee0f0a45fc97107b62572427c5cf0176498217ac2f5053520c61348974905f1b443b4876b0ffe1fac9f14829850e36820c8c31b01f6064240ad3170bc9202e04c857704b520062ba89568e331a14362418f831e0c3c4b3418fa6da258c0c7827902b6249a0c7d36d12c615cc18689030d96056c493858d12c20c04253818f128505fe0bf87190fc91f868a6823a8fbb400c75047dba626075a3cdc831105e00aa147c0bf051d1e6635f937105951e1e2ae83948e9713ec27685868d571aac50f8a6d04fa2bf2355d36b150228d2353c1c51d451a8e2848ee08d3f0b74969469792ea0b6c58d46898aea15dc5a646658aea15dc5b4465f89f613b42bf460fa16e05040cf46018646042498185dd8c620b222ecc5910b81131e2ec8cd918ee095412484c7178d17662ee8c7724ca176463082470b46074c11280c5193a33542d186b706461b0419282ab195e193c66e82b50c86298a2eecc7724ca31842ee8bc722f2091460e45dd98ee49941238c608bb3168c12f8c608b97271459484a7164506f60de80810dd5171628a8c5d277916fe1ef93f289fb1b3456544e1817610642e783ee8297052c06943fd8dce17021cdc4a7034a050a1b7c60f0c021402177c4af0aee470a0b6c5910b8d053e0d286a281bb053c06e40e38086500a001c4cb02da0f6400180e30d6a0dbc27e864d099e2cb417788bf11821adc235810724c60e6a177c8bf11820f4c1ea839106c2186c280416d8006038c32684fd06de1ad435886b30bd61a9c0c086a109960f640b68439084e10d41e9866b090642d41fe83410722066428c868926f61b9c177845b18c614040e181c711d222bc476884f059a20a425784e085df132c26789d905de2d5a0b6c00301c619341b783d902da1b7c30e85190b8505b600180e30c9a0f642df868b0dee118435a816d07a916fe071800307b248a42df83fd0a321a2462245bf81c60f64914836f0006147c8bd8e110c3a1a242e544fd8996133427e85bf099e2d4400185c508b625ac16c8ac30baf0a8487345c58996133427e85bf099e2d4431e80030bae2b0c87385c5161e0b7452382a708d601f49a445d78996133427e85bf05a6171458745bf89fa16fc402876f099a060426585c526e62c3a2e2c0e3099a132c373879a8b7f000c2f586ab0d42191a27ec0e300061334265864d16b5138633b91e126e50dbe265836f099a0f6407186b5099e2d441ea84f70d6e2cbc1ee8b590dc60f4c1ca808f0fba06cc270846a86df038c35880030bb60dbc241819909c21adc326926308d613fc27e839b9a1e0e6a270c60700050dbe001843501c6000c34586a70302)) (q (ReplayFast.packedGroup 6 0x188c31286e0873717ac1cd833f06820d0c351847f0df31aec1eb439b8df2196c1a083430736194432c865708fe0c0445146f986820d0c0d5915d02861f143e786510cae1f8c3b7847f0df220ca33bc5eb086a166c457867722ba22c233bc59b0d9a1f143e787e30ede19dc0d488b10df34c5437c88e08cef166c41986570ced22c6186865a915f123c25188bc87370e6c0a181a9104522b636d86cf11dd1d2618e8748915708fc75148a98db209fc2db478d8b1a1d2634188808df3195c367867683ab010428b839f03aa1be23a2c51725e50a3e28985d1051e1d243fc8bd287e318c4163405f856a0a3c3a2878d00bd0e3e26784cd07e10b9e31e82e6801b00343c7838e913b23bc24b88de910f343432d487b8d9a2442424c0ef219914c62c68683110d017e298805e879f226c0eb88da83f30f641e741f783ee07e232dc8b10cb621240d2868310f60cfc56788b51156220e2c6827915f1218e07783d68cb7196c18988b88cb7196c2bb88aa8cb7220c32d43cf867e0d041e7465b915622c425186cd0cb644a4268465b86820d0c32c865a909b0c1c8ec47dd860e09023aec30d10891d462c18ea28e5322540eb88d88e3315cc56446e1908a075c42546ab86820d0c3a946a38d46126c25388de8d472144247884c8d1b105c84246838b42428a32dc89d0cae0cd4456460f867e0d042ca83d68bbb0cf41a08b5f11810f3e2ca83ce8b37051c918453785261772239c3df0ae2244a016c1a921de1d4415c4023804600b42ca8f61219a435481c83e5245a0bcc873425fa07248f2097c4ad139100b6011812f1ec2019491e90390222097c8c2853500fe01240ad926b265611cc01683251a920904620922d226e159405586c5033e11f440481690d220c5223eca35050a287a239d23d064a0194023807f1ec206cc3ab81c1067e40e48c2825f011a2a72101c6c508fa080a1aac68d0d061b12016c2830059036637486c4805b11cc40b8355025e0194995802d01620f6454d90390222008c192819f067e14ec29a825f00fe0114024844908e611648c281c30c1e1bdc06c859b12c62d1458281a905b643e206cc64d0d8a18442b289d8805b0cfc01183550a7614d481c825f15360444097806500fe0114024844908e6116431e802d230a070c19280ab035e0f4c2b3860f01b218444ec40d98a6e08641058f190d463a0c7a48f3b01b2108416d884e8a6f1f7429b8b448c1f1b744ba8f128b3739dc1078d588a6f1f745a68b0526362752239c355025e49ac81c825f0046461429a847302b60c9418486e924761b12239c02302b611cc1408b1a88e7008c916812f00ca4cac03f804907b20f1c2398b1512de2cd42a782db1c62401c1d1901488e72fac0368359178e0dfe0d481ab12a504be0118355230a2a6c81c811104be070c192833f025e47240cf80cd011a26d21aad23d0045080e2ef8408820f097c1654023840624f40838b71179e008c935924d127a080c0838b7102c6019403f804726560f949a885c70d660b2c40386ae84eb1b7c60041078406058c032802326560c7c08381b7063e008c101806500fe011c935932b1d4608ec234845121d1097e29b863b24f9041e0838537089e49f2083c1b7020e02c41f28584820f1b8438c40e98d0a3002011c023050624f4101865b16e2041c074802300f2153c0fb81d109ca0c3c93e8a9515ca17c422d8a86829f1acc938410784ea008a074c0230cb6080c0748275152503a614180238cb6080c1aa865b0046218c49e820316e20c7c1ec8079036601941ac833f0da6041c074886f146a0c0c4c684a509a21f1c3d590fb0eae067c6038a4481d301b41ac80e904f20c0c4bd4107927a080c32d8b71063e008c1e380a707b201e40d98065067e1b4c083886f143228d4092898d0282183c3ab8093194a0d92092c137094a02640a741078da601940368359067e1524074837f0f061f242688489020e09e44bd4107863e0c442c281070332480c3f081c11d45041e092817a81d3069436b854901d1008e32d84730366080c032833f0162041c1b2853307a6008c27a84ef036602c41ca8bb5063e168c39489f517ba25c412f8c6c86ab27fc13c8a52820f041c0d980b10cb611cc101893d00ca0cfc355835509ce13b45b8831f269e343c88386b50b351aae3ae8a2907ba1aaa3aec1b3063e1d5c099810701624d3c04a8079270e343c901802b0292116c88386c70d6a1b841e9928d253a1d744f888a88ebb2634526875d149122a61f090a113f50d5608381b30162196c03c820300ca0cfc454831f269e0d54065802b10de21cc42c85491bb50d560d9831f0eae04cc03c81d10162025408a913b08b60d5488386c70dc2059c45789f193e24d342a4898d149a27e6250814e93e3293c52b898f034a2442457cf3320e23b0c06d9040915306cc058865b08e60454101893d00ca0cfc51489f517ba25c43558b611bae3424820924f223e288c4a58ed3161e036c7994863949a09e44fd465b87ca165423981b3127a0cfc2e185c723ca1adc4bc80b101164a348bc8bb5115e22a443083db1db911ce1938b9b08e63d3c355447388e62e6c7a74473864e080c036835910c60f6c0d586db15962f645ee84d90f8e1eac239832313e2116c31291cf13f111ce1ac806d04060c9c1ed8bd917ba06ac36d80e90a9213643e187c70f02) (q (ReplayFast.packedGroup 6 0x428c1ec88970b1603bc44688ad112a09fc4078571113506c631882ca835b0c0432d4191867e0d0c45081d71111062e817912d207e0ea4721402980520cfc1a190a30d7e4b8a0c1c0ef0b8100a6014817d81de428a0a1c30f0cb504fe25b86aa82771abc45b41219eda3bd41268fb481f3007c27981b300fa43149a140b783561b3419e833f065a3f3c8d2876c80b31634960402980520164078801f09e606cc03e90c50d064d0202cc0b711ea00a422d88db00b221dc078854f01f2215c09082dd05ae196c44d810502fa2552090c1a5067e0d044518c2481f321dc2a7845b11b6188c36980f9061a192432d8805050232e207cc13f10ed02de02c802908b603c436680f90276048443a88690cae123c4338623035a0cfc1a08143016e1f0c45184d0816f219c31184cb016e217c082817d8d061e6485140b7867e0d0418d80b68287132c19e833f0682353486283d910be134418d80b70f85048609d812111c2123c366830d0cb645743e487eb0286183c47841438a9a0f8414385310b6d0486014854f024204fe16e88b0824305540788115081a0c3432d81ab067a0cfc1a18f7120423a941ec80bb000a446c61287070c4232b207cc059005203e442088550d46116c42586cd01e20cf41a1854f027e1a0c32d812122c21fa43f787e50ffe1f2c3ac86450c9217ac16b8441108a12248aa830109aa0a24423817d128104fe2a781ab05ba20a461281f910a5048642086830cb6210c0da81211c4a214a09ec33f0d062b3c42d412187c2444a07cc33d005203c41a1845b00b203e42209163098a0d0c275802509f20d0419a82410b0e4cdc75140f9894e1b340d291810f8e1ffc1a083430bd610d40a186510cae11fc46a88e110d2153c3224059805223bc078805911d621b42a7860f11ce03e419e833f06821a0c1e888811182029c13e8e1e81f306cc3c6854f02420cf419f8d4d07b2431444a82d7213215c446040598052016401280170142473202cc8eb11de04ec46f8657099a048436487491182183c473878d0ae21f4c3f2854907ba16ba014c02900b2214407c88df027712e42cd40f980b200a442888ef11d61b2441a846d01f2239c09d88c1113a04f4458832b0ece15dc707413d834e22c209dc2df0cb61b9c0d840f9805203e2090c33f0686188c312872881f323ac3c688ef106a0cfc1a188c107ba15c4860846903ae225202cc02911de00a4460802911d61b2441a81a102aa0d0c1a084af00b2131419a88a501320bba02cc4eb09f2161c99b85dc805301641e780290736129c36681a523021f1485980f901aa4c8207cc15509d613e419e8341068611042628587266e38e40d286cd06820d0c8db80990ca24ce44884059879e00a425386cd034a46043e1875907360d041a180590d0621f445e83350e3a227a02cc155067a0d0c236805901aa4d5a02cc6cd094e06948c087c5216633fa014c3cf0d9a0e6c014801f004a0cf400b834300b2208c0798441091212e43cd88330cae1a0c413831d1076132c19f8341068611a41ed81d709a220ac3e18625016f1f4c2c583d680b30f3c1cd833d067e0d041a181a900b2215407984410912231c30783d711e2162c0b1847280b30cfc1a080590e261f1c4574059879e0e6c19f83432762016416c875d105901660d486cd09961034199833d067e0d0c05b8441091246043e387c30ffe01643d78b750246211441080f70306062c07e80f909722244446889308ae195c8c591330c3e1f4c1c2813b0c8e192429483ed0bde279a05bc0d501e6048407d884480b306a436684cb06660cf41a1874d00b204ec05b80fb0c4a0ae4984923f0242191c0df80b90a0e0824297805b01aa00c487184410e0e122439887430fa246046c281910f86163c18c40b78d9a016409d87ab081a0cf41a1884501e6110424480b7017600c406f87070f3a0fb44f08371251d04ee2e985ed0c8d02de0d4833f06820d0c090838d01ee224422b86bf07ad01663a681a9067a0cfc1a18059024203ec42280f31d5a0dac75a405983521b34265840d06660cf41a180d50062110424491810f861f3c02c80b701be1c1c3a1813b0a8e04fc09e8191104201bc37541918c4a0ae4148864682770ccc1a08343066a12e4423881f108a04ec60c923e80b31ebc2448031081a0d041a191330a8e0cd425c88470d46211418c86490572064491f82610a5202e402c820903b2037c38687368a8f0cf419f834311264c241b8837720650f3e206833d067e0d0c41e88f503521b4c1e78677091246043e387130e9a1ffc2a3846903ae226c16c82b916ea4c2445386e102421ecc1b89032914f0f3c36981a905b22dd498486e1024200c42838c308a8f0d041a18547027204dc4718335114d151e41e81a911ea1b4c33b848923021f1c3ff874d0e26103419e833f068622d406b84690886075c44d82d905722dd498485470dc217441b883770bf640cc65687f2916b06a43698489227e460233bc83d079e23d40d4839b067a0cfc1a1844101aa03cc42b88b50f8e1c4c09082d92762226a1e7c33f068603f407d83ce87370e6c47a883d0bd619dc46cc65b1173429493848b58da606a48c084a5119122be8fb88a387b20f42370c6d3067e0d0c37046778da606a419f834305be19dc370c647197618941e74677a65e20121cdc677086a0e6a351c33f0686) (ReplayFast.packedGroup 6 0x148602385208a6b14d4866893c912322444498ecb08363ab2449c40f08223aca448ceaf1da11806055810522be067c3e9860116da05040468152911f18c4327488d8d7e0f4a444cd8b1b6e4f0a2efc5df21d9221e867921290d3278c434488585e60a4c634466ba26e21042b38091038a013c8888dbb0cd605440d7881b24ad22062e882b51e4643445bf405580aa312243fc433101921f63d1879d170d21ee97791d50e8921e62a4854d131d136e872803f09b521de3a2851723aa4bba43ac2dd257121c61688ab290db28e42478a3090d312444e7848f138d124624884a71665122e24584a11641122e4e3848b1389219e34a858490bf146c2c14297a12e077414b81cf10bb1e64138485b95fe0a1459d48598c22180c2804857a6da201a42ac043280200aa427c11d109d214e1de8fc4870b071c0e1838490a3184c158484b8336065c9ca406980d2067a423c285234d211625185be908720cc0bd48418122159c11f483d813a027c3944165a19e24f2043c04b010e0592299c533208d005e00b8b469077005c5ac45ff802e17fa1b7c01706dd0d9e00b83668bb3005c2ec40dd802e03720b6c01702d920de00b8ed4906b005c9024833802e480a416c017279d20ae00b91d29053005c9e44827802e2f2a412c017237d208e00b92e89043005c904481f802e4d9a072c01701c9203e00b9374900b005c69147d3802e343a3e8c0171a051ece00b89b48283005c0a047af802e2a723cdc01712951e6600b91348f1b005c90c475d802e459a2c8c0170b211d2600b91228e87005c88e465d802e197239bc01721711ca600b90b6821f005c087471d802e42b2015c0170055140600b85008e331c641228e0a8e333bb41238df68dc31b8485546e784a2094c72046e184a2094c73946db900e04ea357c19b0d8914c60d285308d57069443d41d5881e0752351c58d11510f3e1e78b788d07198471e447388e635da33ec06d1b3d19ee2cb921a85eb033417a46778a2622fa32dc50b19bd192621c92628c8f1b6c50646459b7a0c72310c0892475183e0018c028bdf000c64245ed8006332a2eec0031a0d174e0018ca28b5f000c633459b800630aa2c7c00317a9162e0018d0a8b03000c67a454780063412005c037001514c6366921689f3123467b44f3864e23ea275c6cd216113562ed8a5c88e708449e343dd8956422a1e7c31d04f609f4459439b92d211a21c6c6cd09b10e16412915510b90d0e2a585b6863b09cc18e4341894e4672139c5a104e50cfe0d583df23510cf62b58ea286670704353432d87be0cae252919c863b07040e1831d044a216218ec1c1038607da18dc6cb0e310c660e381c105df03c415842b9802e0c8c088863b0592067c9ba8087016107f633e869d0cf506fe36990dc82fb005c03e93c88287112454d413f807e144c898413d8c96193436240ff8b7616f49f640f98a2e142478140b783fa3aea014c62d0a79009624384810cc2132200fce171f760eec7ed4017827a005c01482850571005e01280b709d613e419e833f0682007c3368f71027e0f6400b8581118a38ac2bb8daa802f00a400b801f0cda064435f80290dc613ac27c9182802f00a43098025002e23441a388c4802f00a4326801f0cda005c07c84eb09f2161c8b785e505564e2200fc0250052007c306861311a60d1c464401f803e183c479401f80521b747898143016e0cfc19e80171ee20f64012813f01f2007c279868303e604f413b822b10f221fc03e888101fe4c14413413d816e0cfc19e85e6804b1a0c01284f9047e02dc19e833f1ffa401c7be8ec706e2368c0538e27048e3e9a00bc017117204f200bc60f0052005c443817d11cd005e00f833d002e0cfc18e41ad8db64a9207cc0f9005218c419f834303ae06fc46c80f9106e069c05b833f0682239c36d8683110a09dc197876d0f96228c26c413f816e0cfc1b58377202103e60d6813f005223b418c802922be18c40c882a70052457c31890df03220a9407c413f91ce02dc19f83411146442205bc2ef027e236401480b710da0b3c44a88ed06331a0c8b042ef91b20bbc0bec33f068206ac18c413f863602de0be88d905de04fc41a80b710790c7603f854485df00a415c8327027a0bbc18dc02900fa06cc341822b045a427c8af82a321890bbe014813f09d6009427c828504ee20dc41386e3230e45bc12083090b0d06b64438028827f00a409f831b05de06a41f08817035a196a18dc11500520cfc1a181d70c62118c30990a50c9d06b614291a8827f0454014833f068604fc0eb863108c6184c45c81ad0322239a0d6c33f027e06b432d82db06362b3c438431b835200a408a833f0686075c23186310c26064419f802509f20d04120921d110a09dc18cc8a323510646371864e827f06b408a802909d613e445c865b05a2225c0c886e30c9e1afc2fa85e5027e161a177c029112a0b4415cc8170cb5064608a8029067e0d0c2f593a90c26118c22181d70322225444d8e7b111d04fe0148459004a13e412088170cb604fc5d782918d7e433209fc02908b204fc5d78631111221e444a8cd1112509862fa81f884133c4c23141f98dba4e6a0eccd31173d06d61bb8f8a835b06b416881a70d0606d20dfc6e318ae193a0dac1b50052009427c833f068214dc149819907ae1aec8dc41b5867e0d0443c83d112f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c64065497591e225d42314913922649dc413497584ba0c74192810f2632067a478c2f911e123ee065877091e3059c18a48c99c4e091c7be48379f06091c718480f901e3ac46aa836b1d71203e407837706d23542407cd4f06e23aaa31cc63923091b9e17f8309262118e611c851d06b518d631c86350a0116ae12e831d064a08d417c85638e52067a287c0dd09090bae2b186c48473056c37388fb045a01ec03e850f044a07840ee8e7d1bd609ac17585ab00ee097418e832504722084183819f101e0084089845906a1047e08f91f4901f30b41204239844a09ac0ee81e100ee01f403d825d063a0c944078837047208d40468859062a067c36e8f130225203e19290d3101e1a34158860d062916ae6f581af015616ac21d88c901e916ae12e831d0b56433a464c0e7264d22f612888c885d749e46f5807d00f60c9413485ad0a92397405588bd106e08d4046819f05d623c49648dac91e303cc99342eb850a2b646f5822f138223c484e82b1162e0a2417548f1887603d245ecdeb21a6203c84e82b08dcf143c116807704ba0c7419280a512ea1e6c044871d101e1b9a3afcb5908d11b9e55182b08a1f056c116807700fa097418e832512ea08940ee86e7035e20840cf850f0042024408984512195143e37381af045a097418e850f12ea089413583250e3a48ec0b588bc8dcf23ec3af86e7045a143c4ba822504d6078473e825d063a0c941b98e5d01562bfc11c8235062a3be44784aff84ba0c74192871d2476434c45ec13d0562203e40788bc8dcf1b9c96249c5889a17a23afc22d0a1e25d403b807d04ba0c7419280a5011218843cd875f0e3a05e441a80cb044a09ac09e844108c525d612e831d12ea433242dc13d05611d7e0448afe8d1b097418e82f3046e216415845ab8ace44dc42c92e48a1f08b403b807d11f60c940b18271219a07840ee850f1cfa49e413482850b5a15242d58e5d0ebe02ac3468021047208d4048808d15b2067c08989c506262c7c32c8b17035246dc42d49c584ba0c7419283151df2197428091fb0d2212144e2468d9cba02ac03e875f02c6433403d825d063a1c74117825d063a0c942348b17021e2d648fa922b046e1f0c589924715b1143e0b1827103ba08b486688fb0a1e01dc03e81f504ba0c7419280a7014a02243cd871d016a032c5e5815502f220d47b08f7104d22c2c8ef8ed304a632ac20e868c9797058c8668089045a2bfe03d80a0938b27142a489c116262bfc27c8b16938b271457e4bc79cfa17241bb86e72586415a5dacd6304a6209a418c46b156e11042268adf10612ebe42c855b02792e7e15888850536008462048fb844a08b403e81df03ba161412e831d11f61a3c19286850d8a43345a68309245a02ac0cf845316f12e6e8fd8468970f43340ef81e104ba0c7411a88850e3a039c1584b79864a2d34620819f16eb00840894b6d9de2091c6fe4b5f88a611a25acc25d063a0c94120810f21d12d3617c808d18812d1e184913696671a1434786c496430c940239159187207440f4896d112e139c99190cd011a09040a48836961f439c2344af9864a1ca444b4ae585b22542565c19701652ade9d4846b07ee039c2204ab594c6255254ec19910461f82531c9db08d129765bb8586948b07e42c24a2381261c7246dc0ab11b524b653182d11259283635b86c30b8125564aa8d8893fb2f5c06f488d911a07e499f83d293e33df47c183731f01209e83090371b660da46dc4295839e4a5454d806b21ce18ec41385991a4e0a5441241b59aca27c40da8d8293e30da41b58d8693cf074c2d1882503e60b0c9a749e3a7c238c24ecca1913fa263452684eb14a9275609b86aa91f7167c47d49c78a3a284a23ecee508f9271658a89bf09f22c424dac63b02224d3c3d7495584d20a144aa4025804a13024aac8e104f2255249dc1d30b46067c39b8d6e80cf01340e985a3223e139427393231b62433405082411276019c0a24975a64625024b8c5c31b1209a44b4c28504f2429c53c895585b2296a4a5c149033d25060b193290f3124ee0f888330e6e067a489c94d050a256a488cd711e6a0de47a348fb8d7e1ad499181630ab24cfc2ff864e91eb03bc13848f38b0620e42c348df8226067a33fc519268d03fe28c85870afa1b7c07f867f11bd23c6416874891df4b2c142827914d923ae1bc8f3491cf113c54d44bd825212f2471c2b92529238653c82791635237e8a2850091b704a40cf48d9930209dc4bd48d591aa37fc2828dfc91ab142c2888e6e91a73c1c8548ffa8e0f3fcc7ed8e210e0e3fb2468ce5d24a63f92464cdfb24de3c02463c0dd090523160cb80b088ff0d9c23f483182a6067a407c08d101d0326064811284d309a449d88308e471c8c7e848c19e023dd41268ff2917f145473c48bd8192067a45cce751bb2095c74e4337866e0cec7e548b781de0c5245ac28704fa29ea31fcf930c7d1c668e380950e323bf41258f72916322c445a8e4704963e3245ac24d04ae3822383c0bb02ae00dc43e870701bd22c66f98f21049e3baa457c14d029200aa456c2d105be2ada454cd6724b90e7670a8fbd073a3eea453c1cf0b0d22962e1805397fa146c02948a39c962ad47ed83971f8922861f091e8913f0c8c082819e913b16349d0489ba3ee443488548978366067a44ac0dd033d224e01b815721c5) (ReplayFast.packedGroup 6 0x34c0a281b300ce472c01180790b56086a033c1450366097418e808903ce26bc05087b3009648f4862806683cf097418e8167013e2be2033c0d32072051412e831d0366019c04489490142013c5da4145a47a097c06981e7046e3cb40d7847d1292097418e832504d6018c936814503320afc084828124d62c8491d878d10b50a06192894901a611f40f381af046e3cb4031926d028a46b412f4145828a067c89b81691011097e91e80d3046e079c796914709de49ac3ee42378112079c426808901a6079c04f825d063a06bc1928167033e1cdc96884ef0fb9079e069823703ce097c36e926b247648f41358f851031097e0f380d31292097c011925701560c942a191ad033e0be410dd1372195079e11b80d303ce0bc491e9039168e432a0f3c0d304be08dc4a4816316e211940f381e904360c2414e913721ce0d94865421b81a6252412f823708fa39f42e4821b06a611ac219830916822dc4818822f226e432c0a190c70502277c45e435384be25245e3425f846e497412f82f101a60d4c054823724ba0224050804d009e010c025825f16e2058c3108949064a0c245da8a9b0bae18ec362869110610d4e11b830901a602240508043009e35345b8913702c9097e310808901a60c9412f86dd162623d212fc0d316e207c427786fe846f034c12e831d064a0c54179823505f2097c01192570156067c11b81090e6e1e34023868d235908de12f823701a625242a18353055645642cfd31704e10d4e0698949046e097c2a1831505f60bcc91e80d300462524135914709ca0d4a2a1cb71100e456493c425f846e0c5417d832526c6097c29b81630dd20a0e4b686c484bf034c11b894904be167c15490871226203c2a18283023a4f522cfce7d0b920a0c1b892f104a637ca232c80724f2421c2a14237862a0bec17c8235046e0bcc4a48325135e028492e804d009e010c025859f08ca02a40cf890f0d1b18c416381e90d19243e08880d316e22a6c5da446581a60c949b0853702c61ba43628a810c76149430d84648b3f034c12e831d064a243c054819f022628941388b710d7e4c8c2cf879910b22712512c0d320722ed2487c0d304be3532178c63103f10a0e1288255104e421c73e890f0b910a061408285050628444c08a2505e22d02140ca4905022c444df8b1b19362c52524ca4916810d4e069832506a630e4022885a86a72ed409e835305612926524898d1936294a540c25d063a0c9436282710c6a14e40f8496d8c7611a24a4cb4d0abe034c1928b1f06121a3c3428c4100322bfc1ad80ef129213944b68a8095ff097418e83250b2e15f457f90d492930c2462080190d0a1a3c19280ef15021b148a281f1058218ec161894896832d0451349df93be12941428980963f056c58f496d92da225a58fc58507ca16140698b1f16b3008c5674b1f8b0a165c2af85870a32147481a80af062a253c179804b05612c4e8a281f095ff1b148a2863503e125d64ba8df0954b38dc71f83711a6919063208ee891b737cc1238eea8ccf107444844039122108482740d381a646121fdc55b0cce1402069c25d063a034c20186df22de15f42af8597064a1a143628635169a20e41fd8aa521aa07840ef801723f6236c572c0ab16f12a96184840381a6165c20191e507f602ac71248fba3f618dc280440387f6100c47d49e389d214645cf49759be60da46fe48fb81a62f3c06983fb0cf643542cb855f0b0e13a428c8975170e0c5462080f311f525d61fd80d30abe161c28c807d07fa16f410448fb99d60ac2104c20908d50ff678f846a87f7034c11683fb061e165c57283fc880317d4220844b08d10fee06983fb0dbe45bc116851d04ba0c742cb83250d0a0c24115913703c2005c8fd897487f7034c57f916f0d621acc1168aa511f60a74155822b03c2077c1fd9137062a278c8a143fb839e097418e8237046a140441285e908020fec2304aa58b2e097418e85e50a3a157c41682ab032123ee0698aff045a08ac0ef82ab055245bc35886b30b2e2a9418a88fb08d52a9611581df03c20aac14e8aa495ff08b4572c51d0e152aae5558ae5162d2a960e7825d063a08dc11a8501104a4e2c2f448fb84ba0c741928f2d035e027c6d881791a2e00ac27388fa93c749d486549418a361c2a473d1fb06122de211cc453033d034e11c80d304ba0c740e78941219919760da8249104d034e0ad80d28a87278c12a8ef281a708e412e831d039e2504069822104e10736065913c81a708e412e831d039e25040e682a901a647346d8817c81a708e411580d3061244dc12e831d039e25042a1865d0286432a456c6910d8919760e78309226e073485d81cf04ba0c740f0865d05560aa419284410d221b1447390ca8ee322b43b8454381a608e40e7825d063a08ac0f0865d12820c942a186910c7317d4362454381a608e40e7825d063a08ac0f0865d055618e42a1869a8ee30b6455240d38472034c201c2212479034e12e831d0472073c4a0822b03c2077c3b881cf053a0aa412e831d15fe40c49b18f2d062a08dc11a8501104a034c1fd840309852bfe0e68db121e925d654d90ca8ee308e411581df03c2097418e81cf053a0aa43b891cd20624d8c7968315046e08d4280882501a60fec20084628ee308e411581df04ba0c7415581cf1282073415483251b6220940be89750ee2)) (q (ReplayFast.packedGroup 6 0xf6422982390c8214c416c8ac514c22b344d584eb153d14c65b189eb15e22da42758a928473019c13c823904a608bc2d3853105b2248c47c892f0ca624a2298ca5f14ca29644c985730a61169e547899d152e1d845344453805a092403d8b8301b215f418f81b7060211a409182a9039e0aac235830d061e01dc0b1806708a6175c2d34641920e251c495896f09d625da2ebcb610059169e37f844908a21904220445390821f8412ac45107ad08e603382790a92169c547899d152e14c4534412380ce37ac1128c2102221f8206cc02d0bae08840338d89049215f40368ab508d2276c06c8253106241545f5823900ce09242be80d904a620c42eb802d04422ad434640d98afa0924033802d0bae088455a825508d211ac15482ab1b122e0c0b1806d0af620dc1ec80ab153a03640cf831301ee1134229890502461194362871508821b1c3c18345231a47741c08831162909565e28255198520de033884102c60f4a2ebc067049215f493c8e7d12aa20c482a86430dc2175c234423987b24b7c07d8ac522122ab206cc1c5153a08e406c457b8aca15ea418c2850a9223822d6ce7d1cba16b43ee4249805a01f4124468d8fba4b62124c57d005a01dc41881c104420aac3468249063e49c435986b1053a073c1868469005a029441b85e9005a010c0b191990ad2140429e84510cb920de1fb844d10a909263468831005a08842be8a6300ce362401680a712e225a45f687dd13e2092480e468d805a20c403b8067011208ec3468824906300b405380a500ce089423488e3005a029c413c16307a918860e985a3014a010c54e8c4d01121882407c823021e067a0f2c1e51f261f7603392cc8dcf0c7413b88b28d1b0c1c4d7457d805a4f9403385850d1e49c434286950d321a34016807d0afa0884154829d061247b420081630d8a0b1c4aa8bc5048e317a2bec02d00ee01f411281d30b461f7214cc2990afa0da437347dd82c61b140338225228a07cc1608b0e8f5f1ebc3ee83691ce2091c7cc47dd9f12091c72147af9c92091c7c746ff919220dc1b48e29048e3dfa373c8db048a0944704469194261b9a346c02d0b0a029c03d81630626465c1e94687853a0bfc0a68149104906d64ec81b504f215cc500465da69e02820dac9d904f206d2084c32303324d4441d924f0211006600c8b748c8b113c2344641912a1312319c53306ca18cc3ae463fa52a439c54d457d8c8209141288e068af70bec11e429996da09141288e0c82130bfc18a402d821200b40d78bb88307043c234402d821200b45e7410d8dbe060a016c1090b9204249b68109005a1b7c077863f0b8d00b692e8067249e04348bc856b02120c54600931f03de356c46c857b0afa0bfc144829f053218fc149802c8c7f0f94084402d8c8a042403393611e2a00b46c0816c805b4b5c3719207100e499c016931b140515f60848193177115ee03386511dae0f645d89266852b061c60083fb05fd043603381090456074c0e1810d0b46061c36f80ef0b821a142be857b228a1b1431a81f3001e49749f78294821b042408685c987ca02ba086c06702122f3c1848ee7249e08b402688a723c6156c17f41098212043488145a984f227fa129c25325d639ba129c24704aa3e5a0f1c6e5111d0436084810d102e058c0db831f061a49c4359933d24ba078c026829d0f5e26d4163808b15360f5a0f1c09503c506d64f98a0112f614c44fd410d836a2fb408481b701660f6408641e58c7e477c2d485ad048a3e5a0f1c109061a0c041878067045a36dc4ec827913e625ec4fd89d514010436084830d06020c3c116810c80d301a41b241b5836a013408481b7063e019c18683310142058c045934f07ae4a54115911f09ca49d20dac109061e04240db831f0d1a06d404e809f02ce067c228927509ea1ca440b8468836b06d41168109063e06dc6c883d9021906d61808108821b019c92e81eb1ab6276413c89f312f627ec50089f70cb206948db41098d0e0434033810926c648d42e481c11dce073c11582c921ce078c0f2863506ca094c32e82470abe06d2086c10d0d0f2fb42e4410d80ce042491a810d052b019c184822b252a094c32e824723da06d2086c067246a042408682950cba4a54115465d904e09541294295a06243c428e89c70552089c18a8ee70dcd089e0d7817a821b019c11392951ac6094412941098b922fb42e4804d23c61a4419185c9009a07043438067246a0a540548353021a0444084873701121bfc32e8a9b04551bfe191868f0a3a160c2778b7713ce08aa14ac5c900ce48d46a6829504551a462e48bed0d0e17240339235009a08ac03381d3252a168c6a680a90b5619740448c4d047613bc17c8d6e8b57074c2d186850d1e478c2d5468d80ce358c5da8245249e06d2343c067246a17240e0804d1dce08ac0e985850b461a1c8738a9b17da19746a6808911e21cdc1a9468780ce48d42e4822b0b0a01340e08bed00ce4a5432e8d4d0112313447880a90c4313bc49d45c980ce08b491a40d982c603622d5d1451add13e627c8a728a870a1413c899488fb109493d44658d0e22b21a9c0a9033d0cd6142827914dd019e033918485032164327425f89de451a129caa51a6e0ddc722423786022862033c15b00cd051681d825504a625d2069c31509921314211833480cf019c4a48bce80cf) (ReplayFast.packedGroup 6 0x2ac67386c5058609e2275d1390459136e2888d6089a73f9c7d081451fbd114e77e887b1f79107694f841d25aa253220ec77125350a16052828487f738cc18a43f5811a454a1bec42109b50dbe0cb819d02610cd6046824085f34acc5d242998da61b245b24285a1a61c7213bc1270cb9036e08e80da84a70bfc45b41b59a92061a0a2cc430e8e432208cc7291295019e0528043028202742b1402d814a010c95f4029805a04640538029004606d40338145246a343441341b5805200b408c8067014e029402180232656051491a831f221e059c8cb83d0828b00b40148b58823f43a43f04119828a00a40338253246a0c7c08c811f1bd606cc0da802c84a7047c08c8067005a05140d98deb141a06d609484bd05f21f8208fc02d028a01e408c80290046019c290908703a2139c0da92351a1a0c04187830d047a094c08f86ff0a6208642d441b5805a051403c802903a24c8c27390870a4204640338a0d04ee08fc04684bc828b00b4014926b00ce04640da8deb047e139c0118b61028906d6016802924d6046401180670a42011c84381d109ce4c8c11f825304ee48d4187830d06021bfc10c81b484ef0464129802d0052008c033936d0b821b8c08f9206823309dc0d98029005a4f7c0118129023209e65a69265033d09de0148067005a008c9ef926b249a046212ac06504931b7c31986c4847308948738b98823f1bfc32187ae81a730043a5851d0e160fec343402981a6058c016807b00ee01f40148067023e4ab405280a7249e3b5c2e386b70dbe11a411c81870d0e478c60082ff110a089211cc09d0e9620d208fc0d302c600b403d807d0052019c11c86df0b821a149f78469048e0924932811e849301f423480770d8a18ec6738224848f11ac34c8695038208841548441080211241fa853d0eb908e611c8bcf005108e60148067047221044bc42398472034c0b1802900ce091c0c38ed90d6216f46e882ff0526089494a8118848f00a40d78926847300a411c8bce848b1a1c0c34239805200b428e870b031701dc1f28ed70d0e061c0d780b0823f047c12282470001047e6098251177504666f5802d27ca0a62069c0291706019c01680770dc6034c11281e503a6168c32580d881bf0dbc23140d98dc61844301860d14ba1762069c029005a0aac0c88b7b159d00a6016807d00ce036440b823904ee36240168077023201b4124841d07b202ac01482251bd632cc54e819f01ee034c06a82ad023e1b1c0f240d38af632cc05a935b184204f497240b582220afc4288462805300b4110841d07b2092403380d9102e362411c81a902320aac14e931710060fc401486dd03f20c24189869b04122dec24493930d06134c47787c307ae1d6442086ff016a0a1413c84f90a8500a6016822101b20a741f882ab10064c5c15481cf083a02ac033881704ee01dc08c8029066a0c5419088230d0e067c42080d304aa118a069c02d062a0c8405584590226032c5b084408053019c06c88171b1208e420e83d90c8e47d43e287e30f861d640168221053a0fc41558803039e09dc03b811909124e4c0698687062a00a41e386ff01be12e423a839308c617d422b810b0e39037e05a828504f2482c539874f14f502d69d184eb14ee08c456b402981b2205c13b802d1042055408c824904a612240338d89047210741ec91f50f8e1e044019317015606a403d80770c7a07d403685691446024c41680b50c9e1adc0cf80cb0e8603dc2f4846323ba047c280840d0a4e00a4477835903160df4283834901be1c2438686ed0fee15445bf85fd241617348da40d380ce036440b8d89047210741ec864723ea1f143f187c30eb2200c98b802d015601b4117884101a60c1c11e84ef08a6118c10486b70fc203dc22691dd0de613ac142827914e6496453d44eba7462c448e08ad688a7116493e83d681a7036440b80d2883b092406c8817023216b408c80d9005a3744033881700ee0aac15493171006114c20e8227062a1a1c42083d288a74c5c275802c883b03641558803102e019c08c802d00ee02c40d7831501a62104343424980ce03640168077049208942c2868f0d2a0792124c0d9102e09dc0168119083a43c46e880d9053a0aac98b851d0552205c113824903f21a4418a4249805a092406c441d80f60aac28e82a9102e01dc05593ef21e20cd420e86b10dba271c3438314883b4c5c104864f1e26110435c86c1105a177c2ae850e866b20840bd4277863a09e437341e5a2d2193c31881f282330364033802d08a60794155931704422e0c40b8d89014e0a741f88119066a2b0413b8b6f27462ab45868629083a13ae12481f8883b2c3498b802d014e191c1ea8359088e1ea43e187dd23e909de0338d89158200b40368277162a2ab4586837f083a1c4213bc02d00da019c13b930115190cd61558817014a01dc3178f1303f21ac435b833502460c5219ac0a500ee010c3438089101d04661548067050a09e4853930b1da6296c1f081a902320cd45388629241a10761ac83d4866b0aa47698279050a019c317845903f249ec19a8a7b161610742b9842109f907965c1806701b2205c01680a7044a18840f24453814e16143478695262e193c124cb7b07a908e6985925a8247027441a40d9805a01f406c8301061a0c3c0db831f005a09242be806708d2048c11089db22fe))) (q (q (ReplayFast.packedGroup 6 0x406a348d33d10551a365f6822c8d0f226455546838bae27a425489d28cf721c44ac467585a22ae2329ca3f1af22882325c3a1202519062d1820503fe2e3a100c5a318ea08045c945618ac2245a319c94d059e24d2314cc9307762efa310c2db059e24da30ec9c105ae268a2f4d26b256a01fc234910f0c2e2b7c0a945e5a59e26a22eccfad1f4e0ebc70941a383464c745f386231411175e25584af169117360d4894c8b8f128c2e34403a09e100c8228890893f275c24f44a19852131224fc5cb093e12844e745c9894612944e145c78d9a44a499242798156067a0f6c8fb0d8907ae0f6827903d5170693588190cc631022ddc2db035916c633a90ae8b5b032c204414982921eca047c89f011e1eca2cbc3210b2d041e49e81068b5711a431d8f628a4f20cc29345a9828212f22d3c1d303da0f962d1914481cf13bc1b240d3979e039c28e80d307ca4d1208ccf6f06ee35fa021c04326560464015459780fe22bc25e40938332024c39b453d8042023c29e4593891a12944c4448589461212166c2ad000d033619187370056067c06682cc8afb03740ca42818c622ddc140457b8d9a44ba17cc2f91fe1158e48c8a2705a2282a2b0ca2105a2281a2add0d301e914f688788de81cf0f945be80e685070c5414991c881cf0a0c0d980e71771134e3ab8068892b122c5978b23092a2722245c9d1091512762698983093a2612269c4a122a10bce523849913150b0e4448a1c85072f3c161851b01b20bcc0738bfd25622f3c19180530b7a0a0a161c0e705850bce9b682f2890b12bc4c542f99b2e0dc47e642f381a60bcc42b80e7179e00a49eb8bfd12821b6a179cbcf0d0a039c36f80d310ae2f3c0148d8d1f6631d423483711f52113c36285bb06f23eb2174c04927ed0b2e31b853c828b121424384232279039e07380a705f2051416580e7014e0be40a285c70d6e12f2165c6c30979051607380a705f2029406988a50ac1039e2ca80e70366249a073c3e5114a2f3c2e386df180247949a88a8b1dae037c069802924d6156c28c856305660b2c8dd8145230e310417482f322022a6c22180e709a60dcc7fc8fa325024fac7f544d3a502134a2b4c0291f9d158e5e780d30db6451c86a924c8ab730042c3870b16aa46ec2ad456180860254935932b0142443c0b980068ab70b2c36d45518052150e70a93cd1ded14c64c7897d05a6260217fc31505260bfa126c24d04ae3832293c8af0629147e27284f10c3913f6018884e821300a408444f99eca2542275c51f21750fde6fe824f1de10afe52893a714590a560148bbf1926095c60a427989ca333212ac23d0476139c00881d084a707b45d481ea848f00a4122ca33274e287a11ccfc51fee08d61bb8d9a836b450c32e410982123f120c5c0292775061e01487230b6204241b593b682db00a462c8c93049a3052086cff11f62190c7fa40ff898e2e3c1bb8c8e81d300a42a240e186e621dc78140dfa4ca13e206cc6850ab6161a069c0d901a60aac98b83e501c103660b6822d01a603640538b7c81b308b407484f901a6037c07086bf1706036498b40df80ee03a427c918701be034c3718b83044a07943258b7701fd03a606f80d30dc6157c07480af26a245dc07080771e121afc2c982c903e60892074c22d01be499406980770b76157c0e286e3044a09e407f820903ba3c4c5c38ae481bf08b406985e51d4607142b086e322de3c242f285930dc645bc40a823901bd034e0699187031603a403e81b3030e070402691e3021a0aa428e90c504563b9c3e885ab0529043602691e30382170c50692f706a6040c394809d021a09120c3c0e902db01f411640e98316034c8c380e9046a070402691e3030e2b2c9b085c311521474773939d114e300427b84eb0d6605b20c3c18b046a0134069918701d2478c0e080a9030e14742de85bb04563b9c0da8c01052a027449d4187a5ee0434506823501a6062c07480a9009a478c115909b048a061c234423581d208b20dac1d30b4606d20c3c1d30b46070c04e8167013e043c1a9410980521fc2074c18b01a601dc05380e90556170c76b8bfd05521a1c9ce8187013a05e441283f726f903a6069818b014e029403d807717064db411281d30b463b5c2e1918723c6067c07486df180207cc15f810881d3074c2d18ed70b86461c2e380e910760afc1294121805204820c5d1cd031617220dac1c30d0a451411a418b836a091c9ce80d30315091e0da8bcf01a6062c9f285bb048e11a20dac22501a6461c5e784f907ca3b5c5c1807b00ee2b3c2ca8a9b252a095441d81b489f300a462c9255177d03a60e985a303e603a46734397873a0ebc1cb8e1687fb00a44ae435d805209d67b693651f69034e5e780d304ea2ff4161c02907ca363a13ad24f0112157c03e807b014a1d7a069d1cd01a508d65cd875c828b10341ae40e788863f1c7ce8449028a3efa069c5c9179e157c0e2807701a643542cb867b03c2088413a8839016206bc0c3823511e61c744f180e707f909d65e780d30b2e157c86a81c524ca03fc05585bd0442078433d807704ea1c2c4f190d3058603cc10442c3a1aa08842cb807b030e2e1c07a42758b2e49940e2868511ce1d72069c077179e47b413a82250612034a13ac55f1e1215ec932827926a20b0c0f9827519cd0b0e54582c884f315ec93285bd0b76) (ReplayFast.packedGroup 6 0x54e17e81528a6b434c99844dd8bfa13742fb44f7805242ba25cc5851f69121e0d3935488f716349d74453a52e3cda1eec4c521da11021b6d289149d05c61ee89d282d3026412c402d82e205a40cf401d805200b400e932b00ca029c6418c7b06da323a207c3db27cd00b6016801c88070374243416f82de059c0cf437386464ddc91b427b921a0dcc495827b12a50ebe9bb802a8227034c0898584872f100c448841f0ccd0dce1438924844f1b0435b864e80ff051c113406180fe0182113c4b9044d0d56747840f1d2d0bae6da84f712110ba69c18a350a9228da070c0e11c2a214c7e040e181c20edc1dc8e2081c33fcc1dd8e1c803f038400f42d5882e21da145c6dd0c9d09f651e83e11475097e51a83e11465082e10c820b1e65086e93e859d07a5080e3048748829f1ae4785401d829e00740248b6124d62fb461c84e7247a22aa0d8c3bd074a385a0a7d3e5003902d6508827f13e501fe2a7875d16350076014801c80c31d74514401d80c249ac0d880ab029e0cc410d80e1003e0f1c00e804700fe011c29081d11006139c9578395221e11ec0a88147273e0c5200ec21b00c2038400f81b1029e2cac00e85671d45007693583c701564ad400e8395105a0f240fc825f15d202d43268613220a118c10181e903ae2b9a12fc2710b8102d61988063227602d413792e5226d02d63ab80b5241d091e35291e684374f7c0698061029e086c0d880ab06620f64935858501de1b741eb87870cc20bc440c831303ee09c448285e72546158c44193a713e9053e0d8806101a6097c13e80e11ca6007c023807f00ca02ac95a926b03a2139c1ca8adf048e11a40a7861684bf06c4030827d01c2394c00f926b078e02ac95a80d30516091e403825f048d0a2e0ad85c0848f091c403427d81a649ac2c2830f01de09f41eb8787224a201c2f3427d836201841e386991715097e1918469224a04441899397033d091e1918469224a1ba41e4863b05d60e5210dc1b1078e018406990f1171506c603080d30d920e5c2ae821b03623e441ea41b180c20e5c36480d300ca01fc02381b0843701842ec9351118a0e5c3648dd1033e06dc00e80d3043614740d8423b81de161210dc3970aba231462288070d2e13e431a83df022638649ed8fe0836316140d88091043506c62c281b1249a086e2a88719075e0eac34c8e1c83630c2491640e181c247f471040e18742038209fc63304fa0a1c948411381de0d52070c3a91c290186030830d063e0384935881724e2056c0db86b3060217a411d80471d4503e63af8fc31ff23a6c09f8fa280c300a407c8bed01f2012461c877100fe01840d882e9213a4c5c07083d5009201fc0308ea3052a086a07cc7710d3e03e4023807f1872114a07cc69f256a49ac00e877101c20dcc05580f91d460a543718e7d06d2086c0cc806102261e3422c844d08a21b7c16a84171f95086e0558279023e0fd412f916a81f31dc43188691008a0dcc1ec869f24d6007407080d30fba03e410d80b5048d086e3b886310d22003c0708537036249ac14581e98436461207cc3d9079603e493a853b048d03e6178832304f214dc0d881071536050c0f483c70a6a116412086f709ce159423f813d0e6603e495487068d3f038434f47dd946a256c16d8afc8ee300a407087711d521f465f681888ee33aa434fc5e700ca01fc02381888d2f1a5c48d877114511a5e34f86968ebf081c7a68f511d1204fc7af4691a4d630e43484757a01a0ac21b9c0e111a239f41b986e28c671d5c4df4621a27a435a145c28b1d4517064208ea28ac31584516459f894e240a2b0c27f14010b562b08621154e0b540c745439f4e3a3420b8fae88a701840d8863314090f3e13983ce8503037c59940e181c20f649ef875f01560cc43a382f10dba0a04123c1f7048d0a062e0826e81c300a4935801d0ebe1d1c30682f10dba07e4401862d10320a049f280e08503157c92688590b3d03869a8875f003a49ac462828127be07dc06985431f9e019403f804501c203e428c86030f7e223207cd28121ad038607c80e108a50a06031914703de0a0429b86b5188243323d7c87913d6153c4c6475f8ebe1ea618787468f0713c4205475fa7be1d7a3b8c2df14a51d7e0698ea925761614014866d01de1a64342868f0d2a31d47098ef51f621b147db803908d23bd431d844b228e3ebc0fb84110b891d762a6854914551d5e948827b133509f6948827d13291d1e069858484df2ba4031826e8aff13dc2bf472981de2cca391cfab1c260e8c7d346e18dc2234a38ac029118119ae950866a89fb106427e401784e6005a388c02919c11c2e014904c83cf02740f3470980524e9a37fc0291139124625284908de700a4445413f884204fa376c0291a411906014915a84b300a412c425b8052096a100c64104010a66368829888130c9444b43e588ea10ac2738395004213a4204433983a60f92006c33900191b9e014880a8baf4cd417f439d893e175c4e94397872e0e747ea83a31c311b8e77b8fc504ae385236fc02911710b5e43a8aa705ae2c1a355ca3b14821aac4c242f585ea0ac2319d0ff0c651b6e1db8fe08d872c0425389b889f313e436146678826199c82446c98d9238848ca8e188d931b247de83bb1fc91b261da83af1f8913e627c82db05c22c5a361ca27149e0b7c48c46b9841e)) (q (ReplayFast.packedGroup 6 0x23b4230402781a6016403e8129004e025402180ed00ce10340bc81e702de0c7c2d1884b018a48d41558c7317de31d46478881192d009e02c804301da01fc22d8067081a0454069812901be07140e08027038e13fc01480b708163a8c01684410d2a197a06fc0590252117c03a81b3008603b403c807d00ce034c0a08843097a102444f90f1063e48d411e40598086472c04e809f01da0c340d140438366037c02c8323020a4d3c078807500f201f40538101038200ac02193770a620b2414880e68203037c078807900ea016408281b306464d3c08081c3135e00aa080c07d056606cc08a837303ee0e143d940f181e24ed402c40e59f9e029c8cb821a80b303c40d9805901be039403c831f0589039602c87a91e2a040c080914b0366116c02c831f01be019c2a8830f030e070402682ab01ca022c16781d109ca13a493a83dd0df20512167d2710d6a041a0c3c1b308b6016418780df0aa23c54080914b00ce02cc93886b1030e49d41e384f1028a12844188714858b04a432e41a380ce034c78a882909ea088c1e792750a89016606f809500ce016403a807900fa029c22d81a303a200a427283651f9d068e033800700f201d4033845b097a068c1b28568834713c427a82f50c32149a02cc0df03663c548a5810300b2070402680e50112022c0d1810703a2139493a83d6820f041c1eb41a38d7603bc1fd41078ebe08aa02cc45f08b6019c116916d01a60f6416181a3059e209c47281a5005215149d38f6113ea01645154073806a0d2c37e807281cf0b1416485392231037e06f831f2396039c25e40dfa39601f4073806701a6037c1918105081209e491a81071f9d037e8e5807d01ce019c0d9845f0252102417780df118a067a06fd3df01be09e2177c0d3246a067c11ec4c718ea18a42fc419b908203bc18483d7029b08f4277927481cf06640d980f108b640c403e80e70556066c0e087d300f201d403381d10336139427384e924fa15f443183dc81cf40c40cc80e701a643c42c286190299039e8188199033606cc35387d308b601d40738ea2829b03c422d806705de0534220424d90623f82033c1b30902019c0e08319049a20f430a431980ce05b62918b6080cf120418c809d013e03b40d98bfd22fa13b44d0806718aa05b218cc1b30902185403c807501da10e4219831910851856076824d086636b2240cbed08761204094861500fa01e403a843903660c64158859716c219744d784e906460a6a30ac48117da4f947518b6109da139403e807900ea06cc22d81290b2e185493e811b09261e3230ac12925321f4a0a9c323113e4ddc0a94481906606cc1268dbb08660664212848117fa45f4272927507ae1854014883105f120ce0d99363049b10ec09841d9849a07641b888b0905f409c6d38371201d039e0cd811f07ea046c07390ca9017153c7a3850d1e91153e28585070a0a3d2a26dc4db1e0a14147814153811a054a1fbc549105d06fe2a7854d1015068e0df81a317d64fa20dfc1a327b2442403081bf1455068e527898b144e29342a481a286db06b41b6424da07a09341fb47758aee05a2126c24d20790cd62c686f2829b311c0a640b78b4630546398bef016e323a137c07d15ce451c137840909de0cd21fcc5cb10661eba0a6c1c70eea06cc1fc91570f6505260a68148837f136461287c714121ffc0df4835949a28cc2b88a509067126c2538a4687570eac7e244ad9cd234fc10a8dfa841712b499d414f9066082c0a748339fc63bf41098fac82bb12bc0ae4339867207ca416c485105a2642418c49110d227244f4849713b920b62528a508d8724e461a449189221b0a139c27310b90a5e13982968597167416544f78d9e13da14ac0df05290c86069886e80870c8402146018c0223b2415c3231075023e0d9808e904f2b1c9ee4825925a29e240cc9e513321ed44d8457f95122b8c5a787b51695005e679857f002d06560ca80190f0d205691e8840832b06540cf480f83ba276a405cb63035a2c6a3fbcff50c863fc2361d35d0d851fc66a58e9b06e23a423eecfe91d3210647fa478d84860f5a3b8c45108d11d7e8c292948ebb4d4c7f846c3967212645ae4493a30a046c865448ba65a104c9ac41718916124c0b845c98b921b0a3a4c1d30b4508361068efd1fc608546c947339e023fc410a8d968ca70a6436686d716d10d869bb88e885e7164c17942cb86c20b2a243c82f090d172e9418a54892b194c9aa4171891605c424a4493892a124c25589dc873b0e742e54653a32216ca0cac55d03291876697821d1bf914c6009802118360742071ca3301c628ba167c2cf0a610b5e16b865285bb00a470942cf8c3a0b7416789ac825f127c0978b388bf715dc2fd44fd8c86141c27e471985b22a62383cabb05a22c1a33dc2d905be2a9a31ac61921e517a631685e88b6319ec57d44f38d9e16c21bacfa71b1a0dd47d642c789e6268c47f82d91381024e16382c50c6a157404946e392f608c44bf46b9886e1322348cafb258e2cda325c6b90d220edc32546b9a01240a41cf90168d3f288461e8a3a8b8f15dc32c85c68d2340141d28ffe8ccf003c1b24633853a439a12ac30104a9185e8158e308bef17dc69945fd9dde37e41278f3c8bef38c410a8dee8bd318bc1b245d991fa1ed447c45518602056c9194537a54e2bf217ed3770535) (ReplayFast.packedGroup 6 0x1a1a146c51b05190a1e019803d1aa50a0e14186d90d9e2cf2141cafd0d962c0213fd23d0a76495a13ec221020d09de0148e9e84df040c841837120b108062248e60820b04140f641a39716107207ac657091e15ea025cabd05a22c22010c1a302ea012c0508021004610dc07a41a3812a430c26382ad03460aa40008029192e322c20d8877073e452463f41a383ea068c100425f84be09e203cc02900f1097e3a4817c84ab10ec90a423d847a294424b8a32847b123443642359ec2495a111c02302cd087e2ae885e838f071c9508091075d086e04883d2803300648a6420b8b9e31aa101c7ff2611050603881a70db2153410f814083ef1a4c21a867f18a230042ac8baf256d07c6253857a81b7084406d41e78a2a00cc10881ca83a300c40e6c2150b89070634c8746837f07b404541b58cb22ec20d9c58d0b71068e096801c83170d3c1a884e50ccd05ee68b83f502f5061e3bb834a82fb089400e41278a92049a060c0c106a505c6401869a82cf07d400e82c282cb2bec04c89bc82a7074c2d181c3040505267d88e8d1c263e9c7cd87f51f6d05160ba85348173174405c89fc82830a1c16d832e825303f48ff412785be121a059c023003a02ca08fc11f0dae1d6a08fca4d0da2293a08ac75505c9043613f93990d4504260848afb034e2562084c1ab0b99041e011801c820b0b2c1b341039b8a08cc69f410182ae386a06fc0df08a24532047c5370aee023a07fd0251f8901e678080791fe503e611a8fc481d71b2c39d40e78d5243aa072c9cb07c22722070c23115d902d634492aa811f15d458e407f9b260dc47e4407d8cca2cfc2b98b3a80f3095c70e40758a1a14147fc40438a5e076a013c46b0047010c075807f0d6e1b0401380d3016a01e403e8075012a029c04792150c9e008a03ac0b500fa01fc01380d300522fbc14a86b70d82148493d864f192e131c2108074816b0dbc03f408f855647ac003407f8086023c03f8167097901fe047804301a60c4c2d481c5038201fa047c0430366472c04f809d011e03ac414914b09ea134a047c0272396476c074408b8a660d92011c4c7011631d465f80231d8d022e191831f00ea0d1c2fc4087881e097a03ac323063e01d416b8cbe80d30ad41474061816a286202cc061037e0db2021c06900b206cc0588043020200a422e807901c901fe32f8ea280eb4f4c9a6404380d20164094802708c2010c03e8ae9038601d43e9807f03e240e4278853901fe115a03fc07d15d2070c01381b321ce022c9bb808f02c9010e014805900d204b4094807d00fe07042909087268a13a4021829d06020c3c18f80d300fa009c8bf80ff012a435c07393d301f23eca021c06900fa016403f90870a42009c021802908c2034c0968087277e435a043c02905ae021c9e98fb280ff01a407092710d6a09c4363830f063e034c03e81f700b200a42f78027008604a40d9917f097a047c04a813306021aac03f89f90f5e1b8c7bb40e181a601a403e81f7004e010c014805901c2320c63a882707c22392070c06900fa07dc014811501c20c841c2886b10c221cc1698da081c301a425e812901a601f40fb8059036602c49a78027008600a409687b326ee033c158909d010e4ccc2a180610f5e1904413408784fa021a02cc069025a01f403c8075004e06cc1ec80590382148484381d10b2e1394274810308ba3434113927d039a041c01490d701c204142f3410780fa01e40e8917309ca07048ac91bb0c024332082c8ed05fa03e2081c06900fa01e402c81d109ca07040948027036611840818ae922b246ec3e990e702a64612081c02900d201f403c805903a213a403a81c10b2e421c9ef8521014e0f640968129004e034c0218105063e0c3c0ad87d301fe095426190d70e16040c9e983f8820b009c0348461005201f403c805903a213a40e090870a420f64096812901a6021c86b8449255e03fe01381b30fa616b2043c02905ae03840df8fb280b301a402c8d0d014e04a414a8279010e070c0a4826f0c0218c475187290505021e013806900f2029c094829504f2021c02c80d303ee03fc0e284fb09da1d4207fc1290052343422e83d9025a01f401381b30fa6038426081710209038651d8709144101660138069014e04a403e807901a600a414a8279010e01641878585099239f407082e880b301a409480a7052a09e4014802708c206cc02c81c302921f4c13784c102e2439c70e8f0102a6092c7ba4059804e01a403c80a702520a5413c8087005201f406981f7008603fc26081711fe23f0402c834705d103fe03e802710ca1f4a045c7db21cd021e9f290bd1d46139c1fa4069821a472c0d9810700d207040268bad223e45cc11384e5010e049c0da40879e2a20a493a808b07ad01a601391cb23b6043422e81b301a600a407f85451ec2042493a8069010e04c2084c4e509de31342c1810903160ddc38841078446472c0d9822d045601340e985a3028243140834141809a09da083cf1502fa02240458107230a4e02086c029004e472c8ed81b30c0a012c09380ff0cb904169b484d52659040e014810d0afd040601391da81e31a2c34086ae81db1bec87040e78d56285409b898481bf070c035802a816f129c4d3407f93f6282c50b8a4f14a229344c5858d0c4a0a642f8820a80cf4ca48b9880480b30b5c34f404393b6)))) (q (q (q (ReplayFast.packedGroup 6 0x28ec0118917034e034c51e86d90052468c3b687cb145e0f7c26c404b80560ffc463404181a6137401480230082258c5a282db035a0f6c592404180461374025804105b625841f08708809706ac0d3896080831374014802326aa1dac3f5804112c20f8440091268083137400b802926aa1dac3f5876d0f96008c03881411142074c542826d04d602dc0258b49003a010205bc3d9224e15d4591404b84da2d1c86740418a9a15cc6e9401789ba0c7419f804b0052010400b822d24f64f5a020c297002e48f491793ad0bce3eb43af83c704d600940b94017844e0a5c00b83d90046033200bc0fb245e0c9c01180d3016202dc02080c90c061844306809d040a09cc00b81e9052a159c45140fb804606bc3e680c9864e137c02092490c1a0aea025c33f09ba0c9c011831d019203ec11d802904e2077c26f80410bea3c5c0fc804a84e348f40578221230a09ac0c4423b863a137419f823b0052032407d923d03ba008c9168271056d0aee3b6804b22290ade8678dbb06e909c626f830900963c5a11dc31d09ba0cfc91e80a50046032403d84c1044208ec2d08db08477123c38e40b783ba09c488b86bf016d07a6011895705a20a5c55840fb81920c9c011890507b2034c0f491090052233c4658961168a3edc194876907ee11ac231874d1b9a2ae498b80fb00524334138826b03a63ed415b82bb0a1a15b457a85d10c4e43f20f4c3d9004603340efc023101e118a0b9c64b2781032691e81af004607740ef81e9206a02c4110816f02e6048c06482b083d3077c183823b1e5a048c0f4423b83ba0884053823a891f123c158423b87b2034c27a826b0476433227ac0230312033638484de816f01dc03d80cc80970c9c27a82d1016e012a27ac59f12cd137e33a8960867f00a454280d3150e137419f8a7c89bb137c26e88170046098458184f501a62c145848af707be171c1838ad289eb034c5828b09005226ec4998af689e300a446b44df8c7a009a26ecb0702b62a22263c7dd098e3a5c208827689ab3ce40ab8e7e89a736347d983711f51131e3ee8413083e3fba061c2770c863a6a000c00101850c7e000831e820b000408244c38002359a260c0010ab500660008018897b000429e414580020512250c001229906fe00081be83ef00040fb408b8002022a06fc00101bd06560008194892f00042b7436180020d82247c00126ed048e000812282df00040b741138002044a246c001166509e6000827883db00040f6446580021192243c0010cb90d4e000835284930004124448180022c4a23fc0010bbd04f6000813c88c300043f0445d8002501a22bc00127e1103e00085e08817000440d416b800205aa065c00101950c8e000874285a7000486942cd80021b120cfc001033d0a560e2823f03c22162113c2ab045908660db86e883d33d840f44207834e2332102c799219907fe45a856083b7366c08e8e9c833b0a1408340c1800203020cbc1a903422722073d2c10a920f84073418fa53a1e32098c1f5020e04c40c782190bc9063e0c781311af607fc2f2418f8262085c2f241318262179410e82051eb504c66ba8d99040e1792078c70f0e0a002a062cd9b1fee3fec7f684fd1d390106020867b126e0b4c0c740418e0e2592010c65b0e561f5c321841f0ce61372003c72b0fae082a002c11d02ae0012000c02918ea323c0038c730542001c639802117de311c6438001192e141c321820b0ff21cbc32d8bed1829008601082a30529001e0008007087e001c2d182b5040e074c1918c97044e190c50782a90449001e2d182b5051200045f78041000e325c440840d24f60ac2020cbef0b46081c0784007a13a00062d184c7000e00a463a8207008203145df800118e600845f7802d0556325a078c1d3033a065c191822b171e04c4554404180820aa4155802917de010463a8007098e168c64b842111020a746394041812a0a52003c029191d00062d1852f098e03141668001000e01043e080210e4e2f945e18731056a076a016c4211101009621a80250046118a012c3cb078e10d42248451089e03c40128023005a10d435e93a90de903c607886f68813112466243f981a6008c48d43f58ce60ec459e43e580523fea076c0bb01d90f7637685730d9644aa1e7c51b043e109423f42678b1a099a1a1c6d10685076e26f800903b50ebe3be84e525010dce2e78b7e865f0cbc1da83bd06420ebc1b983cf078e41dc83883e5069d0f3e82e82eb20b50ebe1da83bd064220341b9c373078e4be21b9c43320ed0cbe1978bed1bf90bae1f2842b217a004400982ea86db14443ce87f306e50cbe0e4928a864315ac19781c91cfa0c841d0836f06d90e1604490f48183030499843738aee4ef21b7d1f306420e940148ff0865f0c841d083a5065e412c5f68f40865f0cbc19083a106db00a47e1432f86420ea41d091f30b122fca192c68b09910c860148fd8863f13242fa8464818710d492f868b0d0218e2060c0c301810c6628685cf083213843ce87f30bf50a16010828485fb0084a0042ef80421e6a135c0d304d5048e0d7812285030a0475142e58bfe4e7a16bc1a523ad0b3e305939e8597208481842c5a7960b1474384131e7d0b16208841f1cfd0a6602c8fb284d71614162829904d60c941848b3303d20b262278f60858b48f414cc585061247b2148c26907c2) (ReplayFast.packedGroup 6 0x21428981df06d6035c64a8187042e0df4004807281af06ac03780d702ed06060898057196200c406a81ab02e6077c0c0836b030e01bc06bc3b701ad061e0d5800d1a3e33c41cf8294830300c40b980d503be00341b5817706ee34920bbc1730a260d2c3bc87bd035601bc5c680d781ae33ea089c0d500ae06ac0b980b903be00fc0898175814e00a45c8411382e6144c01d800d17c62f7c060c3b7030e2e3205cc1ab00762f240538b9680af021402b81ab017205d421b8023018102e602b81ab030206341e380b9170a0dac5fd40b9822600340b984cd08420cfc0bb836b175602e45d0417783560f1c0068173099a33c405c8176831b015c0c0811302e61334139818d173a2ffc1b5842119c6063c05c8cf8831f133c26584230f71063608984cf09960e8403787fb165a10845c28c0506d62daa0c0c0a7035505de006817317f633946788421067e01bc6714113806a00fc5c240b986321fea037c18f0f0a4bf202bc03b0491014620691da807701440b9800d0b1600ec2a380570bba19cc0f685ed00de183c21882570b36148c3cf406f883e09c42c08673049e16bc048856702ae00dc28680b91176174a02bc051001a162c02b82570b35015e0288173001a162c01d85470846015c037927b0bd901be01d85470846025426684cb068a108411384751685015e02882a90c1d00ee01d85ed00ae21fc2ee4057877a351a01dc03b040901460b9827300ae00ec1dd87fb056e05cc139805100ae00ec28683bb06961de43de81c102260f1c037814599d20da468d4113807614341dd834b0ef21ef40e0814509960c7467d405784e60aec0428bed00ae044c1938051065209ca089c48905d610ac1a7921506a233f42748b9d002644f41b884490359015e04282bb04e6015c5f68257184d015e04282bb00a209cc0b984cd099e132c1e38113030206341c98057165a0ef40bb8d11063250320bbc4cf099612dc1a44057831a2fb402b87a50f421eec0e08433064d015e22d8ce51a2a05dc62781c3099e14b41b8835f1742015c02480dd021e097a0c6d215101a34541688ba08303133426784cb16a20f1c0c0411397da1dfc37887bd0f4a070412b81128303075c5f684cd09962cbc5a18ac3077a11645ad845b12d606340c0877f0de2095c3d28c2e831b10cc674418185b206040c686a102ee1ff491f83710e2d0d265ab857101a62d4a194c3bd09960ca4591433f899a132c23a842316850aee028817304e60aec0424329899a133c2658b2d07e62cba18ec42316450aee1d484e30f161ef45c686f10f4a132c15d8d1104ae11f461942bb88662c8a102c3bb0ff5014615d808502e609cc01d83bb0ff6108415b805104090ade0148c8882ef133c97f4051856e008c1398177201601440148257182d0ade15b823a8577103493d82b704e60aec18e832784ae30ca18ed27b17e64b2439c84e9002644f42248257186e308c1b88b88857709cc0b9840d24f6430c15d841904ae30ba183ccf9078e0b461b88ce48577203460242b7881a05cc20d8411083e0adc66790c318090ade13983bd056e0aec93d90c304ae2fa215dc4cf099649cc66342b7856e2fe412b82a9183d0ade861921518160dc45c24271810613341d393f504e10a561e38d0084e700340148c9483830ef45c641ad99c60bac6744113984e30cc1758c2e80df13342658475165d00360e0808500de05cc289800d028a106c11d81730a2601bc0068145081a008c089400d801a0922037c1ad00dd044e2fa811284e3133426583a727f109260148bc0844f163c2c085ed0a2610840a241c1838207a60148c9083830d5c1028173001a06b40f491b3081a4fbc00a8011001e2fb428d8b611eae13342658bf5044e09c40e08c27049230ca138c4cd09962e745d18249874e12ca0e0c4cd0a821c9c3ce84e103821334393879d09c21e8c61f83a7084a3442113cbd1176e2e042a087270f460dc41cc8bcd177a157c1ad82410b0e198c12441e98a36163c2c081e917ea17720f4c4cd09960e9c61f878b0de21ef40f4860f083e4fe20f4c79f086210343d28546835b00340b981ad0b1e07a42f680d3043d07a60f4866d03da1a642ee41e98aba161c28e859b04a217ba0d6c173005206b428d83c703d107b626684cb0cee0ee420d914e83d332440f48c78835b15742c38c910cda07b45c881ad18f20d5c5f691b3084a2fc460b840d03a232220f6d3e518f20f1c0f4c36918f907062128cf8828b0e8c61f878517ed04161b480d7878e33a2054c1ed020a11e41b3853b07ad003601485ef001a2ff41e380a70a8900365fe800d010b00a463c400d801a01be0148c80801b07040b9826b01a61614336800d0052103462d83990f161bc43de87a503d232242118c8c801b02a405385850046051411392db099a132c46589d3164625841a480291722316c5f8806f010a155c06b800c844f133426584bb16850516011841b044e051411dc0291919089e210820580522fc20e0cbfd0b0217b401181730382106c20a84210bba151c217860e838309ac2d783990f161ef406985850cda07a40e085dc83d31334265839f0961077e20d8421181106b61bb8c90835700a42f7418f87420e1a0b9c0291931050689093a7011d03ee011801d206903368598d68819312dc24940b7a196063a020c0292339005e00b84dd0082)) (q (ReplayFast.packedGroup 6 0xd8c9088b610092041c27681df076a0ec46fd8de31cda02ec00141df83ae07d406780290ad601e636f86e100f2055c01e8dec83af06bc42141d5820a0f6405781c196c2139493e410587b2065c2b585c3020a45f4272927509da139c027843317da075411680650382117405288af0b42090c38a41d597da041c04380290e6504168be850300de065c21d840d17da192401481051e063a6c7fc803d017619cc2e793bd02621fcc54d879d157d04161d8802922fa13b427384e5009e01bc0cb8433087610342b586490b4a07540eb80d3167a0c4c1bc8d13038236746a5803d03ea04c44a78104838349d41ec81c083af16941d8802922fa139493a84ed009e15ac324866d0ce6492c1bc8d9d00ca2cc406e845c83ab00a48be84e509da139c027819708662fb43248f070b4a00a493a83d90ad6034c1fa83791a26357c0e0c06508ba15f41e9406f832e10941ec856b00de06b40148feb06f236520d6d17d09ca49d427684e7009e10cc212864900ca49f422c845d024603742be83d31a26058c4188fe880df065c212806f17da065c212802904ae3bfa0d5c1ab1e75065e5f6880d242a0d44007834f09ca0d9422481ad23b6065a0d6cd6b06f23cea0cbc1970357095c731419786f2095c69e418f8c92420483c818f081a109421d9073007a3b120c7c34f06a22034272800f250e41ca0c6cdc91aae375401e8dce81cb03441638269066a1a1a06dc0e501b5061e17b8314830b029c0c0d3e50fa105de0148fb682eb00a47464173809e0e120a2d2330159044e1f09306820b49748be84e503dd039649882df0e31036e5508ad881af1b0c2b140d1904a1fb460840cf81b6033c4dc80d105be008c48040d181b6272406789b90052035c36a40cf81b6034c01189cb019e034448040db81b6205c4e640db939200a44dc93a701af034c07240d1805227240cb80e6819f272c01489c9004624040cb82e105b24b044c189a50b1a489c4cb40c784d64332060c4a3148d02a623184bf0cd202a205fc64f100618c42d34063887210cc849403d807a018a018ce9d1fda00c404240b99bfe379c739802f00c63992042c489098e3a747fd80631e0901ce79580631d7901be0148e1a80c722fc396870d0e4e1e742e284e10936438a02fcefd05aa3a5202bcf9d1f7e3d4402f8fb8809b1d043ac818504cd00ee23482cf08c500d6112822d00c60ce2000c0010fa900960128fe507563fca012c0251f7a0ec47e04025875a1b6a006c48b06aa4cb2004c2211df9000e2e7836d07d9000602b80010012000c0398aa3198d000e0d58035004a003401d804d1a36345405c806f1982036c605800903aa000a026c085004900ee012806f009a00ea01ac02500de013401a803b86ee30da01ac06f00da00d40a18472806b0094037803506ee330201ac009006a109c2044035804a01bc06380d10e8a1cac1bb8755181632a40a180bf023a0b9c629402580de01b40268009099e00d40068cd7183e32c46698215004a333c21384490812050c2038229189648dc64f82b51411009601a8cd700de013460f82150a1632c40608009006a2fe421e8cd700de013460f85410e4e1e7401d80248183047405d8413244502fe00680090bb6109c2248409078e101400d80cf2326147c1b240b9878e33f2042c37700dd0136039804d010901ce037837703d101be01480010bde029c5c8404d8012000402684ea80a3008c9d4402580120094153843f193d0096000800918e22fe2001c2a71951000602884cd0996000405f84cd099600045a184cd099600040288249165e0ee400181ab078e014400484350289000e26684cb00022cbc06b80b8800301cc0d58009004a0004039806f0012000c216847709920c9407784cb099e044c59640038006132c00084cf165a24fc1eb4003899600042678b2d005201cc0d5800900061ab4350847508f20f241e381d7156604f459b80d3166a152482980230fd2080c4ac4001804601cc03781ab001203041e480008183092402883bb074601bc0048d010d26497a039c06f0356014412484cb00e627241dc80b9020a346a039c24900520304039411388960b32060c157191901ce014807317e101be03984cd0996044c6d680c100de2cbc0a384c28183044c00484cd0996146434a858701b215748d780c0822706ac004802900ae009463e40578052015c64840d780a2002426684cb165e0d1c1f140c181722cba05fc347165d02e6028824907460ee467d4073855a0022037c05104920eec1dc8d1e80af0da4028c0090c92021201dc5d5017e0e3a01ac64900110036012800980760924004805103560024006817323e6476c5f6842500e6015c0378d151a32344401a830680df05cc3d287a70e5e02e40378cb51a3502e60068c3b0a823492037c06f02e5015e0398009035647cc02b800d02e6303c6058c09006a0dc45ff83c717f501ce0d5805700e6029c5c24073801206ac8ed91f3014e01ca037c4cd00dd01ce004800d02e61334a088bab174601be18c8d4680af430c0044035874a1eda004c057001200d405c806f00e600ec0068be317c205cc1db8d4706d21f62039c175035501be0d5803b17be029c5d1403580ae02140b98273006a106c11d4035806a06ac0b9806f00e633ec1e3836b19d101ce28980c08013015c006817301aa044c0188181023a) (ReplayFast.packedGroup 6 0x139c27683d12222041c053802100ee037200ac001002a00a426940158d1a034c5f682c323b610948f990c317fa013c2758001005203142298015062636ec3a94015a2fa13b42738bed2222124c1eb86b51a264c5c93882c3045a008c069804f012a201c34b8ea9056200541498031018a09ec0ff813f01d60182018c5710b960dba010c4830d760f5200ac09d0e6e05ba005c23d14620304525400381c62e9c52884a914750006001917d09ca49d4276804f000201940e080a5000b048c2434001800a000c5fe800117da2444005853f041e3572005cbed0002000c5fe80051222170c8f9818f045a021a002c06f000700040018005086620348d980291fd90016002851b2176003c005868f0d0a022c227848d0b2a45c2005c0050a3642ec00a800f01b2002c2c28c51180216441b2844f059a16f41a6400b8aba146c85d83cd002a003c06c828d0d1e06fa002d0c3000600045f68649004200c4732908d1e7a3b2420f9089000a372408381f5117e1cb4386870300160ecc1d39073078e419a002cbed1e7a08545f68f3d1cca3b2420f88bf0e5a1c34002902280630084001800117da1924406840d087600dc54d81c11afa00bc05c80311e8e3a146b88f4b1dc6173c0dd805b00e63cac1e388ea80e702ec19d80830dde0b8a018c80d08762fb420680010c92008401b81c100062a6c6be818d005200c201bc80d08761034010800300022fb43248443006e02f40398e6f1a86085405c40738c922fb40008021101a103421d8443006e02f4017807901e201cc04183a7020209dc05d81570135040623783a70106173c1f487a10f120e22039d06b20da085403940f18c920004010880d081a10ec221803717da02f403c83c701e20ecc83e8215031d01e66ab80791ba903c61e3880d081a03c43bd909481e300a474e85cf017603c44a140bd9bfe3a147a580798176173c1f687a70e1e224a01bc80d08761034010800117da19245b0804900ca041c27681f503ae02f403c8dff1d0a055c01b80cf07660e9c79a83c700e502f6739827702ae033c1d983a721020f1c836407983ea00f46f382511d390086001800117da19247358f432126421440685cf081a10ec767908f0176008422183ed0f4e1cbc32d9028804302ec19d8bed1e8600e40dc8a9b03823d9c0fd8dcf00b622fc393879d037a1bac2708f95010611b408d906880071124212818a800300a4000921502020f1c324856b00061ce40e08b6109ce13b42288459017a00840d885e2804300045b084ed020e48540e084510e72019402482550c9215ac00184e708b202f40eb802103ea10345f68079019d04060008739242a2d8427686490ad6000c0e084e708a2116405e8bed0ad6234205ec0650092029c22e81230afa03741e98d1302c60932010c00116c213b490a83af0e720954001856b0042029c0d6402180ca01240eb81d5019e00a47f481011d2d00063248bed000600048ed880d069e13941a8800f06ca1124010844f24ea004427393270ad604146fc8f2f078e0f2c79280bd07520b1426a8f39019e19cc59485fd06160902082cbed000600048ed880d069e13941a8800f06ca112408281ed1cad0416324800123b620341a784e506a2003c1b28449089e49d499383cb017a095c73181df040102f6232849680433cfc12b8e66800300840018bed000200a477e4001800201be027917d09ca01ba010c00122fa139402784330876109420680030c920084037d1e324ea0d4a010c06f1d7e41d4837907100424062037c06f04ee41fc6e180bb1d4e407a037c35917da02548be850300de0a1c33980bd1aa6073476140bd841a00f2037c28720ee36fc83d8ec1042a072c2e780bb19561c9c395922303421e743eb84e107da082c09c89e10e3e057a000c433087610340018bed0c9206ac000806f1e62095c72c406f80de396c6fb8d3b1cbe377c10a803c80df00a47f38efd0ce600a465b8e94800306ac0378bed087600bc219840d000619241e38001020a02f413b80bb02ae045c041809b90fa1c0404d411780523f7205ec029081a0d642868673017a3bec65b8e92820b15ac5f6835911aa04146fa80bd1c0104160148bed1c4615ac46a8359017a39440828196817b19cc2e7855508de30343c587a30fae1bc43de87df0be60fbc1f484b1096a15e431180bd034a4832000c33b005e15ac1ac81e911aa34fc7348de31cda2f6c2568dfb1c9e15040e880bb0b9e06e42aa87270e5e19c433792230e4a1e7408b85290a560fb422387ad000107a619d856b04ae202c7a08e811ada3d1479380bb0b9e155404184e30f161bc41f6844315363b7c0dd9220835710cc2128bed0356398412b8f38835719245f68425087606ac00181df03d207b41e382571e4907b612b8f2e83d31924212843b00de2fb421981ab03be020c2aa802f04ae13541c5878f0e0a026a0efcbed1bf2399c6f080211c5901be2198425000601bc0eac1d5074a0ef472683c71cad0756730906f07520f1c832406f8c922fb421d840d000601bc1ac832f074a0ef40cb81d5020a37d41e38df6820b041401e41d59cbe0f1c72a41979bbe0f1c6ee4105842a34ec1e38d3880df19245f68359065e10ec219840d000601bc1d482571e620f1c793406f9a7e378c7368dfb0aee0742001c10500de065c219843b081a2fb432481d50886))) (q (q (ReplayFast.packedGroup 6 0xe010831301a6000c5288a5507be2944011891f01a6295436b91f50f921fac005802908a616cc40b85ca801700a415f40038016000c0108489094600a40698087004624645268835028e1614062804d102e289c0d3884709ee1aa4352876909e61eac26185eb01ee1164521844507ce200c24140c581a6293441a85491fed00de0698452804320b4062803709120bcc2558a3b061e008c48c81a101a629345138029235602642ba87690eda1d9c3d5874d0e421e5439e8169045e038c099815102b2285c06a823113f61864077826d03a6035c02680d90ea611041c1834500420f0206bc6610dba11647c28a4301ae207450540e381a6293401491ab0ed21eac0118919218e0f9c1f98a4301fa021c22286a9238903661f383f3057a290a062c98b006f12242528593093a198401188f703520364167804d0da618d44c683df260e1f1c3c087ff01c61ebc062803726120edc4c3897d06f60fcc9c640e385be0c3c4c040d981a615ac47b81a9131a0f7c08980c50dba182c32781070ad606a44c68113018a11644c380fd107e187c316920d079e0d6407440c58f921fac4c687af005216ca061c7b1231d03060118279089a118a05ec3d907a902c61ec80b08173034c10c40b3836e02ca027c04f04dd026e01483168093012408140958dba05c2042c1a503e101a67e58f531fa601a47cf408381a6219a03fc247234d0136527804d01a6294a026c07f14ae01344c78029126628da03fc04d131e01fc2528a3680ff01fc069811f14a601344c781a501061f3c8c040838ede34741828a2a80ff286c0698a53009a263c16b8a36809b0134515802900fe0c4c52b8b732339013651b83030622286c52b86cd0aee128c56488130f96008c03f891d03520132040c4a326dd01fe0698a5307be28da026c6cd272100e60268029007225349d389588073256401c895f01a6256c026805f061a033a02fc1a5094e15cc27886a5176101364ac80d307c2256a01cc30f129a034c4ad802912b20f849d3400780520024861800117da004c01480d30046059c003822d05d2245426987f1023a3662003cbed0046059c02980290c92136c00a83330092485439c8185003a02ac21280771086033c9e880072526030c0ab87f6800f00e470d8e23000e376201cc03904ae3fb40428ff2807b04bc1ce40138026485401080290012004c90a845f08b2109439c86492186000400a8053003a2fb45b084e509da200c024803d09ce4c5c02f83d680271924401801517da430c00080530052004c20684250866117c9cf802105620a240408b3912b201fc0848afb0d9e42bc3b487650f021d64041882f0b62015431882930452064456d81d303ba2cd432c804d14fd020e000801500a6020c978867304ee38d408e8d448107000400a8053010619cc04a8f111ae20474742409585620a240ec824b25ca0bb456d4083868a09dc0bb815705b604741c08d731b96153c8b2408190064e7c03f8029274e0424580838d0f861d640ec82b1051208bc97282ed15a101fe1588803262e00a437281e32766103c17a80cf0906124417c40138c9200545f690c30002014c1a7835109ce13a40088013056201fc149824103b101fe158829b25ca076203cd3e50d19014e0298bed002a4f941ec8029045a02b40db82c3048901ce0a9828a80df4ee46c7405f8156205c03b8843118e0e543ab84bc80ab28cc4ac82db15f5011e09d82ab02760aa4023802917da0a740a4404785ba0d7401486990e963ecc09d8f6d0a3a0aa4040858702ea154c2ae8fab00aa07dc7d387231f6e14242108bf70ee61e8c1c5404585a60bbc38e80ac807f1b2c2b8815c80430f64010402d80520022003c007117d0026004802d0002363a016cfe300fe0026004909d1fce00b477e8515008a3a547d680491fc6196c321872b0fae082c97a8fde805b05b4004cfad008a3a547de805f1fc600247d0803f1fce00b413e8f54807f3ef4155805e80133ef402f8009054a3f9a004cfbd008a3a547f1803f084200240fa8106808b01147f1806f1fce01cc214843b1fbe3ef47d6805f0c8609f47aa8069008d01ce039805f264e3ef2039c04500de3f9c7f1827d24f63d547d68fbd1f9e190c1518fa1056a0a3c2338fde80df13ac7de82af00bf3bf41a2805f00de04b400e817d17063f3c29d927500e638641258f7304d62342039c2fd050901be1a28d8e80bf053c02f8e94808f0a8c7d0400980e63a546c780471fce3eb402f81c9020e00240378f54808f01cc74a8d8f1f5a017c0e482a5020e00240238f5480e7363c09680731fce10f415382af002e05f412e863f1f9d01ce0968fcf00e60aa477e40739f5a07243e0817d0e56050c3eb83731fbd01be7de802d053a3e8202fcd8f00de3bf47de87450e561f5c0398fe70e4e1e7428b80d526be4a0493e8fdf088602ec20b805f07d632ac23681550932329c7f040739fc63eb47de8efd0a2e190c105935f1fbe4a049d5406fa6be14ec1128106808f074c11581d3044a3e840238fe300de0aac7f3406f805a22047de840d24d10186276858280b7008c06980e5083900f627386090a4a4b24172403783521b4c26c87c70f562784389862323620dc487540319c5e38b471a803d1bdd008600083d508724c5c35f8023002a00049a88f62802b005405392150002013c39c842522fa) (ReplayFast.packedGroup 6 0x1d72008c003000e00640698131045600a401b85850471000e00c830f0022005c115802900060f6401480d3010e001c00c82450aea08e2001c00700320f6434c875d0006091200bc0070032005c22c8a9b01d1005e0118260802307d4008813108b203bc3068a9b0dba02fc06380c9012900460fa86dd0c1a001c011802905e2059c0fc88031e2604c4154862b017e120412e801b0c42005a007c02301a60dfc58e80f51621001e5f68019045a001c0118463086600bc3248469100600ec0098bed0032430c0b38433084a0004069800308a6018c767908f1b9e20bc27e9084800f1924000801517da0d1400c83d90046034c003910321960e0c116800f08d617d4104801305161b1c111800308a60efc3cb87930ede1f242688919144e29440d384f6801f00645f6822d00520054881802f07b2008c0698459016a201c02c8616800f2fb400c800f002211642198007045a094a003c001002a2fb400c83d90046034c1148d5b015a3cb400381b700420394417401197da005400c802f00020d441a7801109ce08fc0ec400f80022fb400c802313b604442d5845906a20d3c00784e5045a07ba019c5490a9a0132017c649005d00c619092ec804f00542a2401f87c2002200cc029003e041c01881f90c5a18ac5c182f1004e200c00c9317219a1b7401a81cf0a02029c5f6830901560d8403b81e50c5e17a431e81f500460f5c1c8819508fe011c385803300ad00c600c801f01a616140538027102e09d41ec8141006100ce1b48068803f00a406980330b0a007c00c8027014e00c47da4033803e0064013810700f6029c0558023062603bc02380310d3200cc2608061091900ce083869900322124077830f091a1a143478033044a4de416080348067041c03c8b83003201ec053802301a609f428e937f053a157404981a280630f947fb8ea304fa2fb4154829d1eba3a7407f88811f49007e00c801f10920c3c18980a70046011c19e827d053a0e6c02d401f81a601f42b58019004e029c1fe80470c861c2a00cc1c5004e041c03b807b015600640e38091008a205413e82b0803300cc13581c5004e041c03b807b014e02ac018801903320b2c41180dd011a02dc262804500020e5c4048441016500660e2802300320f5c01e801907ae09e40e2811100ce041c03b801907ae167486581f3003e071403d80310d76100c019826b004e029c011846b02c60cdc02488311f9a3fcc7ac8fd71fea3fc470e8fe90a5a01d40dd855509c6173c8fc4049838a041c03b807b014e02ac0798842803f034c00c83d70d6a49c435d827901ee00c4019826b020e01ec05383d900da008c96486f5009211640888163003e0a0c01c841d231a477457d4049838a008c01ec06708d1006613c81070156008c93a877108a213bc29d808b007a006411f403d9e120fc2018c1c5004e041c03b807b0156008c065871d011a1284018844d08d24c5c40183d70a1e4e3c22a8782806700cc07783130156008c18f84b702360f5c184803d0592119201ec14d08c100ce0558309226e00cc0cd8460806748f4083826b004e2abc0fc80ef00f602ac01183d708d2000455b80de8063108c06040278066020c0188026806700cc30687468067183430988170c22041c5c180a70156008c3268033055a019c09e80a90aca0bec0bd831480670aac7514031886a008c1508613161e008c155817d020e2e0c30386130c3642740538189100a00c41eb8809252a056c20e4031820e01dc03d802300620e4c06e818304f100c61e380a709261702017cbf5005e4f9400a8bed23664fbc212804901d600f41198dc71ad6084c6d2402f97da46cc01893e506ae014c0008015081a109421993ef002200bc786867d01ad00be017805d00663d140278f4880bb3a0c740804f843a035a019c0331e760dc478e4033823a13f40768f4108da11bc3c38f28806300c40e4867c806346cc0e493e500a6035c2198031204e424428a8433081a00c41ab8ecd25f60474911403180664f941ab80530002005410a850b01e22ecc8d9840d086602ec9f7804f00ba173c01881e720c62dfa018c1c902ea00c404b916481e308540e493e501d7014c06bc22d000502ee1b8905e80bb013c02e83711d6d01760dc88bf0e4e0cec05d84fd0dd60174807403d807a17da068c6d70b1a16dc0bf85b8819b008c1878ea8818b08c40928d69026e1a7438d40c3818611c42378b948117078491e406580ca022a05ac4690002467a059c0b31646008c01c81a901a62c940148017102e16349608b268167034c5928b2307c2008c01c81a90052031400b847b04c202d2043c087145202cc068898d019a29540438a2907b229346f287c5216628d46b4823681a3033452a808714520fe41818a190cb203ec1ec8a4d035246dc51a40cd810e0c3c51440878052293404393a68187030c6f440618046191406880cd0d7e1acc135802301a62d7c23484570c6e0f5c2ae80610f7e087c2009149008d0186069806081a3186455740cd8c32008c18980d30d7e1acc234863b019a15ac93880c7120a09a406b80d081c7049457e40d98046034c4958a7705be2a4a06bc68707c200a423d40cd8c760c4c3598aaf091249c4011890501a61a1c13482c7083a16fc18487c5019a036a062c02915ee2c9c44d8b22807b187410982111a81002e24f86830079)) (q (ReplayFast.packedGroup 6 0x44011830f120a005c01483d90046034c27c86970aea4c1c0199188802f034c1ec8298800f001c005800f00060334011800f0016006400180d300520c3c1ec8059002e36a2003c00b001e00a418783d90046034c0018469000e0a7c87388070531001e003800f00461224001846b08d2110422480190052001c2a24017813601c401c400b806e00a4005801700220f640698021003600ec9d38b1b15ae26fc5f580e28043002c0088023002e00ec01082970d0e0b1c06d86d7024a1072010c027007644dc005826b0022005c9198021005e0acc02d40218052008c482800707b200d401e802100621a4201ec58d07b2008c42385750d2100d65478a75024e24a2017c03b0052002c013822f0022008c00b890503ea0f6401e802f006900f698387c30e82163406892c104ca098c0518043274e045439a403b8612003a013c00f0006009c01bc029000e00649eb40278052003c07790cd002e00441ec80d3004e0364184801b274e26fc56b80c515f9006e069801b1629009e00780ef219a005c0088023004e0c2401a802f14ea24a416f8a8e806b248c53382df14d100be1ec86d70e1226540928a6c804f003c0088023002e001c00c83d9061216340148905004e00bc58b8ad90b7208c408c402f8b1a00a482992c10fca1a1c56a87410dfe074c5314027920a009c2a4810c804f00a408693a701c20462010c549162d006e01180d316c60b7c4b74017861e003e069801b001e2d9400889e5004625bc0d08021162a1b3c00b8029215e1da4389808705b601c40948b53040e2b146a483148043008c00780d3003625bc00b80870052001c00c81b706622d8c17093d68037003c00b80290022006401180d3003606dc198815b060205140178573097200ec50b894505c22bb200dc023120a00a400c83d901a61614890801b0042289c4a880711b35008601486d9215e1dac3f5912714a2121403f401b920a01545198afb0a9a1252007c01b001e00840ad81b70662004418080268043003c0ad81b70662005c01180d3010e059c09884690c6607aa007c3d90036004400b80351bca1f1c389805f094e010406980290042021c6d78aad07b237943e2873d094e010402f8023120a034c57e808f0eea46dc007822f0ca2175a01ac023120a00a41ec80d3006a26044df8573019e21143e487eb224d00d61ec80372339006e00b802900220f64011801b007a00d401f890b0b76270a01ac0d3006a2c7201fc011002e006c01e8023120a00a4069864707b213643e487cf0fd61dbc68e808f224d00f601480d3010e2644516832d1471006e00b802900220f64069815b0036021c4c88a01034a114c23d401b82b606dc198801107b2008c069803d13da242c4cf89ef0352006a01ec15b0046034c01e804912ed00f60ad81b7066200f40ad8011060200fa01ec3d9034a034c32984d90f921fac01e858d152e0b84073403d87b21bcc1a18b3e8037152c0d94017802e00a400d8019036e0c040ad814506620044011803d008e242c4cf8045136d011e008815b060200fc93886c70092011c535858d0de62b82024c023125e16343798038808f01140928a82808b08c400c8d7f1eda047474582a9045900fe06989ed152a2bcc0628b3c807b0f6401180d3004e00fc483803d128d00fe1ec80d3035200fc4d98659236e033a01fc01907b2034c01e803f013215dc2c292dd097203540ed403d807a06d201fc0d315b900f66f287c52166129c8cd824f0ec1009e1ec802300be17640d480270d4a0204067402787b21bb43f787cb035247dc91c84f0802f034c00d8019036e0c040ad814500520044198802f002e2bac2b984b90b0a009a00bc011003606dc198815b060200640a28029005e034c01d8f6d0b0a08c400b8fb4807700441ec80d300762a3454789990ae615242d987e70fc64e1418d403b80320f6401180d30f6a08c44b78b631afe0b6408e8469158a4684745402f80320f6401180d313d22a444b98b6516ce2bbc2c69053034204dc11887ef1afe3db4390811d22ea0562013c01107b2034c40c80191b363de40088023004e251456d81db095e1ae41548714804f008c0698231151a24a453f81a1023a00fa00dc02903ea004401189050036009c01780d316ca279458a84f70eda1d8c06187670e7a1e5439083d901a62cd404c84af0dce479c09a83c3078a1d1432a812a805f0044013801b004624140fa83d9005e26f458c816515f61b2c46e84af007616d41ee87ef0fce195439087950e7a1f8c09a81610786096c0fe812b117d00ee36586a50b1a19e453a8811230a1cfc1178258805f034c2c2800700320f6436c90af0ed61fac07c85b2804f004400d802f004e034c3238023120a0f642c285c909ae1f243f585b3000e006407c402f81a6191c00d8011004624140fa83d9005e00848fa93a70f8a26fc859873d0f221f8c25380850e9e19541ec8afd013204d41e286e7078604ac3a2403587b200d48ce84a7006f128c067403581a627b41958b3c805f034c9d38b1c804f0f649d3402187b2008c069890712de0d044a940178ae62a32008c3130e8e00a41868007003208e401483130035002e0148011002e002a00dc3d901a6050200bc1af003202b40d781c3013e027400b8a9b00d60c8a00bc019004d002e00880030046001c00c854500de2a6c22c831f0016) (q (ReplayFast.packedGroup 4 0x400280d3017a230c033400181a600145bd8a450002041c03d80290006008c00380a523c62e0c0cf80671a4e0674050810f081605e454d800d004a05f400d80b2800f00140008b7b102e000c003800f001609f41558dd126a22054401828b09860fea007c0010052000c364400b800a2dec083881700ee01ec0018013000e0f3475181c51082024491d8921023600ac13f923d046a11641ff810b029605ac03984c90095001601480030012001400893ac800b00141878023001600a4001800914c6005a005c0050052000c0e1827d020e01ec18780090016005c54d844f0572029400180ef103e086c140400580460074002800b800600442b44005800601ec5c18077000a20ac14b802308d20ae48738193036e02e400583d30d76166478482fe80170f340c3800a800b2e0c03b807b001e00440148023275a11a43b88017036e001400c401b8556110200bc02301a60a42008c011002e00a4001802301a6006c01180b508d5006e134801f0d0d00660db80b0802f000c0b6818117fa04840b980890cd6221a008c1b70052000c0118009003a49c45c180770d6a11a405883d3024636ea007c0030059002e166844f00c9001e01180031c7600e401480d300120ccc92093ad05be0f4c03392508007003c028800f0006001c005800f0052) (ReplayFast.packedGroup 0 0x400180af002a00a400080031b1d000601480030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30992 : (runProg 6 (evenMask 217) (s30992,get4 s30992 0) p30992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h72 h86 h88 h90 h92 h94 h100 h102 h103 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s30992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R Z7645 u92 92),(R u1 Z3 1)⟩,⟨Z976,Z5221,Z976,Z976⟩,⟨Z2125,Z6142,Z2125,Z2125⟩,⟨Z2994,Z6916,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z200 1),(R Z4356 u112 112),Z7832,(R u1 Z200 1)⟩,⟨(R u22 Z1193 22),(R Z5478 u102 102),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R Z2343 u111 111),(R Z6371 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3209,Z7049,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z539 79),(R Z4912 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5724 u102 102),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2540 113),Z6623,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,(R Z7211 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z730 15),Z5062,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5955,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R Z2801 u86 86),Z6783,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3654,(R Z7427 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3922,(R (R Z7675 u92 92) u116 116),(R u65 Z28 65)⟩,⟨Z999,Z5261,Z999,Z999⟩,⟨Z2156,Z6198,Z2156,Z2156⟩,⟨(R u63 Z3019 63),(R Z6957 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4492,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5596,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2361,Z6418,Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R Z7108 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4953,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5797 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2576 113),Z6698,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3456,Z7263,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),Z5115,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1930,Z6007,Z1930,Z1930⟩,⟨(R u127 (R u103 Z2852 103) 127),Z6817,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩,⟨Z3701,(R Z7494 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R Z7751 u116 116),(R u1 Z45 1)⟩,⟨(R Z1074 u86 86),Z5297,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2187,Z6234,Z2187,Z2187⟩,⟨Z3080,Z6999,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4608 u102 102) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,Z5640,Z1382,Z1382⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6483 u92 92) u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3259 127),Z7154,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4993 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5839 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2655 36),(R Z6728 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3536,(R Z7287 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5146,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1947,(R Z6047 u88 88),Z1947,Z1947⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6866 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3756,(R Z7527 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4210,(R Z7794 u116 116),(R u65 Z116 65)⟩,⟨Z1148,Z5440,Z1148,Z1148⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6310,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3153 127),Z7023,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4704,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1414,(R Z5679 u102 102),Z1414,Z1414⟩,⟨(R u49 Z2518 49),Z6570,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R Z7185 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z5038 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u103 Z1808 103),Z5868,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2739 113),(R Z6752 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,(R (R Z7340 u92 92) u116 116),Z3596,Z3596⟩⟩,⟨⟨Z950,Z5185,Z950,Z950⟩,⟨(R u36 Z2047 36),(R Z6091 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2953 113),Z6895,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3814,(R Z7548 u88 88),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R Z7650 u92 92),(R u1 Z9 1)⟩,⟨Z980,Z5241,Z980,Z980⟩,⟨Z2134,Z6155,Z2134,Z2134⟩,⟨Z3002,Z6937,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z226 65),Z4424,(R Z7840 u116 116),(R u65 Z226 65)⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨Z2348,(R Z6379 u88 88),Z2348,Z2348⟩,⟨Z3214,(R Z7054 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z4919,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5737,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2544 49),(R Z6642 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,(R Z7229 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z735 15),Z5068,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1893 u39 39),Z5963,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6791,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3665,Z7452,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4070,(R Z7683 u92 92),(R u65 Z32 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5265,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u108 Z2166 108),Z6206,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3037 63),(R Z6973 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u72 Z394 72),(R Z4518 u102 102),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5603,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2365,(R Z6439 u116 116),Z2365,Z2365⟩,⟨(R u63 Z3241 63),(R Z7117 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4962 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1627 u30 30),(R Z5801 u102 102),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2595 49),Z6710,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3489,(R Z7269 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z765 15),(R Z5123 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1934,Z6022,Z1934,Z1934⟩,⟨Z2875,(R (R Z6826 u92 92) u116 116),Z2875,Z2875⟩,⟨Z3716,(R (R Z7503 u88 88) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,Z7758,(R u65 Z65 65)⟩,⟨(R u22 Z1080 22),Z5304,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u108 Z2217 108),Z6254,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3096 u44 44),Z7008,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4620 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1390 u92 92),(R Z5649 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6539,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),Z7161,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5000,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1725 36),(R Z5849 u112 112),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u36 Z2664 36),Z6733,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3561,(R Z7291 u116 116),Z3561,Z3561⟩⟩,⟨⟨Z864,(R (R Z5161 u102 102) u112 112),Z864,Z864⟩,⟨(R u103 Z2006 103),Z6063,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6872,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3761,(R Z7532 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4236,Z7813,(R u65 Z129 65)⟩,⟨Z1155,Z5452,Z1155,Z1155⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6326,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 Z3164 127),(R Z7031 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z496,(R Z4714 u112 112),Z496,Z496⟩,⟨Z1447,(R Z5698 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6587,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),Z7192,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u94 Z707 94),(R Z5043 u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u36 Z1821 36),Z5872,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2750,Z6757,Z2750,Z2750⟩,⟨Z3616,(R Z7395 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z961,(R Z5189 u112 112),Z961,Z961⟩,⟨Z2104,Z6103,Z2104,Z2104⟩,⟨Z2961,Z6900,Z2961,Z2961⟩,⟨Z3828,(R Z7553 u88 88),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R (R Z7657 u92 92) u116 116),(R u65 Z20 65)⟩,⟨Z984,Z5247,Z984,Z984⟩,⟨Z2142,Z6170,Z2142,Z2142⟩,⟨(R u90 Z3006 90),Z6945,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4448,(R Z7850 u116 116),(R u65 Z239 65)⟩,⟨(R Z1260 u26 26),(R Z5505 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,(R (R Z6391 u88 88) u116 116),Z2352,Z2352⟩,⟨(R u94 Z3219 94),(R Z7086 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4925,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1542 94),Z5744,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2548 49),Z6659,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R Z7236 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z741 15),Z5072,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u103 Z1911 103),(R Z5975 u88 88),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u127 Z2834 127),(R Z6797 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3672,(R Z7471 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4088 u102 102),Z7734,(R u1 Z37 1)⟩,⟨(R u22 Z1025 22),(R Z5280 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2171,Z6218,Z2171,Z2171⟩,⟨(R u127 Z3051 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u72 (R Z403 u71 71) 72) u88 88),(R Z4540 u112 112),(R (R u72 (R Z403 u71 71) 72) u88 88),(R (R u72 (R Z403 u71 71) 72) u88 88)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5618 u102 102),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2369,(R Z6455 u92 92),Z2369,Z2369⟩,⟨(R u127 Z3248 127),(R Z7134 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4979,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5808 u102 102),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2610 49),Z6716,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7274,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z787 79),(R Z5134 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1938,Z6030,Z1938,Z1938⟩,⟨Z2881,(R Z6845 u116 116),Z2881,Z2881⟩,⟨Z3735,(R (R Z7508 u88 88) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4176 u112 112),(R Z7766 u116 116),(R u65 Z69 65)⟩,⟨(R u22 Z1088 22),(R Z5309 u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u108 Z2224 108),(R Z6282 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3124,(R Z7013 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),Z4664,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R Z5654 u102 102),Z1400,Z1400⟩,⟨(R Z2475 u44 44),Z6554,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3269 63),Z7169,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5008 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5853 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2669,Z6739,Z2669,Z2669⟩,⟨Z3579,(R Z7310 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R Z913 u86 86),Z5173,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u111 111),Z6071,(R (R u103 (R Z2025 u71 71) 103) u111 111),(R (R u103 (R Z2025 u71 71) 103) u111 111)⟩,⟨(R u49 Z2921 49),Z6880,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3765,(R Z7537 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4244,(R Z7820 u116 116),(R u36 Z161 36)⟩,⟨(R (R Z1180 u71 71) u88 88),Z5458,(R (R Z1180 u71 71) u88 88),(R (R Z1180 u71 71) u88 88)⟩,⟨Z2318,Z6346,Z2318,Z2318⟩,⟨Z3188,(R Z7035 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u90 Z501 90),Z4724,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1471 u30 30),Z5705,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2531 113),Z6595,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7199 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z713 94),(R Z5052 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u36 Z1828 36),Z5903,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2767,Z6762,Z2767,Z2767⟩,⟨Z3620,(R Z7402 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z967,Z5209,Z967,Z967⟩,⟨Z2109,(R Z6115 u88 88),Z2109,Z2109⟩,⟨Z2977,Z6907,Z2977,Z2977⟩,⟨Z3832,(R (R Z7561 u88 88) u116 116),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R Z7667 u92 92),(R u65 Z24 65)⟩,⟨Z988,Z5255,Z988,Z988⟩,⟨Z2146,Z6182,Z2146,Z2146⟩,⟨(R u90 Z3010 90),(R Z6952 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u22 Z267 22),Z4464,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u90 Z1268 90),Z5587,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2357,(R Z6399 u88 88),Z2357,Z2357⟩,⟨(R u94 Z3223 94),(R Z7091 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z568,(R Z4933 u112 112),Z568,Z568⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5749 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),Z6667,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3439,(R Z7254 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z747 79),(R Z5098 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1926,Z5994,Z1926,Z1926⟩,⟨(R u127 (R u103 Z2846 103) 127),(R (R Z6803 u88 88) u116 116),(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩,⟨Z3689,(R Z7487 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,Z7741,(R u1 Z41 1)⟩,⟨Z1065,(R Z5284 u102 102),Z1065,Z1065⟩,⟨(R u108 Z2176 108),Z6226,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3062 127),Z6993,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4552,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,(R Z5634 u112 112),Z1364,Z1364⟩,⟨Z2381,(R Z6470 u92 92),Z2381,Z2381⟩,⟨(R u127 Z3253 127),(R Z7142 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4987 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5813 u102 102) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6723,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,Z7279,Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5139 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1942,Z6038,Z1942,Z1942⟩,⟨Z2885,Z6854,Z2885,Z2885⟩,⟨Z3743,(R Z7522 u88 88),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4194,Z7783,(R u1 Z89 1)⟩,⟨(R (R u22 Z1100 22) u30 30),Z5431,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u108 Z2271 108),(R Z6294 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3128 63),Z7018,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z472,(R Z4680 u112 112),Z472,Z472⟩,⟨Z1404,Z5661,Z1404,Z1404⟩,⟨(R Z2479 u44 44),Z6562,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3273 63),(R Z7174 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5025 u102 102) u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1765,(R Z5863 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6747,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,(R Z7316 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z940,(R Z5179 u112 112),Z940,Z940⟩,⟨Z2030,Z6079,Z2030,Z2030⟩,⟨(R u113 Z2943 113),(R Z6887 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3793,(R (R Z7543 u88 88) u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4320,Z7828,(R u72 Z178 72)⟩,⟨(R u22 Z1186 22),Z5462,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2329,(R Z6363 u88 88),Z2329,Z2329⟩,⟨(R Z3201 u30 30),Z7044,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z513 15),Z4906,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1481 94),(R Z5720 u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2535 113),Z6607,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7206 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u94 Z717 94),Z5056,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u36 Z1837 36),Z5939,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2774,Z6775,Z2774,Z2774⟩,⟨Z3637,(R Z7409 u88 88),Z3637,Z3637⟩⟩,⟨⟨Z972,Z5216,Z972,Z972⟩,⟨Z2116,Z6131,Z2116,Z2116⟩,⟨(R Z2989 u26 26),Z6911,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3849,(R (R Z7565 u88 88) u116 116),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7646 u92 92),(R u1 Z4 1)⟩,⟨Z977,Z5236,Z977,Z977⟩,⟨Z2128,Z6143,Z2128,Z2128⟩,⟨(R u90 Z2995 90),(R Z6932 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z201 1),Z4358,(R Z7837 u116 116),(R u1 Z201 1)⟩,⟨(R u22 Z1195 22),(R Z5480 u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R Z2344 u111 111),(R Z6374 u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3211,(R Z7050 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z543 79),Z4914,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1529 94),(R Z5734 u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2541,Z6630,Z2541,Z2541⟩,⟨Z3378,(R (R Z7212 u88 88) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),(R Z5064 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R (R Z2802 u86 86) u102 102),Z6784,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3656,(R (R Z7431 u92 92) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4052,(R Z7676 u92 92),(R u65 Z29 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5262,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u108 Z2163 108),Z6199,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3024 63),(R Z6958 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4496,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1322 90),Z5597,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2362,Z6423,Z2362,Z2362⟩,⟨(R u63 Z3237 63),(R Z7112 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4954,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5798 u102 102) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2577 113),(R Z6702 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3458,Z7264,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),Z5116,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1931,Z6015,Z1931,Z1931⟩,⟨Z2859,(R Z6819 u92 92),Z2859,Z2859⟩,⟨Z3703,(R (R Z7498 u88 88) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4132,Z7752,(R u65 Z62 65)⟩,⟨Z1075,(R Z5299 u112 112),Z1075,Z1075⟩,⟨Z2189,(R Z6238 u88 88),Z2189,Z2189⟩,⟨Z3086,Z7000,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),(R Z4610 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1387,(R Z5643 u112 112),Z1387,Z1387⟩,⟨(R Z2397 u112 112),(R Z6486 u92 92),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3261 127),(R Z7155 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4995,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5843 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2656,Z6729,Z2656,Z2656⟩,⟨Z3553,Z7288,Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5147,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1948,Z6050,Z1948,Z1948⟩,⟨(R (R Z2908 u88 88) u116 116),Z6868,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3758,(R (R Z7528 u88 88) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4212,Z7801,(R u65 Z117 65)⟩,⟨Z1151,Z5441,Z1151,Z1151⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6311,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u127 Z3154 127),(R Z7024 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z486,Z4708,Z486,Z486⟩,⟨(R Z1415 u26 26),Z5691,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2524 49),Z6571,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z7186,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z697 u30 30),Z5039,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u103 Z1809 103),(R Z5869 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2743 113),Z6754,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7380 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z951,Z5186,Z951,Z951⟩,⟨(R (R Z2054 u8 8) u39 39),Z6095,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u113 Z2955 113),Z6897,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3823,(R (R Z7549 u88 88) u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R Z7651 u92 92),(R u1 Z12 1)⟩,⟨Z981,(R Z5243 u112 112),Z981,Z981⟩,⟨Z2135,(R Z6159 u116 116),Z2135,Z2135⟩,⟨Z3003,Z6939,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z227 65),Z4428,(R Z7841 u116 116),(R u65 Z227 65)⟩,⟨(R Z1256 u26 26),(R Z5495 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2349,(R Z6386 u88 88),Z2349,Z2349⟩,⟨Z3215,(R Z7068 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),Z4920,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1536 94),(R Z5739 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2545 49),Z6647,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R Z7231 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z736 15),(R Z5069 u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1894 u39 39),Z5966,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2806,Z6792,Z2806,Z2806⟩,⟨Z3666,(R Z7458 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4072,(R (R Z7685 u92 92) u116 116),(R u65 Z34 65)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z5266,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2167,Z6207,Z2167,Z2167⟩,⟨(R u127 Z3045 127),(R Z6974 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u72 Z397 72),(R Z4520 u102 102),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z5604 u112 112),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2366,Z6442,Z2366,Z2366⟩,⟨(R u63 Z3242 63),Z7128,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z602,Z4963,Z602,Z602⟩,⟨(R Z1629 u30 30),(R Z5802 u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2596 49),Z6711,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3493,Z7270,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z768 15),Z5124,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1935,Z6023,Z1935,Z1935⟩,⟨Z2877,(R Z6827 u92 92),Z2877,Z2877⟩,⟨Z3719,(R (R Z7504 u88 88) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4168,(R Z7763 u116 116),(R u65 Z66 65)⟩,⟨(R u22 Z1082 22),Z5306,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2218 108),Z6255,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),Z7009,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4657 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1392 u92 92),Z5650,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6543,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),Z7162,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5001,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1737,Z5850,Z1737,Z1737⟩,⟨Z2665,(R Z6734 u88 88),Z2665,Z2665⟩,⟨Z3572,Z7292,Z3572,Z3572⟩⟩,⟨⟨(R Z888 u26 26),(R Z5162 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u103 Z2009 103),Z6066,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2912,Z6873,Z2912,Z2912⟩,⟨Z3762,(R Z7533 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4238 u112 112),(R Z7815 u116 116),(R u65 Z130 65)⟩,⟨Z1168,Z5453,Z1168,Z1168⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6334,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u127 Z3166 127),Z7032,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4716 u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1468 u30 30),(R Z5702 u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2528 113),(R Z6590 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7193,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z709 94),(R Z5047 u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u36 Z1822 36),Z5875,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2753,Z6758,Z2753,Z2753⟩,⟨Z3617,(R Z7396 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z964,Z5190,Z964,Z964⟩,⟨Z2105,Z6106,Z2105,Z2105⟩,⟨Z2965,Z6902,Z2965,Z2965⟩,⟨Z3829,(R (R Z7554 u88 88) u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R Z7663 u92 92),(R u65 Z21 65)⟩,⟨Z985,(R Z5249 u102 102),Z985,Z985⟩,⟨Z2143,Z6174,Z2143,Z2143⟩,⟨(R u90 Z3007 90),(R (R Z6947 u88 88) u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z244 u71 71),Z4452,Z7851,(R Z244 u71 71)⟩,⟨(R u90 Z1262 90),Z5506,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2353,(R Z6394 u88 88),Z2353,Z2353⟩,⟨Z3220,(R Z7087 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z562,Z4926,Z562,Z562⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5745,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2549 49),(R Z6662 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,Z7248,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),Z5089,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u103 Z1912 103),(R Z5982 u92 92),(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R u127 Z2837 127),(R Z6799 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3675,Z7472,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,Z7735,(R u1 Z38 1)⟩,⟨Z1037,(R (R Z5281 u102 102) u112 112),Z1037,Z1037⟩,⟨(R u108 Z2173 108),Z6219,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3056 127),(R Z6980 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u72 (R Z404 u71 71) 72) u88 88),Z4542,(R (R u72 (R Z404 u71 71) 72) u88 88),(R (R u72 (R Z404 u71 71) 72) u88 88)⟩,⟨Z1341,(R (R Z5621 u102 102) u112 112),Z1341,Z1341⟩,⟨Z2370,(R Z6458 u92 92),Z2370,Z2370⟩,⟨(R u127 Z3249 127),Z7136,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,Z4980,Z618,Z618⟩,⟨Z1659,(R Z5810 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6719 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R Z7275 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u72 Z789 72) 79),Z5135,(R u79 (R u72 Z789 72) 79),(R u79 (R u72 Z789 72) 79)⟩,⟨Z1939,Z6031,Z1939,Z1939⟩,⟨Z2882,Z6846,Z2882,Z2882⟩,⟨Z3739,(R (R (R Z7509 u88 88) u92 92) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4180,(R Z7767 u116 116),(R u65 Z70 65)⟩,⟨(R u22 Z1089 22),Z5310,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u108 Z2225 108),(R Z6283 u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3125 63),Z7014,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,Z4672,Z455,Z455⟩,⟨Z1401,Z5656,Z1401,Z1401⟩,⟨(R Z2476 u44 44),Z6555,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3270 63),(R Z7170 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,Z5009,Z669,Z669⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5857 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2700,Z6741,Z2700,Z2700⟩,⟨Z3582,(R Z7311 u88 88),Z3582,Z3582⟩⟩,⟨⟨Z917,(R Z5174 u112 112),Z917,Z917⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u111 111),Z6074,(R (R u103 (R Z2027 u71 71) 103) u111 111),(R (R u103 (R Z2027 u71 71) 103) u111 111)⟩,⟨(R u49 Z2926 49),(R Z6881 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3771,(R Z7538 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4246,Z7821,(R Z162 u8 8)⟩,⟨(R Z1181 u71 71),Z5459,(R Z1181 u71 71),(R Z1181 u71 71)⟩,⟨Z2319,(R Z6350 u88 88),Z2319,Z2319⟩,⟨Z3194,Z7036,Z3194,Z3194⟩⟩,⟨⟨(R u90 Z504 90),Z4728,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u94 Z1478 94),Z5706,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2532 113),Z6598,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z7200,Z3325,Z3325⟩⟩,⟨⟨(R u94 Z714 94),(R Z5053 u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u36 Z1830 36),(R Z5907 u92 92),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u22 Z2768 22),Z6763,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3632,(R Z7404 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z969,Z5210,Z969,Z969⟩,⟨Z2110,Z6118,Z2110,Z2110⟩,⟨Z2986,Z6908,Z2986,Z2986⟩,⟨Z3842,(R Z7562 u88 88),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R (R Z7670 u92 92) u116 116),(R u65 Z25 65)⟩,⟨Z989,Z5256,Z989,Z989⟩,⟨Z2153,(R Z6186 u92 92),Z2153,Z2153⟩,⟨(R u90 Z3011 90),(R Z6953 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z269 u8 8),Z4468,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1287,Z5591,Z1287,Z1287⟩,⟨Z2358,(R Z6402 u92 92),Z2358,Z2358⟩,⟨Z3224,(R (R Z7092 u88 88) u116 116),Z3224,Z3224⟩⟩,⟨⟨Z577,Z4934,Z577,Z577⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5750,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6691 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,Z7255,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),Z5099,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1927,Z5995,Z1927,Z1927⟩,⟨(R u127 Z2847 127),(R Z6804 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3690,(R (R Z7489 u88 88) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,Z7744,(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),(R Z5294 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2177 108),Z6227,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3063 127),Z6994,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4593 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,Z5636,Z1366,Z1366⟩,⟨Z2384,(R Z6478 u92 92),Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z7143,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4988,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5814 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6724,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3527,(R Z7280 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5141,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,Z6042,Z1943,Z1943⟩,⟨Z2888,Z6861,Z2888,Z2888⟩,⟨Z3745,(R Z7523 u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4196,(R Z7784 u116 116),(R u1 Z91 1)⟩,⟨(R (R u22 Z1102 22) u30 30),Z5432,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u108 Z2272 108),(R Z6295 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3140 63),(R Z7019 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4692,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1411,(R (R Z5676 u102 102) u112 112),Z1411,Z1411⟩,⟨(R u49 Z2509 49),Z6563,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z7176 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z693,(R Z5026 u102 102),Z693,Z693⟩,⟨(R u36 Z1773 36),(R Z5864 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2731 113),Z6748,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,(R (R Z7317 u88 88) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z941,Z5182,Z941,Z941⟩,⟨(R u36 Z2041 36),Z6085,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2946 113),Z6892,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3794,(R Z7544 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4328,Z7829,(R u72 Z179 72)⟩,⟨Z1187,Z5463,Z1187,Z1187⟩,⟨Z2330,(R Z6366 u88 88),Z2330,Z2330⟩,⟨(R Z3202 u30 30),Z7045,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4908,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1482 94),(R (R Z5721 u102 102) u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2536 113),Z6615,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R Z7207 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z719,Z5058,Z719,Z719⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5943 u116 116),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2781,(R Z6776 u116 116),Z2781,Z2781⟩,⟨Z3639,(R Z7410 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z973,(R Z5218 u112 112),Z973,Z973⟩,⟨Z2119,Z6135,Z2119,Z2119⟩,⟨(R Z2990 u26 26),Z6913,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3854,(R Z7566 u88 88),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R Z7648 u92 92),(R u1 Z5 1)⟩,⟨Z978,(R Z5238 u102 102),Z978,Z978⟩,⟨Z2130,Z6147,Z2130,Z2130⟩,⟨Z2997,(R Z6934 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z213 1),Z4360,Z7838,(R u1 Z213 1)⟩,⟨(R u22 Z1197 22),(R Z5490 u112 112),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2345 u111 111),(R Z6375 u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u94 Z3212 94),Z7051,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4917 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1530 94),Z5735,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2542 49),Z6631,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R Z7213 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z5066,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1879,Z5959,Z1879,Z1879⟩,⟨(R (R Z2803 u86 86) u102 102),Z6789,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3661,Z7444,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4054,(R Z7677 u92 92),(R u65 Z30 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z5263,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R u108 Z2164 108),Z6202,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3025 63),Z6970,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4500 u112 112),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u90 Z1323 90),(R Z5599 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2363,Z6426,Z2363,Z2363⟩,⟨(R u63 Z3238 63),(R (R Z7115 u92 92) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z593,Z4955,Z593,Z593⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5799 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2593 u116 116),(R Z6703 u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3467,Z7266,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z762 15),(R Z5118 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1932,(R Z6018 u116 116),Z1932,Z1932⟩,⟨Z2871,(R Z6823 u92 92),Z2871,Z2871⟩,⟨Z3704,(R Z7499 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4140,Z7755,(R u65 Z63 65)⟩,⟨(R u22 Z1077 22),Z5300,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2212 u44 44),Z6242,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3092 u44 44),(R Z7006 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4612 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1388 u92 92),(R Z5647 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6534,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7156,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4998 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R Z5847 u112 112),Z1712,Z1712⟩,⟨Z2658,Z6730,Z2658,Z2658⟩,⟨Z3555,Z7289,Z3555,Z3555⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5158 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1950,(R Z6054 u92 92),Z1950,Z1950⟩,⟨(R Z2909 u88 88),Z6870,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3759,(R Z7529 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4226,Z7804,(R u65 Z118 65)⟩,⟨Z1153,Z5442,Z1153,Z1153⟩,⟨(R (R u108 Z2291 108) u112 112),Z6314,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3162 127),Z7025,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4710 u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1416 u26 26),(R Z5694 u112 112),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2525 113),Z6579,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R Z7188 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,Z5040,Z702,Z702⟩,⟨(R Z1815 u100 100),(R Z5870 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),Z6755,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R Z7392 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z952,(R Z5187 u112 112),Z952,Z952⟩,⟨(R u103 (R u72 Z2066 72) 103),Z6098,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨(R u113 Z2956 113),(R Z6898 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3826,(R Z7550 u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7653 u92 92),(R u1 Z18 1)⟩,⟨Z982,Z5244,Z982,Z982⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨(R u90 Z3004 90),(R Z6943 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4436 u102 102),Z7842,(R u65 Z237 65)⟩,⟨(R Z1257 u26 26),(R Z5503 u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2350,(R Z6387 u88 88),Z2350,Z2350⟩,⟨Z3217,(R (R Z7083 u88 88) u92 92),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z555 79),Z4922,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5740,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2546 49),Z6650,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R Z7234 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),Z5070,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1896,Z5970,Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R (R Z6794 u88 88) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,Z7459,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,Z4080,(R (R Z7686 u92 92) u116 116),Z35⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z5267,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2168,Z6210,Z2168,Z2168⟩,⟨(R u127 Z3049 127),(R Z6976 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u88 88),Z4536,(R (R u72 (R Z400 u71 71) 72) u88 88),(R (R u72 (R Z400 u71 71) 72) u88 88)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5605,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2367,Z6446,Z2367,Z2367⟩,⟨(R u63 Z3244 63),Z7131,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4964,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1630 u30 30),(R (R Z5803 u102 102) u112 112),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2597 49),Z6713,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,Z7271,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z785 79),Z5125,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1936,Z6026,Z1936,Z1936⟩,⟨Z2878,Z6839,Z2878,Z2878⟩,⟨Z3722,(R (R Z7505 u88 88) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4172,Z7764,(R u65 Z67 65)⟩,⟨(R u22 Z1083 22),(R Z5307 u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 Z2219 108),Z6266,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3109 108),Z7010,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4658 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z5651,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6546,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7167 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5003 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1758,Z5851,Z1758,Z1758⟩,⟨(R u36 Z2666 36),Z6735,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3575,(R Z7307 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u90 Z904 90),(R Z5163 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u103 Z2015 103),Z6067,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2917 49),(R Z6878 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3763,(R Z7535 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R Z4240 u112 112),Z7817,Z141⟩,⟨(R (R Z1176 u71 71) u88 88),(R Z5455 u102 102),(R (R Z1176 u71 71) u88 88),(R (R Z1176 u71 71) u88 88)⟩,⟨Z2295,(R Z6338 u116 116),Z2295,Z2295⟩,⟨Z3177,Z7033,Z3177,Z3177⟩⟩,⟨⟨Z498,(R Z4718 u112 112),Z498,Z498⟩,⟨(R Z1469 u30 30),(R Z5703 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2529 113),(R Z6591 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7195,Z3320,Z3320⟩⟩,⟨⟨Z710,Z5049,Z710,Z710⟩,⟨(R u36 Z1824 36),Z5879,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u22 Z2757 22),Z6760,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3618,(R (R Z7399 u88 88) u92 92),Z3618,Z3618⟩⟩,⟨⟨Z965,Z5191,Z965,Z965⟩,⟨Z2107,Z6110,Z2107,Z2107⟩,⟨Z2966,(R Z6903 u88 88),Z2966,Z2966⟩,⟨Z3830,(R Z7555 u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R (R Z7664 u92 92) u116 116),(R u65 Z22 65)⟩,⟨Z986,Z5251,Z986,Z986⟩,⟨Z2144,(R Z6178 u88 88),Z2144,Z2144⟩,⟨Z3008,(R Z6949 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z247,(R Z4456 u112 112),(R Z7852 u116 116),Z247⟩,⟨(R u90 Z1264 90),Z5507,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2355,(R Z6395 u88 88),Z2355,Z2355⟩,⟨(R u94 Z3221 94),(R Z7088 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z565,(R Z4928 u102 102),Z565,Z565⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5747 u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2550 49),(R Z6663 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3436,Z7251,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z743 79),Z5091,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),Z5990,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 (R u103 Z2840 103) 127),(R Z6800 u88 88),(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩,⟨Z3677,Z7484,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4108 u112 112),(R Z7738 u116 116),(R u1 Z39 1)⟩,⟨Z1063,(R Z5282 u102 102),Z1063,Z1063⟩,⟨(R u108 Z2174 108),(R Z6222 u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3057 127),(R Z6981 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4544,Z406,Z406⟩,⟨Z1343,(R Z5622 u102 102),Z1343,Z1343⟩,⟨Z2373,(R Z6462 u92 92),Z2373,Z2373⟩,⟨(R u127 Z3250 127),Z7139,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4982 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5811 u102 102) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6721,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3503,Z7276,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z790 79),Z5136,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1940,Z6034,Z1940,Z1940⟩,⟨Z2883,Z6849,Z2883,Z2883⟩,⟨Z3741,(R (R Z7510 u88 88) u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4184,Z7768,(R u65 Z71 65)⟩,⟨(R u22 Z1092 22),Z5311,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2230,Z6286,Z2230,Z2230⟩,⟨(R u63 Z3126 63),Z7015,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨Z1402,(R Z5659 u112 112),Z1402,Z1402⟩,⟨(R Z2477 u44 44),(R Z6558 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3271 63),(R Z7171 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z671,Z5010,Z671,Z671⟩,⟨(R Z1762 u100 100),(R Z5858 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6745 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,(R Z7313 u88 88),Z3585,Z3585⟩⟩,⟨⟨Z938,Z5175,Z938,Z938⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u111 111),Z6075,(R (R u103 (R Z2028 u71 71) 103) u111 111),(R (R u103 (R Z2028 u71 71) 103) u111 111)⟩,⟨(R u49 Z2932 49),Z6883,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3773,(R Z7539 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4248,Z7822,(R u72 Z172 72)⟩,⟨(R u22 Z1183 22),(R Z5460 u112 112),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2326,(R (R Z6354 u88 88) u92 92),Z2326,Z2326⟩,⟨(R Z3199 u30 30),(R Z7039 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z507,Z4732,Z507,Z507⟩,⟨(R u94 Z1479 94),Z5707,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2533 113),Z6603,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R (R Z7203 u88 88) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z715,Z5054,Z715,Z715⟩,⟨(R u36 Z1831 36),Z5915,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u22 Z2769 22),(R Z6765 u88 88),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3633,(R Z7407 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z970,Z5211,Z970,Z970⟩,⟨Z2112,(R Z6122 u92 92),Z2112,Z2112⟩,⟨(R Z2987 u26 26),Z6909,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3847,(R Z7563 u88 88),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R Z7671 u92 92),(R u65 Z26 65)⟩,⟨Z990,Z5257,Z990,Z990⟩,⟨Z2154,Z6194,Z2154,Z2154⟩,⟨Z3012,(R Z6955 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u72 Z275 72),Z4472,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5594 u112 112),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2359,Z6410,Z2359,Z2359⟩,⟨(R u63 Z3232 63),(R Z7093 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z579,Z4935,Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5751,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),Z6694,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3452,Z7259,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z752 79),Z5100,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1928,Z5999,Z1928,Z1928⟩,⟨(R u127 (R u103 Z2849 103) 127),(R Z6805 u88 88),(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩,⟨Z3697,(R Z7491 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4120,Z7746,(R u1 Z43 1)⟩,⟨(R Z1071 u86 86),Z5295,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2178 108),Z6230,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3071,Z6997,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z421 1),(R Z4604 u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1367,Z5637,Z1367,Z1367⟩,⟨Z2393,(R Z6479 u92 92),Z2393,Z2393⟩,⟨(R u127 Z3256 127),Z7150,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4989,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5815 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2645 u116 116),Z6725,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3528,Z7281,Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5144 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,Z6043,Z1944,Z1944⟩,⟨Z2899,Z6862,Z2899,Z2899⟩,⟨Z3746,(R Z7524 u88 88),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4202,(R Z7791 u116 116),(R u1 Z92 1)⟩,⟨Z1129,Z5436,Z1129,Z1129⟩,⟨(R u108 Z2278 108),Z6298,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3151 127),Z7020,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4694 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1412,(R Z5677 u102 102),Z1412,Z1412⟩,⟨(R u49 Z2511 49),Z6566,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),Z7181,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z5027 u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u36 Z1774 36),(R Z5865 u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2732 113),Z6749,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3593,(R Z7318 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z948,(R Z5183 u112 112),Z948,Z948⟩,⟨(R u36 Z2042 36),Z6086,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2947 113),Z6893,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3797,(R Z7545 u88 88),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4336 u102 102),(R Z7830 u116 116),(R u72 Z184 72)⟩,⟨Z1189,(R Z5474 u102 102),Z1189,Z1189⟩,⟨Z2338,(R Z6367 u88 88),Z2338,Z2338⟩,⟨(R Z3203 u30 30),Z7046,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),Z4909,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R Z5722 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R Z6619 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7208 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),Z5060,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5947,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2790,Z6777,Z2790,Z2790⟩,⟨Z3641,(R Z7424 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z974,Z5219,Z974,Z974⟩,⟨Z2121,Z6138,Z2121,Z2121⟩,⟨(R Z2991 u26 26),(R Z6914 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3858,(R Z7643 u92 92),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R (R Z7649 u92 92) u116 116),(R u1 Z6 1)⟩,⟨Z979,Z5240,Z979,Z979⟩,⟨Z2133,Z6154,Z2133,Z2133⟩,⟨(R u90 Z3001 90),Z6936,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z225 65),Z4364,Z7839,(R u65 Z225 65)⟩,⟨Z1200,Z5491,Z1200,Z1200⟩,⟨(R Z2347 u111 111),(R Z6378 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u94 Z3213 94),Z7052,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z545 79),Z4918,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5736,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2543 49),Z6639,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R Z7214 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z734 15),Z5067,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1892 u39 39),Z5962,(R Z1892 u39 39),(R Z1892 u39 39)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6790 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3663,(R Z7450 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4064,(R (R Z7682 u92 92) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5264 u112 112),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u108 Z2165 108),Z6203,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3036 63),(R Z6972 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u72 Z392 72),Z4512,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u90 Z1324 90),Z5601,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2364,Z6434,Z2364,Z2364⟩,⟨(R u63 Z3239 63),(R Z7116 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4959,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1606,(R Z5800 u102 102),Z1606,Z1606⟩,⟨Z2594,(R Z6707 u116 116),Z2594,Z2594⟩,⟨Z3488,Z7268,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z764 15),Z5120,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1933,(R Z6019 u116 116),Z1933,Z1933⟩,⟨Z2872,(R Z6825 u92 92),Z2872,Z2872⟩,⟨Z3706,(R (R Z7502 u88 88) u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4144,(R Z7756 u116 116),(R u65 Z64 65)⟩,⟨(R u22 Z1079 22),(R Z5303 u112 112),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2214 u44 44),(R Z6246 u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),Z7007,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4616 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1389 u92 92),(R Z5648 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2399 u102 102),Z6535,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3264,Z7159,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z648 79),Z4999,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1723 36),(R Z5848 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2661 36),Z6731,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3560,(R Z7290 u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u103 Z2004 103),Z6062,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6871 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3760,(R Z7530 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4232,Z7806,(R u65 Z128 65)⟩,⟨Z1154,Z5443,Z1154,Z1154⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6323,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3163 127),Z7026,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4712 u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1418 u26 26),Z5697,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2526 113),Z6586,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R Z7190 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z705 94),Z5041,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u36 Z1819 36),(R Z5871 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2745 113),Z6756,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,Z7393,Z3615,Z3615⟩⟩,⟨⟨Z960,(R Z5188 u112 112),Z960,Z960⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6899,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3827,(R Z7551 u88 88),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7656 u92 92),(R u65 Z19 65)⟩,⟨Z983,Z5245,Z983,Z983⟩,⟨Z2141,Z6163,Z2141,Z2141⟩,⟨Z3005,Z6944,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z238 65),Z4444,(R Z7849 u116 116),(R u65 Z238 65)⟩,⟨(R Z1259 u26 26),(R Z5504 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,(R (R Z6390 u88 88) u116 116),Z2351,Z2351⟩,⟨(R u94 Z3218 94),(R Z7085 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4924,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5743 u112 112),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2547 49),Z6658,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R Z7235 u92 92) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z738 15),Z5071,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1897 u39 39),(R Z5974 u88 88),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u63 Z2821 63),(R Z6796 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3670,Z7460,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4086 u102 102),(R Z7687 u92 92),(R u1 Z36 1)⟩,⟨Z1023,(R Z5278 u102 102),Z1023,Z1023⟩,⟨Z2169,Z6211,Z2169,Z2169⟩,⟨(R u127 Z3050 127),(R Z6978 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u88 88),(R Z4538 u112 112),(R (R u72 (R Z402 u71 71) 72) u88 88),(R (R u72 (R Z402 u71 71) 72) u88 88)⟩,⟨(R u90 Z1334 90),Z5606,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2368,(R Z6454 u92 92),Z2368,Z2368⟩,⟨(R u63 Z3247 63),Z7133,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4965,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1631,(R (R Z5807 u102 102) u112 112),Z1631,Z1631⟩,⟨(R u49 Z2598 49),Z6714,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z7272,Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5126,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1937,Z6027,Z1937,Z1937⟩,⟨Z2880,Z6841,Z2880,Z2880⟩,⟨Z3733,(R (R Z7506 u88 88) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4174 u112 112),Z7765,(R u65 Z68 65)⟩,⟨(R u22 Z1086 22),(R Z5308 u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 Z2223 108),Z6271,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7012,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4659 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,Z5652,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6547,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z7168,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5005,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5852,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u36 Z2667 36),Z6738,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3578,(R (R Z7308 u88 88) u92 92),Z3578,Z3578⟩⟩,⟨⟨(R u90 Z905 90),(R Z5164 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6070,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u49 Z2920 49),Z6879,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3764,(R (R Z7536 u88 88) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4242,Z7819,(R u36 Z150 36)⟩,⟨(R (R Z1179 u71 71) u88 88),Z5457,(R (R Z1179 u71 71) u88 88),(R (R Z1179 u71 71) u88 88)⟩,⟨Z2300,(R Z6339 u116 116),Z2300,Z2300⟩,⟨Z3182,(R Z7034 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z499 90),(R Z4720 u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1470 u30 30),(R Z5704 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2530 113),Z6594,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,Z7196,Z3323,Z3323⟩⟩,⟨⟨(R u94 Z711 94),(R Z5051 u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u36 Z1825 36),Z5883,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u22 Z2762 22),(R Z6761 u116 116),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3619,(R Z7401 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z966,Z5192,Z966,Z966⟩,⟨Z2108,(R Z6114 u88 88),Z2108,Z2108⟩,⟨Z2976,(R Z6905 u92 92),Z2976,Z2976⟩,⟨Z3831,(R Z7556 u88 88),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R Z7665 u92 92),(R u65 Z23 65)⟩,⟨Z987,(R Z5254 u112 112),Z987,Z987⟩,⟨Z2145,(R Z6179 u88 88),Z2145,Z2145⟩,⟨(R u90 Z3009 90),(R Z6951 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z256,Z4460,Z256,Z256⟩,⟨(R u90 Z1265 90),Z5508,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2356,(R Z6398 u88 88),Z2356,Z2356⟩,⟨(R u94 Z3222 94),(R Z7089 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z567,Z4930,Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5748 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6666,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,Z7253,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z745 79),(R Z5093 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1925,Z5991,Z1925,Z1925⟩,⟨(R u127 Z2841 127),(R Z6802 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3679,(R Z7486 u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4112,Z7739,(R u1 Z40 1)⟩,⟨Z1064,(R Z5283 u102 102),Z1064,Z1064⟩,⟨(R u108 Z2175 108),(R Z6223 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3061 127),Z6992,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4548,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1362,(R Z5623 u102 102),Z1362,Z1362⟩,⟨Z2380,(R Z6466 u92 92),Z2380,Z2380⟩,⟨(R u127 Z3252 127),Z7141,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4984,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5812 u102 102) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6722,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,Z7277,Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),Z5137,(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨Z1941,Z6035,Z1941,Z1941⟩,⟨Z2884,(R Z6853 u116 116),Z2884,Z2884⟩,⟨Z3742,(R (R Z7511 u88 88) u92 92),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z88,Z4188,(R Z7779 u116 116),Z88⟩,⟨(R u22 Z1095 22),Z5312,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2241 u111 111),Z6290,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3127 63),Z7016,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z460,(R Z4678 u112 112),Z460,Z460⟩,⟨Z1403,Z5660,Z1403,Z1403⟩,⟨Z2478,(R Z6559 u116 116),Z2478,Z2478⟩,⟨(R u63 Z3272 63),Z7172,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z689,(R Z5022 u102 102),Z689,Z689⟩,⟨(R Z1763 u102 102),(R Z5859 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2719 49),Z6746,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3587,(R Z7314 u88 88),Z3587,Z3587⟩⟩,⟨⟨Z939,Z5177,Z939,Z939⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u111 111),Z6078,(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R u103 (R Z2029 u71 71) 103) u111 111)⟩,⟨(R u113 Z2940 113),Z6884,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3774,(R Z7542 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4252,(R Z7827 u116 116),(R u72 Z173 72)⟩,⟨(R u22 Z1184 22),Z5461,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2327,(R Z6362 u88 88),Z2327,Z2327⟩,⟨(R Z3200 u30 30),Z7043,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z512,Z4904,Z512,Z512⟩,⟨(R u94 Z1480 94),(R Z5718 u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2534 113),Z6606,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z7205 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u94 Z716 94),Z5055,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u36 Z1834 36),Z5931,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u22 Z2773 22),(R Z6767 u92 92),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3635,(R (R Z7408 u88 88) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z971,(R Z5213 u102 102),Z971,Z971⟩,⟨Z2113,Z6130,Z2113,Z2113⟩,⟨(R Z2988 u26 26),Z6910,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3848,(R (R Z7564 u88 88) u116 116),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R Z7672 u92 92),(R u65 Z27 65)⟩,⟨Z995,(R Z5259 u102 102),Z995,Z995⟩,⟨Z2155,Z6195,Z2155,Z2155⟩,⟨Z3018,(R (R Z6956 u88 88) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z284 72),(R Z4480 u102 102),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5595,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2360,Z6411,Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R Z7094 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4936,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5752,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),Z6695,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3454,(R Z7262 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u111 111),Z5101,(R (R u79 (R Z757 u71 71) 79) u111 111),(R (R u79 (R Z757 u71 71) 79) u111 111)⟩,⟨Z1929,Z6006,Z1929,Z1929⟩,⟨(R u127 Z2850 127),Z6814,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,(R Z7492 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4122,Z7747,(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),Z5296,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2182,Z6231,Z2182,Z2182⟩,⟨Z3075,(R Z6998 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4606 u102 102) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,(R Z5639 u112 112),Z1381,Z1381⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6482 u92 92) u116 116),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3257 127),Z7152,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4991,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5816 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,Z6727,Z2652,Z2652⟩,⟨Z3531,Z7282,Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5145,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1945,(R Z6046 u88 88),Z1945,Z1945⟩,⟨(R Z2906 u116 116),Z6865,(R Z2906 u116 116),(R Z2906 u116 116)⟩,⟨Z3747,(R Z7525 u88 88),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4204,Z7793,(R u1 Z104 1)⟩,⟨Z1130,(R Z5439 u112 112),Z1130,Z1130⟩,⟨(R u108 Z2284 108),(R Z6302 u92 92),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3152 127),Z7021,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4696 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1413,(R Z5678 u102 102),Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z6567,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z7184,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z5028 u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1791 u39 39),Z5867,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2733 113),(R Z6750 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,(R Z7319 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z949,Z5184,Z949,Z949⟩,⟨Z2044,Z6087,Z2044,Z2044⟩,⟨(R u113 Z2952 113),Z6894,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3810,(R Z7546 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4348,(R Z7831 u116 116),(R Z191 u100 100)⟩,⟨Z1191,(R (R Z5477 u102 102) u112 112),Z1191,Z1191⟩,⟨(R Z2342 u111 111),(R Z6370 u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3208,Z7047,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z531 15),Z4910,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R Z5723 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z6622,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z7209 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),Z5061,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5954,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R Z2800 u102 102),(R Z6779 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3647,(R Z7425 u92 92),Z3647,Z3647⟩⟩,⟨⟨Z975,Z5220,Z975,Z975⟩,⟨Z2122,Z6139,Z2122,Z2122⟩,⟨Z2992,Z6915,Z2992,Z2992⟩,⟨Z3860,(R Z7644 u92 92),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30992 ok30992)
