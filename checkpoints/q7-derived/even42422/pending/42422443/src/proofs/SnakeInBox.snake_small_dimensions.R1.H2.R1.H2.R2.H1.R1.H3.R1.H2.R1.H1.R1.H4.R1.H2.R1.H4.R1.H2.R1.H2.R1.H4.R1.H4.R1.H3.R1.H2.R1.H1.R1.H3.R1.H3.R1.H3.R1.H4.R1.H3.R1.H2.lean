import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s22174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6198790635077291409424) (lf 57349) (lf 57349)) (node (lf 1269903) (lf 1062930883168428052) (lf 1269903) (lf 1269903)) (node (lf 51132727140421) (lf 936825693676109836) (lf 51132727140421) (lf 51132727140421)) (lf 8255135803)) (node (node (lf 84122371432581) (lf 102265050841116) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920724719606218145800) (lf 114355585286192) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 64327135158341) (lf 8117450188125295378468) (lf 64327135158341) (lf 64327135158341)) (lf 3473693)) (node (node (lf 114908697059469) (lf 16107044940) (lf 114908697059469) (lf 114908697059469)) (node (lf 12550856883) (lf 1062958370959122502) (lf 12550856883) (lf 12550856883)) (node (lf 121510666338460) (lf 990907372917112880) (lf 121510666338460) (lf 121510666338460)) (lf 3490139)) (node (node (lf 1253401) (lf 860268902083624972) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 7674593206973476683784) (lf 516143) (lf 516143)) (lf 16040943819) (lf 13087473688))) (node (node (node (lf 1597579) (lf 7822284257551779889168) (lf 1597579) (lf 1597579)) (node (lf 10805813393) (lf 1004411579561197604) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967755) (lf 8707854071681992327180) (lf 131405666967755) (lf 131405666967755)) (lf 139105067180253)) (node (node (lf 13624270987) (lf 102265856147496) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 1004411580500721714) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990909030104334484) (lf 91263223595046) (lf 990909030104334484) (lf 990909030104334484)) (lf 3457325)) (node (node (lf 5570207763) (lf 138554572243056) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 1004418179583852624) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892581) (lf 8707854102468317904964) (lf 1892581) (lf 1892581)) (lf 3482023)) (node (node (lf 6107389979) (lf 891817738975625228) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 1062924286098276360) (lf 1614019) (lf 1614019)) (lf 138554573168874) (lf 963877533915988008))) (node (node (node (lf 11074084997) (lf 6715371531134182948888) (lf 11074084997) (lf 11074084997)) (node (lf 6778331173) (lf 860280998456541222) (lf 6778331173) (lf 6778331173)) (node (lf 7583965261) (lf 945837291111645204) (lf 7583965261) (lf 7583965261)) (lf 1958079)) (node (node (lf 702640716170477700) (lf 7822239238048180518958) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 120952655151160) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357961242) (lf 7231925411090868355114) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440955)) (node (node (lf 46731190509587) (lf 738665112055087112) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511056563710617518104) (lf 120954064461916) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 1876069) (lf 3506559)) (node (node (lf 10478164982626875818004) (lf 1062972117002059788) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127008023109831) (lf 891787500795248648) (lf 127008023109831) (lf 127008023109831)) (lf 8855513644349823500462) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 7822239225953552613400) (lf 13355786375) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 93464864161834) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020455122562727954) (lf 8707628904894762926116) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3408145)) (node (node (lf 13892706443) (lf 117660227125306) (lf 13892706443) (lf 13892706443)) (node (lf 35737416622097) (lf 1062957277017636932) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133398294605) (lf 891820483057057840) (lf 51133398294605) (lf 51133398294605)) (lf 3162439)) (node (node (lf 14295474325) (lf 909801897895477256) (lf 14295474325) (lf 14295474325)) (node (lf 9224227823600260169882) (lf 8707529810309797806088) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1892519) (lf 864780748316999696)) (node (node (lf 14832345237) (lf 105013293023252) (lf 14832345237) (lf 14832345237)) (node (lf 129206509461643) (lf 738667308461096972) (lf 129206509461643) (lf 129206509461643)) (lf 7718199347) (lf 13825761358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 684626313297985552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 860278799299035172) (lf 1564823) (lf 1564823)) (node (lf 51132727140365) (lf 882782497342423052) (lf 51132727140365) (lf 51132727140365)) (lf 16980598971)) (node (node (lf 684626317392527492) (lf 116558702215196) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11342766217) (lf 122609640030256) (lf 11342766217) (lf 11342766217)) (node (lf 51132995510293) (lf 8707755005684329529380) (lf 51132995510293) (lf 51132995510293)) (lf 3473695)) (node (node (lf 114909770817677) (lf 119860592590926) (lf 114909770817677) (lf 114909770817677)) (node (lf 16308920467) (lf 936859779543466058) (lf 16308920467) (lf 16308920467)) (node (lf 138553297895580) (lf 120954064437296) (lf 138553297895580) (lf 138553297895580)) (lf 3293533)) (node (node (lf 10330428900450345598984) (lf 738667311078342668) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564847) (lf 6567806576947399835656) (lf 1564847) (lf 1564847)) (lf 15772246187) (lf 819744752848519196))) (node (node (node (lf 1089541) (lf 927820693310636048) (lf 1089541) (lf 1089541)) (node (lf 12953329809) (lf 936838888822538276) (lf 12953329809) (lf 12953329809)) (node (lf 113813078204559) (lf 747678905225494548) (lf 113813078204559) (lf 113813078204559)) (lf 139105000063196)) (node (node (lf 7453250302387237781643) (lf 8855301938875533361192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2885984269) (lf 990896933328093234) (lf 2885984269) (lf 2885984269)) (node (lf 14430134471) (lf 91267250126886) (lf 14430134471) (lf 14430134471)) (lf 3162419)) (node (node (lf 10134659219) (lf 107764958093380) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 122609506091088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 8707854105766852788298) (lf 1876131) (lf 1876131)) (lf 3277173)) (node (node (lf 12550627475) (lf 909804096918732812) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 882780298319167496) (lf 1613893) (lf 1613893)) (lf 7584211023) (lf 819750800632234030))) (node (node (node (lf 13221601413) (lf 7822176175558769311768) (lf 13221601413) (lf 13221601413)) (node (lf 1026913085091496068) (lf 105014500982822) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12396716465226540220432) (lf 8707745989688981749780) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8657969217)) (node (node (lf 85771571798148) (lf 116559910174766) (lf 85771571798148) (lf 85771571798148)) (node (lf 131403384938639) (lf 14966227000) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139091) (lf 7674728333653995716650) (lf 138003542139091) (lf 138003542139091)) (lf 3408193)) (node (node (lf 10182981044251920580612) (lf 74773166424072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 6124949611188743929864) (lf 32439015923739) (lf 32439015923739)) (lf 7852564549) (lf 105564055560256)) (node (node (lf 86322065875085) (lf 860277698713649172) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575395639430) (lf 8707800026287440527368) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13577312605488510795824) (lf 12483584058))) (node (node (node (lf 13355901063) (lf 105563317338136) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 105014769909802) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 891802890870849572) (lf 133605361377491) (lf 133605361377491)) (lf 3178773)) (node (node (lf 1187857) (lf 113262583201856) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 107759924928580) (lf 3288670225) (lf 3288670225)) (node (lf 51133398229021) (lf 990899676335603760) (lf 51133398229021) (lf 51133398229021)) (lf 3260747)) (node (node (lf 5838675991) (lf 945860934235734024) (lf 5838675991) (lf 5838675991)) (node (lf 1532061) (lf 738665108900970504) (lf 1532061) (lf 1532061)) (lf 1974503) (lf 10939924496)) (node (node (lf 270351) (lf 1004410478975811604) (lf 270351) (lf 270351)) (node (lf 1053962173196812426) (lf 8707601870102859120652) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 137455262646450) (lf 14227767363)))) (node (node (node (node (lf 1335429) (lf 756683907336044560) (lf 1335429) (lf 1335429)) (node (lf 8191210140627507527822) (lf 122606552743972) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551661581) (lf 7674728317161321299980) (lf 59928551661581) (lf 59928551661581)) (lf 16846250171)) (node (node (lf 756688309946753156) (lf 138548935098396) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3959808043) (lf 129755190755376) (lf 3959808043) (lf 3959808043)) (node (lf 14295916741) (lf 990882085760368676) (lf 14295916741) (lf 14295916741)) (lf 3260709)) (node (node (lf 936828446616682632) (lf 119860995244116) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466533) (lf 990902975072010314) (lf 1466533) (lf 1466533)) (node (lf 778319) (lf 107759924707384) (lf 778319) (lf 778319)) (lf 3309923)) (node (node (lf 88520954912905) (lf 860280996711710732) (lf 88520954912905) (lf 88520954912905)) (node (lf 11806492703664705503264) (lf 765686711228645384) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 8389533805) (lf 864780749122306076))) (node (node (node (lf 4630585349) (lf 8855391997673941401616) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 990896932388569124) (lf 319523) (lf 319523)) (node (lf 8781650092566125265038) (lf 882786895388868628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1056863)) (node (node (lf 1946296333) (lf 113260972589096) (lf 1946296333) (lf 1946296333)) (node (lf 7315267621) (lf 107764957872184) (lf 7315267621) (lf 7315267621)) (node (lf 999917328870719638) (lf 801734195516145706) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326259)) (node (node (lf 12013723795) (lf 12818743391) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 1062964973599031378) (lf 855784546461073558) (lf 855784546461073558)) (lf 1892515) (lf 3449251)) (node (node (lf 14698373275) (lf 945860934504169484) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115943859833552900) (lf 7305793433487435923464) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16175194343) (lf 11678277678))) (node (node (node (lf 7231862348606289805445) (lf 9297915701458217795608) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88858040197222780681601030) (lf 1062954526560845862) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131955422773392) (lf 747687701855387684) (lf 131955422773392) (lf 131955422773392)) (lf 3260675)) (node (node (lf 3154239499) (lf 105565330604086) (lf 3154239499) (lf 3154239499)) (node (lf 1071961176664227982) (lf 1004413780731969604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 936846584397054000) (lf 138003407855819) (lf 138003407855819)) (lf 3522881)) (node (node (lf 10268876947) (lf 122604673761288) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751532957843482) (lf 630578718380752904) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1876165) (lf 734172510832263184)) (node (node (lf 14832345243) (lf 1004393986301149204) (lf 14832345243) (lf 14832345243)) (node (lf 5436399625) (lf 990866692597579784) (lf 5436399625) (lf 5436399625)) (lf 16175194349) (lf 13087801408))) (node (node (node (lf 1677795333) (lf 1134990677303197720) (lf 1677795333) (lf 1677795333)) (node (lf 22542605918217) (lf 14965735472) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206034056162730178) (lf 1062939679261065252) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3326229)) (node (node (lf 44531361882121) (lf 131954281152576) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703057) (lf 1004413780866187334) (lf 7583703057) (lf 7583703057)) (node (lf 68725718556701) (lf 1062958370958917680) (lf 68725718556701) (lf 68725718556701)) (lf 3211601)) (node (node (lf 12282175639) (lf 990866691188293640) (lf 12282175639) (lf 12282175639)) (node (lf 2072769) (lf 8117306057544056471560) (lf 2072769) (lf 2072769)) (lf 1974441) (lf 1135014318145765392)) (node (node (lf 778263) (lf 909808494965243924) (lf 778263) (lf 778263)) (node (lf 59928820162635) (lf 765688905688498188) (lf 59928820162635) (lf 59928820162635)) (lf 1675403390463279188) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 95667175669776) (lf 1335431) (lf 1335431)) (node (lf 2214797329) (lf 882795693293994020) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 7674755338759085572108) (lf 1695823) (lf 1695823)) (lf 68727329366109)) (node (node (lf 10403029131) (lf 819747496258879528) (lf 10403029131) (lf 10403029131)) (node (lf 837765199679471754) (lf 7785406512) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 117112149942421) (lf 765703199876530214) (lf 117112149942421) (lf 117112149942421)) (lf 3211559)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (node (lf 11946721428) (lf 111058459811914) (lf 11946721428) (lf 11946721428)) (node (lf 942181) (lf 7674755369545411149892) (lf 942181) (lf 942181)) (lf 3375473)) (node (node (lf 720660063086346376) (lf 1004400582834143244) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 891787497708060680) (lf 565315) (lf 565315)) (lf 139104396091621) (lf 878297596123529256))) (node (node (node (lf 4630683653) (lf 9298239956233342550032) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 1062939679261450276) (lf 1400995) (lf 1400995)) (node (lf 62127843434573) (lf 990873288056373268) (lf 62127843434573) (lf 62127843434573)) (lf 2056431)) (node (node (lf 5167620109) (lf 119858042454056) (lf 5167620109) (lf 5167620109)) (node (lf 1351139265060569100) (lf 122608834625592) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 1745049) (lf 936842186350526506) (lf 1745049) (lf 1745049)) (lf 3211577)) (node (node (lf 14161436819) (lf 860268901815189512) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 122609640308818) (lf 35737953558569) (lf 35737953558569)) (lf 1990851) (lf 3416479)) (node (node (lf 51129505521685) (lf 990868890211549196) (lf 51129505521685) (lf 51129505521685)) (node (lf 1026937276495052932) (lf 8117450172732132589576) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040943791) (lf 837769597188259894))) (node (node (node (lf 4765048839) (lf 8855220865286147522584) (lf 4765048839) (lf 4765048839)) (node (lf 100616656707719) (lf 122606687518758) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 765702100364902436) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 9731956871) (lf 131953610063926) (lf 9731956871) (lf 9731956871)) (node (lf 3288719377) (lf 945863680263340100) (lf 3288719377) (lf 3288719377)) (node (lf 9224371956933029675162) (lf 114354578456624) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227973)) (node (node (lf 117108525703317) (lf 891817738707189768) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550758555) (lf 6272559592575707807752) (lf 12550758555) (lf 12550758555)) (lf 15369543845) (lf 819744752043212816)) (node (node (lf 10805813389) (lf 105013292957716) (lf 10805813389) (lf 10805813389)) (node (lf 99740291233316286277107722) (lf 8707529812508821061644) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 132507124990160) (lf 1335372))) (node (node (node (lf 2751668233) (lf 9298239960631389061144) (lf 2751668233) (lf 2751668233)) (node (lf 31339370061861) (lf 108864469516336) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056095482002) (lf 936838887815708708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3490073)) (node (node (lf 82209907429036952849072140) (lf 1080977167783411788) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1466419) (lf 990900782491205702) (lf 1466419) (lf 1466419)) (node (lf 12839492372788973043740) (lf 945870276460675120) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3293523)) (node (node (lf 12282159239) (lf 1062972116733624328) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 747672308155727880) (lf 1564735) (lf 1564735)) (lf 16040960235) (lf 878301993096364056)) (node (node (lf 1319055) (lf 945837291984273428) (lf 1319055) (lf 1319055)) (node (lf 42336231399437) (lf 76969572433932) (lf 42336231399437) (lf 42336231399437)) (lf 7986667575) (lf 16107462768))))) (node (node (node (node (node (lf 90117) (lf 6420151563962208682000) (lf 90117) (lf 90117)) (node (lf 1564827) (lf 1062972117538930708) (lf 1564827) (lf 1564827)) (node (lf 59928820162629) (lf 990868890009862156) (lf 59928820162629) (lf 59928820162629)) (lf 16980599027)) (node (node (lf 92918464454789) (lf 105563585773596) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920724719606218129416) (lf 122609505796144) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 46734814781461) (lf 8707745998485074772004) (lf 46734814781461) (lf 46734814781461)) (lf 3490077)) (node (node (lf 114908697059465) (lf 16912449612) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388627) (lf 1062972120894373958) (lf 12282388627) (lf 12282388627)) (node (lf 1135028616763703452) (lf 1062964968028782640) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3178845)) (node (node (lf 31337759285257) (lf 666609717040283660) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 8707610875103090622472) (lf 1581247) (lf 1581247)) (lf 16040943787) (lf 1080971123154092056))) (node (node (node (lf 1335443) (lf 105562780467216) (lf 1335443) (lf 1335443)) (node (lf 12953329821) (lf 909832139095752740) (lf 12953329821) (lf 12953329821)) (node (lf 131405666967751) (lf 1062926485658894348) (lf 131405666967751) (lf 131405666967751)) (lf 16980599021)) (node (node (lf 11476885643) (lf 864783492532666408) (lf 11476885643) (lf 11476885643)) (node (lf 3288686629) (lf 936846585403932722) (lf 3288686629) (lf 3288686629)) (node (lf 1761367) (lf 882796790993518630) (lf 1761367) (lf 1761367)) (lf 3359023)) (node (node (lf 3422740499) (lf 105012488036360) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 990906273606893648) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925349) (lf 1062957271984472132) (lf 1925349) (lf 1925349)) (lf 3506545)) (node (node (lf 10537361555) (lf 891789698409218060) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 74774575710216) (lf 1630403) (lf 1630403)) (lf 138554371817700) (lf 11275624488))) (node (node (node (lf 13221568645) (lf 7084306412609045069848) (lf 13221568645) (lf 13221568645)) (node (lf 10773348921001831055364) (lf 765703202493775910) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436448785) (lf 990873288056438804) (lf 5436448785) (lf 5436448785)) (lf 137454927200446)) (node (node (lf 79174300680324) (lf 105564793733166) (lf 79174300680324) (lf 79174300680324)) (node (lf 91277957943850287122137102) (lf 129749620613176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357895706) (lf 7305712387385840779306) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506491)) (node (node (lf 46731190542357) (lf 1004392885984198664) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405154423445192728) (lf 122610311397468) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 7852630117) (lf 89619861889040)) (node (node (lf 10478164982626875817996) (lf 105012756643852) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035945575865442498) (lf 7674755336560062316552) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1974385) (lf 13087719478))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 882810541734133802) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410953392339) (lf 801730896981262372) (lf 120410953392339) (lf 120410953392339)) (lf 3457297)) (node (node (lf 11745222791) (lf 131953878499386) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446959) (lf 1062957271447494724) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725718605909) (lf 909834881834975280) (lf 68725718605909) (lf 68725718605909)) (lf 3342663)) (node (node (lf 7822122132367603810436) (lf 1004413776705437704) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1581243) (lf 666607519426314248) (lf 1581243) (lf 1581243)) (lf 16040911047) (lf 878307490117713936)) (node (node (lf 14832345229) (lf 122605479067668) (lf 14832345229) (lf 14832345229)) (node (lf 1053962173398212802) (lf 7231862344203410636812) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846315731) (lf 13826023502)))) (node (node (node (node (lf 1106053) (lf 8855121781696298680336) (lf 1106053) (lf 1106053)) (node (lf 1826967) (lf 747687704472633380) (lf 1826967) (lf 1826967)) (node (lf 59928820162573) (lf 891789696731381772) (lf 59928820162573) (lf 59928820162573)) (lf 16846315739)) (node (node (lf 756683911430455428) (lf 117658213859356) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342749833) (lf 120959097602096) (lf 11342749833) (lf 11342749833)) (node (lf 64327672045589) (lf 8707800041680603316260) (lf 64327672045589) (lf 64327672045589)) (lf 3490079)) (node (node (lf 114909770817673) (lf 131955220676686) (lf 114909770817673) (lf 114909770817673)) (node (lf 102816619585683) (lf 1004417079669555274) (lf 102816619585683) (lf 102816619585683)) (node (lf 1826911) (lf 129750157590576) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 84122774184073) (lf 1004392886252634124) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 7674611221371986198536) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 878301993364799516))) (node (node (node (lf 872488965) (lf 9664299024) (lf 872488965) (lf 872488965)) (node (lf 864779649611399312) (lf 1004417077119418404) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8781650092566125297862) (lf 765693303735009300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1056891)) (node (node (lf 1155085) (lf 11274911784) (lf 1155085) (lf 1155085)) (node (lf 7315218469) (lf 1004423675128807474) (lf 7315218469) (lf 7315218469)) (node (lf 14430134423) (lf 882796790993584166) (lf 14430134423) (lf 14430134423)) (lf 3195187)) (node (node (lf 10403094675) (lf 115461539487826) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 990907379560972370) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925351) (lf 3309941)) (node (node (lf 14698111123) (lf 1004413776973873164) (lf 14698111123) (lf 14698111123)) (node (lf 5704884293) (lf 891787497708126216) (lf 5704884293) (lf 5704884293)) (lf 7584210991) (lf 878301994572759086))) (node (node (node (lf 11074183301) (lf 7895963151853741735960) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 882810541465698342) (lf 1368103) (lf 1368103)) (node (lf 132505178595473) (lf 8117459186528457113620) (lf 132505178595473) (lf 132505178595473)) (lf 3162371)) (node (node (lf 1171471) (lf 131953073193006) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 891820484734795844) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439131) (lf 7674737340853250474026) (lf 121510733439131) (lf 121510733439131)) (lf 3440961)) (node (node (lf 10182981046450943836164) (lf 122604673695752) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 6272523563778688778248) (lf 67623924949035) (lf 67623924949035)) (lf 7852564517) (lf 119857706909763)) (node (node (lf 121506572230805) (lf 738671709124853780) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 8117513223126915891208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 111225898279995991998988336) (lf 13087752250))) (node (node (node (lf 13356032135) (lf 8855301930079440338968) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 93466273767466) (lf 1384489) (lf 1384489)) (node (lf 120410953375891) (lf 909817289648767012) (lf 120410953375891) (lf 120410953375891)) (lf 3195157)) (node (node (lf 9346855575561) (lf 116561118134336) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583703081) (lf 122608700784708) (lf 7583703081) (lf 7583703081)) (node (lf 68725718605853) (lf 1062957271447273520) (lf 68725718605853) (lf 68725718605853)) (lf 3342667)) (node (node (lf 5838921751) (lf 945830694914506760) (lf 5838921751) (lf 5838921751)) (node (lf 2072763) (lf 738665109437841416) (lf 2072763) (lf 2072763)) (lf 1892521) (lf 13087408144)) (node (node (lf 778273) (lf 891817739512496148) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 738667312487628812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13724936101522781798484) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 92368640737296) (lf 1597573) (lf 1597573)) (node (lf 2214830105) (lf 860285396368900132) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468941) (lf 8117450174931155845132) (lf 59929625468941) (lf 59929625468941)) (lf 16846119099)) (node (node (lf 5033271307) (lf 7084333443002902364200) (lf 5033271307) (lf 5033271307)) (node (lf 7181033515) (lf 129749620613168) (lf 7181033515) (lf 7181033515)) (node (lf 14295916693) (lf 1062939679798427684) (lf 14295916693) (lf 14295916693)) (lf 3309861)) (node (node (lf 936836693155233932) (lf 131955623329876) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1466517) (lf 1062960575552520266) (lf 1466517) (lf 1466517)) (node (lf 1827035) (lf 990907372917112888) (lf 1827035) (lf 1827035)) (lf 3342691)) (node (node (lf 10805780629) (lf 105012756086796) (lf 10805780629) (lf 10805780629)) (node (lf 96718788228421268019740704) (lf 801715503818473480) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7584194637) (lf 107212853313564))) (node (node (node (lf 1409392645) (lf 117657408552976) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 990882084351082532) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 909808493555744788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1007727)) (node (node (lf 42333143965709) (lf 116559507521576) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315267597) (lf 107758515421240) (lf 7315267597) (lf 7315267597)) (node (lf 1761493) (lf 93462246850602) (lf 1761493) (lf 1761493)) (lf 3424567)) (node (node (lf 14161207443) (lf 860264503768612872) (lf 14161207443) (lf 14161207443)) (node (lf 104465887019174) (lf 1062964968028889170) (lf 104465887019174) (lf 104465887019174)) (lf 1990891) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 945832893937762316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125358554259650) (lf 7453367386077380771848) (lf 125358554259650) (lf 125358554259650)) (lf 16175194319) (lf 13087653934))) (node (node (node (lf 1105927) (lf 6715398552731947221016) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1062940778773078054) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131955422773392) (lf 7674593222366639472676) (lf 131955422773392) (lf 131955422773392)) (lf 3285391)) (node (node (lf 3154239495) (lf 12214435894) (lf 3154239495) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 936856481008582724) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410684874907) (lf 990889780730806320) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 10537312403) (lf 882810539452432392) (lf 10537312403) (lf 10537312403)) (node (lf 12550824107) (lf 8707493781512778776584) (lf 12550824107) (lf 12550824107)) (lf 1876133) (lf 756694357259911184)) (node (node (lf 88521223348365) (lf 860280997248581652) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436383241) (lf 1062924286635638792) (lf 5436383241) (lf 5436383241)) (lf 132507192107217) (lf 1080969474624847936))) (node (node (node (lf 22541666230281) (lf 113259898847256) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061863) (lf 107764957872176) (lf 31339370061863) (lf 31339370061863)) (node (lf 8043744303020015894674) (lf 90167738499108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3408153)) (node (node (lf 44533509398541) (lf 138551351017536) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416572945) (lf 936857586962661446) (lf 35737416572945) (lf 35737416572945)) (node (lf 68725718491165) (lf 936859778536783920) (lf 68725718491165) (lf 68725718491165)) (lf 3162451)) (node (node (lf 14429659287) (lf 1004423672310235144) (lf 14429659287) (lf 14429659287)) (node (lf 16980123805) (lf 8707601867903835865096) (lf 16980123805) (lf 16980123805)) (lf 131956832239784) (lf 878287699444989976)) (node (node (lf 86441664369572614215221262) (lf 1004413777510744084) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535388921869) (lf 765688906225369100) (lf 44535388921869) (lf 44535388921869)) (lf 13724936101522781798484) (lf 1080981571400237142)))) (node (node (node (node (lf 1597575) (lf 8855220860888101011472) (lf 1597575) (lf 1597575)) (node (lf 4362346521) (lf 1004410480049553444) (lf 4362346521) (lf 4362346521)) (node (lf 44535523139655) (lf 8117477196528920117260) (lf 44535523139655) (lf 44535523139655)) (lf 14020102025499227553884)) (node (node (lf 11476770955) (lf 7822239234749645635624) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422562) (lf 14966226992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832804037) (lf 7231889380094826070054) (lf 14832804037) (lf 14832804037)) (lf 3424553)) (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 122609103437898) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 8117477227315245695044) (lf 942183) (lf 942183)) (lf 3408241)) (node (node (lf 1946378251) (lf 882810539720867852) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 909801896485978120) (lf 581699) (lf 581699)) (lf 1135039063399416036) (lf 878301994170105896))) (node (node (node (lf 4630814725) (lf 6715317487938654404632) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 1062972118612672548) (lf 1466531) (lf 1466531)) (node (lf 7583965263) (lf 1062930883168043028) (lf 7583965263) (lf 7583965263)) (lf 2056415)) (node (node (lf 86321394720907) (lf 131952670539816) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 122609505796152) (lf 1433647) (lf 1433647)) (node (lf 14363033752) (lf 1062942977795948586) (lf 14363033752) (lf 14363033752)) (lf 3277113)) (node (node (lf 7748434236364146507923) (lf 666607518017028104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 1062970465587028060) (lf 35737953558553) (lf 35737953558553)) (lf 1990819) (lf 3473789)) (node (node (lf 51129237020685) (lf 1004423672578670604) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 8707745983091911983112) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040911055) (lf 878304194132918326))) (node (node (node (lf 9597689991) (lf 6863008534118911098904) (lf 9597689991) (lf 9597689991)) (node (lf 127005875314855) (lf 105014769352746) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222141603906) (lf 7231889378995314442276) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3211529)) (node (node (lf 11745239183) (lf 105565599039546) (lf 11745239183) (lf 11745239183)) (node (lf 7583703087) (lf 1004418178778546244) (lf 7583703087) (lf 7583703087)) (node (lf 9224371956933029609626) (lf 115454224302128) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260741)) (node (node (lf 10268876933) (lf 891787499385962504) (lf 10268876933) (lf 10268876933)) (node (lf 16845856939) (lf 666607514862911496) (lf 16845856939) (lf 16845856939)) (lf 6912794663) (lf 878301992559493136)) (node (node (lf 121506840682637) (lf 81370236190740) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233317385788735498) (lf 6125057699778824273932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1990771) (lf 1597516))) (node (node (node (lf 79790579942186610048679940) (lf 92369446043676) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 111063492804656) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 1062939679261130788) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 82209907429036952849072136) (lf 14227767372) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 32439284424723) (lf 990900776048754758) (lf 32439284424723) (lf 32439284424723)) (node (lf 139103053766869) (lf 990906273405468720) (lf 139103053766869) (lf 139103053766869)) (lf 3342675)) (node (node (lf 14429642887) (lf 105012488208392) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 6567788562548890320904) (lf 532543) (lf 532543)) (lf 16846266603) (lf 837759151089598488)) (node (node (lf 1564833) (lf 1004418175557320724) (lf 1564833) (lf 1564833)) (node (lf 59929625469003) (lf 882782497342357516) (lf 59929625469003) (lf 59929625469003)) (lf 8389615723) (lf 16107724912))))) (node (node (node (node (node (lf 155653) (lf 6715299469142098378768) (lf 155653) (lf 155653)) (node (lf 1826971) (lf 81371645861908) (lf 1826971) (lf 1826971)) (node (lf 44535388872717) (lf 1062926485121531916) (lf 44535388872717) (lf 44535388872717)) (lf 16980599019)) (node (node (lf 92919001391241) (lf 10469605404) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 115461539381296) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327135158293) (lf 882795694703280164) (lf 64327135158293) (lf 64327135158293)) (lf 3522845)) (node (node (lf 88520417976457) (lf 116562057658446) (lf 88520417976457) (lf 88520417976457)) (node (lf 16308953267) (lf 108859436556358) (lf 16308953267) (lf 16308953267)) (node (lf 138553297944732) (lf 115456506216496) (lf 138553297944732) (lf 138553297944732)) (lf 3244381)) (node (node (lf 10330320810210796666888) (lf 1004384090159480844) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564859) (lf 747672312719130632) (lf 1564859) (lf 1564859)) (lf 16846250187) (lf 1135014318682636312))) (node (node (node (lf 1597587) (lf 8855301925681393827856) (lf 1597587) (lf 1597587)) (node (lf 10805780625) (lf 909817291058266148) (lf 10805780625) (lf 10805780625)) (node (lf 114912858267791) (lf 6272631656766815633428) (lf 114912858267791) (lf 114912858267791)) (lf 16980599005)) (node (node (lf 13624369291) (lf 7822284270745919422504) (lf 13624369291) (lf 13624369291)) (node (lf 3288686605) (lf 1004417078058942514) (lf 3288686605) (lf 3288686605)) (node (lf 12617996332616565440534) (lf 936839987327270950) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3440943)) (node (node (lf 3422773267) (lf 105012756471820) (lf 3422773267) (lf 3422773267)) (node (lf 65424633258023) (lf 1062963868517261392) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 8707800060372300988486) (lf 1990885) (lf 1990885)) (lf 3539313)) (node (node (lf 10537361547) (lf 1004411577950584844) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 8117369107938839773192) (lf 1663171) (lf 1663171)) (lf 138554573168868) (lf 13087604776))) (node (node (node (lf 10000375941) (lf 756688305382555672) (lf 10000375941) (lf 10000375941)) (node (lf 11342749829) (lf 105014500917286) (lf 11342749829) (lf 11342749829)) (node (lf 62127843418129) (lf 81371645542420) (lf 62127843418129) (lf 62127843418129)) (lf 8658067569)) (node (node (lf 85771571798154) (lf 8855301942174068244526) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403384971431) (lf 12818743352) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825607806998102042) (lf 882798990016839722) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3350935)) (node (node (lf 10182728842672787832836) (lf 860278797419986952) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405158271937216536) (lf 129750157590623) (lf 1405158271937216536) (lf 1405158271937216536)) (lf 7315693637) (lf 89620667195420)) (node (node (lf 10478164980977407000588) (lf 76973599350796) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 963883583311200390) (lf 8707773004689676255240) (lf 963883583311200390) (lf 963883583311200390)) (lf 62129722499121) (lf 1135007172595253302))) (node (node (node (lf 13355835527) (lf 7084387477402337886232) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 936842187357421610) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605361361107) (lf 90163711967268) (lf 133605361361107) (lf 133605361361107)) (lf 3490065)) (node (node (lf 13892706439) (lf 12885524544) (lf 13892706439) (lf 13892706439)) (node (lf 62125695688721) (lf 1062972120760156228) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398294557) (lf 936856480001851440) (lf 51133398294557) (lf 51133398294557)) (lf 3162443)) (node (node (lf 1237015) (lf 936853734980976648) (lf 1237015) (lf 1237015)) (node (lf 12953542813) (lf 6125057697579801018376) (lf 12953542813) (lf 12953542813)) (lf 16040911015) (lf 963859940119330832)) (node (node (lf 8117288054694580748428) (lf 882810540257738772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 981897982089117834) (lf 7305649320498383061004) (lf 981897982089117834) (lf 981897982089117834)) (lf 16846315699) (lf 1135020368882270286)))) (node (node (node (node (lf 1138821) (lf 6420223621556246741008) (lf 1138821) (lf 1138821)) (node (lf 1564815) (lf 105014366699556) (lf 1564815) (lf 1564815)) (node (lf 59929625468997) (lf 1062926485121597452) (lf 59929625468997) (lf 59929625468997)) (lf 16846315707)) (node (node (lf 756688309476966532) (lf 119857237147676) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 92919873962120) (lf 120952655151152) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327135043605) (lf 8117513238520078680100) (lf 64327135043605) (lf 64327135043605)) (lf 3178789)) (node (node (lf 720655664502898824) (lf 138552290541646) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213598867) (lf 945866978798223434) (lf 133603213598867) (lf 133603213598867)) (node (lf 778331) (lf 945863679390810168) (lf 778331) (lf 778331)) (lf 3514795)) (node (node (lf 10268893333) (lf 860278797688422412) (lf 10268893333) (lf 10268893333)) (node (lf 11806208975238511067168) (lf 8117333079141820743688) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 7584194667) (lf 837759151358033948))) (node (node (node (lf 1409359877) (lf 1080943082922934288) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 945860936114782244) (lf 1335331) (lf 1335331)) (node (lf 8191291231262545068174) (lf 8707628896098669903892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1056887)) (node (node (lf 15944059559947) (lf 1080956277062467624) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315218445) (lf 97864320278578) (lf 7315218445) (lf 7315218445)) (node (lf 14430036119) (lf 891803990382542886) (lf 14430036119) (lf 14430036119)) (lf 3277107)) (node (node (lf 12013707411) (lf 120959097626716) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 990907373118521426) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1990887) (lf 3342709)) (node (node (lf 12550627467) (lf 936825694683004940) (lf 12550627467) (lf 12550627467)) (node (lf 5167947781) (lf 936823494652919816) (lf 5167947781) (lf 5167947781)) (lf 7449731119) (lf 878307492130979886))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 1004417077253636134) (lf 30239724216359) (lf 30239724216359)) (node (lf 16107839694) (lf 1062930883705405460) (lf 16107839694) (lf 16107839694)) (lf 3187075)) (node (node (lf 3154255887) (lf 864791189114060854) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260774) (lf 1004411581708681284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139083) (lf 8707800044979138199594) (lf 138003542139083) (lf 138003542139083)) (lf 3473729)) (node (node (lf 10182981046451145187332) (lf 860285394489851912) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11584834533905444192282) (lf 630578717843881992) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6778560549) (lf 138549404860483)) (node (node (lf 10537361549) (lf 1004392886789505044) (lf 10537361549) (lf 10537361549)) (node (lf 5436399685) (lf 945830696323792904) (lf 5436399685) (lf 5436399685)) (lf 13577380161132323012656) (lf 927848738507571264))) (node (node (node (lf 1122313) (lf 10201169944) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 105015306240048) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605092909203) (lf 936838887815643172) (lf 133605092909203) (lf 133605092909203)) (lf 3277077)) (node (node (lf 18143082815497) (lf 8855392024062220468288) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362477585) (lf 909835989198389318) (lf 4362477585) (lf 4362477585)) (node (lf 68725718556749) (lf 107759924707376) (lf 68725718556749) (lf 68725718556749)) (lf 3391821)) (node (node (lf 10268893331) (lf 1004418174752014344) (lf 10268893331) (lf 10268893331)) (node (lf 16980074653) (lf 7453223270889304653832) (lf 16980074653) (lf 16980074653)) (lf 1974501) (lf 1080971122617221136)) (node (node (lf 221199) (lf 891794096455729172) (lf 221199) (lf 221199)) (node (lf 44535388921925) (lf 747674507178983436) (lf 44535388921925) (lf 44535388921925)) (lf 1675407238955417700) (lf 981902379597906006)))) (node (node (node (node (lf 1138823) (lf 8855193839290336739344) (lf 1138823) (lf 1138823)) (node (lf 2214830097) (lf 105014366765092) (lf 2214830097) (lf 2214830097)) (node (lf 100344827939109294114947084) (lf 8707745985290935238668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298289549712696230074)) (node (node (lf 5033517067) (lf 95668786282536) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 129757338239024) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785989) (lf 765703199339659302) (lf 121510330785989) (lf 121510330785989)) (lf 3326245)) (node (node (lf 936836693155233928) (lf 138552693194836) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12013838485) (lf 1062960569982378058) (lf 12013838485) (lf 12013838485)) (node (lf 1827031) (lf 115456506216504) (lf 1827031) (lf 1827031)) (lf 3244397)) (node (node (lf 10268876937) (lf 76972189679628) (lf 10268876937) (lf 10268876937)) (node (lf 12953567392) (lf 74770549178376) (lf 12953567392) (lf 12953567392)) (lf 8389501005) (lf 10940022812))) (node (node (node (lf 4630618117) (lf 119856431841296) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 1004423674189283364) (lf 1351843) (lf 1351843)) (node (lf 1712209) (lf 936830091722620948) (lf 1712209) (lf 1712209)) (lf 974959)) (node (node (lf 5167521805) (lf 8855392010868080934952) (lf 5167521805) (lf 5167521805)) (node (lf 7315169293) (lf 122608700391480) (lf 7315169293) (lf 7315169293)) (node (lf 14430150809) (lf 882798990016774186) (lf 14430150809) (lf 14430150809)) (lf 3506487)) (node (node (lf 12013756563) (lf 630578720997998600) (lf 12013756563) (lf 12013756563)) (node (lf 104465887019158) (lf 115461539659858) (lf 104465887019158) (lf 104465887019158)) (lf 1925315) (lf 3219847)) (node (node (lf 1286173) (lf 1004418175020449804) (lf 1286173) (lf 1286173)) (node (lf 116561454579844) (lf 7674728314962298044424) (lf 116561454579844) (lf 116561454579844)) (lf 16175194287) (lf 1080971124630487086))) (node (node (node (lf 2617319431) (lf 7084333434206809341976) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 105014501474342) (lf 100617059377319) (lf 100617059377319)) (node (lf 131955422773392) (lf 8707610890496253411364) (lf 131955422773392) (lf 131955422773392)) (lf 3293443)) (node (node (lf 5301985295) (lf 116560447045686) (lf 5301985295) (lf 5301985295)) (node (lf 3288719401) (lf 1004417079266902084) (lf 3288719401) (lf 3288719401)) (node (lf 9224371956933029675210) (lf 107756703383600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178821)) (node (node (lf 86321931657349) (lf 882780300131205128) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824091) (lf 6051198663690790535176) (lf 12550824091) (lf 12550824091)) (lf 15906676933) (lf 878294295977984016)) (node (node (lf 10805813397) (lf 765693306889125908) (lf 10805813397) (lf 10805813397)) (node (lf 99740291233317385855918146) (lf 6051198665889813790732) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16175194321) (lf 1080971125838446656))) (node (node (node (lf 1677860873) (lf 116558433779736) (lf 1677860873) (lf 1677860873)) (node (lf 26940786663433) (lf 107758515421232) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929188018558074372242) (lf 882795691481956388) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3424537)) (node (node (lf 44533509398537) (lf 9298239982621621616704) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446953) (lf 945864779774967878) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492372788973043788) (lf 990902974870536240) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3227987)) (node (node (lf 12282159251) (lf 1062954524547579912) (lf 12282159251) (lf 12282159251)) (node (lf 2072733) (lf 738665113464373256) (lf 2072733) (lf 2072733)) (lf 7315742795) (lf 878294296514854936)) (node (node (lf 1319067) (lf 936830092729516052) (lf 1319067) (lf 1319067)) (node (lf 51132458688581) (lf 7674611223571009454092) (lf 51132458688581) (lf 51132458688581)) (lf 1675407238955302996) (lf 14631067738)))) (node (node (node (node (lf 1204363) (lf 7822239221555506102288) (lf 1204363) (lf 1204363)) (node (lf 4362346513) (lf 891817740586237988) (lf 4362346513) (lf 4362346513)) (node (lf 43435743043599) (lf 8707773006888699510796) (lf 43435743043599) (lf 43435743043599)) (lf 14020088513050675347548)) (node (node (lf 13624254603) (lf 100066832859176) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981793255562) (lf 882810542271004722) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832803989) (lf 7305676356389798494246) (lf 14832803989) (lf 14832803989)) (lf 3375405)) (node (node (lf 1812111379) (lf 131956025983066) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 945870283775557712) (lf 31339772796967) (lf 31339772796967)) (node (lf 942187) (lf 8707773037675025088580) (lf 942187) (lf 942187)) (lf 3441009)) (node (node (lf 3959660571) (lf 882782499154460684) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 936823494652854280) (lf 614467) (lf 614467)) (lf 1135039063399416036) (lf 878304193193394216))) (node (node (node (lf 9463472261) (lf 85772107743256) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 105014367256612) (lf 1351717) (lf 1351717)) (node (lf 5436465169) (lf 81371645476884) (lf 5436465169) (lf 5436465169)) (lf 2056383)) (node (node (lf 86321394720901) (lf 138549740404776) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349415) (lf 115461539381304) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 93466273382442) (lf 1794139) (lf 1794139)) (lf 3326265)) (node (node (lf 1220629) (lf 1004384089891045384) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 1062972122370768988) (lf 31339772715033) (lf 31339772715033)) (lf 1597603) (lf 3539325)) (node (node (lf 10477894764999764770828) (lf 1062954524816015372) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5839118407) (lf 882780301540491272) (lf 5839118407) (lf 5839118407)) (lf 16040911023) (lf 864791194952532022))) (node (node (node (lf 10134560903) (lf 7084369463003828371480) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 93464864096298) (lf 100617059360903) (lf 100617059360903)) (node (lf 102157552558725185994768402) (lf 7305676355290286866468) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3293449)) (node (node (lf 13892722831) (lf 12482871354) (lf 13892722831) (lf 13892722831)) (node (lf 35737416622121) (lf 990899676537126980) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956382669815962) (lf 129749620293680) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293509)) (node (node (lf 14295441557) (lf 1004411577682149384) (lf 14295441557) (lf 14295441557)) (node (lf 102816351084699) (lf 6567707497755597504520) (lf 102816351084699) (lf 102816351084699)) (lf 1958119) (lf 837759150552727568)) (node (node (lf 10537312397) (lf 122605479002132) (lf 10537312397) (lf 10537312397)) (node (lf 129207314800843) (lf 6272631652368769122316) (lf 129207314800843) (lf 129207314800843)) (lf 7852679251) (lf 131954482479180))) (node (node (node (lf 84122371432583) (lf 95667980976156) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833158153) (lf 111057050353712) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995625029) (lf 7674728330355460833316) (lf 51132995625029) (lf 51132995625029)) (lf 3391773)) (node (node (lf 82209907429036952849055752) (lf 14362001484) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11289920813158002606098) (lf 1004423676470984774) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733455517) (lf 1062963868517138480) (lf 121510733455517) (lf 121510733455517)) (lf 3424599)) (node (node (lf 14429905047) (lf 74774576095240) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 747672308692598792) (lf 516155) (lf 516155)) (lf 15906726091) (lf 878304192119652376)) (node (node (lf 1826977) (lf 990873288258060308) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 891789696731316236) (lf 51132458688525) (lf 51132458688525)) (lf 8389615707) (lf 16912769148))))) (node (node (node (node (node (lf 286725) (lf 7084234350616960499728) (lf 286725) (lf 286725)) (node (lf 1237135) (lf 122605479559188) (lf 1237135) (lf 1237135)) (node (lf 59929625501773) (lf 76973598965772) (lf 59929625501773) (lf 59929625501773)) (lf 16980599003)) (node (node (lf 6198790635083801870468) (lf 113260167282716) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766245) (lf 115455096930352) (lf 11342766245) (lf 11342766245)) (node (lf 64327672045637) (lf 7674737337554715590692) (lf 64327672045637) (lf 64327672045637)) (lf 3359007)) (node (node (lf 114908697043081) (lf 117661569302606) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308986035) (lf 122608835002438) (lf 16308986035) (lf 16308986035)) (node (lf 1135028616763703452) (lf 1062970465587003440) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3277149)) (node (node (lf 10330428900450345598996) (lf 860277698176778252) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564855) (lf 765686706665242632) (lf 1564855) (lf 1564855)) (lf 16846250155) (lf 878297595318222876))) (node (node (node (lf 7158066364012550996100) (lf 9298023783451228373008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329817) (lf 936853736860024868) (lf 12953329817) (lf 12953329817)) (node (lf 131405532717255) (lf 8707601874500905631764) (lf 131405532717255) (lf 131405532717255)) (lf 16980484317)) (node (node (lf 13624500363) (lf 105564391079976) (lf 13624500363) (lf 13624500363)) (node (lf 7315267627) (lf 1004418177570586674) (lf 7315267627) (lf 7315267627)) (node (lf 12618104422856248672278) (lf 1062940778772693030) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3506479)) (node (node (lf 5570453523) (lf 105014367084580) (lf 5570453523) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 1062972121565462608) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876163) (lf 8707800062571324244042) (lf 1876163) (lf 1876163)) (lf 3178869)) (node (node (lf 14698127515) (lf 909832137485139980) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 801715508247674888) (lf 1728707) (lf 1728707)) (lf 1957999) (lf 1080956280485314600))) (node (node (node (lf 11074117765) (lf 7600815246673852039192) (lf 11074117765) (lf 11074117765)) (node (lf 15369314469) (lf 860285396503117862) (lf 15369314469) (lf 15369314469)) (node (lf 7583965201) (lf 8117450179329202356244) (lf 7583965201) (lf 7583965201)) (lf 8658067521)) (node (node (lf 85771370446980) (lf 11677564974) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384971407) (lf 7785406520) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439179) (lf 1062942977796014122) (lf 121510733439179) (lf 121510733439179)) (lf 3375425)) (node (node (lf 10182981046451145187346) (lf 105012487651336) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1531963) (lf 6051162634893771505672) (lf 1531963) (lf 1531963)) (lf 7315693605) (lf 102265520676922)) (node (node (lf 10478164982626875768844) (lf 122604942688268) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1035941177349128326) (lf 909801899304763400) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13577380161132323242032) (lf 864793393975787578))) (node (node (node (lf 11208417415) (lf 864774696439644184) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 1004423674591936554) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133604958691475) (lf 882795691481890852) (lf 133604958691475) (lf 133604958691475)) (lf 3522833)) (node (node (lf 13892968591) (lf 1080969471202000960) (lf 13892968591) (lf 13892968591)) (node (lf 4362477609) (lf 107764958265412) (lf 4362477609) (lf 4362477609)) (node (lf 68725718605901) (lf 945863679390810160) (lf 68725718605901) (lf 68725718605901)) (lf 3244363)) (node (node (lf 3691192343) (lf 1004417075240370184) (lf 3691192343) (lf 3691192343)) (node (lf 16980123835) (lf 6272631650169745866760) (lf 16980123835) (lf 16980123835)) (lf 15503777959) (lf 981874338628845584)) (node (node (lf 270363) (lf 882786897200971796) (lf 270363) (lf 270363)) (node (lf 1053955576127045770) (lf 7674584201973245181964) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16309182643) (lf 14227767331)))) (node (node (node (node (lf 1204357) (lf 7084306408210998558736) (lf 1204357) (lf 1204357)) (node (lf 1826959) (lf 90166329212964) (lf 1826959) (lf 1826959)) (node (lf 51132458639373) (lf 7453367388276404027404) (lf 51132458639373) (lf 51132458639373)) (lf 16846250203)) (node (node (lf 756688309946753158) (lf 131951865233436) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1400875) (lf 122610311200816) (lf 1400875) (lf 1400875)) (node (lf 14832804051) (lf 945846089486581796) (lf 14832804051) (lf 14832804051)) (lf 3195173)) (node (node (lf 7674566190327676371080) (lf 117661971955796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8929061901273685835922) (lf 990902981514461258) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 990899676335603768) (lf 778327) (lf 778327)) (lf 3260771)) (node (node (lf 10268893321) (lf 747674510333100044) (lf 10268893321) (lf 10268893321)) (node (lf 11806492703664705568800) (lf 8707628889501600137224) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 68727060930637) (lf 878304192388087836))) (node (node (node (lf 2483101701) (lf 113259361976336) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 945846088077295652) (lf 303139) (lf 303139)) (node (lf 8781650092566125297806) (lf 765693308298412052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1056879)) (node (node (lf 42333143932939) (lf 1134999473396219944) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288637453) (lf 122607492825138) (lf 3288637453) (lf 3288637453)) (node (lf 118211661586583) (lf 1062940778772758566) (lf 118211661586583) (lf 118211661586583)) (lf 3309875)) (node (node (lf 14161191059) (lf 129755190755423) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 1004423677276291154) (lf 100617327796375) (lf 100617327796375)) (lf 1892547) (lf 3252619)) (node (node (lf 14698111115) (lf 1004417075508805644) (lf 14698111115) (lf 14698111115)) (node (lf 5704818693) (lf 1062924286098341896) (lf 5704818693) (lf 5704818693)) (lf 16175194347) (lf 927848737299611694))) (node (node (node (lf 13221798021) (lf 8855193843688383250456) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 990883183862710310) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027440272) (lf 747687701318516772) (lf 14027440272) (lf 14027440272)) (lf 3195139)) (node (node (lf 5301739535) (lf 7822284278442500816950) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260750) (lf 909834883244310596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733373595) (lf 882803388063301680) (lf 121510733373595) (lf 121510733373595)) (lf 3506497)) (node (node (lf 86321931657363) (lf 105012487716872) (lf 86321931657363) (lf 86321931657363)) (node (lf 11585104751532957909018) (lf 6567671468958578475016) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1941733) (lf 878285499884830736)) (node (node (lf 121506572230797) (lf 860278798225293332) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294601) (lf 8707854069482969071624) (lf 4765294601) (lf 4765294601)) (lf 13577380161132188794928) (lf 12886237248))) (node (node (node (lf 1677795335) (lf 1080947480969445400) (lf 1677795335) (lf 1677795335)) (node (lf 31338833174565) (lf 12818251824) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361344659) (lf 990882084149395492) (lf 133605361344659) (lf 133605361344659)) (lf 3293461)) (node (node (lf 26939175837705) (lf 119859653066816) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583834161) (lf 909835982755938374) (lf 7583834161) (lf 7583834161)) (node (lf 51132995575837) (lf 936857579513495600) (lf 51132995575837) (lf 51132995575837)) (lf 3490125)) (node (node (lf 10268893319) (lf 990896930509520904) (lf 10268893319) (lf 10268893319)) (node (lf 1581213) (lf 7674584199774221926408) (lf 1581213) (lf 1581213)) (lf 1876137) (lf 1134996725959720976)) (node (node (lf 778267) (lf 1004411578487455764) (lf 778267) (lf 778267)) (node (lf 51132727140427) (lf 8707610877302113878028) (lf 51132727140427) (lf 51132727140427)) (lf 1675407238955417684) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 7084333429808762830864) (lf 1204359) (lf 1204359)) (node (lf 4362346525) (lf 882810541331480612) (lf 4362346525) (lf 4362346525)) (node (lf 100344827939109294114897932) (lf 8707754992490189996044) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2072701)) (node (node (lf 9597722763) (lf 8855220874082240544808) (lf 9597722763) (lf 9597722763)) (node (lf 129204361715851) (lf 12818743344) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510330785941) (lf 6567806593440074252326) (lf 121510330785941) (lf 121510330785941)) (lf 3162407)) (node (node (lf 936836693155217544) (lf 119861129461846) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1351829) (lf 1062972121162809418) (lf 1351829) (lf 1351829)) (node (lf 1827023) (lf 120954064437304) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 10805780617) (lf 122604942131212) (lf 10805780617) (lf 10805780617)) (node (lf 1597507) (lf 882780298319101960) (lf 1597507) (lf 1597507)) (lf 110016824881924623630630988) (lf 13087506460))) (node (node (node (lf 2483200005) (lf 131951059927056) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 1062954526426628132) (lf 1368227) (lf 1368227)) (node (lf 5436465229) (lf 945837291111579668) (lf 5436465229) (lf 5436465229)) (lf 115457138689183988937637950)) (node (node (lf 1946263557) (lf 117659019165736) (lf 1946263557) (lf 1946263557)) (node (lf 1351139265060618252) (lf 108864469516344) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1761433) (lf 891806189405732906) (lf 1761433) (lf 1761433)) (lf 3178809)) (node (node (lf 14161240211) (lf 1004379691844468744) (lf 14161240211) (lf 14161240211)) (node (lf 104465886920854) (lf 115456506323026) (lf 104465886920854) (lf 104465886920854)) (lf 1925283) (lf 3391869)) (node (node (lf 15944730714125) (lf 990896930777956364) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357547602052) (lf 7748515291257270468616) (lf 125357547602052) (lf 125357547602052)) (lf 16040943823) (lf 1135014320159031342))) (node (node (node (lf 4764803079) (lf 95667712540696) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 91267250511910) (lf 96218610196615) (lf 96218610196615)) (node (lf 16107839632) (lf 765702099828031524) (lf 16107839632) (lf 16107839632)) (lf 3326211)) (node (node (lf 9731956875) (lf 117659958689846) (lf 9731956875) (lf 9731956875)) (node (lf 4362477615) (lf 945863686705791044) (lf 4362477615) (lf 4362477615)) (node (lf 8191345281055680184474) (lf 108856349229104) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195205)) (node (node (lf 10537345173) (lf 1004410478170505224) (lf 10537345173) (lf 10537345173)) (node (lf 16845856947) (lf 6124985639985762959368) (lf 16845856947) (lf 16845856947)) (lf 15906676901) (lf 878297594512916496)) (node (node (lf 121506840682645) (lf 1004396185324437524) (lf 121506840682645) (lf 121506840682645)) (node (lf 99739700883462732043010058) (lf 666609713886167052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175177937) (lf 113262784528460))) (node (node (node (lf 2751602697) (lf 131951596797976) (lf 2751602697) (lf 2751602697)) (node (lf 31338833174537) (lf 122608700391472) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206032956583854226) (lf 891802890870915108) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3473689)) (node (node (lf 82208726765350394861289480) (lf 13825065036) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62126769446929) (lf 1004418178912763974) (lf 62126769446929) (lf 62126769446929)) (node (lf 12839352759550854397980) (lf 1062960569982206000) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3277139)) (node (node (lf 14429642899) (lf 1062924286098661384) (lf 14429642899) (lf 14429642899)) (node (lf 138551351525532) (lf 6272640657369000624136) (lf 138551351525532) (lf 138551351525532)) (lf 7181262891) (lf 878297595049787416)) (node (node (lf 1319063) (lf 1004417076045676564) (lf 1319063) (lf 1319063)) (node (lf 59928551710789) (lf 8707628891700623392780) (lf 59928551710789) (lf 59928551710789)) (lf 7986798647) (lf 14631329882)))) (node (node (node (node (lf 1335435) (lf 864770298393133072) (lf 1335435) (lf 1335435)) (node (lf 10805813401) (lf 891802892548751396) (lf 10805813401) (lf 10805813401)) (node (lf 114912858300615) (lf 8707800028486463782924) (lf 114912858300615) (lf 114912858300615)) (lf 14020102025498824900700)) (node (node (lf 11476787339) (lf 8855256902879259574312) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 1004410480989077554) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14295802005) (lf 801731996492890150) (lf 14295802005) (lf 14295802005)) (lf 3391789)) (node (node (lf 3422724115) (lf 138553095848026) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 945870277333106768) (lf 31339772796951) (lf 31339772796951)) (node (lf 106994141370981130044981282) (lf 8707800059272789360708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457393)) (node (node (lf 6107144219) (lf 1004410478438940684) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 945830694041813000) (lf 680003) (lf 680003)) (lf 131957302051044) (lf 927848736896958504))) (node (node (node (lf 10000343173) (lf 6420223625954293252120) (lf 10000343173) (lf 10000343173)) (node (lf 2751766533) (lf 90167738884132) (lf 2751766533) (lf 2751766533)) (node (lf 62127843434513) (lf 882786895388934164) (lf 62127843434513) (lf 62127843434513)) (lf 1958111)) (node (node (lf 702640716170477700) (lf 9298239969427482083368) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122169894) (lf 120959097602104) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133398278219) (lf 801734195918815274) (lf 51133398278219) (lf 51133398278219)) (lf 3359035)) (node (node (lf 15944596496403) (lf 860277697908342792) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 120959097798748) (lf 35737953443865) (lf 35737953443865)) (lf 8929278100447367282850) (lf 3383707)) (node (node (lf 85837127537679366701088780) (lf 1062926485121916940) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 7748524298456525225992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040714415) (lf 981884785264377910))) (node (node (node (lf 11208302727) (lf 819738700165857304) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 801734198536060970) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438002440724053245970) (lf 7674611236765148987428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3375377)) (node (node (lf 11745222795) (lf 113262180548666) (lf 11745222795) (lf 11745222795)) (node (lf 26941189333009) (lf 1004423676336767044) (lf 26941189333009) (lf 26941189333009)) (node (lf 1810525) (lf 7785087024) (lf 1810525) (lf 1810525)) (lf 3342661)) (node (node (lf 10537312389) (lf 909832137216704520) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 8117233999950018412552) (lf 138001260109995) (lf 138001260109995)) (lf 1892551) (lf 878304191582781456)) (node (node (lf 121506572181645) (lf 1004400583371014164) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416439435) (lf 738667307924226060) (lf 120410416439435) (lf 120410416439435)) (lf 7852679219) (lf 138551552344140))) (node (node (node (lf 92918464454791) (lf 100066027552796) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061833) (lf 114362027737136) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045651) (lf 7748515306650433257508) (lf 64327672045651) (lf 64327672045651)) (lf 3440925)) (node (node (lf 79724190736521) (lf 14630469708) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920815357025861650) (lf 1062958376529264710) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103053766813) (lf 114356994572336) (lf 139103053766813) (lf 139103053766813)) (lf 3391835)) (node (node (lf 7896026202252887867526) (lf 122604674252808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516151) (lf 7231871349203642138632) (lf 516151) (lf 516151)) (lf 15906726059) (lf 927848735823216664)) (node (node (lf 1269911) (lf 1004423673115541524) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 909804095509233676) (lf 59928551710733) (lf 59928551710733)) (lf 8389615675) (lf 16913031292))))))
set_option maxRecDepth 524288 in
private def p22174 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc37946378e8218da28fc70f0a3d1a26389851e8d0f1c4428f41f38d1607ca32bc68903e5195634381f28013195c00446518caa0022327c6510011192e327800886fb192c004434d86fa0d321a7c37d069d0d461be8350898b143426244c18a1a1302253c50f094d129628784a487af0e741eb43d9873a0f621eac39d07a911861cf846087770e841dd4deb850e37aa1dcc3a1077135562898d549b9f08dc6e74dd5874237526eec2391bb9374e1d38dd29b4f15446d34e03845236b26cbc3a51b2d36862f38da09b230e946c84d65873235926c4c37d1b11349e1d28d26876f0e841db4d8f8a26363a6abc3891aad376e02486629a8f01346a342cd87120b32169c38905a510ce28b8432853308e414c429d84720a7214dc2390535135628984d4876b0e841da43b387420eca1f5c3a507d50f961d283e487c70e941f1442d8a2e10b2215c517085510c628b843086670e1c1994337870e0cda238c3a708e10d861c2836084cf08dc1334263846e098a134c23704d10a7e11c829e88f30e9c23c4473874e11ca130c23704c10f261d183c8896314542584331870e0cc219ac38706690c3e11d830e854308e415043cb87460f2a1e3c3a3078d0f0e1d183c2878b0e8c1e243e7874a0f9a1f4c3a507d111de1d3847689bb144c26e44d98a26136226bc51309ad136e28984da9b9b0e9c6e64dbf847236fa29ec53d1bb535b61c38d6c9c0301246a24dff822a018c13246758e6219d234dc7310d351ace39886b29bfb089408a4dfb8cde1caa6fcc0631bee09921ddc55507750b2632182c9042137de07180df004d37d60098527019137ce297801b04c937c61c38171066937be17482eb104911d61d384749bdb0e2406d8d569bd708d42b08d9f0016099a6f4c1af01ae0842342c6d30d09379e11281988773010c1dc4de58b6216bc29f4de3870e05c41984db78ab236da23ac5e708e937865038b3909062baa6efcced187a120c6824475827211d26eec3a50b1214fa6edc52f0036099a6ecc1f503fe06626ebc1fd041606626eac04f0775374e09784769ba3004c00d80869b9f017c1334dcd8a2614542384dcb8aca190a17ec23305f9372610f81989b8f0e9c09784748f9b0e9c23a465d8e1619723bfc79f0efe0cfc3e64dc5807e06540464dc38746157c1e34dc1846e15841314dbf8b12029c14f42d187120b42610c2cd183716f42dc853e9827306c6df8c1307ee30826dfcc1b1b7e0fd460a4dbf87f6306e60e8c1b081a303a690c3fd07f234826dec0351b7715141d846dd8e161b72337c70b0cdd35fe1cc840f037635946bf8db98dbe19c636286709b6f013c0644bcb97962f442408bb89a33159c68c4db58a9e15846c94db38b560e0417280cd058136c632285fd0b1e139c30d85cb1b5f1cdc39c871a9b5b036c0894dab8b5616442e54da98c8e0e3a078c40501e220aa6d3c5530a9e320a6d2c6a90cd1368e6c986428d531ccc35441178b22164c4814111822e07e40884d239b46152c2a38d229b47320c2a18c849b4304e423c432986fe0ca26cfc553019136761d1806501ce0f2a6cdc5531b33011c0644d97813a0f926cac51502f6009c0d182108d471cfc351467d8e7219f26c9c6050c0614fa69bc0db022909266368ca504e22e72064c23504910316062800d0191099611b82649a4f02741f34d19846e34da60cccfd07ee33ca608cc191a3e304468c4c1998320fe41fb8c1e9833349c2088c18978716141f383e3003e182c29f4bb5976a2f241fb8bc2872b0e0c1ca4c1187fe0fdc608442f8a2e039c2174d91813a0fa26c7c60b08ca13626c6c54f0afa167a6c5c0451aa2009a6c4c60103420d3a6c3c3850c2236162d786429b07144c1c286130c850ede02683b69b03036c114810c9aff123408f814a919b0cfc19e88cc9afb1a3c32dc7350cb535ee2da85d89af3078c0634d778c32122c2f94d75836a052a6b9c0bf0392074c1084d7186b2084238ac6d90e5e1c526b7c1d9020a02fa329c6530e5217ca6b6c17d06691b9637287330da935ae37287330d1935a6010800d076d359e00a800d012e041c0448191031608426b2c549007212341d84d638ba2190a6b0c4850242052a6afc14b1abb1a44336c7170cd9356e2d985d89ab307dc19b4d578b6a0b426aac60709b1354e6a982b1055e2d4a6a9cb4705662dca048c09b017d023e048800b011d352e1d28589014e0f9a003c007000a352a6a8c12b02520842217c5bf085d353e1c485bf05a10b3e1c482ce9a9b145c2df84329a97177c17e4d498a2e10ba370c7330dc9193632686e08d7b0fec67446598cb21af237bc6530ded1ab632986ac9a8f0e8424f83b48d331cd434c4d45874215441db42cb87120b2a015c031005e00ac0148d3f0cc62f8a6a1c6a10e421a026a0c3a1077134fe2a9855117c51a5e39986968cc70e841db45a58e42198a0bdc17702f6009a2d0c5a50a46168269ec17902ea009a69dc16f02da009a69cc54f0bb134de035826687230dec1c84d3580fe020c01340f7816203da699cbf717e20ad465d4bf785620abc1518bf69a5b2f7c63882ad18ad2fae6498c7305662faa3eac2b50562301a3d6c48708fa34523b1cd2d0faa1d8c17287ac9a5b34b43da82e10ed934be6978d31888210ec47b4d2f920220be2218437105d34b617182f70ead34ae03180670421) (q (ReplayFast.packedGroup 6 0x290630b8376939f29041518a44931b153c3314945931a011c6cf828b128a294418b89ce928b26340238d9f051625145248311062e375452389cf14aa00b47618ebc90cb0e141c4838310c9294609e898d149629045248209070a07ec1c48383128a06640c1886590ca0a4442a4a4b870a0e24757498d94a2263418b89cf006629541888a47149208240fd83831baa3b1c6db8d9f149601042a4894503323adc0c188429d8f294418b89cf131a2924104820d03f60e0c1458945021a0664522818301de201a528c98d062e273c0198a550622291c5248dd51d7a150c5288ebf14820a945224dd58aa63752762c04f0ab23502761ca550a92292c760c04f1a89375652a8317139e11ec2468dd514953afe1c283891c753af62ef811f1d760cec75a4eb78bbe047c75b8ebb85fa3ae635487270be13ade19e8eb582923ace6fd85f09d633a941214eaf81360a62756c037029235741214dc78952371a755c4a91d53157c1e44ea78bc2049c1cf4ea58be23a8e38386909d43294415a898c9d3f010c3314e9d8bbe17c26b9c44b1ae5382e324821d05ee382a74dc52d078e3a5a74cc239046e0b3274bc46d09613a562f286429afb35f41214e938362184c26c41a581ae036401341a3834a068c0cdc08100fa009a057c0af0336070a1a7c19d0bfe0d3a748c5f902d60caa747c56104cd3a3669e802706060cd26c5c09b0472362a744c09b018d34a66948bf905622f82694c2b505663192606cc0d055e31ea08bc117124216544804d1b82fa12c209bcc130e52346c2088d28826704dc099821090f33a242c988789d1710cc2264e898b2a16444374e8784520e52742c00d002a0232741c00b002a031a69cc60d0c2234e429f4e4d853a16dc7264e818b7e039c2184e7f85522832194c16b0651387e1488e1e8d3b15fc14e41e98b560a4415b869d0d421a8c36682c103d2383273ec29d013e026c0894e7b85d202c45ef4e5986a239640e146578cae03e273cc03d017d1a0610a8681037939de02a82529ccb16fc7324e758596081c1984e7380ea0622738c587053d39be2fe861a9cdb39640e04e6b807e0222734c4790941399e2d381ec9ccb039c16843298bf20ca2731c42f1b7e16b2339c6730379199e32282150b2202c43334e618356084272fc4db1cbb08046a44e5b8d0a070a72cc6830d85395e10084da9cab09541658207066d16b607385ac9ca700fc34380269ca3080408a4e4f80860ed2726c5891a91306660c8ce4837f050c0df4e4b8722070c34186ce9c7f163c71f430b84ba0c2c0134e498346069469a46ad817a3652327c6ad0c9d391e0d181a5004d39160b381888caf169432b4e438c8e382a720c3f919d538fe06685ab0ccd38f632383909c7715fc14d4bf5855e2fd271cc6471c6f0e4430d870f0d9102d610e82ed016a382a0a7c155029e009a2e7c29106a107b606581ed0b9d197e058865e9c6b01241da473d8c921cf2719c2cb05a216e414f4db38d2a1b7a32fc2f1019a0a4407c8db30d46197a718c085044a38ac33cc20703310e3e1c78679031138be69e83369c5b184c26e4e2b810a38a6112810c9c4f2f9c5fa82a31801389602280c09c170e4470580f89c47036408a4e218b560b8c39ece0f0da2172a342c6850e79387e0d0860106a138760b883369c37017c1324e19853a0d8270bc56104c9385670583909c27069c26d4e118ace0f226ddc201021d130e0cf84eb0bfa130a0acc21f02b2079239ac5ff0e6a16ac14887190d461afc6dd82c08c5f06c430984da8b9f0d4414782ce8b93173c31785c89c1f085c706c6490721382e33286ce9c13036c1674e0781b636ba702c7110b9937e60ce81c29bdf33a42028c029bd302740634dbd88062fea392c62b07211b4636887248ce719f433946798cf21b3a6ddc1ed06a136d6343808a9b5f16d416745ad8b7e0b3a161c5ad058536ae2a883b28d0303f42d286809b531bdc36d4d859b5e186a6bfc22307291a1e02d805d0421194632886869aef089c1ca463783e618da333c0f90b96199c3924d738b6610c26b7c015010d147e383851e9acf319c2a48c729ab312046184d21969a2e841568b868123024405f80df059530862da82cc97871afc1a742c987120b223a0c0451ae51cfe1c48c208e7302646b34737846e37e239ac6451b551cce2a18d7681ef085407b473185ce37ba397c5131bd11ca61ff8d208e4310446de471f8c0a361238bc2371b691c4e1bd8da88e1b0e646dd470b807235fa380c1fb1ab11b4e01e8d6e88bf0e945e1439386f60e4a160c38105810f6e1ce83da86570dfc19542538462094a128c23104a10b0e1c082c2865b0dfc196432786fe0c9a15fc381057d090e117824285ff08cc17f438f86f60e3a1c6c37b07190ec61cc83b0873f0e7c22f43bf87360efa22dc39f08b511761cf845c8987143426146d18da61b42333c6d30ccd07ce38681f28d071c3434146ef8e1a1bba362c70d0e01199638686648cf31c3433c40098d8a002234ac6c50d291ac636286b08ca31c2c32847098e161c2237cc70b0df11c46390871e8d431c8435046fd8e621bf2387c7390e6d1bfe39c86fe8ddb1ce4376469f8e721a7a32ac73f0ca91afe39f86be8e0f1c5c39447058e2e1c1a35dc7170d751bce39787048dcf1cbc37346f18e6a1bc235cc7350d710df6399837c8d17) (ReplayFast.packedGroup 6 0x2182340c9c900a60c744c3838707120e0c51388411342270c51680310bc20bf435786a90df21c9c23086811182207446780cd05c2087451e8e430be51a061c2838702ba058442e885b100a20ec0d086809083014c1258387020e283414682731082057444d49c380a60c744c389a1145a178417e86af0d521be439384610dba0ec451e89b1897a17cc30b84e71462077c24e85069343014c18e838707120e0c51e85df05fa1aa439385f30926230440e88cf019a0b8410e8e4292f7157c761485d870e0e241c1885d10a60b8440249698a360bf24acc13d063124e649c8311147a24e4528831112d2261c50b89591dda27241c28387061e003c08c801d145a12042ee85f100721204395866f029606d4063495994a228b424085dd0a6614944bd8a3712b226842f987270d16118425e8d91144612fc56b8a30934314cc29286170b4525ee4bd895992b226824bdc97b13430c4c4e4497b8a66294451684810bba25ec39585f30c2e26824bdc5dd12f526861c283830c3226066ea8a3092f7120c37c86dd08c2359425e83f71b22288a4b4c93912d215241888a1692d324e41888a3c927324e42a6854b15cd24e61898a1d12d224e44e18a1d062625a449c898114a226c401d8ab700a609b44c9493993422be44f08a5114d224e401d82430d2619bc0a4814b030206d455e897b03062b1257cc03b14a20e141c3848d15f2090c34986910cde1c1c2f885db061e04646ba89ea95f3123401d805304da031454281b50bba3acc6b04af3807a0224576c01501852af601e8ecc93d7003c00e80c093c327ac02949d3836a03124b4c31312d226044d0c9d914960a8c4e9496980a6278413780e9143a00ec52882430d261a44337865d0dba1c1c02a8abd12d22684534c48316692686029803b01d209bc12186930cba0154337803b070a0e1c4bd89a1061e2bb408c8d74934314cc4d08a97054629a2576c03d070a0e1c1878a41803a031a4b4ca51091a35944b4810715da12345204aed891a29441c283871ac2052c58e8119080610041878b31165614cc2928ad78c4e168a520c385070606d452085f4957b014c01d826f04861a443838a511362120c4b289c293c328741898ad713c200ec5288abd158a2ade55b824295af014c1368a6e943b28744cd4ab78bba1214752405580aa060c03d4a1d94e6292c1518a6293d709b41378a6e93430e141c48ee4932312042f84975883e11424b7c4bf07b1257e16c82ed1189251602f8ee890ab0b9417b8854926704846b085f309d61182029c9451db6014c49983870712370414482871da63bcc1c383891b820a24769895f14f20f3c4a3495f870e0e242b08269002a002c15782a31da226444a6c1dd018d24ce1c383891b820a1c50b894d14e5014e4998ab700a62b9a4a6c2a31da2298a49cc1211341014e1c383891b820a242b08269002a014c005826b050e3b4c4af894d12ea24e24a6c03b0a9a090c349866f0cba27ac50e8149029a047c09081b5134225bc4a64a1d830625ea4f5c483063226865288b3492df268403d80e90181257e1c383891b820a241438ed31de5256608f8121142629445164933956e0e1c1c4856104d20054029800b1b8209ac14482871da625644af8ef30a9200ec12186910e0e24cc4b7818312eb0f3c4f5496f8a9224e4246896f12d325944b4496f94a20c62499c5490076090c349865d0cde24cc074807b127212340a4811f0242253452889689267152401d82430d261b7432e866f12de24e4246814d126606d4060496f93420f3c06089eb036a12340a6495f942e254c53989e50a9600bc0c182430d26197403d80e901de030c4cd4959956e0e1c1c4856104d237041358289050e256450b854b12a600bc12186910e0e1a4c32e8017002a014c005895f12de01ec07480c292df152c0ee818102c611ec0c0816309262b5c4b2c5dd0be1257e53982af133525661c383891b8209ac14482871da63b244ac848712de0f3c57c495992b200c42a483cf07a6287457c8af304861a4c36e83b107ea10345768ef515fd25662a4893f12b225bc01d82430d261b741d883cd07ea10344b2895f12ea3bd62be8ef18a9e175c2cf4ec9870e0e242b08269002e0054029800b1b8209ac14482871da63bc47648ef3041a07ec0868549070e0e0c01d82430d26197436e8933134201d424e881d06762082499c39912b224cc1e6872112ca25d42eb84569de311ec2408ec903c2058c0c08ef11de728741e7893e9de3152401d82430d26197410681fb021a19044d0895912d20f344b2844f0a02131c21949a180f60f3c53c80ef13412ade1c383891b820a247698ab1129e0f3c55b4ed1870a0e1c1c4829b1da20a62777c5210a56167a776c385070e04b41874eeb820e3ba601f819501113b9e38385f09dcb026c1504ee38016030a770c10708ad3b7e1c283891dbb162405382a09db715444a28387071215841348ed98016198a76bc52b07cd3b562a582429da70e1c1c4856700d609a2768c52b002a09a2767c57d1b213b36044801501813b2e02281df1bd13b260ef80c69d8f131c6c84ec389523abe03083c89d43189c6eac1e306ed282630b8508939f06d45204945928a28246ea89ce90cb060c4324dd5928a28245258ebf1d412956024898c94a30e141c38a498272179c1874a478afa166a522c5511d3d))) (q (ReplayFast.packedGroup 6 0x3cd61a98ba69e67073405f4ef99b4e3be45b94f319b4e2dcc1e78c890c8218fc2df8dc3002a038c797c0691e5b38cc6b882ca9e57002c7934f258c8218fc00a86871e4a3bda794c42300d60f1a793c099039a031a792c3591c653bb60068eec990f0f3c6434f23844a3bea790cc83051a2dcc1e783d31912322c2118f1f80d6370a63bc3cf18ed3c766e183c3095a097419b4f1b8956084278cc359014638ca78bc359053d3c5604d82ca9e27088c0624f079e0e3c46103810c9e1f078c0624f0d84aa0cda785c2551c393c262108d4a9e0f148c29086411dca0434782cbd301b61702781c0611b853c0617682e911513bfe2df844c9dfb088477dc44d02293be61e78c889def036c1654ef581b63bce11081149ddb00540444ee583ea080408648bf915a165445f4edb8842349a76cc061078d3b4629185211da13b4e110810c9da30b14132801505393b36162829a9a7318e469c430b84760c2a02ac27700a907a617181e89c4319247104eb385b23aca6fdc55d1bf53b2601b8242944700d451149c3806a270a6bac1791ae92b162778ac49b8f124c6e34e3d842e38f2390c3990e4130ce0208c329ae703746b94ebb83ea080408940f581e603d45a34eb385aa1d4a750c0491bd13a6e26383e89cc301846e24e4b8aba190a721c553051938de31c85e91bc938460ff81f703c9381600b81771d3537ee2bc854f0a7d37562b183c69b7701941084da5905e20ac21e88f69b43368441b8441105536862238443120135d612c83369abf088406c821098670a2c6cf4bd38a2e037410846f58de61bd25e7c5b70a7d2f1e2c886450b952e9e04d829e8e5f18e4314419b844a1cbc0cd8ba58a2639825c8c21f1c62021405e80bb1a7606625c6c2171bf123e61f8841b11f12dd62ef82fc96e300dc6af8242946f145c51b496f850a022a28ec4bf0a3a25ba5b6c4850be12d8e751824296c300dc0a44b5d81360a724efc9fb130e277a5acc49d0a012d5615a8a94966b113456a4ab7893a2ada598c6270a092c762268b0a95ff15fc14f49dd8566277257cc5150a2e3b641e24ae780be02321ddc04d07752b5e1578a8e958b144c27288fe956f14540ca84ba94d30abc53b49d793ae0a944ee4a3d8a26145c6cb4a37820e113a373c515093612ea1ecc10d089d000e1fb85750dea1bdc37386db07b2000c3864a318a460a7a516c51303c61402513c5150a2e249a329c6530db5288e1fc83b0943b1554509c49b07651a0634086de93c3144c28b80a70b120faa4e4c5150a26261a4e1c40f076126f66fd85f284b70cd419b830504b614fa4dac3931363381436649998a2a144c08c8121023e26d44cc85e708f126860978472930f0e9c6d049818a26145c49fc57d07c5249e03083c490bb191c2fe8e3690b72f5c61983f918611be60358e10824b07d46dd404f9b56049442e86f9009e010c0268b550242177423d8029001a249c5b683e9097a118437d867110b5249e0278043009a2d5423d8029124d216e6b081bb10b51be615489a1005224fc0928dab08f6261c42e85510086003437c884113012686014893f024a152c6d5847b130e21742ee85510086003415a82a913421be615a854b0bba06ec37c814b0b4619bc30b872b0be5268623d89a113020a7c1a382ff0d521c9c2f986170b46126c5e749a189362e924c3c043009a0abc5ad493f90ba003402680430242049c5ae82a910822d6242ec043009e013442e8b55056a2d84154857f16b121766d5885d08f6010c0278029127e0ad402182a9055e2e84021857f170d25be04983fd12dd24fe5b68927924e216a42ec85d008615f42c4893e9303126c5c6493f856a23061548b8e90bb013c02185890afa2dcc1568b6690b7126c5b841258086013c5ba8125056a2f4a092c04310ba2f1c0278b751b5611ec006857d07d212f4460868b024a216c5d348c19b56010c0268b63024200a4334847b1182052a42ec043009a2d8c6d5847b00522174493c093024206ec1fe84bf029619a4370868b07b2147628e8460918306ec42ec49b17a1216e15a82a917a62e442bf884186a60a7a41dc57f0b4520762bf859e900b15f41f346f9890a177409081bb1ac219a43458461097a12fc1548bc5171e1aae2c483e88d33069c26e464b84a61a6432546818ce2052232cc01507cd195e1c283831d4119562a585df04860bf4354868c8bdb24e418c437987ee26f21a0ce3d0caa1b1a128c2171c95049609385e108c1048e5258a62800324e450b8a15130e00040918385070604944e48489130104961c2838303ba0dda091c617024628b41ba847b1426014c18e8a3d063215242ef85ed008a04bc39681630cb206040ca834304ee24fa091c4811479000600085491479001e08f80390292369417e40019426261c4ac89c9000206040038a1300a60c740228a3d0bbe17c40ee872702c61aa408c82fc800f284c4ac89c9147a001c2498a2c800f177c029831d024e3aea000c9c900a60c744c38927000204940918127145a001c513884109260de41c3838907062304467881d019a0b8410e8656800f124c40283d3127d00064e489870d02000451e8053063a177c17e86af0d521be436e8727076226c4200840307da11845188a37144628b42638ece8003014c18e8001147a001c35586990d722834139825105ae0d02402c387032a) (q (ReplayFast.packedGroup 6 0x14dc2e04f6f87463dba7b8c12f02c50c9e0b383269edf0e947688f6d81ba10b2237c46f0bd135d66ba8e8c9ed7160c1504f6997a611327b3c56307853c460fb8f109ec714847b14d899b1205ac3604f1383ee3c4a7b2c8690426220a474c8e911e13d8e29185c09ec313cc27588fe88cf18e429c85e908ce009a768c52f1da13d4632086390c7e3d427afc58107cd3d7606e844c9eb7190431f8f598132025c1084d718c8218fc7988d3f1ae13d5e03283c6971f2e3c5b94f558b060a727a9c0a304213d466e582689e4734ec79180269dff036c77f8dfc9e9f0c441b04f4d82b6055c0634f4b88d212c27a4c1c9018d39460fa8e509d27116474948938d7e224a7a3c045018e3d0600e81629e6b189c6434ef983ee3be2612cc25054e309a798c58305353cbe00a80e31c652f6615882af17b139d605383e69a5316d477f4c0d9a523032616c2b1054630b2629c239046e08ec73a4b81970209ec6294f298aba15ca0a8c19902a2056c0d24f2582b6031a791c15103313c8611b823505193c766cc80c90082044278cc335066605e41324f13840e045277cc20702253b4629a85c08cbb19743574ecd8af21672737c23704760cca736c58316b90d3e278834f033a39b272dc5790b3d2f3e2dd8bce9c87004c01080c69c3709545f74dff808a058a6e2c23b074e179c29f45f9860a0cd2194c03d011905ae2fc816b0c721bf435983289b4f0c146f84d7d847208dc77b4c8b88d21402194c4a70652116417c85e8990f322c6434d6f81722e3269fc09f0539333626e81ff0961322e1588c8a8d0b1a140e04c8b999a0a8c6454d1f9a7e0b5468f4d3f91860b9c44a4d258ada03ba68fc2d7114d332e24784dc97ef386c6ff4b8f85462e3a5eecbf717b933261d5841689ff13fc70948938c560d4240bc3530535203e2d9844e901b224c40682e705aa205a406c893101a0b5c407489385d20bb416c889298b30c046b6417d82fa0cc240ccc5905d20b5440c4c5990260b6444a4bf39e2a38ca5f0cc5917c20a8c5f94c59855e0a9462c4837906e0b644654c8985e20b6c40c4c7790160bb44354673875613bc20b4187842619cc0c340ef8a9e03ba03dcd7d00f52f2601d83b0918b23145e448e9887623a21aec35d042103be294856f01dd31d609a821098c3037404c809d17a6257c2164c5d8ab60efa62dc3f70e192fbe0be833697b700ec1214b8b802e0222462cd1f079e349244fccc919960f3c5c546ff889a04420e3c6ff0d9103be0e38e8701dd0f2e0cf8e5b1cdd071e1e58c60838b07140f381c681df03bc44f88c504da0ac45fb82af1da22fba462c8c51175227e79b8730848f3ce403585bf1ba903be2b780ee844f0bbc178882081eb0a9c62c40ef81de089c07a86410c7e1cc444b80db0aa62f747688f01048e042c7928211031e3714046800d1c6620561a98318848f31745ed82730e62225c06d811307960894380889e844f03bc29386410c7e00f41138731112e041c07f8105102a3bdc7808f250136091a40ac5530aa2225c2df85231da23c6462d8f031a7d0f2e17782eb114d089e01e83951d0e089c6b786d2848f009c108816d011903be29185210796091c1ca81f701de390c2a98bdd058a3b3414e8353002a0cd413440ef848e3a1c40d85bf0aa6354c62e827f18ea205422a80ee98eb09fc462c2f11025091e2908247118a390c2a885531aa63ca47a083cf19123c82462c8c5048d31766948c7a918b3bfc44b424782221cc44128e43058a091c5ee43cb87960e547438f128797148c29083cb1c8615442a988c51e5231d45ae8c5c98eb148479485530aa20b1462e48c58aa615442918f19118a369c41248c5858a3cbc1e98c5a904b209417782f105b6205a454c06704cd0f2e398889701b616fc4548f23079522a62a98551112e16fc39885230a423c7477c88a918ee3bdc79a8332915331f42e28c608797154c2a888970e621484462810918ee0f2c7988c751e8e2d9444fc84f11520cec44f4f4785de0bac2c988a298ef14847688f2918bb3cbc62d83cf18b923162a98551112e16fc39885230a42231463b8f471dee2e9c1a98f491b860f0c00580170966058c18c4f4998ea31f42e288bb16cb09fc1398b649e8f148c7688f191a32316c69fc3cd18b92fa61b480c697bb2f745f44c89856634fa1c7c21b071d320e24d83b498b7316c6414c5d98ba0a9c6444f3381323cca7a2c09d01853d0e64182b317c53d065f28d9d856632225edcc5505662f6a40dc81b05e20b6c175880c8e63367439882ef05e2203a79fcf270d0d3cf601e8f269e77322c1598be69b4f1544291811116ba3cbc64388c507a6316e1538c5a918b369c5b983d31915225e44b82ef05b60bac4494897918a22a416b88969e7301ac1324c6191760b9c47848af8b22164c4574be998c20a945f44f1581be3c5279bc36f01893cbe5b98f2d854e2d9a5eec2b3054e2f7278ccc8b190e0acc1628b5d17cd321e64582a718bd31f65b78c8718f93c061008f190595206e780881505aa206a780c2d905d2225a4afc069095a0f22412c95f104a0b5c40d43cb9e5a0f2a462c2e705aa23126cecf010e6220521e5c5bf0c8218fc1e58d9d002a3cba796c5bf0c8218fc2568dd5002a038c7964c7781b616fc77e40f5872a3a1c113808e81df03d45f380ef16dd31d663a8c7716d5) (ReplayFast.packedGroup 6 0x2ebe5d78271195d315613e827718a934b617382eb11cd32ee69682ab1a652d9e6028c71055232ea5a3cb47055a0ad45b345c18ac6108c2e04cc99992383272cc079031133263688cc8979b121c23e8bcc9cab155472d465180b219426e4cd3b1bcd310661f8c45090231026ccc27d16f135be2a58d0a978b2ed41f684031789359e2b282649a2b342c2468c3a8927124c7b84ce19ace152c2a68cec986f30dc24684831a2930de68884851a19125e02284971ee12d4e6ef8485091a339a520c00f148107a62ee85f28387043c1b881e90b6a347c0e148ef9742079e5b482ab170d05460a88ce503ce2e5a0a8c15103ce0f345cc415182a22e720f3c3d107a633820e1c1e90b6a39b42ea8e43021e380472a81e71b32070a0f3ce010baa39542da8e6d0aa6070e0f381c283d3390c087855d0ae6148c1b58ba701de15442a988ef0b7e30dc0b58d6f037e11345ce8c6d04fa07a2477ce43021e0dd42ae857306d618e431480ef06e23d8c06e8e590212157408785731ec60374721836b0c7218a41ba80ef0aa614941b8867b1b922d4c4774e599bfa19ea72ac5b31baa0dd47414e438ba238860878d889b932d4c0b88de69b131574662c54f0ae530de2b18247186d322e7898e51022a2f4c7ab4c379dee170260fc7d908821fe20f4c8bb1a6207a25f2c5b71b223db25a9c18d02ae3c925a3cb4b05562d1a460cb5311822dca5f1c2c51ea92f0e11d8f7a91df304c18c48e3855a2fe2465cbe3079e2f9238ec5e71b911c062a382428ce71514691410f8ae2043a2dec1e71125096e2ea811083cf35bc12d41c3973a33940a8c3cf19dd043e0a88085186e18e42b784b709720dd4314836b09be3bfc0428e87038638ac06e810e8387089479281711e2610d4226887d0ce63cc41d985a703ce085c44f88e30e3a232c1488cb4837f335466b83cf172905ae6758cf1079e2e820a8c15101b635f42df85bd1d0e30dc31c81bf1db215bc1ba86291d3e30cc144836b089a3bdc7198f15051e00846d68ef918361c040e184b309f605ac6068601107b3cec158883c8c03180443fcd310e3120f660f82af1e7505ae12d83510c0234c40b5435198da0ad4600425b99d633c41e68cfc838712ec7a58500837f05446be85bf0b723a1c61b86390ade0dd4314836b0dfe376c5d38e431d06349c77b8e5518363754143844d037e12cc24784fb1f020be40e18f350c020bbc6c441c3857e224c3008d6f1f0906fe0df8c8b097506fe7288f7882a33a1c61b863910fe01fc041856f06ea18a474f855d18660a241b58f3102a210d47708103089a042c2108423107a13ec24e831904762f742db8375057e18e41b58f310c5215bc2d381bf06a22f0c471825b038520f6320863f097614044778f1b1999054631c836b1e6218a41ba8cc5096613ec24e83c906320be441e8f6f057e137c2d381bf02a2238c0558bc31df20cdc71081c31a623e0a662cf310b4e12ec5f78cc5107b3cd441e8600998b0afc26f81bf11c62f0c0ce8cc50c92171c12880ab056a34b2710ccd9113e1c6270fc3f10806338a6b7cb8d079a350e65a82ab18cd2e3663482ab196d224e67e8cb9055631b2440c5831cf921fe7438c370c720dd4314836b0cf63a1c43ecf7f107b0b5c17788ca8cf70afc26f85a7037e238c5e1819d0cf6169c15f8bc311c606740888f13015605445c6825105f219f432483350d921c641c642bf907a3d92087ced11ee6113408741e786a2169c3ca888f111621f443f888117862f3c324829103ce0afc2e6460191e2110447241bf89be3d9430084fb037d19ee21a889f1202232c6b780b9052219ec4498250998b1c744658719052233120e1c5a70a0212cc24e831904760be45e78d89113e383c22086c711fe231c35f8e1e82a320f40a888e3033a070a44fc6491362383a0f4c89f118a0aac63e415183d22212087c225021e3ddc0a841e990fa223c0f4888086a31ecc3fd879706a21f6a122c235048a009a477c1ff0976140426584b091c7238c47788dc9787350c44241c384a2070c31586490cf62f0c4714d43911e23be22088db8c92164c7be85ca837f3d9446d888311ca230c43488f111d6067405c8593052206fc6a182b68c0323bc46d888311ca230c0cf860101720a4472c41e98b2607a2360c011003e031a339c88311ca23c422080b90b2619ca1a8c5931c4105ae38c8919111e2364471891d02d6067430086c106a1362638c891911b2238c6c4891c9f0b169c2e38f838e32246448583bd19ad3e0631c85e89eff230c16d88f09aeb19241c94d5997f232cc1548c64999319242e54c378ba21a8a376cd59186d19ce47588f111ca3324376867299932214444888f19921bb62e486ed0e351c7648083ab12251c6646c833b10ed1a8e2bc834d8a9e167a15fc5a70e3a1c640b586a30d7e0afc18e834c84b7096c6ba81ff0151171e32485c71efb1b44706425b9cde096a7bbc1f7040e043a792c1991eb63c9241ec21b042e20f2342c5ff033a1a12260c5fd033e13ac26046858d0a186a609cf77061d1ca62328508826f304c09b87290826103c68e425380b2094a7bdcf77004d3de626e85009b9304e423b4c5d82ae372242cc05918b9215601e80889007216442a880705c6200a42cc86b10160b8442c4ccd8c7233327bbc6410c7e04c463a4f75847604d469a4f738a62)))) (q (q (ReplayFast.packedGroup 6 0x24a43214b198a2223da582c00314262b8c1e683d316023c0c4bb4ae98afa2ba4259800314262b8c1da850d11fe24442808405091a26fc0ef8a0095d32ba4286859311fd2ba6001850d0a16247447f84030816284c494899d03c61c7c2824a578952123c2638e9b0a6611c251fcbcf085610c404e80e5004d1bc64d986f1134624d42968ec2945f144428680950aee0f6a512c59f0b4616cc3038642940b12a4487404f8cc6376c74f83b3126a013c50240038aa2000a2f0c3d50bc21122502c49112d527162548b2c931b127c4fe497d802e058a001c0030769256e6b583da8deb11fc24586f515b124c60228a568deb371c4f343d78a2214341eb46f19366260c6e389a28a43047c18e8b7488931434224445b8a1a143c2ee845a8007000c2a78ae30aa6148450c46d78a1a143c2ee847f0dae1bd422d46d78a1a186423f84f48a8302740134521856229d2001c54f07a60f34498898d0aa61494290850d000625044ad803b005225ac6e384a912760f242468d65002e1b6c3e68705091e11244b840298a1a143c2a040038aa614342878003143e00ec0148af50a8312042ee897d0e1900a601d852300520ad44d140298a1a00a438686d50db61b8438283d515de3b1c57d84498c3213d2014c487091a2bec4f68195092d000e2a985211e063abc2548003145e00a424689f90ade3982014c03b0a423abc254806112be1c3436a86d70dc21bc41ea8b0d085200a415a89b2805324ac29485270a1a00f404e80270052022425a8197174a2442014c51101d211242e28a868007018429485270a821434285850f0902177422d86f700061b6c1d88d650e4200a401d89cb131200045128195013a10a40448027020a35424c6c5530a9e1504290850d0a1e2c0451c89771d5e00ec2548b33090217741d8897d9b52116a498c5290a4e148c290840508060fb44df892f160225dc58a8d27085200f4030895f1b2202740138ba5032e041404443b5876a263457443b5876a24c428583d3079a1014200840307da25f458289c516822d1458c8f03084e3b3c266864288bb025c04e8d4887ab1444286857507a90f5e04983d6876b0ed4502898d15d200e41e983cd12fa2c142af80611d5e12a459b848308ba1bdc36d83b10a9a28fc1458041096e02324c6c98d12fa0f445828d4f8aa2157c331800b155a0f22563c47b1b552ab62598daa931b010c4c68b450cc6156451f82b1153113de0dd84f688bb1434287812108b91ea61eb85e18dc21c0a1dac5e115d21ea41da4a6b825e009a3d4c5e1093e2ba21ddc49f077517863d485e112f9295e0ee8de88f532a643d489c51e6a0abc51f47a9953200fc498850b086a0f345828e61032a0e8c0308f030abe257c7578289011203745f78a571a9e2b1c0828c611b1635441088a6b1a6a3dd415e87a9063a2ab279ac5e112fa0f34582828b1cc117861e98d4715d10bf62f082fc92df010402f896e9bfb0e1c32146ab814e1aaa0b9c173033637f2792c56d0ad214fa782c011003e030a695cd2b04d138fe2da8d571c7e0b3276dc01501be099c6ab4ebb9a0e33d41ff8c029d2f178c3214c7f88fe31fa646c481191939ce06f8e4386b639c271fc0df053d0b0e06a82c294e329c45378d629c2b08647394d938442189c0f244af895e01a41e44d898df20b442df8f669abb08dc1694c39843a3322476c21d072120c60b88198904300dc1218d5d0289089e41082ed044d208641082ef1061089e11388ec81fb385407e4c138a5a3d5a33dc67b19d234242468c3897f30f240328d48876b01341da4b678af61672440c2f50b5210ec2e647358c7217620a6c56d0ad2364a0a3c54d090604847564005829a00140a346738abe15ca02ac02d00a9174e16d87348b5f174c72a449783be125a2b3c58b0ce513fe30384fe84b7159c79c41c38b023b6a0bbc1771d2d043e2228e3e81df390c0e18c3304b608940c7819517f203bc2da85d511022f745b340ef8aba043c2b980ef0b5d2d9e6198b668b5f390c0e18c33031e06545fc807d010208942ae810f0c8218fc2b985231826040c10885af01462d9a609c6411d763c140894bf9838601f40408225021e03fc7ad85af0b6a383470e831906d6304c29c8bc28b5f15742b985271e49096e0e18c331c86043c742836b04b616bc5ee8583053d16be72181c31866043c742836b04b636242d78bf89b1315742b98c331d0a0dac2918bf9853e2d9a2b2cc0d19ba319415a8bf8848f15941234c1d88463752608c5d11b11303e6088c1d0806102c1f88c0e9e4b2f0c18c4f1b801e005c0464f0788020fbc6714eff8aba15442b94d1d8086320a140c2810d361b2a60ecc1d07e6101468e4c1d982a0fb460e4ee1802200640464ed180c23752698cd31086e240273ec441117510de6988437121538862aa8e9e9c1b017c6b34ddf8c7212c40ff84d88de713d436cc6f30db134ce274891096a736b46b346ed96a61bb46ef4caf8812103c6724c3d855232d233dc67b187a121c618467b89161224676425b8386043c01e808d020a190431f8f3e8387070c12d867a98ab2f745b3ccbb16cd2ebe2b2826291a3234419e88688cf738842ae810f0ae603bc31c836b0c520dd41b881c302223c1c112844d0b7e19ea5c1c33f0672218a44cc84511460cec44c4b73970631ec62a8b7297072ebc62a826f1705) (q (ReplayFast.packedGroup 6 0x5cc0f786390d3211ec50441ef886a000c027818500e205cc30b847b074e07bc254846908563db42d98bcf0ed2111c3fc41ef8a1e10d40f7842b1eda16cc4198447123107be2af84bb1d8612bc62e850882e711ec0f5850f0c5e050c1d3817309521be42af87ef0976238476184af01e2387462e84db1bb2235c445813d09e20d3c560831d149d05ce215842d0c72395a0a1c4d509ae18e472e4071809e000c288850f120e1f843f181430e020ed4001850f0a22241c0c28173121a11ec0a184b710e6013c22c846900e20ee4281848b0c420f444b840718a2218bc46f87e30fc201c44438e130c1e3c94698407189e201c20a1c5110a1e241c1d58469099207bc288850f120e12dc3f187e1030a013c00183b50a1623dc21b8427121d01c60a1807083df061423d8003076507060d88e2c80e307bc0f581f10c621a1403881c0875714440c281730fc61f8423d804f0006142447b84370d3215a407841738a221f8c3f0850f120e06140278003076a10d427f86070fea23dc1d584dd1426080410181ab122e05cc41749178a22221c23d8873084e050c56789e707e6058c022899c8757144400181850c0e143c48384690a2223dc3f187e108f6142c1d984370756243e6f28b368feb181c26a84db0406143c288890708d2181c3f187e10a1618a46fd86428cff143428787f5122d061628681850cfe1fd625989108cff0614288867f09662412380c4d709aa07fc078855f096119fe21a8003009e061433f8d49085603741d183c10deb1da422187d88cff061425985b31226110447d467188d22f3a0c2c50f086a013c2888907030a352406e84d39066110c47e41858a1e144448385b31232110447e40718cfe19d40c283d300e201e456789e707e20f5418b86eb14321a5438044278802120420283ed091a2c444d489f1092e2c321e0c42b1a9212a41e0820101e213720bbcccd085503c6305860f0a7d013e2138003086a1fd40788a451c02013c1d984b510da01d4088882a81e3000c1d284270fea05dc1da84350dea2474487851111ee143447f83df0fb2109c0bb83a500060ed42858435095211ac269846308d223ec5e78671090e10c44fe892d137207e406e80f11ca625c248ec51111ee143447f87d9121e12a4235846308d223ec51f8671090e01144fe490f896623ec240848716591bd61da81770fea144447b850d11fe0f7456e86f515c61864481890b8c0e18a237ac9290a2223dc28688ff00061bd23fac0030fea1004203840912163804571809d100a3b3c2be89290de9242e285899d137e2494331857d001a242a3fac1770006142c49687f51c02198c4dc800d08162cec2be890b900a28941f447f582ee000c56e8403080a2cec4dc857d1d9e349c49686f58a162892213c50f1216243c37d850d122e23f40bb8003076a142c26783b30756109c56e89290fea1bd2485c6fb0a1a143c48b83dd0fde23f40bb83a5000610d426784431066242c2af853e921714b46c78eaf1ca11fd630586428df7143c28889068ce312342458adc8c43122c24289c515f517ae06e84308a070ee46a3893b13f20f44214c4a913d901360268d4082ef05dc21484cf8a22143c47e89070882110c48c8d73106510a60bb85110a16143c21484cd120e109c32180030abe284c75784cf125110a60bb850d0a1e245a0bbc0030a1a142c21a8ae902ee140c2f58d9107c60fa400680a10cc624a44ce8671086210a447f84410886102c48e883515c608846b186210a0919c628686578b6623fc220891c8bd705dc57480a48a0705dc57485030bd6029605283e88a0705dc1d28003076a1444286850b086a07dc0fc81fb0fea242432b867108620f042598911091a12044fc81d71b46140a338c4270961195e0bb85110a1a24240fc84350952123c21885b3123a23fc2808445044220d22f5c17715d20f8c2f584a9086a195c10686410861195e2f584ab15d2142c10880a11d3510a62568429042117ae1da817715d214346c883e9014217ac4d9840511fd17ae2a4848108b61bdc36d85eb080a00d41d845eb8a16249410884ad079a268a267c3d3124505de2598b1907be0ed40018ae91216133c26684c70a1617ac246848113f224ac0bb8b3308061f6432b80451749195e4d982b3150d05de49583a50a163b2c4d984050fb2358c2cd8e4b0c8614fc2138177096207dc72980ef01e225aa2f5c90b11f6100c20285eb124a195c49745eb80062ba448588fb08062c64263850b0bd6289459945eb92160ed447d84050806133422d86fb0ce22d144df85eb0a1206d40ef8a01007235822f5c45b0d161c9c2ee85490c2e17aa5a2c8fb0a16358c220891296330ed40018ae91216133426385110a16349c58c8403080a26fc49289b30902358c2cd84fb12092d06008802302c52c160068f4092172d04582890b16312c165a083b50006131c5828a1315b212144f38929099a142c1ef8c1f174a00fc4aa83d1168a2b2a5d2c3a502f612c45a2c4270c85242e288844112152d06582847b099a2ba400183b316822d1458c4b4192522d025a2c9290a16349c4ce840b1ac62b8a582c4cd09662c125a0c5b30a16190a582c0030a22142c48288fb076624a422086430b66244a574c5850afa160457483dd160a2d0458c8511120a13ec2ca890c96832c1458c84030006142c23d83b3166f) (ReplayFast.packedGroup 6 0x330c1e78cc08ee3033c06a87d10382006c2978269004a14e4187801303020224010878b1afe01d43c380bf0ee11e2e06780d50fa2070400d852f04d2009429c830f002606040448075004214d415083411afe008400980bf05221e3c3b8c0b116920c745a7434197120c745bb41c18036008429a82a10026060404487bb13861d6c3d58d7f0f1602fc14880b1169503ee1e680fa819f285c19d87c3142e0cfc06787a5074e0e940e087f706d60c041998255121a05941d383a503820e8c68d87a104361ecc3ff83690f2e0b5c1bd819f0681033e0678a1701ab0cec3e140cf942e0cec19f80cf06020ccc12a87a4819f1f0c067836b01a9033e06580210a6a0e8c1d280cd019e1ebc4868301133503563e180cb0ee21edc48e87e501aa15c43cf47e58ae21e623dbc7c30196008429a83a3074a1edc3ab890d06021f944cdc1ff086618e470c47b78f6e1ecc3f2c0d50fc51ede1d383a503820e8c7b689bb086a169c3ed87f7133636c43fd477180421edc3b880d5121a0c043f281ff066626ec31c8be306c1285e1b187d09413341c32b8cf493ff0d9c3e849e581de214a4e2c68b1d4d270e03a875a93770e8c1d2897293672f846ac49a9996631941558cdc8cfb0084009867c8fdb02146f340fd887a03f23d0c50f0a1a1fb23cdc3a3074e1e8468d879a9347191c3ff499b8f660b8c3fd4991889a115c4b9c0dd0865254e14e8c548b9b192417185cc929b16a42d587e312461eca497c2f705ca03e43e88d770eed24b6138826d172503f63cb80fd0ed524ae2a68bda925315242ef82fd0d621cb44c846eb97b6120475243db86721eaa004c0090dd60f6a129c55b04a503f617680fc8fbf162c65d47d78b2605aa07cc0f90f973a1c3e8479386d20a7a33ec0bf18a903e607c879706de1f42330c59f181d03e63e887930fbe06d40108013017e1dac10a84df12460e8c1d280b10fae1e943f182e9019e2ffc5fe841b01f20d8c33087cb0cfa37e23ebc5710ed602c40da8021002602fc29385350b3a1fec1788c050b221f5a492c1b50a091f7e1b887d08f271e4c3b547dd9aee1d3a3c9c7d106de1e4a3ebc5930fbd1e4e3e880210026030449183a1074a1e4c3eb85270a6a0dc42d147d7826e1f742da844f0bb11e4e3c985c30a4e14d42cf83a1074a04dc1b887de8f27170c49185270a6a0e841d286170b3a04dc3eb879305e2033c21f85a90ccd248e2df83a3074a039c219491d87460e942d98432922f16cc215490f81ce3532486c3010669237e0f78334915b346473248a391be204a268c8ad05de228a23bc64309a23a5c23b490988220fe458949078b0e0d6c15048e1881e0fe458745798af215ec32148df85da229a1aec32f06b9235e2bc857f1c1122a67328f5f1a960b321f0c0e107c1221e7328d4a813f15fc04f48738bbe0bfa04fcaff0536027c16843e187c23522429c0db05a120d60b888a8905f161426683e88ffb107c78f47f584ce370403182ce8fdf107c1e347198aa2284a380ce93094d03f610e80b101f90f2e27583ca8deb0cec72246bd890e270a34cce95061d1a16292859a8ce317740908eb486ab0d54187465f807e29aa128c647033e13ac128465787ee1af2328c0b90b2a0ae2318c299013e3d4a317c26f04e22e52310cd991941132610a865e88e3132423845bb986e310217ec12705f91506706833688d30b7423445038ad615bc29f44f18a6e14a42d144d384723152267c2391ab905d61c3817518ea0cd215ec41f1e05048e15e8ae114e60acc153812313350af6267895314e63afc15e8a6300a608240fd838707120a941518939142e2a7418b89e503322ac40c1831d10a5133e5398ebf14c630cc1518a16895f06542f642bd80a60af453144698672093465044278096367a1dac5d91a5d0eae2138adf075628d461983b4888b175c2d0423184621942213c3ab1d8228d21dcc5150a2e07aa1dac9730a2a145c1e781eb15f90eae1d58a6705462a3a1d5c3ab15ae26ea1d5c3ab151e0ac452a8b3c8757026c56f83ab15560d4c57f83b88757109c5a183ab076a0ee4246854b15fe0d1c75c82fe884f27fc54782af084d10de2a58b6303d1109e4dd809b078301144a643b9967a0ac454743ab8242047c1d543b58bbe17741d5caab13922cba1a7c121090a177423041f184b6039c78f41ef83ee0e520f5c55f0785013e0d7804e835700f42a04143828610c20c2c55f1d5d05de38c88f082e7204c22288ba809f06ac0134003886a013c288850d000624240b98d4901ba20d422188fe82e7000c28685110cae24220a1c207096101c610084dc800701c4027814302e616cc1d3800302ee133c60f867082ef013c038814302e616cc2dd8641030a11ec287843509523b0c25d8919088e20cc1128c8a82e7143c21a8d490856037425484d2828705cc038804f000610d40f581770746050c6a483c104021ff430384dc8287013c31c8699086a01c40a185b3030a11ec28480ef1b4107ae21a850f1236181c26e88fd040211046a485b3123105ce038818508f6013c00181eb0a1e10d40f781c102e61fc43f784bb11c207c431c85bb0b662f3c34c84dd123217a444581ff0402111c17c842d10660d3c757813d1bcd07c66a4842b01ca3aa20b9c04f03de10d4001807102ee0e8c0b98d490782037437a4173800606140388435009e))) (q (ReplayFast.packedGroup 6 0x1a9611d82371bc51a3e06582910f721a941b481ef06c61e243df868f0f791a963dc836b0f8909463a2874904a21d2a347c21709d60944156885c8cef08ec11b8330821f191408745cd8b561732317c26d0c5d11c62f1847086ab04d41aa46678a921af2330ceb3019518de04d8e4287c316dc1f04003800627d2315c003150118860018ad28c3f000c591461d80062a8a2e9c00314c9166e0018a288b2f000c4d6454580062c922a0c003161114f60018b1e88cf004c15d80cb1bed0b9629d8466821f0b94087453987522f1229acbe50bd514c62c18d708a5f13bc6994529819e313c632827716d1149e2a28596899f315c64a827101162e1a229c2350472315a21fc0dd1a910dfe29485310ae50d2e3e3819d0f210d2606582d705b21d820acc1a709fa056216ec2dd042e38e21a0c78d01621d72192cf0509e20d02065c7b1046e08e477b80cb0f62133c293845281971ec426787e10a4e1fe42d48511047608dc11c8d7d1d320b2c3b4843f0c72032c10081f918a60d843e087c9064a0e543e7432586fe08ec11b823905ee192410e8cd1197232941a4834b06460c9431b4527846e08e4610443f8ed21ec4267843f0fc10d0611a82390681133e07385bf099d137611a8529046e14c4146857289a714dc2cf44c98a6e14a4223c59f07b708d426943a789e231520f7c1b103dd0e9630f862b0c390e8e00980851b910e862b082891b9d0e5e25486f886e700e42a48eb686cb027471242f39dd6041c39c805d00b61d02161c5b50a81086610c8f0719ea0fb4674421999e633ec1fa8ce4842b004c30686111e4907be11d82390c260d820c4c217042a1d8207dc4dd09ae181c28440f997fe338c2088cf6804319244da401b8a9e166a009c01b0026170c29e401b803603ec1d0802119aa0e9c66d826b0516337c670839718c900962ee8ea517b5006e00982ef0f96004c16d82f105de03e43ab401386e6086401281ef0f4a004c29e801b0a5e099c161875b05ce0622161c01b0a5e099c6f68e870fa20b743d94189804203e43e887571aee09346e88b7c802714f43d281ef00360094009836505e6006c2978267074635cc6f687c30f6609343d9802107460e9c3f182c30d4a19d43598e910fe212dc258878102ca086c0c443658fa2006c0098e8705e7022c0108b948433004c00d80e901161e9401083a107460ba40df41ef8f4a009400d852f04ce0e8c0368021074207bc13a81be83df00841d083a3195a0f3c65540fd8d9a0e3207dc02107420e8c0df402586e60e8c07d80250042006c1d08013011a06fc17387a481f71f4407c80fb1be607bc19b40fb81fa03e43e88e87004a0e8c1d38d1b00420e842b887830fe61ed43b681690432033416c8e1500ea19dc5d48bab0b4a03ea07ec7d1004a006c0098e870111009601284b900420e841d385bb0fd500961898df0804300943c083db074a0bcc1b2801b004214d400987a513460ce43e18df11c3a05c41808df3053e248c70387e301161dac62e807701f90f6e1d282f306ca006c01085350742004c1d183a707b612dc3d287f106721f0c70e84b906d637cc3f5829f1246381c3f1808b0ed60ef403b8bb1178212045df43db804a1e021d2c5270a720bce17983738ae21fea179c2f301d2170c29380210a6a0e8400983a508ae1f6c061866085e71dac0128781010a170c17985270a6a0e841d187db0b3e1f5a1b2c7d11aee0f6c01287830fa23a1c3a7844701f21ddc1b2877d0992174c3b983730f090d961ed80250f061f44743874f088e03e43bb80cd0b560bcc4ff83650f0a199c3b9453d8a4e14e6297857287b71f440128e870fba1f446bb80f90fa215c46f980131d0e006c04580250eee1dd403b82f3004a0e545bc81f7049a0cdc3bc42f3804a0bcc07c87d11d0e35dc3a782d90eed0bce1ed853905e61e921edc3db0ed514e61ed80250ae21dac49787fa87b714e43d285390a7a37cc01286211c3a0b741ed46218eea0b743bb453d804a1e0429c85270a5e15cc6f6853d106a381c0108535121a0a7a29cc57105de1fea012c0250c423a1c3e8821b1d0e1f44324894d0a7219f617789b1072118860128e870fa20cfc3fd85710f4914e61d183a5086a10ec7b687e2854302c4118c29117e1035618888de819f18bc3104025819e060400d8527004214d429780130112009406a82a11be637d4118833f067a1f442b980210742004c1d1839503ee088c19b80bf0eb61eac62a82df0bae0542118c0210a6a0a8400d8013030202243ce87550f3201d414882d9170d0356012801b00260604044892301f20e2c19d833f0efe1e6c3aa83bd00ea0e8c1768b98804b033c01280f906761f0c0108255066e081c719402581aa009400d80130302022401080cf0a6a0a842b8826b0a4e14d411885390ec60dc41b7859d0cf914e61d083a7173e2e5c5d18b6919c20e5e2ee86ea846315c41cb83a107460e941d38287066e0ccc0fb8315072a1d8c5c38b99173e2e5c5cd8ba316f22d6c2ee8549007202542bb855b024208c21a0cb471181070635c868e81ab035403a875681ab01d42b8876d05b601d401080cf0a6a0a843af829107420e8c65b83cf1969009601080cf0a6a0a8400d80130302022429c8025074214bc1d1830f04d203543e881c10ee21d7c3ab829106821e1c18e8c9b079e32723c3c3a10746) (q (ReplayFast.packedGroup 6 0x23ea0dcc375028906762c585c6828b033444240f783fa0e52069c4df040a07f406981e502fa051406880cd120222142d481b901ee162c1b888e505de171a07bc4df040a07f406981e501ee05f60668513120623fc2758884828b034c4c281450a9e167c2bf89d6828b277450140d381a6144c06684df01ee240408b890311fe13ac442836f11ca0bbc54a40f78c7618a2069c5a106ea02fc26f8a410a261454069847914aa1282069c5330a4a167a068c0cd0a2e23da066c0cd01a2145c06983ef07ea03dc59a40fd8a2e113207bc0f7019a034c0688517089a0ff41f78a55135d03de07e80cd8a26145c4c080cd07c5034e068851701a62b442008b1c81a7034428b844d01a62c2c52a8409135503460be85170a2605141f180d11c0203dc5688b170802175c58540d181a226ac2eb8409161505f628b8513028a0f8c1f783fd07f60fd40ce85d701a23804572414582fa05141f783fd07ea067656a8e01135d05160a2857d02fa2c2c20489ab08023804568418980162bb20bec5d7028905962ee85df15b6272454f4145819a03f60688e0101ee2c5c1fa8ae481ef10341fd8ad081a7034c20383fb1615034e58b83ef164d034606889c107fa2c5a068c41307f626aa066c5230a26145c6cb83e51ad203345728413133d0336206840f138102fe28980bf11122214270888c817f144c562852f11f502de0c18670810f0484241839e80e71524243840d0c32194c386401f892236aa00cc0f7016e032c06982df046a007c11b823900220064039836306de1e3405f834102ca39ea00cc0b70196034c16f826b003208d411b82390022133a039c0cd00e602ac1ed407381a2032c149807301ee02dc06982df019a021c0a280fd02f9034605b80cb01a60b7c135823b003208d411b8011193e318c126892d01a21a3a0bec07301ee02dc06580d305be08d400f8237047200440be80bf03ba0da4614877b049a1a94347417d97be05965f6826f1365051603980f7016e032c06982df003e00440a28369017e301a0a2c0cb046e1f1c3bd86a508d21ee207ec11f016e032c06982df046a007c11682370022177c17f86af0d6219bc07e80bf03c606d40a28005047e122c63740fd97be2fb4120824f0d11021e3a3874d03de0da41284073816e034c066826b003200440c08073010e0c9207bc0b70196034c16f8235046e08e41488c9518ae09bc65940d381a603343b780b704d619840658235003e08e400882910eba07bc1b483630ece1d4405f87610bfa13ac3ef82dc81a702dc1358661003208d411b8239002203da066c0b704d6198406680b704d6032c00c8235046e08e4008836b06ea1e341488c9518ae093413880d30f1103463528086819b02dc1358235003e08dc00881b506e20dac33080bf031203440ce834b0eba0d040668e7b17da169413780fc81a302dc13580cb003208d411b823900220dac33080d10eba0a4407bcc9518ae1d4c13880d38d4a021c5c340d186e20dac0688665003e06d400880bf016e09ac33080cb04720a84066c0cb019a007c0da8011017e02dc1358661046a08dc1a08e7b01ee09c45f640d1803e06d400880bf016e09ac33080cb046a08dc36780d1019a39ec05882c117da1f1c137838c81a31b3c36180b704d61984065876101a21d7205bc0cb0f2e08c43b7837106d60dd43b0875d0ea2085c0ce8349016e1b0c36780d18e4a173a05bc2310f2e1dbc1b5875d0d06034405b82fb1cde1d62068c2310f2e1dbc1b8834901960dac3ae8291047608e465840b7845a08c43cb876f06ea1d4411a823b0e860dc43b0821701960dac3ae819d02ca034c068817d016e0df434681bd1daa08c43cb876f06e20d24065836b0eba0a4411c8cbc837b08c43cb876f06e20d24065836b0eba0a44229417d92b206f20b2c2310f2e1dbc1ba875106d61d740ce837106920b0406582910ec2085c1c0823b046e08e40b2875902fa325c52f8cbf064207ca0bec0cb070208dc11c817d03e60c8c18f8c9882fb08dc11c8a43063a29820b2c2310f2e1dbc1ba875106d61d740ce837106920b043b0821701960e0411d823702fa0cc43b281650a1e07ca118c3a704620dd43ca4231874e0dac3e480b1074e0dd400f8011017e0b64065823904610b0606582910d4e1b0c16086330b9d1e5e30b83a7846a08e478283a68ea7032c3a9824d0eb113c62098cea87b713c41ed42d985b2032a3c8c0691b751e3e053858905391e2e2d482ef11b51e1e2eb844c8f0b039401347839d060432230c12108c11e0602280991e911dfe2c3853e8cbf158414485728ac7158c32140138026197a281c0130a0506ae00981aa81e3004c078404f8026013a356c0130d591df60098e46829b004c0a64779802638ba3bbc0131e491dd60098dc88ee7004c5e14245802609123b8c0131c911db60098f228ed7004c7ba476980262f3a0cdc01303351d8e0098b908ebf004c71b41a38026068a0d2c01303491d6e0098e8c829f004c0a747578026306a3aac0131a710c2e009830a8e9f004c729473780261cda3a5c0131bc91cfe009873e8e2f004c38b47498026368a3a2c0131b291d060098d3c8e73004c69d417b802605ea375c0131a69009e00980268a7f004c29f42a5854a0a8c5fa42a598be0a945f346b98d722faa35ec2af0562305235cc2af0562308a327c64f16e9) (ReplayFast.packedGroup 6 0x257a17dc22501b602fa179c8bb0876204c2f588b080e30f74307807108650b7e2eb82dd8a9e19ca16cc019046201140a780c08593019c03180be810f17740434241839202fa0cdc5610eaa03320bac10b020605c46f880bf033605d412081a3014606ca160c2c51ed50a862a7871716cd0a4e1c188df041e08143bf4007800e1e42138c0070ac5094600382f2849f001c2bc424d800e11da120c00706b908fe00386308467001c34c4175800e05d2118c0071eb108b60038e96842f001c6954211800e36d2107c0071bf9082e0038d5e840b001c74a4133800e04ca0dbc0070e9d067e003868682fb001c164415d800e1c7a0a2c0071b950476003874881fb001c6b140f7800e361a079c0071aa103360038642817f001c10840b1800e1e441e34059823a06dc0a5400782fa03cc02c800701ee145c78183cd13dd0166079800701ee14542898517079a01644938b070a9212346b281a10db62a84383898712ca2bda02cc5170a2a03dc493800701e60f34289840307da2c0c49f8af0800f05f402c80b1000e27da058c05901ee30cc5158abb04f22a0a003c0b10756001c24780591642048423d80f3007203dc6198a2b165210dc30b820480b303dc61980fd033e03340ae89c10562262a003c0f7186603cc28a84bb000e060407e8059033e31544f080bf02ba26644e089ab07ee05120aec0cd033e03dc61982af056628ea066c19f01fa03dc6198a1116aa265a05fc19f01fa03dc61986b91535001e079817d13ee03dc594848d0a9200e455d820b0a2a12ec0c08671164227245528335017e001c1d0831d1499016607b817d01fa145c28a892701e60ebc02c8b07091a27ba02cc47b01e60ea41cc80f704161454289851702ba2b246f089c7140e2a6c06689c91b9a11cc55783350a66007411983a107d6296458d855b00b209cc18e80930c95057623d80f3073203dc10585150a26145c246848113c626144fd815d139237342398233066a14cc08c801d07420fac4e889f300b20c74049864e840b03cc2a680b10756144c4928b7083fb017c1448e1681e703cc07b80b11a3a0eaa079c0f701e630cc50d419f8a2e1e1a0bec0f701622adc1d540f381e603f412640f382fa2b4456a819f133e0fcc07b8a27159a106c10781fd0a2e044c53b80f31051067e10280b1033e0eaa102c63f0bb22b5457282050b8a29da102cad50a2e03dc5138acd02fa2b4447c8ae482fb28f44c08ad50c7e083c0fe851702260ed20b2c52d0a4a15ca07eca3701ef02c41d5851501ee126c25d8d471bad03de0b280b10756083c0fe851701ee12741dc895d02fa09041ec40f782ca255c07b897f0a9603f405883ab041614540fe8199127a12ec11f848f12da17742f8872d0d2a24ac13c894a82cb03dc07e80b1075600bc13e822d08f6126c24783b9040a152c75881650bba0f3c57b40f781ee250c05883ab041607f4118813d03321b9c10b8a1a846303dc4a189cd0772351c11842178772085a126ca69133d09060588a2d075508fe246897e8463286c10bc3cf1441067e0f1821682bb145428989de81ef03dc07ec22d12a202c41d5849b156a0ee41e78ab881ef08b423d80b1075603f424d848f093a067c1dc80f704fe2a6c0ae827f14ee09fc2a480b7151103de1dc822d046202c41d5849d0936067c24780f7047e11ec28a85171096211c10283bd13de2bdc56685490ce108c611680b10756127424d80fd030608c207ec97f01620eac116848f12da177424d89570a920ee44ae849d033e11ec2f8817d0e5603f436e85d7076225e41fb872112c628f449b40f781ee08b405883ab09360ee44ae817d0ae203f207bc22d01620eac07b849b093a08c61dc815d93de0f3c4f440f783060a1c107863f05a203dc11f85710462200c0ae423f845a02c41d5849d1bad08c610781fd0a2e3bea116c0b1075614542898231045a12ea118c20b0a2a07f40cc84ba845b055c280421781620eac2898b30840b25fc57583cf160d07be370868b0a3906f6017827d086d06862ef85491aca3b9c36d419f833e00e4018893c833f27a40168956833b0c7417e415d8a2e11540ae41878ac215ca0bec17d15aa0f3c4b3417d879a0f444ab415d9a5e2a0a0a2cd6500721a02068c92b0a9a36cc5e440cd8a2a144c08c812108e62ce205fc5db0bba177c6e68aa68163033426f863b0416034405889c9017e05141b888e50c52057419a88d309720cec436415d8c7615c445582e714e1051606680bf0162272422c851311fe05f4481836f06d2239446e81a1028a12e4436414586f6144c47f85fd0a2e23dc28a88fd0416142c0b4821b028a1c4c19d833511a5051636586cf0dfa1b140f984a5083a131205fc0bf06ea06f2058c19f019a144c47f851511fa034426f863b041605141ba8371017e22144728629033a04f40ae8313016221b419a8169030e06e619d88d2833b03340cf863b09be0dd405f862901a2166444284a1033a033428b88f70a2a23f457c83bd13de06ec4d2419f89be07f4102817d037a05840f2819d9c0212820a2c19f034222141b688dc8163175c10781fd015602c4089882a81a7005404540d181a605140da80bf02ba05140da817d01a2033426f863b120221b42d4821303722394177819d0c5106e60a281b506e205f20a2c0d3028a06e40b081bd819a144c47f890309c6))))) (q (q (q (ReplayFast.packedGroup 6 0x89c15387570c720c442f4857101ea18c42b382871cca115416284d101be029c16542c58ace0a1c07a8571058a3b1421e42c581ea159c2b8849108790a9e1c482d1059a39cc06642278ace0a1c7808e650ade0c5c619856b071215c407a80191e2a011c048863b06220dd40ec81e306d2131417680b11e5e0b143ab851d05ca089c76283c7054e19942ed84870c323122332c183091a122c5dc42a78cca30bc1538c4c8ccb060c5e8848917790b161c482c50599194e6198287062e0bfc16842b181ea115469782b08c770dbc04845678ae2120e07a863a883b0da411f42e981ea3cda16ac1fb041206620cdc437051903d607a819b05aa3a1c329889685ab199406d83890ace0ba46198bdd01ea066c16a862905a215846e7848302ea1072241c0f505d219940cd86290712159c6198bdd1d0a0eae72180cc85d3159c33280db1da6360431f8111033603d431482d10ac215cc2a98551075636243fe8483019a12cc09b86250a11066e2b386650712036c6be8ded0b6a19e42eb8e030226066c174822106ed19e63328ded0ac2381c6be80db0712159c07a8d7b0cf238a40ba8dce8cf319946f685610b6a381c07a86791b9e3a14721820e8cf31994743856d0b6a35f406d83890ace3b4c2bc466581ea3a1c68f466198660c5c17f8e288ca7235c1a646118e521412289c11d0a2517fe45085ff1179159e743856701b60e2407a86110c520b443258e088c53349479446118712381c2da82c48b8f03fc0cb45798ad20d7408e83768acf03d468f42459e7a394207ace8701e906b62a4854d0ace324a0b6c09d086503d607a816d1c56035c2b881ad01b20914042822505dd0eae1578d52848b03d4718816d81ea02140b68317051a092c02981dd008a08940d4c18d0c9d05b62b881ad01ea1d8c3f6820902da05bc0d486110ade162c18c83ab0ead06a607a87ed02de05b41048571035a1d8c04282251062376421b828d0ae206b4122809b0b1618e40d483a6886f158410b42ef82b61db207ac0f50a9e15c421b85c6852b396c06640f58ae206b407a85c705de2f742bc82891cca214c6928757089a0a546d68221074d15e607a85710b8e036c1c481ad1da61bfc2df858a828f060c0a342ef98660a1c17740f58ae206b407a82890b8e214c69285790ead03d62b885c701b618a407a86010899192e31b809b17c60332300c3890b5a16fc162c637019903d61468255071215c40d68ef50b1616fc16280f50c020e02314c287008e3c545f48bf28c230a1c78a82448be30c041bb45c78ae221f22cec2c5051904ce31480f50306171a009c0130bda04ca2c5c56f0ad6047406683770c1a184428140f7870a033407b85f0856323141588c7c855f162c1e782af0b160f3c46582b1182d0d660c7819706b208fa151c03d1e663bb4151885485b7093c2ce41ad81960b6c0d6436181761ab216bc5870c950a8e369819e835b032c16b87d281eb03d466382a318f503d615880f483530c441b081ad03520912327c231018d0b5606582db05aa1e9a325c35b053508b611687cc8c870d841bb463f83f60834086463b991220da003c007079106ce178823103650abe1578d9c83cb08840f24145828a085a318c4911d8918a65c782b11e59183e31280cc85e3042408080be85d316d41c4856285cf228c17382e91045099e031826685d70bc417482eb101517f600383c485e32004178884e8be3183429f45a5845a128221ece6508790bbe73286fe85db169417682ef10710f1e1e385f10912122c68845f19a1e123468b43c7988a30fc2438c4284e309c41e345db9896311c1e78b5e8b9f1154697883c8b8f30b461245c58a660c3a2d4c5850199169641382f111e9162e35e8f4285672f645ea82b3184d027e04f82cc857715fc29f429580fe021404182bb01960a541a986eb05ca381425d457990a618e403f808301b60aec06583891e2a04143758773026617a22b1c6230199156e39c8c5c8a3b16e43c9451781de3b3228ac1fb041a0452267c24f0b3a03bc2674513849e168a054c6eb034a02a2285c9bd029511462d186030a7d10f6228843d1152303a271c433089d136e0c68193017d13566a58c0e8123011c04844d1981e10f621e82ed05e2239a267c11d0b39131626282ef18ed131640382f110d512961258053040a093c29f44839a5a134223bc5050a1203c466544698496014c05f8741042d114e72d82cc839f076c0e780be887b20b4177881e887705fc05f443791ae167a20ec2250225106e7768197831e065c05f44098462030a1f9c54f0b450fbe2bf834c87d71df405f43e598e61f5468541ef9a0e33dc60281ef1a050d4641e835119f90f8e077811c87b707ec106811287b303c426a43bd826205fa1dccb8d19e10ed62a58ec8875f08ec3b586eb026202fa1d5c307074f03bc1bb439f8d3a0a747aa852b0bb215ca1cccd571dfe0b421c0cc8711250a9671380ab054a31b41548cb886db03c426d435d870a085406641ef824206ec01981ef0cd2052a1a5c86910c62134234885685b316cc7944191902610f4458418b808a062c0c8823105b203040e4819e8693153c523434184163a0a198cbfb19ca0fcc67143259c02291408843239832387c67b83ed19d50c866458150863f112c6ad407d843e01f40d180bf01ae03fc0a781e485ff07e433c42fd8abe) (q (ReplayFast.packedGroup 6 0x188e2de85db8a9e3bbc2b945cf8a661a122dec0b1011d0f9635c83e4877302441dc40b7890a02da21cc4390f15145e058851680b300cc02c4373891a0dca2dcc649110113160488bc6895f0e7439f42b781220ada15cc0910571120e26284ae873f120c1cf40718b6e01c217dc38905f5162e0b88c5c873b35f400c4009873a00222bfc4850ce115e60588efc8acf0bdc61c455b81221942198ce6f0eb5088e111833119e60fe460045479ada097c6e2453198ce33ac15a8bfa86ab0d5418c40d3801a034a19cc8cd0671147666b8cd5079a3362272c40d19f5102e2058c051b7a3002205c40b19ca104467e440b88161014675427b975a09ec63c44d7802a09920eac23b0ba20752268ce6f0ef106e60dc886c86770cec46a4135826a02fa262c05304ee09cc4a344af80a629bc13a894e86b30d64424433990ce0ce442f448380a609bc1398a0c88bf2a44208899288a70cfc19c8860873f0e7c029444b91c226da21ecdc31e06388a21dc1fd17de061220ec3050e950fc60858103017d0fb60678c6516d609d462843c78b6a2eba067c0cf0c5e09ec13c8b7c87570c641b5830e873f29bc1368a14848b0fc45d940b18ae202c412285570bae3c721b3c04f09ad029602780a486b72134453833b11390d66452833b11350d2e0cf843a864b0c046f8431f91fe23ec272888485df22e4274887a85db13cc43d42a39802339467f8c3519a21c2c67d42458162175c12285150535091618f82ed020a02c452a80ab0ba2153c2eb8571048a0a8c41d82ef1aee037c2f680cc863f0bb408280b114aa15a42e8854f0bae15c412282ef06ea02ac36084af02390bbe01e80ab1d0a0ca4063819f03ba17b2176c0b10bae0f6c14dc5d10a9e0a8c066429581222fec61e8c6684e312dc7b3407b805e01ea06fc1dd0626190a058c0b101be0a5414d85b31da209c205bc02d016d0a6e05885d8852b0a5406f80b104e10a562b880df1b3602c40488a450bb235ec73685bc846b024414a42158b0e0a6a06fc0b10ae2044477c8c3318aa15b46bd85d9073e14c41128e84816308d41c3844b0ae215a406f8215020e04247008d9b0162079a10acc5518663c4416240df846a3a1c2ea820f0ada15a41c385710472161c10a853f174e0a6c71f829f040a09740068df1011a037c2bc4235846a15c46cd82350212041c22585d51c0215a417581e7055602c66e18f2b01610bae11c82e794960d740668587174d08d62b882eb1b6e08d422580910baa30cc2a98d9f0ad237ac31f800b009637b46e182e703f61984743819902d60bb4066837508be0bbc03c834a85df0244455885b0b2a060c42842e785d615c46f58ded0baa08d41ae82e685d7315411c82e905d6037c176c5d50ada3a1c2bc42eb85d215a42b881030216373c6f682d706b23a147aa80cc85d302444c98a91056a2832173c29b0532148c00680c885a3317432742c586220cd214ac29519d50ace04888ee83cf02441dc816b052a0f3c0f342ab8122296c54882ab14190ac611282ef1bcd037e788863f1da6036c06f42af96d231a41e78c66844f3afc11342a38c4615ec2d142a1928e048c1e78a7884e33c4c728851506820c9439a8091063e09c40a842958122350a149c0911351089e0488a5b1cfe264a111c331080a0fb45ff41fb812234820ccc0911966238c66e40f58a8e35ba06fc221083902460cc81fb01ea037c048873110360e540fc8c11059d07ee04880df044607ec144854f0332114a111c0df0122088c1498383044d0a4e06f809101ea20941c48223044f153c14682a10529088e0cc8091050e037c2a7845303f7037c241419981220fbc06fc5710332037c1ca81f91b5e0a8a0eac2050eed06660ea80910afe037c1c185d10a9e03d400c839503ee07e46ab85610a7e081419a80df03aa02442a7857f0ae2066416241d58122037c2a78e3b03330d9c41d41339e9e0dda06fc57101bd035610481fb0bda30cc0cc4091812235dc09940a381463c5a048c1d501220ac409980d501ea0a4c1758c0d011e354c0c182b31a8e0e541118bdd071218a415380cd055e1584721806b044e0f2206acd9f072a0d8c06a800d03f237ac719429382660ac41c481d5012203d400c85b50ada15a41688bdd05263b6c1d542d1872a03540fc8deb1aad0b360c1884c858b0a7c71f85611db50ac604882a381ea20620eac0f51e6e04ce04880df81ea0b9a048c0f50ae2159c06f8091026612dc2e780e71b12115c74041338122037c6bb85670ae203d46198287062e194c73282ff097216e41658ec508aa39d4268409181be159c1c4857101ea024430084551a5e0e0431b864b019a0a3478082c7032d024600c8c33050e011c0488f150ab5037e2b7856b0ace0e242b880f50032037c0998bdd03aa35fc1ca85cf03f216fc73280cd023a0d6c721858701e218546df82051a9a0c6437c822789662c120eac0df026615c407a85cf01be04cc5ee856f0ad6159c1c480f50032039c2df80cd0b1604741ad8e430b0e03c430a8dbf014608146a6831912be075405f413385d2159c06f80f507120a8c14682570ae2131432586011b8604cc6a382b081bf15bc2b380f500320a1c06f839503f20b4431c8757044e18c418885e8844f03d42b382871cca15c4697845518660d8c7978dc306e2045c46240df81ea00642b3856f050e) (ReplayFast.packedGroup 6 0x16b478f84af18260b2a13fc27f1bde33ea13fccaf17f61004600427388ce0b3a138c25b04c22ebc031843284630bb445e40e181c21e120ebcea30a31072e0eb81cb017d032611880c918fe3212118cc91191a3202116cbcd176e11fc5de419f833e0c7a0dfc31f09c213bc4464155801625f2064c48708fa323a04fc6d10b91001e0588571000e03246bb85d100320d7404f880d0bae12dc2b481550ba2175c170856282ab05542be83f282ab0d140a840c98ae2001c25c84b7019238740588019037e17546bb835d02aa109c6cf82ff05aa003c278822d04661bb413988b282ab06fc2ea8155016200641ae823105d20332118cc55054e08520dfc0070bb2356c138833c82ab15c400384b70ad2366c16685d50c520bac0f340c9819217442b485710162006413f8292819315c42b68155019214bc2b240c9800e15c425b856d046203240058ea906e60bfc05881be846315940aac1550ae2366a0aac007016215c413f8231043e0e240aa818d08110e260038231043e02c42b8827f096e376417f864b06e606fe27881be846302c42b8827f000e0e240c9823084ff0e0c13f4389800e12e425b831908ea16ec2b883ed116509fe1c4827e870f110c45543739aee001a1b1ca490c261c721afc5950be50b5e16b8c54867b02440a8427781221472139c27304ed0b860918a7f07a6251a118c18d04623892151c3c3078a14ac32c429b890e186429342938a9e144a0ffc81100ea21120dcc3d3172906660dc88e481470d7c329400783320cdc10383870ad207dc0ff8bef000e0ccc2b680b100320c143bb874b014611cc27185d8833315c405881990706120c1ad848307120e0c537894f05c2204a13fc80d14dd06662b880b100320a8c14d85d50bae03341ae8293067a0662139c66504fe09ca13bc6650c7e09dc2fa433d854e085462a84270cf20d6a0ccc2930162006414d85d50bae03341ae82a7042a0662149c29b054615b405880190baa15a42b885d7023a0d741758d9b06ee3c3c61081dd101a0c6433d8a490526128419e429b85360a8c2b885d91ab635ec16680910ce21a1c0a883d91baa002c6cf42cd816217642b88d7b1ab639b434442a38ae20e546bf836303f2355c15185d50bae033410a861118aa109c18882cd033109ce1398b5716f60dcc5c245f597462e4c1b98b5a859b07ec2fa82cd0d03024434046118bae15c46cd868485470e540fc8d570ae20d8c1b88d7f0ada0a8c12783f2854702c400c85d91ab60244798874b0d12315421383110ebe18446d282a28d13366c067819107011a1e60783388b4b12cc2d28e6882db025c0b645278a4e1c32342c62f18a91a0661d8c2b055a2f5a33cc3110be919c666a8b9507a63362050c0a107d1110e22188128a4f1c5429340c184620302170c07505c11996332827304fe2dfa332cb9704ee328a170c84305c220fa13cc27904fe2dba1a2cbf903d507061a281c1048519861fa8cf68ca7161c30a444f8162113a325c55f000d190e0728e168a5331b45ce827d19b1033e29483ed019e2d9231bc17b07790b4e2df82d28c530f2400a86288c5f02c406242d381ce0b4a314c0b11dc60f22311c5610fe917d604881fb04ee18fa2f7cf191b8116f65d08b69056a2d321e6c3cd10dd03ce0798dfe8b032e8413e8c708a3317d428c85ee8a8f02441c8452f80960322164c2c91c2d0f362c88870865322bc45f419f8a5e2222046c0b9056d010e048808d00860ca4030808f020e29fc53c83cd148a048a0bbc44102ed02360478043065202340828781033d0236021808f020a0ca40cf805d016200f457381651b3602320ecc1dd168104d60ec81cd017d04c649c81310269148e05885a089e31cc46ab880c834f069c27e81e489a311cc1f4429f853e2fec2788ce8853f0a7c206840f18090a7e6838411180503e614f80f888e716042d443e78ed217aa14ac4c708e507be2a38d1a81470e1c12740438122010a046c33706a9010e14a808d0086028c74f8e4f1d0a3b04573852308f6351c641849103de22a44a941ef9d7607bc20983fb17fd07be0f78c3a85bf18bc3c742959c420236048864301463a1404682df053e03e414a85bd0c760f9c1f484211b06194414c8c5485bf16f416f808f011a040c2d080ef1b1a3a2a16fc2df01190a5620f8ed71db10236742808f0146102c1118805011a30442f5408d8146088c20585bd00c20234020829488cb03bc2d042958b421194053829488cb1684111880508ca1a7414ac295054a10142008627180511961b58e62853f0a7c7208c04853f0fdc14f43ff915a3a0214fc3ff17f5028e0518e87011d028e0488a450c96028c020808d15ce18a214ec9d914da068624681a081473c6c7428ee1011e188c2de863b053a042c62a82e9053e028c0db881487430a7c62a429d8b7a18ec742808f0c460f6c26883a118aa14c41a8829d08ca0f342df8ed117fa33c415a8c6889a3023c77c8e850b7a18dc268833701de002c01f8b53044217c2328c5ad1b7e243a325c6230aca190e0208d9e8c7f327c6518c2906e632a231dc52b0a4615ca268ce8515ce134231bc337121a07f412f8e09146215ca317ce811a9517c62f8831888cb0334429890685e710d417944538c7217a43b443d98f1e31521acc46507b10cf61ac8453119e0cf443a462980ba0cdc19cc3391131))) (q (ReplayFast.packedGroup 6 0x10c144809b118e214c2d3807e813710d4042c2e31efa173203fc6490cf901a6012807d1d0e239410d886c804b02c40128d8d0162004c226802500fa010c1448e65020e0a2c1ec4025804a01f40218013020e0a2c62a80690162093c1a6406980fa010c2b780b109a6148c0588013089a19044b98185004a041c101807d0086048c05484b300d203ec280819f089501a6009810702a6364a012c07d008602c400981070ade00940918edf103a24241bc89a6804b08e403e8043051202c4009844d0ade15ac03f8083013600941f1810701623b34027c09101f1009603e8043010601fc144856b0ade004c058844d013608e4732810b0206041c0428185087604740128137009e1d143b8801d00d22f4a04dc1a51e12021611c8973014e377416686ab004e1834186846e804b173c15d4013804a004c7818276804b01f4021828b0512004c0128ef9066e3a1c04282a5016223a403e80b110fd0216042807d008600941ed856f0ad602c411c82bb07c6173a042c07d00860a2c1448013004a3be419b8e8718aa13540cc4025814a02ac009807d008615bc2b5828b010a009418c81130476026c2f683c507010096042807d0086020c249807d01fe0414021813101e611ec135809119c233fc6368ce5004a33e2098c09114fd044e08280ff015617b41d78318814b01f4021828b0176041407f80ab00fe020c03e8331078207342f68319017e08ec31b402383ae0ed2009c113015601f4021807f0516004c011864105da17b42f581ab03b212cc0c2402380fa010c144856b0226004c0118333020a037403f808318c2009c6bc86c11e4e04d41a580690956050c6ef853480470414055823b1272318437540138226041405580dd026201f4021828b01ba01fc0898105003a02ac00980830ade008c11285eb030a05ec259843f014a1dc40a9813a814b01f4021807f01ba041400e8023051602ac00980a50c7a048c2f685e90a060f745ac816e814b01f4021807f020a008c04180bf08e60292112c77308a5044e03e80430ade01fc0418113003a008c1128769045a0c24172422d80461da403e84bb08da0c24229422580fa010c1ed81130046007421f82250a66033430583e8844b0f6c21f85a90a05044e03e8043051615ac2b782250dd60f84281822d00fa010c743808301ba044c110807d06ee0c1c30685e909260c62116c3db07c5089629b80b1088d085e0588116841302c440741d1802a0034045c04300fa022a0d2c55f0fdd068e227844c80d312b40344197801e005c045417f9a3209c412684b0821b3c4408680db047d055e68a8cea81b303643c140a398de028c683414f81363932034c06902fd04ce03e80b110f201f405883cc81470ad46014085816234c2040c2050146033203ec13302ae01f425c8081010a02ac72780d4810b020403e8c33044d020603e82091bcd01f6099815700fa04cc0e685c7026601f405d80bd08cd01f609980b1010a0dfc0a781a30972393c040863b02ca08940c78195032e12dc03e82fb17a6069423b8d77019a183c238813b06ae18542d084cd042d053e058808506fe0ac2042c085026602c476980d701b20744264814e83a304cc0428ee502223c440f28133044a02c40e88f68842f225c07c86ed11f508361368b80819308b413e80c8835339f44554175853a2a5a0b7c0530c7a080c26c819f157e2aa45958b3f063a24a207dc46b01f504ce0998c33026605bc10680ff01b60214058863b1a7e31546088563003505be0998c3302de089408980ab026606540c780810972393c221416f826630cc0998195031e02140588165020e089c1f883550cee38740ba865f0a9e3152099c225085a04cc08a85151e260bfa099c42d0266366c0588133085a08940b78045031a176c7a6864f01360aaa0b7c133016218ec25c842d1c6a12dc11282d51bce20c46ec816f0bb611343258e8f1cca2d740f34133897210b471a84b7044a02440d480470266063474182d11d520a82099c0471e4235dc11282d51bb20e8c04d809d02660b820d4c56b085a12dc112828d0496014c0d486f9044a02c410b844d0b7e11a46c1865085ff0bfc022864e835301140d442b1844a043406c80d71e220ac20d6c1ad1a4511f611b806b004d11de7b18f28842f092c02988311bb2085a234c0e3037d119e05884dd0ee90b86058864b05c104ce31c80ef0265110e2f6864e885b0894058842d02210d4e1a985c5102d102643d8895114e102445d442d9eba0432204c5ab113d10062008cea848b09145dd41db818a076c204442b890e11f4682427b8946271213cc52904f209ea13ac275110a2244273888c809f1414027847687e734042408d0887db2e0c4684341812214c20c4c34103110ba63238546844f089c17442c78b060b1a15dc23905750f1605884ce8027008c00943218a2a0c820d9c109036502a604180a882eb05d470e4395846e11a21c4c23b09490dce3d68d10858f0b1c69f433d8a5a3c6218fc4670eae0b3a116c22d179509d67b0827485db08343208d4884e33464487827081cb10bc12d80e485d7003c5c540e797a617f2071cd8901c6039c1e24275920613a448f426d84ea09b45b742e182023a2a166c8871db90a4e149825a8397339c676847f19d106fe2d686ab121d05560e58154833f06fc0cf40e5885a10ac0728d668527) (q (ReplayFast.packedGroup 6 0x27f211ec22708ae18aa113c5d7043d022e048808b0bae18aa045c08b043f0244315408b853a115a020c0410115059e1fb83d482bb024454c402584d605746cd815d017602f4135807d0086059c110818d019e08dc0128741020204d20aec16704d601f40218f111dca3b4c0ae80db058a385c067416786de01f41f640e380fa00642128061043d020e61983188043008404188b28197035c08a40838162244c03e82e10196020c19f88748197086c43a408380fa21d41708021012235d436687110d961a6c03e8079010616e4141824b1192241411e82d3053a059c07189150086032a0b3c4350b92164c47d40e385a610bc1b58dbe819716445b9402191920b8406580210492032c17088c900260244071802102ce09541138f1f04ae33645ca83d119ad095e03e82e2844f01f4171842f1d4219c20b3c0db05960b44113402181c60e2c03e82bf086a02c412b80910fd21f9c43a891319be0e3436584bb0d66386c46a81670b4e00820b3c16701223824429829d04963374193832b0a86163474e85df0bee147a12bc07d05c601f470d84ba81c70da411080db01c639945f981a31b59038e11080db00fa095412b80e31dea36b4142813503ba0a041de831881c7095c1b480db05ca3b4c14080e30ca215e2172c255050a041c06d80b105ca0a7423282ce85cb01f41718564844f036c429822705950b8e19d887485c33a1c475412b973a33fc61a8c6d19f2152c05b4001800204aa0e6c00103990b6e000841a823b000408e41cf8002073a060c001018102a600080a882270004089417f800205fa086c001021902060008080833700040cd41db8002076a073c00101cd05560008154859300042d242c780020b22161c00109a10a8e00082da850300041404135800204d212fc00108e5075600081d4849f00042b141b3800206ca119c001086d082e00082f0840b000426d4145800205120c4c001031107f6000824e836f0004119415d8002082a0a1c001040904a600081b681fb000407e40bf800202fa02fcd77012200046f8831302e20b146d3807d0032017c2c585f1025205743bb41299c3a37c40b882c50626017c2c585f10ac212dc25c84750df20c946d3807d028604a431d8cc50dda3684459827903ce115432888168287000403e80190ade140c08e824f0b0616dc22a8d2f1125017e70e81fd0546387412f8f0b00be05c4162832500fa18ec0a180d3198a0e82151cf0b1c3a097c02f8df102e20b146d3807d00320b0c2b68777041e050c1c4858718a9099e10d86f484b32e840c18c3a848f096469841038002040a11ac6bf1ccd089e009859c843f000410f83ea841316fc69841f1883e0a8a066c0010aa6157c14381ab048e07c468c825b1b5e073406641d98aa219ca091c5b304ce245a07fc2871b35035e06e810103f210f406b8ec1012203fc080815081af036c09182c701ae241c0bac0010199048e07f82b302020e0406e81f9087a0f441dc40d587a608d2062c20908ad02b6056837c80a7060c0dd80048003024453780011d822a5c0008d4713b2014c506839f0a960ed434686910d521c1c0e58a8514a2148453640018122000409189d9007203140ba8993127217b45258a6d14b62a5c61980d514de15242468ebd10ca251a0bac1230156101422f8a7f0bae089a062c00113b205d409183850706294454280c5152e04842a48d650db61c1c0ec89cf03d105d60ba8122844f048c20783f9151629ec313834880030c5c0008226826f02c409b42dd8ac217ba16ac2370e9616d419e83c680ef01dc03c8808852b12a414a42d1808e3a2214ac48f052a007452b42cd801a367a15dc2dd02a10ac626285910c8a3612155c3bf0a361cca081c1031bfd0a9613e8eac8257183c28441038256040c4f542a18a861774242834f0d161c9c1af4025804a2fda137c52d04dd09460008250853b02c41f7429b87520c8a120c1d300020902140c22106c109de1ce831e84df14941ac426d881a0a6a133c55f068907be0f78bee84b302c46d2424d8ca2068a124c0130221090e63680d119c901a603e80688357154c0d5423f883e068a045c05f050a022a11cc03d1e8908b62eb85da839f215455e805b00ba073a112c54f03250846103833504cd083620686608317062c1b98d168317062c68984811a1d062e3d6847f1a19058e000818a818b2a5c2408a84800300040ef8045018e031400e807d093a058a000c0ab1a8e048c10683170002024454b8a8b090e03441fa893114f5083613581310905028e04880a28407127c72741d98072052c6dc83b0804b036c01241af917a139c4554027836206bc01341d7860a0cf20e6c95f023a03c40408334839717745b6408380f2086c32482810105064e2bd8450831b158406740c180fa064c0c680c083570a1c0c3414784fa051a0d2c54b005e09f4121419f84de3b220bdc03f032a124a0b7c28900be050e01e808a804f009c12c830e826f023c0034131832a010a094c551030d044e01e81070421042e36c83b0820b072c21583f2820704a417840fb91ca02e444140f3841a0922061c0b1018502a60ef80f2814b177c08f850a8137180c302850281070bd419f839280ff05a472c406980860442012c07d00860452009c07d0086020c2b786630026009474388e480270094058890100d20094009843500fa) (ReplayFast.packedGroup 6 0xa6045804d004600240ae80930a9200c40208095062e040c01a802901822c541fa83b1014a1b7c34a81a4806b008c049808b006201040268095008a002459d80351e8a2c42052c15d001200a456140958046024c045803102ba029407083cf0d16042c22d800902ba02a401480948153087c0048b3b165a00d40548b1081c3008c049808b006201040ae854900da013400c821f001219a434686d507620f3c0708103021604a459d8035019a047458841298116024c018806d009a006410f800902ba00a41fa8b15019a04760038974821700240ae8afb00522c02081c00902ba28cc0148a3881c30ed403c89d300090296004815d13fa00a45004093809a008c001800902ba14344ce8ae315ba186404987030149024e001899d02ba0024571802315ba1864026850d012602964e984f8812705740048ae300462b740528acf0006267402687090e56024c060c1dd06c9024e0ae868b08b62b64326821f00122b8c0118add014a2b3c04589e7012602a456540938a22143c02b82aa81170134011800300120574045899d15c62b744aa8093014a08e456740a587f61782049c08b12aa008c56e8003133a01340ae848b08fe279c0528ad881170134011815d0116024c243848104aa25c459680a59dd205ec04ec05d00b60902049c08b009a0064011800901262cec4b880a513fa0c5c519803b006a2c4404e83650392074c0a98128814b00240118b3b009a00e401a82391621024e045800902ba024c01c802912ee00240ae8039005205bc529803d027a152456180a5160204bc3718695033e30cc51c40a5843e013400c80230a1a0af44bd806109420d9c4884093809a022c0528093062e0a0a049c00902ba28e44e5894101263ba44a2870300c2282c326812f143d029610f800902ba00ec0148a0104a225da045c15d009a008c0018009137e26e449a840d090e1b5c22480410e0600e401d864d131225bc4c7812f0de10136045804d0006004c49a404d809a087a045c0230116057408e80a5090e0a72052c031043e057401a8029162208fc1e78afa805315240144093881a1122037cb1105522bea026c10701222522020c15d0a92000c00489bf137200a6206810b0891008e0458023043e00a402281df093a030408140298046087c0498029047e010449d83cf13d90106026800902ba143424682e300de0f3c4bb804112d501be10f823f001205742868b01008201ba014c023012601340ae850d023a00a44b089f1079e123457780a500822c32052c50f091e2812014c04d0a1e0fdc01a802911fa123449d89f9079e10a2049c21f007a041c0e7818f03b501be004815d13da2bd4580848d05c600d4577404d806200e449d4041854200a201ac1670dca316a011c2570007008c0ae80090a8a00d429e80410c3e1864113862100de000c24c82b50b361564026406f8916024c2a08619055a174c0538589037600cc2a180a510821872020c0230012151402082b50b350106011815d0012151401a853d091e01040378ec50c4101be01a853d091e02ac28683a9091a08f426389108083008c18b8002806b00d4310828108261b5a01ac0350509008e0ae811d058a00d4208802902b6057408e80e1058a00d42a1841107620ad436d870500de1b5432681f10552008c57d8a33079e04bc4b88041149d07c601a854308220ec436d870500de07c41688b10858b04740458ec105ca0bb416280e105c20472176c4951b550b9604580e1023a0574286850f0cfe36ac55688fd08260b9459682a113190b9628784fd09f6246c445858f01662464058883285c3104c17088fa85c71434263848f12210b86286850f11fa118c47f42d1891e23ea165c49b11f50a16208802881c32b1c045815d023a00d42088029091a056c070828282b70244543412f8a22143c42c40e1823a104414280e1023a0784249804b01220ad450740e1834601f400c812f0a1a056c0708205099623fa142c28505390b1615a8a32850b11ec0ae8487091604746d589e7056a0c5c50c40938126144428683fd0f520a12154c4a9083e1bea08ec009012b0244549406f88261122011c50d098e23fa004c0230116087c037800907f21f6408e40098012095a037c09500dd04762a785d7088a3bbc72d811c850b14341fe84f684af02444ca423d8b2e15043108549091a07c2011c095001205742aa8257004604fc2a0823d05031c6430f413f8b5e04fc77840238b2e3b046d58445045a262423d861704d6008a12bc2570776260a12bc5551d820edc00189cb0bae207415489d4847b14341fe83d70dd21bdc382823d0006122c27b423d809a126423d845b0a79089e2868667081e121c37941f187f20f5c3728a22827f15ec0ba40a9895207c2004c009012b089c6c6400994aa0024045c09114e90026004806f812229f2004c23d0502057404582270b42185c004809108f6297451786e90dee1c1422d8257150e123c54640098202042408385a100fa02a41428f470a2214343f3888911f621d41d68091129229744ed806f012a15dc09f8008850b143427f8910815301f4243828501520a760488a8c850b1234141c09113b50a0652a85410c4208f403e815d0502121c240848d0c3e14f424b80028503022c2e98a2f0dd21c1c0ae82270b42185c28c42578a1a0fd427a423d812208f212ac487091a)))) (q (q (ReplayFast.packedGroup 6 0x24ac346868b00a633bc02b8cf90d261b746b28697002604f400d804305d6329401b857104a6179c18d83ab0b422bcc205405792561a44383854d0395014e0c2897b0946021c67c403780520a24652403399a2047c1358b9d030600cc636803719ca1534756848d19fd00de0148ca5006631b45ce813d19fe04ac700854b072e30040018cee806700a41438ca48053334408f826b063a00cc5ce818300521adc1a1403399a20c7408f826b051631b401b865519fd009e23d867b1ba6041200dc2890085004603b81fe801738042a886631d82003409f800b0baa009c0ba400b8aa2198c0068e0108ae068c00d80dd0016076431d818712e60fa400883991d0e0edc1d98457034e10d404884088023154400581871d823a7c067400b8ad6115c00d81a30aa2198c008800d00162ab41e4809912e5009e7218c548007060c117805700da0e6c1358ec900f61a3434983cf0cde000c013847b0066208408f8dab199d00ce01981410159009e0c18053054a001408f80b3199e0b2c6694003830609ac76486910d760d0c18d86930cde00cc0e0837b071601ec07580ed051a092c17c8027054a016408d80030d6a1b3c196862d0721009e074856f08f60ecc23d828d1e421bb402885e708ea12ac38e8363149204e400e802706d208ac0be8144813b36ac038c247013a126c2488d4f0b6610c410080a100e2363c05880190eed02866a7809d0b6610c448b80a10b0a05d204ecda11c02124424d8d4f048e3db42f58639148a3514092800d09b20b0a049c0bb0e8204d2040c1af1171018645e84ed116500ae1ba85a080531a5c35489691ced007625c84b70f9900562b8804300c2001c2b080b1003200742b685710086018400380b1003200a42b880b10ada010c03080070ac20064107835d002a099416e8215001605e403183891b3e04d462a4015816200642b8804300c2001c2b0856d041e03c400a83750056050c1c48081060609dc39a800906220142015c571016200641ae820f0ada010c03080070ac20dd46b682110df20b3c328883b03461cd2014c74b060a0b5200ec263078e188c76d817506ba39c200ac571008601840038561002a098c1e386231db602fa00ac15f0ae2010c03080070ac2054c39b81610ada02c400c85c306ea109c00a85b5005209cc0ba8297039a03c40f789a103c220ec00e80430122041401540158ae202c40218061000e109c2b0856d0032099416e81d7002a0c043a582990712024a030cd470e3201842b880431b6e033c04e80b1014600c471a8d5b012212440c8812a814701842b88d7f1c220cdc054409d80c215c42ea8e010bae05d46db82a705ad01862b485510ae202c400c837501461754700809d041e03c46a38a131c220cd40a180810eee0a4c03081a2813b15c404e40bf9c8605d2051c5710146027604e8e8e8147351c2a885710162006405f8ec1014502fe6bd85d9083a0b72054c3ed06b502960a6817480bb33ac32b8ce280b7065402d805d02a9028e18c81fd03a9019e66c8b9d186a33940a38cf88037006c21181a2803702c400d8553012203bc15180a30026045c0b5401b9a520244058801300360a3431d80a501de028c2e080cf065205aa00dcd2900ce004c05881ab046e03bc2ae81a30b6e006c0548f11017e0c6406085f90a050306134801706a6315205fc0a901de02c40d185b700361084743807d0356028c05f809101f206642b240bf80263c44189833481533a1c05881ab01de18e408480a9041608cc19783191cda037a054c0ef016202a474381ab1d061e042f88f508153004c2ae80a90346088406e8ed3017a02ec793839480cf15740098067044202a413282c700163c9c77240a98b7e036c2bc40679a5202c42ae8cc5035609945d7801500ce243416080a902123152054c55d04ca004c06c40a581621a8a051c0b11caa02942a880b100263bfc509855d1c023b94790836d0aa2004c509872f1c02351c77281e51d8209d405140a58842068a004c5710012068a030c25f009b10cc4878642801300242ea816d1c0215b42b480b1003205d40788099037e10cc10081f902260b1c003402984ba0cc200ec0b1003216d417382ce801302c40048d47004618bc0e981c9000e1be478f84ad0099002600484b309721be42b88e01026d00260588e350012007400b89eb005230742b8801702ea02c400c800f0efa15a41ba895f0ada3aac078800702760204149400980c238d40588019183a05d400485710ad215b46e18ea912be001c0bf81cd0525018671a806100d6001a04ec00b1a8902660ba80f10585008e0b18023157900ae14f81ad012e0d0405183e507a600ac1d883510dbe1a540d28c71055e09b43fe857518d5025e04885bc812b02c400c874a8007000c0f9409383ba3152045c08b19fa1004683408b811633942038ce88117100c272406f9dde153c0c98174809b109405f40418ba2093a01ac13506ed00c62e88175016200642b4822480130024014c107003200a401e87391cf2038c0d1402980c22152011c09d1cd5002604b809905b5000e00182571c02000c004815d004601340458029006226745718add0916279c18b8a19006a1a340d28ab2806b1b840608acf07f60f52018c0290116008c10f800902ba121c240825516762cb418b8a3300621a3437083cf02ce01ba018c1a51581) (q (ReplayFast.packedGroup 6 0x329a012c375042d003e048800e80430244012800f816200ac1ba811719b900060778175000227943048215002602c426e809b06e2024403e8375057e181c00585db00c6003c0f38c5505fa00e2000c37101de08dc0ba809b0c0e0dd40108000801f154c3398175001e2644166882e801f05d430383171b3e003c1644021896603bc00586f902ea181c3048625049a370416e830306260b22000c07d057e10d40588021012202c40b2800b0002009a031c00b086a02c40ba81650c0e189401380218042244c04288ea80c303240c5405f9ca234dc0cd405b81223352020c04100b501765da85390489016e048805b0162356c6d2801680b717540588019014900fe01f84c1097e2172021c22d00d22954048807d008602c415d4059870e02c40d440579b82075c04a820e803b0ffc13080630039014e2448004808b0114504404b8a9e396c0374045841a017201fc03f1c7900e652081b2802b00e41ba806100720dbc45e80450072137c04088130096005425c884d00ae229c323805280af05a425988b680a7229c4268075071d005625c8014809722ec19481731026014c319804a80a7159c453404b917618d4409804b109a229c17b864711da1b2c37e84b3116e05a402987011141014e45386471026229c45d82f711da1b1c35f85ab112a169c0b981ed0169012e453881311760bdc19481730c8e08740ac8369015617fc450810f1c1623b46648895046a1b1a022c8bd012202c40d4807d109a22ec1948e87114e086c04f82e8807308c443d84df05de13bc45980450096181c3d1890b0b32175c0298023032200e43b48e5e80a702442eb8016809702440b9802c808b0dc403e884d042602c445d88a70122383c2c984390d961b2445886b30d3e0234147804503622284148889501de0b4c12586070966083c45b80a91d222272022c0b11176024470786cb0dfa01f44268d5508b2118c45b81690352129c31a873c807f071c261403b9c02001a01cc53b04dd00de75786f9000d00ce0658110805f10d404e401f8122002c6d5871900e2007a015c0b1005500b622b80168007004c00c85690ae215b40cb808f005a000c2ea80f70106017c0db4003805e00b40488002805f15c42b48013011e12dc069856d003210d401785b30132048a017c0131b4900b62b88130805316d42d885b309ae3d7a011c57d0b4601042cf401d84b62ebc218401b8122005e00d8003002e351c0a84017803a000c00f848f095226842658dc70a5a257c7558065040a0552001c01d000618c400e801f091e30d400b801b19b200cc01184748007006c00e801f091e30d400b8cd9006611d425481510036005c636801d003e123c61a8cd9006611d42548cef173a38d450e8c0101ea000a00fc01f005e30d400b8287194a33641888028803f33fc016801f003900be67f83171a8e00b66728cfb090e00ba011c4a902a1005e00d801d004611ec00b8dab02a1005e2af84a91d560f0c00b87cd0a4a178c16c8174804700b461a8d47004600be00e801b00720542016c01b173a00b40c18cd8805b00ec00e801b173a00b401b866d005e052408f8cd10bce08ec08c803f008a09e44594045803a006c2488150807f157c25486730a7e11e40f583dd024500ee00d8b9d005a00dc336802f0292047c668801d007612a423a8491007100ee00d855102a100de0178cff18da1a4400d8279076900be00e86310047007400d81510aa60e5c0038672803b33fc00d8b9d004600740228c6c803b3b0400e803a8047008c76080230d1a1aa467c801d007e30d2011c6930dba008c23d801b173a31b4017854b006e339400e83b1186a127413f8931043100de2a5801b173a00bc34887070d2619bc346868b19f21774011847b093e126c61a893319f5008e67c801b173a33fc2ee802318da00bc2a58037186a0484242804b0d1a1a4c348868b0cde1c1c230814b03d212f40da84eb0c2e141c67d404b804631b467f801b173a01160d28cd8806f006c5ce802318da00bc67f8cf9006e33440938045194a03cc32a831d19b1011600d8cf919fe008c6a3803719a233942408c6d173a33640d281510d1a09ec37c403799f233fc6a38ce50902008c00d804b0ac200dc02282790485011611d8d470816088c2a7857d0a7e179407e8d8c806f04b46a3801b008a054401b806b1e3e11f42b88e170b7e1172025ccff1a8e33942408c6d00362e740798cd90486001c14681bd116a163c15d8cfc807f33640258d9f062a0a1c668819d1949008e011803b862e30d2011cec50039006e5228023003630d2011c013032a00fc0448203032a010c1458c6d007633ec1358ce5004603442438cfe8047008c13f403b893a016a01ccce50076090c01c839712f6153c003828d0ce500ee4bd827880730a6c14a808a806f339401b854f19fa2e7467f8c6d00763c7c1cb8cd904f233e403384810bba06f403982430c2e33ec14d840b093a078428383df078100de5ce8cff18da15343398cd9051a06941cb869119f21c1c2408964803b339467c801b173a33fc2a480b719b1006e6728039003a33e467f85490afe0604021826b0516006a00ecc3319ca33fc246854919b2004c01c801b04d63adc02181970039006e6368ce512561a4c3378cff091a015c67c801b03022d8408c811f003b33442f3801c803733946368cd919fe) (ReplayFast.packedGroup 5 0x84743807d074e0094024801702ee00e2002c02b0009008e7008016800b008c013801300020014114805e800b01f40cc80048057007c00b40278046004c058802101d2009c2a881d91dfe15cc0c682f2804f00ac02180910042004c01a8e870b02011c201802680570084123801301620dfc0158551012233540228b94808f3354633827d172d00d602c8020805702c40b28673005500ce0b8800318b900b66d0802c805700041f3402580420004063845d048d008e0118013000204441ba804701de37a421f802a8047004c0008111004600cc00280d7002600047898035068e0c5c1888013004203fc70080910096014c0228b5b174200945c94053802603a46678b97194630c408f88730cba0152025c013174633b4022c3d300410016002803f9c0200e602d8021002602440dc40338046004c00082290065008e01580010aae145c011843e8057091c010402780fa0ce400bc0270ad6024400980010642009c0028e6f0122004c00080b103ee07e419b8f0d002e06ac698804b029e03541594027800a024400080b1004e07d40fb8189066e005c70b86011a61009e01380130122000401588fb096600e4100820701ce054201cc01300020452015c0130122000403e847b09762fbc2b08320804f02440008017002600146cd80b10bb618ec000807d0882016469880d710ee01e402e8d91004e053c1594027800202c41048d831cc5009620181a08043000400d4015848e068c00d400f80621762002c24900030004058800f12420014447807d10ee084c74388f10c8e005404883910d9619d445d833f00f201fc48c826711b231641bb400f802a0014743807d057e024400984350162168408b800f114e21a403c8ba0801f024400740159d0e0244135800500fa0afc10b80150162248444788f103460ba436786c5007e1b2434f86ef0d0610d40588419120202e4279855b1c7202bc20a8417125617ec4ad4015800a085c03e82bf04d610d40d18419002a220c47980fb11ca19141e584f30042172c15887230e3617ec34186ef0d3e1c3c05781c5082a0ae41d2895b0769008632286330b56186c461873b0b5a1a8414782b6802b10d4007c649013e0e42002c3750a4602440078375004208840da800b002600541b4810d18aa07ec18b8681030604cc67581570009005600780250029001605880e9000a19ac336865b0d2201544958ca7035631c2012c0910016004c03e802506d207740f18dbf04b201144364015817a0404048800f004208840da800b002601f40748025174233ac0ee8f2703c630ec12c8d0710da014c10680150cd6070c790865b1c12024c02a819b050e))) (q (ReplayFast.packedGroup 3 0x1c0288037003a0c2c6b6400d801200c40078c55000615c46db8007005200162b08d9f0aa600340024023801200c462a400f9b7e1aac3098f0902e900262b88009007a074406140098012003c2b685710c7216d402b803a8043007c00340198062351c2b685710262001c2ec86390b6a015a000c001005900160028098802f0014066401380020312008c0010021001600c800180420004009824701ba3bcc00b80050882008200bc00501620084743807d111e02e400b8025007e008c0bb40258042004c0008f77004a2d441e983d11812353c6054025816201f401080051d0e24340bb40178026000408880050162) (q (ReplayFast.packedGroup 2 0x54009804d0ae2002c00880030016008437c8015000a15c41388033003e010400b84b5072e22ac47d850900c1002e00280090062013c0058007800a15c400380e50029001e00d8003005e001a002c015000616cc2b8800d1b6e0014003400d8006003400485710032008c0538d4b05be36fc3c78d4f0abe) (ReplayFast.packedGroup 1 0x488001000600840038005001200c400a80130016003400b8096801b15c4026400b800e001400180210ae2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22174 : (runProg 6 (evenMask 217) (s22174,get4 s22174 0) p22174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  intro h22 h36 h48 h86 h88 h90 h94 h100 h102 h108 h112 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u123 := (R u124 (R u116 (R u108 Z3105 108) 116) 124)
  have u122 := (R u124 (R u116 (R u108 Z3111 108) 116) 124)
  have u128 := (R u124 (R u116 (R u108 Z3114 108) 116) 124)
  have u92 := (R u124 (R u116 (R u108 Z3117 108) 116) 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4734,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z6163,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1935,(R Z6952 u88 88),Z1935,Z1935⟩,(R u63 Z3140 63)⟩,⟨⟨Z178,(R (R Z5134 u48 48) u112 112),Z178,Z178⟩,⟨(R Z995 u52 52),(R Z6375 u88 88),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2144,Z7253,Z2144,Z2144⟩,Z3455⟩,⟨⟨Z383,(R (R (R Z5811 u48 48) u102 102) u112 112),Z383,Z383⟩,⟨(R u90 Z1262 90),Z6595,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7553 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3739⟩,⟨⟨Z565,Z6030,Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6772,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2738 113),(R (R Z4108 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4852,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),Z6200,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2006,Z7032,Z2006,Z2006⟩,Z3211⟩,⟨⟨(R u65 Z233 65),(R (R Z5254 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,Z6416,Z1075,Z1075⟩,⟨(R Z2187 u122 122),(R (R Z7308 u88 88) u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3531⟩,⟨⟨(R u1 Z415 1),(R (R Z5870 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1349,Z6632,Z1349,Z1349⟩,⟨(R u113 Z2525 113),Z7764,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3830⟩,⟨⟨(R u15 Z634 15),Z6066,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6804 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2803 u86 86) u102 102),Z4232⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4924,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z877 22),Z6234,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u36 Z2042 36),(R Z7112 u92 92),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z295 u102 102),Z5436,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1153,(R Z6479 u92 92),Z1153,Z1153⟩,⟨Z2318,Z7413,Z2318,Z2318⟩,Z3593⟩,⟨⟨Z466,Z5963,Z466,Z466⟩,⟨(R Z1415 u26 26),(R Z6699 u122 122),(R Z1415 u26 26),(R Z1415 u26 26)⟩,Z2541,Z3885⟩,⟨⟨(R Z694 u30 30),Z6096,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1808,(R Z6855 u122 122),Z1808,Z1808⟩,Z2855,(R (R Z4454 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4984,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z964,(R Z6303 u92 92),Z964,Z964⟩,⟨Z2108,Z7200,Z2108,Z2108⟩,Z3393⟩,⟨⟨(R u79 Z341 79),(R (R Z5694 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1190,Z6562,Z1190,Z1190⟩,⟨Z2353,(R Z7522 u88 88),Z2353,Z2353⟩,Z3642⟩,⟨⟨(R u90 Z504 90),Z5999,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1499,Z6746,Z1499,Z1499⟩,(R u116 (R u113 Z2624 113) 116),Z4006⟩,⟨⟨(R u94 Z716 94),(R Z6122 u92 92),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1913,(R Z6905 u92 92),Z1913,Z1913⟩,(R u49 Z2932 49),(R (R Z4634 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4742 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),Z6170,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1939,(R Z6972 u92 92),Z1939,Z1939⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z189 u100 100),(R (R Z5174 u48 48) u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 Z1006 116),(R Z6380 u88 88),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2154,Z7263,Z2154,Z2154⟩,Z3464⟩,⟨⟨Z394,(R (R Z5828 u48 48) u112 112),Z394,Z394⟩,⟨(R u90 Z1271 90),Z6603,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7563 u88 88) u122 122),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3747⟩,⟨⟨(R Z590 u44 44),Z6035,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6780,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2745 113),Z4138⟩⟩,⟨⟨⟨Z35,(R Z4868 u102 102),Z35,Z35⟩,⟨(R u79 Z792 79),Z6207,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2016,(R Z7054 u88 88),Z2016,Z2016⟩,(R (R Z3224 u122 122) u128 128)⟩,⟨⟨Z244,Z5265,Z244,Z244⟩,⟨(R u22 Z1082 22),Z6434,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2217 108),(R (R Z7319 u88 88) u122 122),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3553⟩,⟨⟨(R u65 Z434 65),Z5915,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z6652 u122 122),Z1364,Z1364⟩,⟨(R u113 Z2529 113),Z7813,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3847⟩,⟨⟨(R u79 Z656 79),Z6071,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z6819 u92 92),Z1712,Z1712⟩,(R u63 Z2814 63),Z4318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4930,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z913 u86 86),(R Z6246 u92 92),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2054 u48 48),Z7135,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5490 u48 48) u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1174,(R (R Z6492 u92 92) u122 122),Z1174,Z1174⟩,⟨Z2327,Z7446,Z2327,Z2327⟩,Z3615⟩,⟨⟨(R Z483 u26 26),(R Z5975 u88 88),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1464,Z6715,Z1464,Z1464⟩,(R u49 Z2549 49),Z3931⟩,⟨⟨Z702,Z6102,Z702,Z702⟩,⟨(R Z1815 u100 100),Z6867,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2882 u52 52),(R (R Z4498 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5008 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,(R Z6346 u122 122),Z969,Z969⟩,⟨Z2121,(R Z7206 u88 88),Z2121,Z2121⟩,Z3412⟩,⟨⟨Z353,(R (R Z5728 u48 48) u112 112),Z353,Z353⟩,⟨(R u22 Z1194 22),(R Z6567 u122 122),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2357,(R Z7527 u88 88),Z2357,Z2357⟩,Z3666⟩,⟨⟨(R u15 Z519 15),Z6006,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z6750 u88 88),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u124 (R u116 Z2678 116) 124),(R (R Z4034 u48 48) u112 112)⟩,⟨⟨(R u15 Z728 15),Z6132,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1922 u102 102),Z6915,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z2961 u122 122) u123 123),(R (R Z4659 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4775 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R Z6180 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1943,Z6994,Z1943,Z1943⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z193 u100 100),(R (R Z5189 u48 48) u112 112),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u22 Z1025 22),(R Z6394 u88 88),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 Z2164 108),(R Z7289 u122 122),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3493⟩,⟨⟨(R Z402 u88 88),(R (R Z5843 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6615,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7651 u92 92) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3773⟩,⟨⟨Z602,Z6042,Z602,Z602⟩,⟨(R Z1630 u30 30),(R Z6792 u122 122),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u22 Z2768 22),Z4146⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z6218,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2028,(R Z7085 u88 88),Z2028,Z2028⟩,(R u63 Z3235 63)⟩,⟨⟨(R u22 Z261 22),(R (R Z5288 u48 48) u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1089 22),(R Z6454 u92 92),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R Z2241 u123 123),(R Z7398 u88 88),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3561⟩,⟨⟨(R u65 Z446 65),(R Z5951 u122 122),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1388 u92 92),Z6666,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2533 113),Z3861⟩,⟨⟨(R u79 Z660 79),Z6078,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1737,Z6839,Z1737,Z1737⟩,(R u127 Z2837 127),(R (R Z4354 u48 48) u112 112)⟩⟩,⟨⟨⟨Z87,Z4936,Z87,Z87⟩,⟨Z938,Z6286,Z938,Z938⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7176 u92 92),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3323⟩,⟨⟨(R u15 Z314 15),(R (R Z5604 u48 48) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1180 u88 88),Z6540,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2338,(R Z7494 u88 88),Z2338,Z2338⟩,Z3619⟩,⟨⟨(R u90 Z488 90),(R Z5984 u92 92),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1471 u30 30),(R Z6719 u92 92),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u116 (R u113 Z2570 113) 116),Z3978⟩,⟨⟨(R u94 Z707 94),Z6108,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u36 Z1825 36),(R Z6880 u122 122),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u116 Z2886 116),(R (R Z4540 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z5028 u102 102),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z973,(R (R Z6356 u88 88) u92 92),Z973,Z973⟩,⟨Z2130,(R Z7213 u88 88),Z2130,Z2130⟩,Z3420⟩,⟨⟨Z366,(R (R Z5747 u48 48) u112 112),Z366,Z366⟩,⟨(R u22 Z1198 22),Z6572,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2367,(R Z7537 u88 88),Z2367,Z2367⟩,Z3690⟩,⟨⟨(R u79 Z544 79),Z6015,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z6760,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u124 (R u116 Z2691 116) 124),Z4048⟩,⟨⟨(R u15 Z737 15),Z6139,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1927,(R Z6932 u88 88),Z1927,Z1927⟩,(R (R Z2989 u26 26) u60 60),(R (R Z4680 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4809 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z6195,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,Z7009,Z1977,Z1977⟩,Z3194⟩,⟨⟨(R u65 Z225 65),(R Z5238 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),(R (R Z6399 u88 88) u122 122),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2171,(R Z7295 u92 92),Z2171,Z2171⟩,Z3500⟩,⟨⟨Z406,(R (R Z5857 u48 48) u112 112),Z406,Z406⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z6627 u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u49 Z2511 49),Z7741,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3826⟩,⟨⟨(R Z612 u92 92),Z6052,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6797 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2790,Z4196⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4902,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z6227,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2033,(R Z7091 u88 88),Z2033,Z2033⟩,(R u127 Z3254 127)⟩,⟨⟨(R u22 Z267 22),(R (R Z5303 u48 48) u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z6460 u92 92),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z7404 u88 88),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3582⟩,⟨⟨(R u65 Z452 65),Z5958,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R Z6672 u122 122),Z1399,Z1399⟩,(R u113 Z2537 113),Z3875⟩,⟨⟨Z684,Z6087,Z684,Z684⟩,⟨(R Z1762 u100 100),Z6844,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u127 Z2847 127),Z4422⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4963,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z951,(R Z6292 u122 122),Z951,Z951⟩,⟨Z2083,(R Z7190 u92 92),Z2083,Z2083⟩,Z3328⟩,⟨⟨(R u79 Z331 79),(R (R Z5647 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1185 22),Z6547,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2344,(R (R Z7505 u88 88) u92 92),Z2344,Z2344⟩,Z3635⟩,⟨⟨Z498,Z5994,Z498,Z498⟩,⟨(R u94 Z1481 94),Z6733,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u113 Z2577 113),Z3998⟩,⟨⟨(R u94 Z711 94),(R Z6114 u88 88),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1896,Z6899,Z1896,Z1896⟩,(R (R Z2909 u88 88) u128 128),(R (R (R Z4606 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5055,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z981,(R Z6366 u88 88),Z981,Z981⟩,⟨Z2135,(R Z7231 u92 92),Z2135,Z2135⟩,Z3437⟩,⟨⟨Z377,(R Z5793 u102 102),Z377,Z377⟩,⟨Z1235,Z6586,Z1235,Z1235⟩,⟨(R Z2371 u48 48),(R Z7546 u88 88),(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3704⟩,⟨⟨(R u79 Z555 79),Z6024,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,(R Z6765 u88 88),Z1553,Z1553⟩,(R u113 Z2727 113),Z4072⟩,⟨⟨(R u79 Z744 79),Z6147,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1931,(R (R Z6947 u88 88) u92 92),Z1931,Z1931⟩,(R u63 Z3037 63),(R (R Z4710 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4736,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z6164,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1936,(R Z6955 u88 88),Z1936,Z1936⟩,(R u127 Z3151 127)⟩,⟨⟨Z179,(R (R Z5144 u48 48) u112 112),Z179,Z179⟩,⟨(R Z996 u52 52),(R Z6376 u88 88),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2145,Z7255,Z2145,Z2145⟩,Z3456⟩,⟨⟨Z386,(R (R (R Z5813 u48 48) u102 102) u112 112),Z386,Z386⟩,⟨(R u90 Z1264 90),Z6596,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2397 u112 112),(R Z7555 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3742⟩,⟨⟨Z579,Z6031,Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6777,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2739 113),Z4112⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4855 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z787 79),Z6202,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2009,(R Z7036 u122 122),Z2009,Z2009⟩,(R u94 Z3212 94)⟩,⟨⟨(R u65 Z237 65),(R Z5259 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1077 22),Z6423,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2189,(R Z7310 u88 88),Z2189,Z2189⟩,Z3536⟩,⟨⟨(R u1 Z420 1),Z5875,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1355,Z6639,Z1355,Z1355⟩,⟨(R u113 Z2526 113),(R Z7768 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3831⟩,⟨⟨(R u79 Z645 79),Z6067,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6805 u88 88) u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2804 u86 86) u102 102),(R (R Z4238 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4926,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z888 u26 26),Z6235,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z2043 36),(R Z7114 u92 92),(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R (R u127 (R Z3263 u123 123) 127) u128 128)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5460 u48 48) u112 112),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1154,(R Z6487 u92 92),Z1154,Z1154⟩,⟨Z2319,Z7414,Z2319,Z2319⟩,Z3595⟩,⟨⟨Z472,Z5964,Z472,Z472⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z6700 u122 122),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,(R u49 Z2546 49),Z3895⟩,⟨⟨(R Z695 u30 30),(R Z6098 u122 122),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1812 u100 100),Z6856,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2859,(R (R Z4456 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4987 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z965,Z6310,Z965,Z965⟩,⟨Z2110,(R Z7202 u88 88),Z2110,Z2110⟩,Z3395⟩,⟨⟨(R u79 Z343 79),(R (R Z5702 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1191,Z6563,Z1191,Z1191⟩,⟨Z2354,(R Z7523 u88 88),Z2354,Z2354⟩,Z3651⟩,⟨⟨Z507,Z6000,Z507,Z507⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z6747 u122 122),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R u113 Z2632 113),Z4008⟩,⟨⟨(R u94 Z717 94),(R Z6124 u92 92),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1918 u102 102),Z6907,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2955 113),(R (R Z4636 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4748,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z6171,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1940,(R Z6973 u92 92),Z1940,Z1940⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z190 u100 100),(R (R Z5179 u48 48) u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u116 Z1012 116),(R Z6386 u88 88),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2155,Z7276,Z2155,Z2155⟩,Z3465⟩,⟨⟨Z397,(R (R Z5832 u48 48) u112 112),Z397,Z397⟩,⟨Z1273,Z6604,Z1273,Z1273⟩,⟨Z2401,(R (R Z7566 u88 88) u122 122),Z2401,Z2401⟩,Z3756⟩,⟨⟨Z593,Z6036,Z593,Z593⟩,⟨Z1606,Z6786,Z1606,Z1606⟩,Z2753,Z4140⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z810 u112 112),Z6208,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2024,(R Z7068 u88 88),Z2024,Z2024⟩,(R u63 Z3232 63)⟩,⟨⟨Z247,(R (R (R Z5281 u48 48) u102 102) u112 112),Z247,Z247⟩,⟨(R u22 Z1083 22),Z6436,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 Z2219 108),(R Z7333 u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3555⟩,⟨⟨(R u65 Z437 65),Z5931,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z6658,Z1366,Z1366⟩,(R u113 Z2530 113),Z3848⟩,⟨⟨(R u79 Z657 79),Z6072,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1723 36),(R Z6820 u92 92),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u63 Z2815 63),Z4320⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4931,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z6254,Z917,Z917⟩,⟨Z2066,Z7141,Z2066,Z2066⟩,Z3317⟩,⟨⟨Z300,(R (R Z5503 u48 48) u112 112),Z300,Z300⟩,⟨(R Z1176 u88 88),Z6535,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2328,Z7454,Z2328,Z2328⟩,Z3616⟩,⟨⟨(R Z484 u26 26),(R Z5976 u88 88),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1465,Z6716,Z1465,Z1465⟩,(R u49 Z2550 49),Z3955⟩,⟨⟨Z704,Z6103,Z704,Z704⟩,⟨Z1817,Z6870,Z1817,Z1817⟩,Z2883,(R (R Z4500 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5009,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,(R Z6347 u122 122),Z970,Z970⟩,⟨Z2122,(R Z7207 u88 88),Z2122,Z2122⟩,Z3413⟩,⟨⟨Z354,(R (R Z5734 u48 48) u112 112),Z354,Z354⟩,⟨(R u22 Z1195 22),(R Z6568 u122 122),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2358,(R Z7529 u88 88),Z2358,Z2358⟩,Z3670⟩,⟨⟨(R u15 Z531 15),Z6007,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z6752 u92 92),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u124 (R u116 Z2682 116) 124),(R (R Z4036 u48 48) u112 112)⟩,⟨⟨(R u15 Z730 15),Z6134,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,(R Z6916 u122 122),Z1923,Z1923⟩,(R Z2986 u60 60),(R (R Z4660 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4780 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z6182,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1944,Z6997,Z1944,Z1944⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z201 1),Z5211,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1027 22),(R Z6395 u88 88),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u108 Z2166 108),(R Z7292 u122 122),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3495⟩,⟨⟨(R Z403 u88 88),(R (R Z5847 u48 48) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6622,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7674 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3774⟩,⟨⟨(R u108 Z604 108),(R Z6046 u88 88),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1631,(R Z6793 u88 88),Z1631,Z1631⟩,(R u22 Z2769 22),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4890 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z6219,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R Z7087 u88 88),Z2029,Z2029⟩,(R u63 Z3238 63)⟩,⟨⟨Z262,(R (R Z5294 u48 48) u112 112),Z262,Z262⟩,⟨(R u22 Z1092 22),(R Z6455 u92 92),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z7399 u88 88) u92 92),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3575⟩,⟨⟨(R u65 Z447 65),Z5954,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1389 u92 92) u123 123),Z6667,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R u113 Z2534 113),Z3866⟩,⟨⟨Z669,Z6079,Z669,Z669⟩,⟨(R (R Z1759 u100 100) u102 102),Z6840,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u127 Z2840 127),(R (R Z4356 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,Z4953,Z88,Z88⟩,⟨Z941,Z6287,Z941,Z941⟩,⟨(R (R Z2080 u102 102) u112 112),Z7181,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3324⟩,⟨⟨(R u15 Z317 15),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1181,Z6543,Z1181,Z1181⟩,⟨Z2339,(R Z7497 u88 88),Z2339,Z2339⟩,Z3620⟩,⟨⟨(R u90 Z491 90),Z5990,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u94 Z1478 94),Z6729,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u116 (R u113 Z2571 113) 116),Z3982⟩,⟨⟨Z708,Z6110,Z708,Z708⟩,⟨(R u36 Z1831 36),(R Z6883 u122 122),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2888,Z4542⟩⟩,⟨⟨⟨Z158,(R (R Z5032 u48 48) u112 112),Z158,Z158⟩,⟨Z975,(R Z6362 u88 88),Z975,Z975⟩,⟨Z2131,(R (R Z7214 u88 88) u122 122),Z2131,Z2131⟩,Z3433⟩,⟨⟨Z369,(R (R Z5749 u48 48) u112 112),Z369,Z369⟩,⟨Z1199,Z6574,Z1199,Z1199⟩,⟨Z2368,(R Z7539 u88 88),Z2368,Z2368⟩,Z3697⟩,⟨⟨(R u79 Z545 79),Z6016,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1542 94),Z6762,(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u116 (R Z2696 u100 100) 116),Z4052⟩,⟨⟨(R u15 Z741 15),Z6140,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1928,(R Z6934 u92 92),Z1928,Z1928⟩,(R Z2990 u26 26),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z6196,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1978,Z7012,Z1978,Z1978⟩,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z226 65),Z5240,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),(R (R Z6400 u88 88) u122 122),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2173 108),Z7297,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3510⟩,⟨⟨(R u1 Z408 1),(R (R Z5859 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,(R Z6628 u122 122),Z1341,Z1341⟩,⟨(R u49 Z2515 49),Z7744,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3827⟩,⟨⟨(R u15 Z620 15),Z6062,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6798 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2800 u102 102),Z4204⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4908,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z6228,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z2036 36),(R Z7093 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u127 Z3255 127)⟩,⟨⟨Z275,(R (R Z5307 u48 48) u112 112),Z275,Z275⟩,⟨Z1129,(R Z6468 u92 92),Z1129,Z1129⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z7409 u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,Z3585⟩,⟨⟨Z455,Z5959,Z455,Z455⟩,⟨Z1400,Z6695,Z1400,Z1400⟩,(R u113 Z2538 113),Z3877⟩,⟨⟨Z689,Z6088,Z689,Z689⟩,⟨(R Z1763 u102 102),Z6846,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 Z2849 127),Z4424⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4979,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z952,(R Z6294 u88 88),Z952,Z952⟩,⟨Z2104,Z7192,Z2104,Z2104⟩,Z3352⟩,⟨⟨(R u79 Z334 79),(R (R Z5659 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u22 Z1186 22),Z6548,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2345,(R (R Z7506 u88 88) u92 92),Z2345,Z2345⟩,Z3637⟩,⟨⟨(R u90 Z499 90),Z5995,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 Z1482 94),(R Z6734 u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u49 Z2610 49),Z4000⟩,⟨⟨Z712,(R Z6115 u88 88),Z712,Z712⟩,⟨Z1897,Z6901,Z1897,Z1897⟩,Z2912,(R (R (R Z4608 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨Z162,(R (R Z5069 u48 48) u112 112),Z162,Z162⟩,⟨Z982,(R Z6370 u88 88),Z982,Z982⟩,⟨Z2136,(R Z7236 u92 92),Z2136,Z2136⟩,Z3451⟩,⟨⟨Z378,(R (R (R Z5798 u48 48) u102 102) u112 112),Z378,Z378⟩,⟨Z1247,Z6587,Z1247,Z1247⟩,⟨Z2380,(R Z7548 u88 88),Z2380,Z2380⟩,Z3706⟩,⟨⟨(R u79 Z556 79),(R Z6026 u122 122),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6766,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2731 113),Z4074⟩,⟨⟨(R u79 Z745 79),Z6148,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1932,(R Z6949 u88 88),Z1932,Z1932⟩,(R u63 Z3126 63),(R (R Z4712 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4738,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z6167 u122 122),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1937,(R Z6957 u88 88),Z1937,Z1937⟩,(R u127 Z3152 127)⟩,⟨⟨Z184,(R (R (R Z5161 u48 48) u102 102) u112 112),Z184,Z184⟩,⟨Z999,(R Z6378 u88 88),Z999,Z999⟩,⟨Z2146,(R Z7256 u122 122),Z2146,Z2146⟩,Z3458⟩,⟨⟨Z390,(R (R Z5819 u48 48) u112 112),Z390,Z390⟩,⟨(R u90 Z1265 90),(R Z6599 u122 122),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7556 u88 88) u122 122),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3745⟩,⟨⟨(R Z587 u44 44),Z6032,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6778 u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2743 113),Z4120⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4856,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z789 79),Z6203,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2010,Z7038,Z2010,Z2010⟩,(R u94 Z3213 94)⟩,⟨⟨(R u65 Z238 65),Z5261,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1079 22),Z6424,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2211 u44 44),(R Z7313 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3539⟩,⟨⟨(R u1 Z423 1),Z5879,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1356,Z6647,Z1356,Z1356⟩,⟨(R u113 Z2527 113),Z7780,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3832⟩,⟨⟨(R u79 Z646 79),Z6068,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6814,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2805 u86 86) u102 102),(R (R Z4240 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4928 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z904 90),(R Z6238 u88 88),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2046,(R (R Z7117 u92 92) u122 122),Z2046,Z2046⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z5461,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1168,(R (R Z6490 u92 92) u122 122),Z1168,Z1168⟩,⟨Z2321,(R Z7424 u92 92),Z2321,Z2321⟩,Z3613⟩,⟨⟨(R Z480 u26 26),Z5966,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1420 u26 26) u60 60),(R Z6711 u122 122),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,(R u49 Z2547 49),Z3903⟩,⟨⟨(R Z696 u30 30),(R Z6099 u122 122),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1813 u100 100),Z6861,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2875,Z4466⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4991,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z966,Z6323,Z966,Z966⟩,⟨Z2115,(R (R Z7203 u88 88) u92 92),Z2115,Z2115⟩,Z3397⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1192,Z6564,Z1192,Z1192⟩,⟨Z2355,(R Z7524 u88 88),Z2355,Z2355⟩,Z3661⟩,⟨⟨Z512,Z6002,Z512,Z512⟩,⟨(R u94 Z1529 94),Z6748,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u113 Z2633 113),Z4026⟩,⟨⟨Z719,Z6130,Z719,Z719⟩,⟨(R Z1919 u102 102),Z6908,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2956 113),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4769,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z6178 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1941,(R Z6980 u92 92),Z1941,Z1941⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z191 u100 100),(R (R Z5183 u48 48) u112 112),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z6387 u88 88),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2156,Z7279,Z2156,Z2156⟩,Z3488⟩,⟨⟨(R Z400 u88 88),(R (R Z5834 u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1280,Z6607,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7646 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3763⟩,⟨⟨(R u108 Z595 108),Z6038,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1627 u30 30),Z6789,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u22 Z2757 22),Z4142⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4873 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z6210,Z811,Z811⟩,⟨Z2025,Z7080,Z2025,Z2025⟩,(R u63 Z3233 63)⟩,⟨⟨Z249,(R Z5282 u102 102),Z249,Z249⟩,⟨(R u22 Z1086 22),(R Z6447 u122 122),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 Z2224 108),(R Z7334 u92 92),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3559⟩,⟨⟨(R u65 Z440 65),Z5939,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1367,Z6659,Z1367,Z1367⟩,(R u113 Z2531 113),Z3849⟩,⟨⟨(R u79 Z658 79),Z6075,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1725 36),(R Z6822 u92 92),(R u36 Z1725 36),(R u36 Z1725 36)⟩,(R u63 Z2826 63),Z4328⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4933 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,Z6268,Z922,Z922⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z7172 u122 122),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,Z3318⟩,⟨⟨(R u15 Z308 15),(R Z5599 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z6536,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2329,Z7472,Z2329,Z2329⟩,Z3617⟩,⟨⟨(R Z485 u26 26),Z5978,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1468 u30 30),(R Z6717 u88 88),(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u49 Z2551 49),Z3971⟩,⟨⟨(R u94 Z705 94),Z6104,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u36 Z1819 36),(R Z6873 u122 122),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2884 u52 52),Z4524⟩⟩,⟨⟨⟨Z141,(R (R (R Z5025 u48 48) u102 102) u112 112),Z141,Z141⟩,⟨Z971,(R Z6350 u88 88),Z971,Z971⟩,⟨Z2125,(R Z7208 u88 88),Z2125,Z2125⟩,Z3417⟩,⟨⟨Z364,Z5735,Z364,Z364⟩,⟨(R u22 Z1196 22),Z6570,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2365,(R (R Z7530 u88 88) u122 122),Z2365,Z2365⟩,Z3672⟩,⟨⟨(R u79 Z539 79),Z6008,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1536 94),Z6756,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u124 (R u116 Z2684 116) 124),Z4040⟩,⟨⟨(R u15 Z732 15),Z6135,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1925,(R Z6918 u88 88),Z1925,Z1925⟩,(R (R Z2987 u26 26) u60 60),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4781,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R Z6186 u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1948,Z6999,Z1948,Z1948⟩,Z3175⟩,⟨⟨(R u1 Z213 1),(R (R Z5218 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,(R Z6396 u88 88),Z1063,Z1063⟩,⟨Z2167,(R Z7293 u88 88),Z2167,Z2167⟩,Z3496⟩,⟨⟨(R Z404 u88 88),(R (R Z5849 u48 48) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1322 90),Z6623,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7677 u92 92) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3813⟩,⟨⟨(R u108 Z606 108),(R Z6047 u88 88),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R Z6794 u88 88) u92 92),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,(R u22 Z2773 22),(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4894 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z6220,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2030,(R Z7088 u88 88),Z2030,Z2030⟩,(R u63 Z3241 63)⟩,⟨⟨(R u22 Z263 22),Z5295,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1095 22),(R Z6456 u92 92),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2272 108),(R Z7401 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3578⟩,⟨⟨(R u65 Z449 65),Z5955,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z6670 u122 122),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R u113 Z2535 113),Z3868⟩,⟨⟨Z671,Z6080,Z671,Z671⟩,⟨(R (R Z1760 u100 100) u102 102),Z6841,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u127 Z2841 127),Z4360⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4955,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z948,(R Z6290 u122 122),Z948,Z948⟩,⟨(R (R Z2081 u100 100) u112 112),Z7186,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3325⟩,⟨⟨(R u15 Z320 15),(R (R Z5634 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1183 22),Z6544,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2342,(R (R Z7502 u88 88) u92 92),Z2342,Z2342⟩,Z3632⟩,⟨⟨Z496,Z5991,Z496,Z496⟩,⟨(R u94 Z1479 94),Z6731,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u113 Z2573 113),Z3984⟩,⟨⟨(R u94 Z709 94),Z6111,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1892,Z6884,Z1892,Z1892⟩,(R u116 Z2891 116),Z4544⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5038 u48 48) u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z976,(R Z6363 u88 88),Z976,Z976⟩,⟨Z2133,(R Z7228 u92 92),Z2133,Z2133⟩,Z3434⟩,⟨⟨Z372,Z5751,Z372,Z372⟩,⟨Z1200,Z6579,Z1200,Z1200⟩,⟨(R Z2369 u48 48),(R Z7542 u88 88),(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3701⟩,⟨⟨(R u79 Z550 79),Z6022,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z6763 u122 122),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R u49 Z2706 49),Z4056⟩,⟨⟨(R u79 Z742 79),Z6143,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1929,Z6939,Z1929,Z1929⟩,(R (R Z2991 u26 26) u60 60),(R (R Z4694 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z6198,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1990,Z7014,Z1990,Z1990⟩,(R Z3202 u30 30)⟩,⟨⟨(R u65 Z227 65),(R (R Z5243 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),Z6410,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2175 108),Z7298,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3527⟩,⟨⟨(R u1 Z411 1),(R (R Z5863 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1343,Z6630,Z1343,Z1343⟩,⟨(R u49 Z2518 49),Z7746,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3828⟩,⟨⟨(R u15 Z621 15),Z6063,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6799 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2801 u86 86),Z4208⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4917 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R Z6230 u122 122),Z864,Z864⟩,⟨(R u36 Z2037 36),(R (R Z7094 u88 88) u122 122),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u127 Z3256 127)⟩,⟨⟨Z284,(R (R Z5309 u48 48) u112 112),Z284,Z284⟩,⟨Z1130,(R Z6470 u92 92),Z1130,Z1130⟩,⟨Z2295,(R (R Z7410 u88 88) u122 122),Z2295,Z2295⟩,Z3587⟩,⟨⟨Z459,Z5960,Z459,Z459⟩,⟨Z1402,Z6696,Z1402,Z1402⟩,(R u113 Z2539 113),Z3879⟩,⟨⟨(R Z692 u30 30),Z6094,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u36 Z1770 36),(R Z6847 u122 122),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u127 Z2850 127),Z4426⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4980,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,(R Z6295 u88 88),Z960,Z960⟩,⟨Z2105,Z7193,Z2105,Z2105⟩,Z3357⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5676 u48 48) u102 102) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1187,Z6555,Z1187,Z1187⟩,⟨Z2347,(R (R Z7510 u88 88) u92 92),Z2347,Z2347⟩,Z3639⟩,⟨⟨(R u90 Z501 90),Z5996,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1490,Z6735,Z1490,Z1490⟩,(R u116 (R u113 Z2621 113) 116),Z4002⟩,⟨⟨(R u94 Z714 94),(R Z6116 u88 88),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1911,Z6902,Z1911,Z1911⟩,(R u49 Z2920 49),(R Z4612 u102 102)⟩⟩,⟨⟨⟨Z172,(R (R Z5098 u48 48) u112 112),Z172,Z172⟩,⟨Z984,(R Z6371 u88 88),Z984,Z984⟩,⟨Z2141,Z7250,Z2141,Z2141⟩,Z3452⟩,⟨⟨Z379,(R (R (R Z5803 u48 48) u102 102) u112 112),Z379,Z379⟩,⟨(R Z1259 u26 26),Z6588,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2381,(R Z7550 u88 88),Z2381,Z2381⟩,Z3719⟩,⟨⟨(R u79 Z557 79),(R Z6027 u122 122),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6767 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2732 113),Z4076⟩,⟨⟨(R u79 Z746 79),Z6155,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,(R Z6950 u88 88),Z1933,Z1933⟩,(R u63 Z3127 63),(R (R Z4718 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4740,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z6168 u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1938,(R (R Z6958 u88 88) u122 122),Z1938,Z1938⟩,(R u127 Z3153 127)⟩,⟨⟨Z188,(R (R Z5168 u48 48) u112 112),Z188,Z188⟩,⟨(R u116 Z1000 116),(R Z6379 u88 88),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2153,Z7258,Z2153,Z2153⟩,Z3460⟩,⟨⟨Z392,(R (R Z5824 u48 48) u112 112),Z392,Z392⟩,⟨(R u90 Z1268 90),(R Z6600 u122 122),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2399 u102 102),(R Z7562 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3746⟩,⟨⟨(R Z588 u44 44),Z6034,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6779 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2744 113),Z4132⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z790 79),Z6206,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2015,Z7051,Z2015,Z2015⟩,(R u94 Z3223 94)⟩,⟨⟨(R u65 Z239 65),(R (R Z5264 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1080 22),Z6428,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2212 u44 44),(R Z7318 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3542⟩,⟨⟨(R u1 Z426 1),Z5887,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1362,Z6648,Z1362,Z1362⟩,⟨(R u113 Z2528 113),Z7801,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3842⟩,⟨⟨(R u79 Z648 79),Z6070,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6817 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2806,Z4242⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4929,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z905 90),Z6242,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z2049 36),Z7133,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5477 u48 48) u102 102) u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1171,(R (R Z6491 u92 92) u122 122),Z1171,Z1171⟩,⟨Z2326,(R Z7432 u92 92),Z2326,Z2326⟩,Z3614⟩,⟨⟨(R Z482 u26 26),(R Z5974 u88 88),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1447,Z6714,Z1447,Z1447⟩,(R u49 Z2548 49),Z3927⟩,⟨⟨(R Z697 u30 30),(R Z6100 u122 122),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1814 u100 100),(R Z6862 u122 122),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2881 u52 52),Z4470⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5003 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z967,Z6336,Z967,Z967⟩,⟨Z2119,(R Z7205 u88 88),Z2119,Z2119⟩,Z3399⟩,⟨⟨(R u79 Z346 79),(R Z5722 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1193 22),(R Z6566 u122 122),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2356,(R Z7525 u88 88),Z2356,Z2356⟩,Z3665⟩,⟨⟨(R u15 Z518 15),Z6004,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1530 94),Z6749,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u113 Z2636 113),Z4030⟩,⟨⟨(R u15 Z726 15),Z6131,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1920 u102 102),Z6910,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2958 113),(R (R Z4657 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z6179 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1942,Z6993,Z1942,Z1942⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z192 u100 100),(R (R Z5187 u48 48) u112 112),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1023,(R Z6388 u88 88),Z1023,Z1023⟩,⟨(R u108 Z2163 108),(R Z7282 u122 122),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3489⟩,⟨⟨Z401,(R (R Z5839 u48 48) u112 112),Z401,Z401⟩,⟨Z1287,Z6614,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7648 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3771⟩,⟨⟨(R u108 Z600 108),Z6039,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1629 u30 30),Z6791,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2767,Z4144⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4879 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z6211,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2027,(R Z7081 u122 122),Z2027,Z2027⟩,(R u63 Z3234 63)⟩,⟨⟨Z256,(R Z5284 u102 102),Z256,Z256⟩,⟨(R u22 Z1088 22),(R Z6448 u122 122),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2230,(R Z7341 u92 92),Z2230,Z2230⟩,Z3560⟩,⟨⟨(R u65 Z441 65),Z5947,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z6660,Z1381,Z1381⟩,(R u113 Z2532 113),Z3854⟩,⟨⟨(R u79 Z659 79),Z6076,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1727 36),(R Z6827 u92 92),(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u127 Z2834 127),Z4340⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4934,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,Z6279,Z924,Z924⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z7174 u88 88),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,Z3319⟩,⟨⟨(R u15 Z309 15),Z5601,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),Z6539,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2330,(R Z7491 u88 88),Z2330,Z2330⟩,Z3618⟩,⟨⟨Z486,(R Z5982 u92 92),Z486,Z486⟩,⟨(R Z1470 u30 30),Z6718,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u116 (R u113 Z2568 113) 116),Z3976⟩,⟨⟨Z706,Z6106,Z706,Z706⟩,⟨(R u36 Z1822 36),Z6879,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2885 u52 52),(R (R Z4538 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z5026 u102 102),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z972,(R (R Z6354 u88 88) u92 92),Z972,Z972⟩,⟨Z2128,(R Z7211 u88 88),Z2128,Z2128⟩,Z3418⟩,⟨⟨Z365,(R (R Z5743 u48 48) u112 112),Z365,Z365⟩,⟨(R u22 Z1197 22),Z6571,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2366,(R Z7532 u88 88),Z2366,Z2366⟩,Z3677⟩,⟨⟨(R u79 Z543 79),Z6014,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6757,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u124 (R u116 Z2688 116) 124),Z4046⟩,⟨⟨(R u15 Z734 15),Z6136,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1926,Z6930,Z1926,Z1926⟩,(R (R Z2988 u26 26) u60 60),(R (R Z4678 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4802,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z6194,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1950,Z7007,Z1950,Z1950⟩,Z3177⟩,⟨⟨(R u65 Z221 65),Z5219,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,(R (R Z6398 u88 88) u122 122),Z1065,Z1065⟩,⟨Z2169,Z7294,Z2169,Z2169⟩,Z3498⟩,⟨⟨(R Z405 u88 88),(R (R Z5853 u48 48) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6624,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7684 u92 92) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3823⟩,⟨⟨(R u108 Z609 108),(R Z6048 u88 88),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1659,(R Z6796 u88 88),Z1659,Z1659⟩,Z2774,(R (R Z4176 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4898 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z6226,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z2031 36),(R Z7089 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u22 Z264 22),(R (R Z5299 u48 48) u112 112),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z6458 u92 92),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7402 u88 88),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3581⟩,⟨⟨(R u65 Z450 65),Z5956,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z6671 u122 122),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R u113 Z2536 113),Z3874⟩,⟨⟨Z676,Z6086,Z676,Z676⟩,⟨(R (R Z1761 u100 100) u102 102),Z6842,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u127 Z2846 127),Z4368⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4962 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z949,(R Z6291 u122 122),Z949,Z949⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z7188 u88 88),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,Z3327⟩,⟨⟨(R u79 Z328 79),(R (R Z5639 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1184 22),Z6546,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2343,(R (R Z7503 u88 88) u92 92),Z2343,Z2343⟩,Z3633⟩,⟨⟨(R u90 Z497 90),Z5992,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u94 Z1480 94),Z6732,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u113 Z2574 113),Z3992⟩,⟨⟨Z710,Z6112,Z710,Z710⟩,⟨Z1893,(R Z6887 u88 88),Z1893,Z1893⟩,(R u116 Z2897 116),(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5051 u48 48) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z978,(R Z6364 u88 88),Z978,Z978⟩,⟨Z2134,(R Z7229 u92 92),Z2134,Z2134⟩,Z3436⟩,⟨⟨Z374,(R (R (R Z5792 u48 48) u102 102) u112 112),Z374,Z374⟩,⟨Z1202,Z6580,Z1202,Z1202⟩,⟨(R Z2370 u48 48),(R Z7544 u88 88),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3703⟩,⟨⟨(R u79 Z551 79),Z6023,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6764,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u49 Z2719 49),Z4064⟩,⟨⟨(R u79 Z743 79),Z6144,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1930,Z6944,Z1930,Z1930⟩,(R u63 Z3036 63),(R (R Z4696 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4850 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),Z6199,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2004,Z7020,Z2004,Z2004⟩,(R Z3203 u30 30)⟩,⟨⟨(R u65 Z232 65),Z5244,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),Z6412,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2177 108),(R Z7307 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3528⟩,⟨⟨(R u1 Z414 1),(R (R Z5865 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,Z6631,Z1344,Z1344⟩,⟨(R u49 Z2524 49),Z7752,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3829⟩,⟨⟨(R u15 Z622 15),Z6064,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6800 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2802 u86 86) u102 102),Z4224⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4922,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z876 22),(R Z6231 u122 122),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2040,(R Z7108 u92 92),Z2040,Z2040⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z294 u86 86),Z5311,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1151,(R Z6478 u92 92),Z1151,Z1151⟩,⟨Z2300,(R Z7411 u92 92),Z2300,Z2300⟩,Z3589⟩,⟨⟨Z460,Z5962,Z460,Z460⟩,⟨Z1411,(R Z6698 u122 122),Z1411,Z1411⟩,(R u113 Z2540 113),Z3881⟩,⟨⟨Z693,Z6095,Z693,Z693⟩,⟨Z1791,Z6850,Z1791,Z1791⟩,(R u127 Z2852 127),Z4450⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4982 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z961,Z6299,Z961,Z961⟩,⟨Z2107,Z7195,Z2107,Z2107⟩,Z3392⟩,⟨⟨(R u79 Z340 79),(R (R Z5683 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1188,Z6556,Z1188,Z1188⟩,⟨Z2348,(R (R (R Z7511 u88 88) u92 92) u122 122),Z2348,Z2348⟩,Z3641⟩,⟨⟨(R u90 Z502 90),Z5998,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1491,Z6744,Z1491,Z1491⟩,(R u116 (R u113 Z2623 113) 116),Z4004⟩,⟨⟨Z715,Z6120,Z715,Z715⟩,⟨Z1912,(R Z6903 u88 88),Z1912,Z1912⟩,(R u49 Z2921 49),(R Z4620 u102 102)⟩⟩,⟨⟨⟨Z173,(R (R Z5123 u48 48) u112 112),Z173,Z173⟩,⟨Z987,(R Z6374 u88 88),Z987,Z987⟩,⟨Z2142,Z7251,Z2142,Z2142⟩,Z3454⟩,⟨⟨Z380,(R (R (R Z5807 u48 48) u102 102) u112 112),Z380,Z380⟩,⟨(R Z1260 u26 26),Z6594,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2384,(R (R Z7551 u88 88) u122 122),Z2384,Z2384⟩,Z3735⟩,⟨⟨Z562,(R Z6028 u122 122),Z562,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6769,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2733 113),Z4092⟩,⟨⟨(R u79 Z747 79),Z6156,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,(R Z6951 u88 88),Z1934,Z1934⟩,(R u63 Z3128 63),(R (R Z4720 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22174 ok22174)
