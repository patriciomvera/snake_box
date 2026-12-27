import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s33261 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440993) (lf 909834881834975280) (lf 155653)) (node (lf 1826971) (lf 9297861653864642740240) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 9298122878036193493036) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 8560172030501967134728) (lf 15906726059) (lf 15906726059))) (node (node (lf 684626317392527492) (lf 1116999919636250640) (lf 1044942872669454404) (lf 684626317392527492)) (node (lf 31339370061833) (lf 927825091356852248) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605361377491) (lf 8265096221399022469198) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 8707691942095406694412) (lf 16712130775) (lf 16712130775))) (node (node (lf 720655664502898824) (lf 138549404860456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7718002739) (lf 7822194192156302082076) (lf 7718002739) (lf 7718002739)) (node (lf 104576584825607806998102042) (lf 16376389680) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457138689183988937637950) (lf 1099008061383475220) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715094462601) (lf 1116994973108994106) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550774941) (lf 116553870278696) (lf 12550774941) (lf 12550774941)) (node (lf 123709958095008) (lf 8707493781512778776584) (lf 123709958095008) (lf 123709958095008)) (node (lf 3506479) (lf 1062940778772693030) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 127550328799280) (lf 7158066364012550996100)) (node (lf 10805780625) (lf 7822194185559232315408) (lf 10805780625) (lf 10805780625)) (node (lf 7315529797) (lf 8264979110216524578862) (lf 7315529797) (lf 7315529797)) (node (lf 7449731119) (lf 8707908112678497615880) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 963877532842246168) (lf 1099008064738918470) (lf 13624500363)) (node (lf 59926672416811) (lf 9297933715856727310360) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916741) (lf 9298167939321234718810) (lf 14295916741) (lf 14295916741)) (node (lf 136905775456441) (lf 1044912086343876620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 963877534184423468) (lf 12013756563) (lf 12013756563)) (node (lf 169328549068820) (lf 8264979100320919928860) (lf 169328549068820) (lf 169328549068820)) (node (lf 68725987057755) (lf 1044957722250641476) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260675) (lf 765702101975515172) (lf 3260675) (lf 3260675))) (node (node (lf 6107144219) (lf 981897981551394894) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 1117010363385823272) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1098959682065825800) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 1098987171870195750) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 8117477217419641045042) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 837748700360425488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405532717255) (lf 9150539919346505515054) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 8560027917512914272268) (lf 1990771) (lf 1990771))) (node (node (lf 774698310208405636) (lf 927831143905607708) (lf 1099005867192025180) (lf 774698310208405636)) (node (lf 11611185293) (lf 954846689523990552) (lf 11611185293) (lf 11611185293)) (node (lf 47834326425623) (lf 882782499154460684) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 8707601874500905631764) (lf 16980599003) (lf 16980599003))) (node (node (lf 702645114753925252) (lf 954870335063883822) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1107986125593821334) (lf 94562832187432) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369885) (lf 115455096930384) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 828752496758816804) (lf 3375385) (lf 3375385))) (node (node (lf 10478164982626875817996) (lf 1135024766928781398) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630279) (lf 9297942734051098345516) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 7231871349203642138632) (lf 15906676933) (lf 15906676933)) (node (lf 3424585) (lf 93463857463338) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355901063) (lf 878296495001272336) (lf 909828285167910968) (lf 13355901063)) (node (lf 26940786663461) (lf 9298140877041540218896) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416017) (lf 8265123229802647207990) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 8707628891700623392780) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892968591) (lf 107214061027368) (lf 13892968591) (lf 13892968591)) (node (lf 131403384971431) (lf 783712100156768284) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950549) (lf 81370236452884) (lf 16711950549) (lf 16711950549)) (node (lf 16980599029) (lf 7305793440084505690132) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159251) (lf 981891933365026870) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1135002771930857512) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 134155385667676) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 8560199067492894195748) (lf 3522847) (lf 3522847))) (node (node (lf 270363) (lf 684626313029550096) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 954857684640268332) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 990866690986606600) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 1044928579018293290) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1062957271447273520) (lf 1204357)) (node (lf 999887088542466190) (lf 837748699420753936) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1053962173196812426) (lf 9150593961442522431532) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 8560181037701221892104) (lf 16846250155) (lf 16846250155))) (node (node (lf 83572548509828) (lf 89620398538776) (lf 1098993770953326660) (lf 83572548509828)) (node (lf 1400875) (lf 1116976278524985368) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 9298140911126400680014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 8560172032700990390284) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662154376) (lf 819749701120606252) (lf 87970662154376) (lf 87970662154376)) (node (lf 837769598262853778) (lf 9150359765465805717532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733373595) (lf 882806688410271800) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 6789149506826970382372) (lf 2023663) (lf 2023663))) (node (node (lf 101715631349909) (lf 113260637044808) (lf 101715631349909) (lf 101715631349909)) (node (lf 2072749) (lf 136347495497768) (lf 2072749) (lf 2072749)) (node (lf 1892581) (lf 6272559592575707807752) (lf 1892581) (lf 1892581)) (node (lf 3309873) (lf 8560090982201348735014) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 1062970465587003440) (lf 4630585349)) (node (lf 15100813457) (lf 9150359758868735950864) (lf 15100813457) (lf 15100813457)) (node (lf 7315529741) (lf 954858784151896110) (lf 7315529741) (lf 7315529741)) (node (lf 1958063) (lf 666609713886167052) (lf 1958063) (lf 1958063))) (node (node (lf 15944059559941) (lf 1116999920173121560) (lf 134153975234634) (lf 15944059559941)) (node (lf 26941055082509) (lf 7822203197156533583896) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785941) (lf 747672311309844488) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114361) (lf 8707854071681992327180) (lf 16712114361) (lf 16712114361))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8265069172313467502620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 134155385471044) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 801730896981262372) (lf 3178761) (lf 3178761))) (node (node (lf 12550643867) (lf 1135020366734786638) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 1117015860944044072) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 6567779555349635563528) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 1098989370893484070) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3539327) (lf 8707854092572713254962) (lf 1105927)) (node (lf 125355399856260) (lf 954842291477479440) (lf 125355399856260) (lf 125355399856260)) (node (lf 1071978770998051014) (lf 9298122879135705120814) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 6789149493632830849036) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 981874339434151964) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 7822347312344609701912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134471) (lf 122604942393356) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 8707610881700160389140) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848892909928580) (lf 1008901984982138926) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639543) (lf 981879282806915112) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766869) (lf 127558314950736) (lf 139103053766869) (lf 139103053766869)) (node (lf 3490073) (lf 7305793448880598712356) (lf 3490073) (lf 3490073))) (node (node (lf 10537361557) (lf 1135026963804553306) (lf 10537361557) (lf 10537361557)) (node (lf 98530627489893313900199942) (lf 7822239236948668891180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 8117315064743311228936) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 6789203553321033809962) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13745036271623) (lf 837759150552727568) (lf 1062950674377605176) (lf 13745036271623)) (node (lf 31339370061863) (lf 6346382606463792283672) (lf 31339370061863) (lf 31339370061863)) (node (lf 50033618231379) (lf 8265123232001670463546) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 882782497342357516) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 26939175854089) (lf 102265520603176) (lf 26939175854089) (lf 26939175854089)) (node (lf 130853629149326) (lf 927827290380107804) (lf 130853629149326) (lf 130853629149326)) (node (lf 136354475983060) (lf 134155385077780) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104664527069) (lf 8707745989688981749780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 14429905047) (lf 14429905047)) (node (lf 11585104751532957909018) (lf 954863182198259752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778319) (lf 134156257165407) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 1062939679261327396) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 9150269686876188377104) (lf 221207) (lf 221207)) (node (lf 57729259986953) (lf 1116987273641525292) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 6789203534629336137736) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359063) (lf 1098999266766716970) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1062958370958917680) (lf 1204359)) (node (lf 6509830173) (lf 1008885487810969616) (lf 6509830173) (lf 6509830173)) (node (lf 5436432397) (lf 819750794525327406) (lf 5436432397) (lf 5436432397)) (node (lf 13429788191944845590572) (lf 1098989368880218120) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9597722763) (lf 783715955561054232) (lf 1099008064604700740) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 6862963498122637312024) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995625029) (lf 8265105231896812109908) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756623464) (lf 8707754992490189996044) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5570207763) (lf 94562832187427) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 783712101901647900) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 909834883244310596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067577) (lf 8117315080136474017828) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715631349897) (lf 119857706909768) (lf 101715631349897) (lf 101715631349897)) (node (lf 516155) (lf 1008919572671741992) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 7231790284410349322248) (lf 1876131) (lf 1876131)) (node (lf 3506485) (lf 8707691956389057855526) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 134156257165360) (lf 4630814725)) (node (lf 319523) (lf 783705504831881232) (lf 319523) (lf 319523)) (node (lf 7315628045) (lf 1135002771931070510) (lf 7315628045) (lf 7315628045)) (node (lf 16040911023) (lf 6125057699778824273932) (lf 16040911023) (lf 16040911023))) (node (node (lf 3020136461) (lf 774708756574732316) (lf 1099008065007353930) (lf 3020136461)) (node (lf 11068532859376786292772) (lf 9150368770466037219352) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16443416773) (lf 828737104602660872) (lf 16443416773) (lf 16443416773)) (node (lf 8389615731) (lf 6125057704176870785044) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677893637) (lf 1135001675037114412) (lf 1677893637) (lf 1677893637)) (node (lf 135802102669491) (lf 8265105201110486532124) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 134155385487430) (lf 68725987057749) (lf 68725987057749)) (node (lf 3375377) (lf 990882084149395492) (lf 3375377) (lf 3375377))) (node (node (lf 14698111115) (lf 1008922875703066708) (lf 14698111115) (lf 14698111115)) (node (lf 6778691653) (lf 6862972516317008347180) (lf 6778691653) (lf 6778691653)) (node (lf 7315693637) (lf 7453223270889304653832) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 134151559315494) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 123156241842243) (lf 7305793459875714990136) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 1134986279256653840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 9150593962542034059310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 8707610877302113878028) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 1116999920441557020) (lf 9731956875) (lf 9731956875)) (node (lf 25841409253391) (lf 8043735262827291246616) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164807) (lf 1062926485121916940) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 882786895388868628) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 1135002774548742190) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 819750793317302312) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 1044957723190165586) (lf 123709890928797) (lf 123709890928797)) (node (lf 3391773) (lf 8707745998485074772004) (lf 3391773) (lf 3391773))) (node (node (lf 14832345243) (lf 1135030262339436640) (lf 14832345243) (lf 14832345243)) (node (lf 127008023109831) (lf 9150404810258172526636) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 765686708812726280) (lf 6912794663) (lf 6912794663)) (node (lf 3440975) (lf 882798990822244394) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40134926016521) (lf 927831143100301328) (lf 8560181070686570725444) (lf 40134926016521)) (node (lf 57728185999399) (lf 8043483061248158040088) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438002440724053245970) (lf 963886874261880904) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748884) (lf 1044912086343614476) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 44533509398537) (lf 113260637044776) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189333009) (lf 1008892084880736284) (lf 26941189333009) (lf 26941189333009)) (node (lf 136354475983000) (lf 134155385208868) (lf 136354475983000) (lf 136354475983000)) (node (lf 1139548161054703836) (lf 909808493958610964) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10330320810210796666888) (lf 954865386523361338) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16845856947) (lf 102259413696552) (lf 16845856947) (lf 16845856947)) (node (lf 1827023) (lf 6272523563778688778248) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 1099008062457217060) (lf 3309867) (lf 3309867))) (node (node (lf 778263) (lf 6420169578360718196752) (lf 778263) (lf 778263)) (node (lf 57729796874249) (lf 9150512896649229615148) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 7305739390291907379208) (lf 16712016103) (lf 16712016103)) (node (lf 3539287) (lf 1062947375842476080) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1062960569982206000) (lf 1335435)) (node (lf 10805813401) (lf 6715389541134645952528) (lf 10805813401) (lf 10805813401)) (node (lf 7315628107) (lf 9150404811357684154414) (lf 7315628107) (lf 7315628107)) (node (lf 15906676909) (lf 1062924286098538504) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 89620398800920) (lf 134153706799174) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 7895981166252251250712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1531274456545771588) (lf 9150566962934502342742) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 13872528070710259417144) (lf 8560199054298754662412) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013707411) (lf 927848737165393964) (lf 12013707411) (lf 12013707411)) (node (lf 3825508373) (lf 8264925057125391384604) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956382669815962) (lf 945863680263340100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 6567806592340562624548) (lf 3187075) (lf 3187075))) (node (node (lf 6789122479188201341064) (lf 136352529055816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1507488) (lf 1008922871206674472) (lf 1507488) (lf 1507488)) (node (lf 1892515) (lf 7748299118475156291592) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 8707745999584586399782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 882803388868755506) (lf 13221568645)) (node (lf 1400995) (lf 8043564121643404345360) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 9298086850338686091310) (lf 61028197556295) (lf 61028197556295)) (node (lf 15973843176) (lf 7231862344203410636812) (lf 15973843176) (lf 15973843176))) (node (node (lf 95117487743109) (lf 878301993364799516) (lf 134155183292496) (lf 95117487743109)) (node (lf 130303739125925) (lf 9150404799263056248856) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206549) (lf 1044909887320743944) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255266875) (lf 7453223277486374420500) (lf 8255266875) (lf 8255266875))) (node (node (lf 86321931657363) (lf 837765199141748782) (lf 86321931657363) (lf 86321931657363)) (node (lf 828762948696850582) (lf 9298167905236374257692) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057693) (lf 1044957722653294666) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490065) (lf 6789203550022498926628) (lf 3490065) (lf 3490065))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 51129237020685) (lf 51129237020685)) (node (lf 116561454579844) (lf 7895990184446622285868) (lf 116561454579844) (lf 116561454579844)) (node (lf 16443580645) (lf 8707601867903835865096) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 8707908129171172032550) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 878287698908119056) (lf 8560172056890246201400) (lf 13355786375)) (node (lf 1035927981531652258) (lf 9298113855443775946768) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53331750412361) (lf 1008906378532159542) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104933028083) (lf 7231889365801174908940) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 94568939094056) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 8265123213309972791320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150809) (lf 747678908379611156) (lf 14430150809) (lf 14430150809)) (node (lf 14020102025499227553884) (lf 801722102901522452) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10268893331) (lf 107214598111286) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 954858784151683112) (lf 12416639129) (lf 12416639129)) (node (lf 1008927827197329564) (lf 1044957723861254236) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522845) (lf 8707755005684329529380) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 684626310882066448) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 8264979109117012951084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257831) (lf 828737101985349640) (lf 15638257831) (lf 15638257831)) (node (lf 3162451) (lf 1098987172138631210) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79791760605869319544422404) (lf 981874338628845584) (lf 8560199085085080240196) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 783709901133512728) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605092925651) (lf 1117012562409111624) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896951) (lf 1098976175008923660) (lf 7986896951) (lf 7986896951))) (node (node (lf 82209907429036952849072136) (lf 119859854393384) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1369121227708629008) (lf 6715389547731715719196) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 51133398212635) (lf 1044957720505810986) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 134150351355924) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345582600) (lf 981886984287633466) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126002723126591642) (lf 1008908577555300392) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12987084341976450695200) (lf 7453115184498247565320) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359023) (lf 891803990382477350) (lf 3359023) (lf 3359023))) (node (node (lf 1319055) (lf 7822122127965194256400) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 9150539918246993887276) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1098979473275420680) (lf 7181262891) (lf 7181262891)) (node (lf 3490139) (lf 1044936275599491120) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 107757508788272) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 774698303698042896) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212802) (lf 8265123224305089069100) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 8707745983091911983112) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174032212100) (lf 1134996725959720976) (lf 1062957271447371844) (lf 79174032212100)) (node (lf 57728186064937) (lf 954846689523728408) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605092909203) (lf 8043744299713359953998) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 7453367388276404027404) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 138551552344104) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816619585683) (lf 7895981168451274506268) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 97862910869554) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 6272640672762163413028) (lf 2056439) (lf 2056439))) (node (node (lf 10268893321) (lf 1116999922454822970) (lf 10268893321) (lf 10268893321)) (node (lf 16980074669) (lf 117653516124200) (lf 16980074669) (lf 16980074669)) (node (lf 942181) (lf 1098955284019249160) (lf 942181) (lf 942181)) (node (lf 3178801) (lf 134151559053350) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3408249) (lf 129749620490288) (lf 1089541)) (node (lf 1319065) (lf 7895981161854204739600) (lf 1319065) (lf 1319065)) (node (lf 5436383245) (lf 9150422825756193669166) (lf 5436383245) (lf 5436383245)) (node (lf 1958123) (lf 1099005861554880520) (lf 1958123) (lf 1958123))) (node (node (lf 1155085) (lf 981891931351760920) (lf 990902974870585418) (lf 1155085)) (node (lf 24741897609229) (lf 6862972505321892069400) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443416787) (lf 9298276025712291807322) (lf 16443416787) (lf 16443416787)) (node (lf 16712130745) (lf 1062926485121794060) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 981879287706239020) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 981870486714122268) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1062957271447494724) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 8560054952304818077732) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 1008919577168183374) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1135024762163740712) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 6125057697579801018376) (lf 1990819) (lf 1990819)) (node (lf 3440955) (lf 909818389563260966) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 1098989371698790450) (lf 13221666949)) (node (lf 125905692565637) (lf 7896044212248988041232) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813078204559) (lf 9298113871936450363438) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 8707601870102859120652) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907479523466) (lf 927848736091652124) (lf 1099008066215313500) (lf 774704907479523466)) (node (lf 15906218149) (lf 981868287690866712) (lf 15906218149) (lf 15906218149)) (node (lf 12617996332616565440534) (lf 1004410478438940684) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980598971) (lf 1098968478964285460) (lf 16980598971) (lf 16980598971))) (node (node (lf 7822122132367603810436) (lf 963865988708352046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 927836086473162792) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 120952655151184) (lf 123709890978005) (lf 123709890978005)) (node (lf 3408153) (lf 8117396144929766834212) (lf 3408153) (lf 3408153))) (node (node (lf 10478164980977407000588) (lf 1008926174237950042) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47834058006599) (lf 6863008545114027376684) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 7305658325498614562824) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 1044928579018031146) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13356032135) (lf 783715955024183312) (lf 8707773031077955321912) (lf 13356032135)) (node (lf 31338833174565) (lf 9298167898639304491024) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223377) (lf 9298140897932261146678) (lf 6510223377) (lf 6510223377)) (node (lf 136905641205973) (lf 1098971776962347020) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7600842263877932630150) (lf 100059182333987) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 819740897712603164) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101239449) (lf 1044916484390510612) (lf 15101239449) (lf 15101239449)) (node (lf 139105067180253) (lf 882786896194338836) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 1008906383028650038) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 837769590141796392) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 1062977070374420584) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 8707773020082839044132) (lf 3178789) (lf 3178789))) (node (node (lf 270359) (lf 7822104113566684741648) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 963864884029227052) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1044909887320358920) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 1062942977796210730) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 134153572483120) (lf 1335429)) (node (lf 1318945) (lf 79169669365776) (lf 1318945) (lf 1318945)) (node (lf 5436432453) (lf 9298167914032467279916) (lf 5436432453) (lf 5436432453)) (node (lf 15772246187) (lf 1098987169856929800) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 107212584583192) (lf 8707854102468317904964) (lf 2885787659)) (node (lf 32438747504683) (lf 1134990677302902808) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206032956583854226) (lf 9150593980134220103758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781943) (lf 8707745985290935238668) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 878301994438541356) (lf 1204243) (lf 1204243)) (node (lf 1089973376620322978) (lf 9297933718055750565916) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139035) (lf 101161445752888) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023647) (lf 7231871364596804927524) (lf 2023647) (lf 2023647))) (node (node (lf 10805780629) (lf 113262784528456) (lf 10805780629) (lf 10805780629)) (node (lf 2072733) (lf 138546787188776) (lf 2072733) (lf 2072733)) (node (lf 1925349) (lf 666607514862911496) (lf 1925349) (lf 1925349)) (node (lf 3375413) (lf 1098976176753754150) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 134155183292464) (lf 2483134469)) (node (lf 1843361) (lf 9297933711458680799248) (lf 1843361) (lf 1843361)) (node (lf 7315628101) (lf 963865983540854830) (lf 7315628101) (lf 7315628101)) (node (lf 16040943823) (lf 666609716033650700) (lf 16040943823) (lf 16040943823))) (node (node (lf 24740957921293) (lf 1135014318682636312) (lf 1098993771355979850) (lf 24740957921293)) (node (lf 59926672416805) (lf 7895990173451506008088) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832804037) (lf 765686709819359240) (lf 14832804037) (lf 14832804037)) (node (lf 16712016057) (lf 1098999264753451020) (lf 16712016057) (lf 16712016057))) (node (node (lf 1946329107) (lf 1008913530458210348) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407757334) (lf 8043735265026314502172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 108858027147334) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 828752495148138532) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 1135020368882270286) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 1135030259721961512) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 6789140484234552836104) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 990883183661285414) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 107214597963811) (lf 1098999267303587890) (lf 2617319431)) (node (lf 1026915284114751620) (lf 963849490866438160) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 999912930287337614) (lf 8265123225404600696878) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 7231871351402665394188) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 981891931620196380) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 8043708241229526974488) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 990868890211549196) (lf 16577650899) (lf 16577650899)) (node (lf 16846250171) (lf 1098969578475929620) (lf 16846250171) (lf 16846250171))) (node (node (lf 954848893111279748) (lf 1008913530592428078) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 31339772715033) (lf 1008900880973791272) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 129749620613200) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522841) (lf 7453367401470543560740) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230805) (lf 1135026965952036954) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 7896026213243641315372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567)) (node (lf 3539277) (lf 801734197529428010) (lf 3539277) (lf 3539277)))) (node (node (node (lf 22541666164741) (lf 878304191582781456) (lf 134152767275064) (lf 22541666164741)) (node (lf 26940786663433) (lf 6420169582758764707864) (lf 26940786663433) (lf 26940786663433)) (node (lf 63227757748243) (lf 963883575726948424) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135043461982863572) (lf 909804095509233676) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 26939175837705) (lf 107214866432040) (lf 26939175837705) (lf 26939175837705)) (node (lf 130853629116558) (lf 954848888546983964) (lf 130853629116558) (lf 130853629116558)) (node (lf 123159665344664) (lf 90166329475108) (lf 123159665344664) (lf 123159665344664)) (node (lf 16980549869) (lf 1098986071150592020) (lf 16980549869) (lf 16980549869))) (node (node (lf 1253401) (lf 107214866546746) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 1008906378532012072) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843423) (lf 5460866824533992112136) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 134151425097764) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 9297843639466133225488) (lf 221199) (lf 221199)) (node (lf 57729796874309) (lf 1135001672419442732) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 8560090965708674318344) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408215) (lf 8707908131370195288106) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 134153706717232) (lf 1335431)) (node (lf 2214797329) (lf 1116971880478474256) (lf 2214797329) (lf 2214797329)) (node (lf 6241738821) (lf 7600878309163263246382) (lf 6241738821) (lf 6241738821)) (node (lf 16980484331) (lf 945830694042075144) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403029131) (lf 878297595049787416) (lf 909835981749305414) (lf 10403029131)) (node (lf 8633913991695816810658) (lf 774702703623634968) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995624981) (lf 8265123246295321624660) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417144) (lf 1098987170125365260) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 94568939323436) (lf 5570453523) (lf 5570453523)) (node (lf 3825623077) (lf 7600842270470639566876) (lf 3825623077) (lf 3825623077)) (node (lf 8191345281055680184474) (lf 1004413780731969604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067553) (lf 8560036937906308562980) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805780617) (lf 119859854393416) (lf 10805780617) (lf 10805780617)) (node (lf 516151) (lf 1117005965339246632) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 7305577260705321746440) (lf 1925351) (lf 1925351)) (node (lf 3522869) (lf 7453367402570055188518) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 828760193340211250) (lf 9463472261)) (node (lf 352291) (lf 7600842263873569800208) (lf 352291) (lf 352291)) (node (lf 12249124504285802479684) (lf 7822347324439237607470) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040714415) (lf 6272631652368769122316) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 878296495806578716) (lf 134154512121936) (lf 86321394720907)) (node (lf 11068532859376786243596) (lf 9297942723055982067736) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295802005) (lf 882780300131205128) (lf 14295802005) (lf 14295802005)) (node (lf 8389615707) (lf 6272631656766815633428) (lf 8389615707) (lf 8389615707))) (node (node (lf 5704458261) (lf 1135014320024813612) (lf 5704458261) (lf 5704458261)) (node (lf 101717107859607) (lf 8265123215508996046876) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 111057050402890) (lf 53332555767837) (lf 53332555767837)) (node (lf 3408145) (lf 1044925280483147812) (lf 3408145) (lf 3408145))) (node (node (lf 14698373275) (lf 1008922877850550356) (lf 14698373275) (lf 14698373275)) (node (lf 5704818693) (lf 783720897994670124) (lf 5704818693) (lf 5704818693)) (node (lf 7315693605) (lf 738665111048454152) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 1098993768940060710) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 734170311808974864) (lf 7453367412465659838520) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 8265069165716397735952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465225) (lf 9298167915131978907694) (lf 5436465225) (lf 5436465225)) (node (lf 16846315699) (lf 765688905688498188) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 1134996726765027356) (lf 9731956871) (lf 9731956871)) (node (lf 61026049810471) (lf 8265096191712208519192) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 1062972117002059788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227553884) (lf 81369229557780) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3691175943) (lf 1135014320159031342) (lf 3691175943) (lf 3691175943)) (node (lf 8120639529) (lf 837765192095219752) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 134154512228434) (lf 139103322218653) (lf 139103322218653)) (node (lf 3440925) (lf 1098986072224333860) (lf 3440925) (lf 3440925))) (node (node (lf 10805813389) (lf 1135030264486920288) (lf 10805813389) (lf 10805813389)) (node (lf 118211393151111) (lf 9297978762848117375020) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040927463) (lf 8707628889501600137224) (lf 16040927463) (lf 16040927463)) (node (lf 3457359) (lf 8707746001783609655338) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40134926082057) (lf 927848735286345744) (lf 1098987173883461700) (lf 40134926082057)) (node (lf 57727112241161) (lf 8264843990133075312664) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 1008922871206674504) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 1062926485121531916) (lf 2023543) (lf 2023543))) (node (node (lf 82209907356971112272592904) (lf 113262784528424) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 26941055115281) (lf 1116978477548240924) (lf 26941055115281) (lf 26941055115281)) (node (lf 136354475966616) (lf 91265841102886) (lf 136354475966616) (lf 136354475966616)) (node (lf 1056891) (lf 1098989369685524500) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345598996) (lf 954870335869190202) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550758555) (lf 927843783054671912) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 630578717843881992) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 765703199339659302) (lf 3326251) (lf 3326251))) (node (node (lf 86441664369572614215221262) (lf 6862891436130552741904) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12101424440460528091144) (lf 9298086849239174463532) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16712016101) (lf 7453313342881852227592) (lf 16712016101) (lf 16712016101)) (node (lf 3359067) (lf 134152364376112) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3244397) (lf 134153975185456) (lf 1597579)) (node (lf 10805813393) (lf 6862963493724590800912) (lf 10805813393) (lf 10805813393)) (node (lf 6241738765) (lf 9297978763947629002798) (lf 6241738765) (lf 6241738765)) (node (lf 16980484269) (lf 134149546049544) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 107212584845336) (lf 8707854103567829532742) (lf 13624270987)) (node (lf 1417261) (lf 8043555118842196099096) (lf 1417261) (lf 1417261)) (node (lf 1531274456545771540) (lf 9150593984532266614870) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1693423836756508728) (lf 8707773006888699510796) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 14161191059) (lf 954857689941966892) (lf 14161191059) (lf 14161191059)) (node (lf 1387139474911428628) (lf 9150368772665060474908) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1810525) (lf 990899676537126980) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 6789167521225479897124) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 138551552344136) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1117009263874179112) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 8117233999950018412552) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 1098986072358551590) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 1098986073163857970) (lf 10000375941)) (node (lf 1466531) (lf 8264925050528321617936) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 7896161322331974303790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1949932) (lf 7305649320498383061004) (lf 1949932) (lf 1949932))) (node (node (lf 95118293082253) (lf 837759151358033948) (lf 134155988697168) (lf 95118293082253)) (node (lf 11611234445) (lf 7822257240352062128152) (lf 11611234445) (lf 11611234445)) (node (lf 134704470204565) (lf 134149545910280) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255135803) (lf 738671708118220820) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321931657349) (lf 878304193596047406) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986675685277862) (lf 783720896249823272) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8389369941) (lf 1062960569982378058) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 801730898994544676) (lf 3522833) (lf 3522833))) (node (node (lf 10477894764999764770828) (lf 1008923975214694486) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125357547602052) (lf 8043564137036567134252) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241477) (lf 1098968478158979080) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 1099005863568146470) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 89619861667856) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 1035923583015338118) (lf 8265105194513416765456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523123217) (lf 8265069186607118663734) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641320661) (lf 7305676342096147333132) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892706443) (lf 94562496643112) (lf 13892706443) (lf 13892706443)) (node (lf 91277957943850287122137102) (lf 9298140881439586730008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711950551) (lf 828743701672427540) (lf 16711950551) (lf 16711950551)) (node (lf 1711436586065690716) (lf 1098976175545794580) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10268893319) (lf 927848737836482614) (lf 10268893319) (lf 10268893319)) (node (lf 16711622839) (lf 981880382318559272) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520860) (lf 1062970465587028060) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3359007) (lf 1098987171735978020) (lf 3359007) (lf 3359007))) (node (node (lf 14832345237) (lf 6346364587667236257808) (lf 14832345237) (lf 14832345237)) (node (lf 1035945575395639430) (lf 9150422824656682041388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 882780298319101960) (lf 16040911047) (lf 16040911047)) (node (lf 3195219) (lf 8117477213021594533930) (lf 3195219) (lf 3195219)))) (node (node (node (lf 84122371432583) (lf 981891930814890000) (lf 8707773037675025088580) (lf 84122371432583)) (node (lf 31338833158153) (lf 819738698689347608) (lf 31338833158153) (lf 31338833158153)) (node (lf 118211795902611) (lf 1117015860944044104) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 7231952416195958210572) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849055752) (lf 123156241842216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1466419) (lf 6862963500321660567580) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 115455096930352) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007711) (lf 8560280123490093989908) (lf 1007711) (lf 1007711))) (node (node (lf 84122774184073) (lf 981891933633462330) (lf 84122774184073) (lf 84122774184073)) (node (lf 1532077) (lf 1116994970222805032) (lf 1532077) (lf 1532077)) (node (lf 106390194929471084095471648) (lf 630578719991365640) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408175) (lf 91264834207782) (lf 3408175) (lf 3408175))) (node (node (lf 1826977) (lf 7895909104260166680592) (lf 1826977) (lf 1826977)) (node (lf 6107553867) (lf 9298113870836938735660) (lf 6107553867) (lf 6107553867)) (node (lf 16040960235) (lf 7305793433487435923464) (lf 16040960235) (lf 16040960235)) (node (lf 3318163) (lf 1062950674377408560) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 990899676335603760) (lf 1106053)) (node (lf 1826967) (lf 783705503087001616) (lf 1826967) (lf 1826967)) (node (lf 981897982089117834) (lf 9150566939844758159404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 1098986070345285640) (lf 16040943787) (lf 16040943787))) (node (node (lf 83572078723204) (lf 1135014318145765392) (lf 134153572581444) (lf 83572078723204)) (node (lf 57727649128457) (lf 981868287690604568) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206034056162730178) (lf 8265105228598277226574) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880279) (lf 882782498147827724) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170764) (lf 783720904101576748) (lf 87970662170764) (lf 87970662170764)) (node (lf 133603213631667) (lf 8043555121041219354652) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 1044957721042681906) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 747687701318516772) (lf 2056431) (lf 2056431))) (node (node (lf 12416393367) (lf 1135009371618508858) (lf 12416393367) (lf 12416393367)) (node (lf 16980074653) (lf 119852807815208) (lf 16980074653) (lf 16980074653)) (node (lf 942187) (lf 6051198663690790535176) (lf 942187) (lf 942187)) (node (lf 3211569) (lf 7453286337776762372134) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 16375218224) (lf 1409359877)) (node (lf 15100813465) (lf 8043555114444149587984) (lf 15100813465) (lf 15100813465)) (node (lf 7315628113) (lf 9297996778346138517550) (lf 7315628113) (lf 7315628113)) (node (lf 1958119) (lf 1099008060578168840) (lf 1958119) (lf 1958119))) (node (node (lf 15944059559947) (lf 1008895936929988632) (lf 1044946171204337738) (lf 15944059559947)) (node (lf 59926403964965) (lf 783709902878392344) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916693) (lf 666607518017028104) (lf 14295916693) (lf 14295916693)) (node (lf 16712114409) (lf 134149814485004) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161436819) (lf 981891932693938220) (lf 14161436819) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 1008892084880998428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241869909) (lf 1062972120760156228) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 8707628904894762926116) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957988797898440714) (lf 1008919579315667022) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1614019) (lf 1008926169741606952) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 6272631650169745866760) (lf 1597603) (lf 1597603)) (node (lf 3473723) (lf 8560199068592405823526) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 134152364621874) (lf 13221798021)) (node (lf 94569074278532) (lf 9150422809263519252496) (lf 94569074278532) (lf 94569074278532)) (node (lf 131405532717199) (lf 8265105211006091182126) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 1098968478427414540) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907278172292) (lf 954870333855924252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 1008889885857742872) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672278) (lf 1004413776973873164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 6567788569145960087572) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848893111279762) (lf 963877534318641198) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825655849) (lf 954857684640038952) (lf 3825655849) (lf 3825655849)) (node (lf 139103322218715) (lf 122610311200848) (lf 139103322218715) (lf 139103322218715)) (node (lf 3424537) (lf 8560118002699601379364) (lf 3424537) (lf 3424537))) (node (node (lf 10478164982626875768844) (lf 1008926176385433690) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 56630151028807) (lf 819749695013699628) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443547845) (lf 7453232278088559411208) (lf 16443547845) (lf 16443547845)) (node (lf 3490121) (lf 1062942977795948586) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7305658333200028598407) (lf 878297594512916496) (lf 990893079265935416) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 9298275985030361579536) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750363153) (lf 1008908577555415098) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664461525) (lf 801717702841729036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1187857) (lf 100060054863912) (lf 1187857) (lf 1187857)) (node (lf 96218677297294) (lf 837755296490520604) (lf 96218677297294) (lf 96218677297294)) (node (lf 16711852185) (lf 1044957719029415956) (lf 16711852185) (lf 16711852185)) (node (lf 16980599021) (lf 8117450179329202356244) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282159239) (lf 1008913531129298998) (lf 12282159239) (lf 12282159239)) (node (lf 11584834533905444192282) (lf 100060390408232) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 778331) (lf 134155988697183) (lf 778331) (lf 778331)) (node (lf 3195173) (lf 990882084149657636) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 7895891089861657165840) (lf 270351) (lf 270351)) (node (lf 57729796874311) (lf 981879282807144492) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1062924286098276360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 134151827750954) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 108857020432432) (lf 1597573)) (node (lf 2214830105) (lf 927820693310341136) (lf 2214830105) (lf 2214830105)) (node (lf 6241787979) (lf 9298276000423524368428) (lf 6241787979) (lf 6241787979)) (node (lf 1941613) (lf 909801896888844296) (lf 1941613) (lf 1941613))) (node (node (lf 5033385995) (lf 774708756306296856) (lf 1098999268511547460) (lf 5033385995)) (node (lf 32438747488267) (lf 6420241640352802766872) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 9298167932724164952142) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 1098986070613721100) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 837764099630121004) (lf 1812111379) (lf 1812111379)) (node (lf 1089971177395601554) (lf 6715398554930970476572) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 1044936275599810616) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 7453232293481722200100) (lf 1958111) (lf 1958111))) (node (node (lf 10268876937) (lf 116561319460936) (lf 10268876937) (lf 10268876937)) (node (lf 16979959965) (lf 954876376337989672) (lf 16979959965) (lf 16979959965)) (node (lf 1990885) (lf 6567707497755597504520) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 7231952430489609371686) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 1062977062656868400) (lf 2483200005)) (node (lf 1335331) (lf 6715398548333900709904) (lf 1335331) (lf 1335331)) (node (lf 6241689613) (lf 1008901980485648430) (lf 6241689613) (lf 6241689613)) (node (lf 16040943791) (lf 8707529812508821061644) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946296333) (lf 89620666974236) (lf 8707854105766852788298) (lf 1946296333)) (node (lf 59926672416781) (lf 8043564126041450856472) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 74773166424072) (lf 16443482325) (lf 16443482325)) (node (lf 1121531563521933496) (lf 1099005861823315980) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1946361877) (lf 1116987276527599660) (lf 1946361877) (lf 1946361877)) (node (lf 101717107957927) (lf 8265096193911231774748) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 1044943972181205062) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293449) (lf 882795691481890852) (lf 3293449) (lf 3293449))) (node (node (lf 14698111123) (lf 963886881576763476) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1135043453861691432) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 7231862342004387381256) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 1044926379995037734) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 102265520676922) (lf 1099005864373452850) (lf 4764803079)) (node (lf 1368103) (lf 1008885487811231760) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 9150566940944269787182) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 747674509326467084) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 1008895937198424092) (lf 5301739535) (lf 5301739535)) (node (lf 26941189349415) (lf 8265069170114444247064) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650887) (lf 1004423672578670604) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 8707628896098669903892) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 1116987273641295912) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 16375341136) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244315) (lf 882795692287361060) (lf 3244315) (lf 3244315))) (node (node (lf 10537361549) (lf 1117015863829921888) (lf 10537361549) (lf 10537361549)) (node (lf 98531217821732469624815622) (lf 8043600165833586163756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 8707610875103090622472) (lf 7047274535) (lf 7047274535)) (node (lf 3359055) (lf 8707664936990316838954) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541666230281) (lf 89619861930000) (lf 1099005864776106040) (lf 22541666230281)) (node (lf 57727649128487) (lf 702645109585575960) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438020456222141603906) (lf 1008919572671742024) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498644) (lf 76971183046668) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 44531361882121) (lf 10939334696) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189365801) (lf 963856087935942684) (lf 26941189365801) (lf 26941189365801)) (node (lf 1117015867253227672) (lf 1044957720103157796) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549853) (lf 8707754996888236507156) (lf 16980549853) (lf 16980549853))) (node (node (lf 31337759285257) (lf 927843788759089210) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550824107) (lf 1116992771199516712) (lf 12550824107) (lf 12550824107)) (node (lf 1827035) (lf 6051162634893771505672) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 1098999266364063780) (lf 3309863) (lf 3309863))) (node (node (lf 778267) (lf 702640709391581200) (lf 778267) (lf 778267)) (node (lf 44535120437257) (lf 7822347323339725979692) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 1098976174740488200) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424599) (lf 1099008062859870250) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 111056043720752) (lf 1597575)) (node (lf 6509830169) (lf 1134986279256391696) (lf 6509830169) (lf 6509830169)) (node (lf 7315480645) (lf 7822239238048180518958) (lf 7315480645) (lf 7315480645)) (node (lf 15906726061) (lf 990866690986868744) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 878301993096364056) (lf 990900775847329862) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 7600833261072361553944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734814781461) (lf 9298167936022699835476) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756623416) (lf 909804095912099852) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10134659219) (lf 107213927022636) (lf 10134659219) (lf 10134659219)) (node (lf 3825623061) (lf 7822203199355556839452) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029675162) (lf 107758515519556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 1098969579549671460) (lf 8658034785) (lf 8658034785))) (node (node (lf 12416458905) (lf 123156241842248) (lf 12416458905) (lf 12416458905)) (node (lf 516143) (lf 1135020364117164072) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 7453151213295266594824) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 882796791798988838) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 8707691962986127622194) (lf 10000343173)) (node (lf 1351843) (lf 7822203192758487072784) (lf 1351843) (lf 1351843)) (node (lf 12249124504285802430476) (lf 8265069182209072152622) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16040960233) (lf 738667307924226060) (lf 16040960233) (lf 16040960233))) (node (node (lf 95117487743115) (lf 783715955829489692) (lf 1044956066809086032) (lf 95117487743115)) (node (lf 11611234469) (lf 819738699897421848) (lf 11611234469) (lf 11611234469)) (node (lf 16443416725) (lf 891787499385962504) (lf 16443416725) (lf 16443416725)) (node (lf 8389615675) (lf 738671705970737172) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704491029) (lf 819750800632234030) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669479) (lf 9298140883638609985564) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 122609103142986) (lf 8389402717) (lf 8389402717)) (node (lf 3440913) (lf 1062939679261065252) (lf 3440913) (lf 3440913))) (node (node (lf 8043618171440365453450) (lf 1117009268907638868) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115941660810297348) (lf 7600842279266732589100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 8117306057544056471560) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 8707854085975643488294) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 878285499884830736) (lf 882806687403638840) (lf 10134560903)) (node (lf 100617059360903) (lf 9298086833846011674640) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223439) (lf 9298276001523035996206) (lf 6510223439) (lf 6510223439)) (node (lf 16309182643) (lf 6567806579146423091212) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 1135014318951071772) (lf 11745239183) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 9150539907251877609496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101255893) (lf 134149814607884) (lf 15101255893) (lf 15101255893)) (node (lf 1711438235534573676) (lf 1062930883168043028) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 95662343831592) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 134155385585746) (lf 139103053717661) (lf 139103053717661)) (node (lf 3473693) (lf 891802891542118436) (lf 3473693) (lf 3473693))) (node (node (lf 14832378013) (lf 1135043458626453624) (lf 14832378013) (lf 14832378013)) (node (lf 1035945575865442498) (lf 837764093523214380) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577798375) (lf 1098971776693911560) (lf 16577798375) (lf 16577798375)) (node (lf 3490127) (lf 1098986072626987050) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79790579942186610048679940) (lf 954870333050617872) (lf 909834882237677636) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 9297861658262689251352) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020456222074355730) (lf 1008923970718318664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 134149814222860) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429028706310520840) (lf 116561319460904) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1369121227842879528) (lf 1134992876326158364) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1794139) (lf 990883183862710310) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 990873288056635412) (lf 1056887) (lf 1056887))) (node (node (lf 10330428896601853558792) (lf 963872585778118714) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16845856939) (lf 963872580610506792) (lf 16845856939) (lf 16845856939)) (node (lf 12987084341976450695248) (lf 6789032397843495747592) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3391789) (lf 828753594659766310) (lf 3391789) (lf 3391789))) (node (node (lf 1319067) (lf 702640711539064848) (lf 1319067) (lf 1319067)) (node (lf 12101532530700077023240) (lf 7896161321232462676012) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136355080093924) (lf 828737103596027912) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391835) (lf 882806686598234160) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 115454224498736) (lf 1335443)) (node (lf 1319069) (lf 774698305577123856) (lf 1319069) (lf 1319069)) (node (lf 7315480589) (lf 837765193034842158) (lf 7315480589) (lf 7315480589)) (node (lf 1135037413930598572) (lf 8707854069482969071624) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476885643) (lf 927848735823216664) (lf 1098999268645765190) (lf 11476885643)) (node (lf 26941055131685) (lf 8264916047727113371672) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531274456545656852) (lf 9298167937122211463254) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 136905775554745) (lf 1098989369148653580) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 954870334929666092) (lf 12013723795) (lf 12013723795)) (node (lf 169328549183524) (lf 9297942725255005323292) (lf 169328549183524) (lf 169328549183524)) (node (lf 53332555817045) (lf 1004423676336767044) (lf 53332555817045) (lf 53332555817045)) (node (lf 3219847) (lf 7231889378995314442276) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 954876383787122766) (lf 1946378259) (lf 1946378259)) (node (lf 565315) (lf 1135023662652096552) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 8559955857719852957704) (lf 1925315) (lf 1925315)) (node (lf 3522871) (lf 8560181054193896308774) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 8117459203021131530290) (lf 11074117765)) (node (lf 1351717) (lf 9150368766067990708240) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929432590) (lf 8043735274921919152174) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1949928) (lf 7453223273088327909388) (lf 1949928) (lf 1949928))) (node (node (lf 6346382602072256233604) (lf 878304192388087836) (lf 134156257165392) (lf 6346382602072256233604)) (node (lf 15906218155) (lf 8264979098121896673304) (lf 15906218155) (lf 15906218155)) (node (lf 9003002017000365523092) (lf 134149546172424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 7748371182666264117268) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525703317) (lf 107214061240366) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107986675685277846) (lf 819749693805658152) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6241820701) (lf 1062972121162809418) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 1098976176619536420) (lf 3326229) (lf 3326229))) (node (node (lf 85837127537679366701088780) (lf 1008923977362178134) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026937276495052932) (lf 8264925065921484406828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 747672308155727880) (lf 15638241445) (lf 15638241445)) (node (lf 3342663) (lf 1099008062591434790) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 107212047712272) (lf 891813886658396216) (lf 13355835527)) (node (lf 1035927981061849222) (lf 8265123208911926280208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750412305) (lf 9298086854736732602422) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576213) (lf 765688907835981836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222791) (lf 107213926793256) (lf 11745222791) (lf 11745222791)) (node (lf 91277957943849737030778894) (lf 9298167903037351002136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101255833) (lf 882786897200971796) (lf 15101255833) (lf 15101255833)) (node (lf 1711438235534458972) (lf 828743700665794580) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 12282175639) (lf 954870335600754742) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 1008901980485435432) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703452) (lf 1062972122370768988) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3440927) (lf 909817290051633188) (lf 3440927) (lf 3440927))) (node (node (lf 14832345229) (lf 6420151563962208682000) (lf 14832345229) (lf 14832345229)) (node (lf 8486466157489704943750) (lf 9297996777246626889772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 891787497708060680) (lf 16040911015) (lf 16040911015)) (node (lf 3277139) (lf 8707773023381373927466) (lf 3277139) (lf 3277139)))) (node (node (node (lf 84122371432581) (lf 1008895936393117712) (lf 1098989372906750020) (lf 84122371432581)) (node (lf 57728185999397) (lf 837753097467265048) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361361107) (lf 1135030259721961544) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 828739302619283468) (lf 16712130803) (lf 16712130803))) (node (node (lf 79724190736521) (lf 123158389325864) (lf 79724190736521) (lf 79724190736521)) (node (lf 3959873587) (lf 774704902646890524) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 120952655151152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 1098999265290321940) (lf 974959) (lf 974959))) (node (node (lf 101715094462613) (lf 1008908582051905594) (lf 101715094462613) (lf 101715094462613)) (node (lf 1532061) (lf 1135009369000722472) (lf 1532061) (lf 1532061)) (node (lf 12987084341976450596896) (lf 8117197971152999383048) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440943) (lf 990883183661023270) (lf 3440943) (lf 3440943))) (node (node (lf 1269911) (lf 8264843985735028801552) (lf 1269911) (lf 1269911)) (node (lf 7181295691) (lf 8265105209906579554348) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 7453367386077380771848) (lf 16846266603) (lf 16846266603)) (node (lf 3375457) (lf 134152767078448) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1138821) (lf 3514795) (lf 1044942872669356080) (lf 1138821)) (node (lf 1826959) (lf 819734300642836496) (lf 1826959) (lf 1826959)) (node (lf 1053955576127045770) (lf 9298140892434703007788) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 891787498379329544) (lf 16846250187) (lf 16846250187))) (node (node (lf 83572548509830) (lf 878287699444989976) (lf 8117513256112264724548) (lf 83572548509830)) (node (lf 57728185999369) (lf 1008889885857480728) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043744303020015894674) (lf 8265123242996786741326) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880247) (lf 8117450174931155845132) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970662170760) (lf 878297596391964716) (lf 87970662170760) (lf 87970662170760)) (node (lf 133602945163411) (lf 8264916049926136627228) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 134155385323570) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056415) (lf 6567788577942053109796) (lf 2056415) (lf 2056415))) (node (node (lf 88520954912905) (lf 1135014320964337722) (lf 88520954912905) (lf 88520954912905)) (node (lf 1417373) (lf 123151745351720) (lf 1417373) (lf 1417373)) (node (lf 106994141370981130044981282) (lf 6124985639985762959368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 801731998506172454) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 134154512121904) (lf 2483101701)) (node (lf 1319057) (lf 8264916043329066860560) (lf 1319057) (lf 1319057)) (node (lf 6241787917) (lf 927837185985019950) (lf 6241787917) (lf 6241787917)) (node (lf 1958095) (lf 6272559594774731063308) (lf 1958095) (lf 1958095))) (node (node (lf 24740152582155) (lf 1008913529116033048) (lf 1062960569982255178) (lf 24740152582155)) (node (lf 59926403964941) (lf 7600842268271616311320) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206611) (lf 738665112055087112) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641238713) (lf 8117513225325939146764) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7748434236364146507923) (lf 1008900880973791267) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 8043708243428550230044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 134153572704324) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326211) (lf 1098971778572959780) (lf 3326211) (lf 3326211))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 1135026961187029032) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 738665108900970504) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 8707773021182350671910) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 1098993769745367090) (lf 7231862348606289805445)) (node (lf 125355869642914) (lf 927820693310603280) (lf 125355869642914) (lf 125355869642914)) (node (lf 131405532684431) (lf 9150548926545760272430) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 747674507178983436) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907479523460) (lf 963877533110681628) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218125) (lf 1116976278525247512) (lf 15906218125) (lf 15906218125)) (node (lf 12618104422856248573974) (lf 76972189941772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 7231871355800711905300) (lf 16846315707) (lf 16846315707))) (node (node (lf 954846693886673028) (lf 981891932828155950) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655833) (lf 963864884028997672) (lf 3825655833) (lf 3825655833)) (node (lf 123709890977949) (lf 127550328922192) (lf 123709890977949) (lf 123709890977949)) (node (lf 3473689) (lf 1098979475154468900) (lf 3473689) (lf 3473689))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 7600878308063751618604) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547813) (lf 747672310303211528) (lf 16443547813) (lf 16443547813)) (node (lf 3391821) (lf 134151827488810) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 1044936275599687736) (lf 1122313)) (node (lf 57727112241189) (lf 702645107438092312) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 8265069188806141919290) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 828739301008605196) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26939175854093) (lf 107214597963816) (lf 26939175854093) (lf 26939175854093)) (node (lf 130853629149350) (lf 85766739132444) (lf 130853629149350) (lf 130853629149350)) (node (lf 16711950489) (lf 134150351478804) (lf 16711950489) (lf 16711950489)) (node (lf 16980599005) (lf 8560172037099036901396) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642887) (lf 1116999922186387510) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751532957909034) (lf 927841584031383592) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778327) (lf 134155989672040) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 1044925280483409956) (lf 3227941) (lf 3227941))) (node (node (lf 778273) (lf 8264825971336519286800) (lf 778273) (lf 778273)) (node (lf 44535120453641) (lf 1008900880974020652) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 134149545787400) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 8707854088174666743850) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1044943972181000240) (lf 1138823)) (node (lf 2214830097) (lf 954842291477217296) (lf 2214830097) (lf 2214830097)) (node (lf 7315529803) (lf 6863008546213539004462) (lf 7315529803) (lf 7315529803)) (node (lf 8389500973) (lf 8707773004689676255240) (lf 8389500973) (lf 8389500973))) (node (node (lf 5033517067) (lf 878296495538143256) (lf 1099005865581412420) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 6715389545532692463640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 9298276019115222040654) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8117459182130410602508) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 878304193461829676) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376418857106) (lf 6862972507520915324956) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855771) (lf 891820484734795844) (lf 138003407855771) (lf 138003407855771)) (node (lf 137455464202462) (lf 747687703466000420) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 12416393365) (lf 117660831105096) (lf 12416393365) (lf 12416393365)) (node (lf 138550948757660) (lf 963883575726948392) (lf 138550948757660) (lf 138550948757660)) (node (lf 1876163) (lf 6789068426640514777096) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 8560118003799113007142) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 134155988697136) (lf 4630683653)) (node (lf 303139) (lf 6862972500923845558288) (lf 303139) (lf 303139)) (node (lf 7315431437) (lf 1116988373153153070) (lf 7315431437) (lf 7315431437)) (node (lf 16040911055) (lf 1098959682334261260) (lf 16040911055) (lf 16040911055))) (node (node (lf 3020038157) (lf 107212853018652) (lf 1098999268914200650) (lf 3020038157)) (node (lf 59926403915789) (lf 8264925054926368129048) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832803989) (lf 801715506838388744) (lf 14832803989) (lf 14832803989)) (node (lf 2056315) (lf 1099008060846604300) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 1116999921515298860) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 9298113862040845713436) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 134153706922054) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 90165322580004) (lf 3326217) (lf 3326217))) (node (node (lf 12550627467) (lf 981901280086278228) (lf 12550627467) (lf 12550627467)) (node (lf 5704851525) (lf 6715398563727063498796) (lf 5704851525) (lf 5704851525)) (node (lf 7047258149) (lf 7305649318299359805448) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 1062940778772955174) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 13086818339) (lf 1099008063396741170) (lf 2617434119)) (node (lf 30239724216359) (lf 1116971880478736400) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 9298140893534214635566) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 8560036924712169029644) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 1008913529384468508) (lf 5301985295) (lf 5301985295)) (node (lf 61026184060971) (lf 9298086838244058185752) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430036119) (lf 1044957718492545036) (lf 14430036119) (lf 14430036119)) (node (lf 9298289549712696230074) (lf 1098971777499217940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 1116999921649516590) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 1135001672419213352) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218709) (lf 1044950569250971730) (lf 139103322218709) (lf 139103322218709)) (node (lf 3375389) (lf 8560172045895129923620) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 1117015865977405536) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 8264961094718503436332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798663) (lf 1098969577670623240) (lf 7986798663) (lf 7986798663)) (node (lf 3408207) (lf 1098976177022189610) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40133852274697) (lf 107212047974416) (lf 891820483728162884) (lf 40133852274697)) (node (lf 31338833174537) (lf 7822122132363240767512) (lf 31338833174537) (lf 31338833174537)) (node (lf 102157552558725185994768402) (lf 1135020364117164104) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135041812513980628) (lf 990868890009862156) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44533509398541) (lf 13086818344) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941189365777) (lf 981870486713860124) (lf 26941189365777) (lf 26941189365777)) (node (lf 136353804877976) (lf 134151425220644) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980484317) (lf 1098987170662236180) (lf 16980484317) (lf 16980484317))) (node (node (lf 84626873552489231146975240) (lf 927848738104918074) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550824091) (lf 1135007169977434152) (lf 12550824091) (lf 12550824091)) (node (lf 1827031) (lf 6124949611188743929864) (lf 1827031) (lf 1827031)) (node (lf 3162411) (lf 1099005863433928740) (lf 3162411) (lf 3162411))) (node (node (lf 188431) (lf 6346382602065745772560) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 8265069181109560524844) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 7231952413996934955016) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490135) (lf 97861903990832) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 990902974870536240) (lf 1204363)) (node (lf 6509830161) (lf 6420241635954756255760) (lf 6509830161) (lf 6509830161)) (node (lf 5033730061) (lf 8264961095818015064110) (lf 5033730061) (lf 5033730061)) (node (lf 16980484325) (lf 1044909887320621064) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 878304192119652376) (lf 1044943972181082182) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 7822194189957278826520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995510293) (lf 8265123247394833252438) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264484920) (lf 8117477196528920117260) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10403094675) (lf 927836092177694764) (lf 10403094675) (lf 10403094675)) (node (lf 3422855189) (lf 7895990175650529263644) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029609626) (lf 122608700489796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 765702099828031524) (lf 3162371) (lf 3162371))) (node (node (lf 12416393353) (lf 123158389325896) (lf 12416393353) (lf 12416393353)) (node (lf 1515681) (lf 963886874261880872) (lf 1515681) (lf 1515681)) (node (lf 1892547) (lf 666607517010395144) (lf 1892547) (lf 1892547)) (node (lf 3408183) (lf 8560172046994641551398) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 1098979476093993010) (lf 11074084997)) (node (lf 1368227) (lf 7895990169053459496976) (lf 1368227) (lf 1368227)) (node (lf 44535523139655) (lf 9150512897748741242926) (lf 44535523139655) (lf 44535523139655)) (node (lf 15973843176) (lf 6789140486433576091660) (lf 15973843176) (lf 15973843176))) (node (node (lf 86321394720901) (lf 878297595318222876) (lf 1062970465587003472) (lf 86321394720901)) (node (lf 95119232770189) (lf 7822239225953552613400) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206597) (lf 74773166686216) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255332411) (lf 6789140490831622602772) (lf 8255332411) (lf 8255332411))) (node (node (lf 83418980732527781374738436) (lf 878301994572759086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968418983) (lf 9150593952646429409308) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 1004423676739420234) (lf 6510321693) (lf 6510321693)) (node (lf 3457297) (lf 134151424835620) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 1135023667417153620) (lf 1286173) (lf 1286173)) (node (lf 125358554259650) (lf 7822203208151649861676) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906709733) (lf 8560027915313891016712) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 1098999266498281510) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 734172510832263184) (lf 8117450199120411656248) (lf 11208302727)) (node (lf 819750800901554310) (lf 7896161305839299887120) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465169) (lf 8264979114614571089974) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 6789167508031340363788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 94560953106467) (lf 13892722831) (lf 13892722831)) (node (lf 91277957943850287122169894) (lf 9298113859841822457880) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16711868629) (lf 134155385012236) (lf 16711868629) (lf 16711868629)) (node (lf 1711438235534573660) (lf 134150351093780) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 84023517546404981246148614) (lf 878304194132918326) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279021593) (lf 927837185984806952) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520916) (lf 1044956066809110620) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3490077) (lf 8560181053094384680996) (lf 3490077) (lf 3490077))) (node (node (lf 10537312397) (lf 5756068777307456864272) (lf 10537312397) (lf 10537312397)) (node (lf 963883583311200390) (lf 7822257251347178405932) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257863) (lf 801715503818473480) (lf 15638257863) (lf 15638257863)) (node (lf 3539279) (lf 891806190077001770) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760605864921497911300) (lf 963877532305375248) (lf 8117477227315245695044) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 774702701744554008) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410953392339) (lf 1008926169741606984) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147447) (lf 8707664920497642422284) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429036952849072140) (lf 117660831105064) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1369121227842846736) (lf 6420241642551826022428) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51133398278219) (lf 990885382885965866) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 1044916484390387732) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598984) (lf 963877535123947578) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16845856923) (lf 981886979388424232) (lf 16845856923) (lf 16845856923)) (node (lf 12986944728738600452128) (lf 7231754255613330292744) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 882796790993518630) (lf 3457325) (lf 3457325))) (node (node (lf 1319063) (lf 7600761199080276983824) (lf 1319063) (lf 1319063)) (node (lf 12101532530700077006856) (lf 8265096202707324796972) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315742763) (lf 8560117987306438590472) (lf 7315742763) (lf 7315742763)) (node (lf 3440987) (lf 101160438923312) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 120952453726256) (lf 1597587)) (node (lf 15100813469) (lf 7600833256674315042832) (lf 15100813469) (lf 15100813469)) (node (lf 6241787973) (lf 7822257252446690033710) (lf 6241787973) (lf 6241787973)) (node (lf 1957999) (lf 1098999264485015560) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 963859940656201752) (lf 1099005865715630150) (lf 13624369291)) (node (lf 26941055131661) (lf 9150359763266782461976) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832804051) (lf 9150593986731289870426) (lf 14832804051) (lf 14832804051)) (node (lf 16712130793) (lf 990868890010124300) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 963864889196724268) (lf 14161207443) (lf 14161207443)) (node (lf 169328549183508) (lf 8264961085922410414108) (lf 169328549183508) (lf 169328549183508)) (node (lf 6510321755) (lf 1044942872669577284) (lf 6510321755) (lf 6510321755)) (node (lf 3227907) (lf 7305676355290286866468) (lf 3227907) (lf 3227907))) (node (node (lf 3959660571) (lf 963883583041880142) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 1008923970718318632) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 8707529810309797806088) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 8707755006783841157158) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 1098987172675502130) (lf 13221601413)) (node (lf 3020234789) (lf 9297942718657935556624) (lf 3020234789) (lf 3020234789)) (node (lf 100949364644899552838074382) (lf 8265096203806836424750) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1933544) (lf 738667310071709708) (lf 1933544) (lf 1933544))) (node (node (lf 702640716170477700) (lf 107212853280796) (lf 1098999269451071570) (lf 702640716170477700)) (node (lf 130303739125901) (lf 927825091357114392) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 134155384979464) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 8560027921910960783380) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108257235077) (lf 954858789453594670) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986675685179542) (lf 837764092583575592) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718556701) (lf 134153975357514) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211543) (lf 7305739405685070168100) (lf 3211543) (lf 3211543))) (node (node (lf 10478164982626875818004) (lf 1117010368419266646) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1026937276495052932) (lf 9150368781461153497132) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 6789149491433807593480) (lf 16443613413) (lf 16443613413)) (node (lf 3375433) (lf 828755793683021866) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208417415) (lf 774708755769425936) (lf 8560181064089500958776) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 9150566924451595370512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223433) (lf 8265105215404137693238) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028069) (lf 8560054939110678544396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 95668450738216) (lf 13892706439) (lf 13892706439)) (node (lf 96218744414351) (lf 774704900767809564) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711868569) (lf 891794096455729172) (lf 16711868569) (lf 16711868569)) (node (lf 139105067245789) (lf 1098979474080727060) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429659287) (lf 963877534855512118) (lf 14429659287) (lf 14429659287)) (node (lf 136351858475160) (lf 1116988373152940072) (lf 136351858475160) (lf 136351858475160)) (node (lf 1135030266232471708) (lf 134155183317084) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3490079) (lf 8117477209723059650596) (lf 3490079) (lf 3490079))) (node (node (lf 8117288054694580748428) (lf 6862873421732043227152) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535120453701) (lf 927836086473392172) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 74772159791112) (lf 16577781959) (lf 16577781959)) (node (lf 3342675) (lf 990885382684540970) (lf 3342675) (lf 3342675)))) (node (node (node (lf 684626317392527492) (lf 1008913528579162128) (lf 990899676335702084) (lf 684626317392527492)) (node (lf 57727112224777) (lf 83567715876888) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410819158163) (lf 8043735292514105196622) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 8117396131735627300876) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520417976457) (lf 136352529055784) (lf 88520417976457) (lf 88520417976457)) (node (lf 3959840787) (lf 7600833263271384809500) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357895706) (lf 127558314950704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 1099005862360186900) (lf 974943) (lf 974943))) (node (node (lf 10268893333) (lf 1008913531397734458) (lf 10268893333) (lf 10268893333)) (node (lf 2072763) (lf 113254932742184) (lf 2072763) (lf 2072763)) (node (lf 15101304993) (lf 8559919828922833928200) (lf 15101304993) (lf 15101304993)) (node (lf 3457327) (lf 1044926379994775590) (lf 3457327) (lf 3457327))) (node (node (lf 1269903) (lf 9150287701274697891856) (lf 1269903) (lf 1269903)) (node (lf 5302214667) (lf 9150548925446248644652) (lf 5302214667) (lf 5302214667)) (node (lf 15906726091) (lf 882780299124572168) (lf 15906726091) (lf 15906726091)) (node (lf 3408225) (lf 891820483057057840) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p33261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10161d4840488070ea4201444b8ae2112a224c5710891113e2b8844e890b0eac242425d846e097212cc23704b1097e11b825e852f08e414b50cf8132433a184c23b06110c3611d830c890f0eac2434257846e095a1edc3a707b5134e2b784d2862308ec188430b84760c2a187c23b061d0a6611c829887bb0e9c1ee43d9874e0f621eac3a707a90f5e1d383d6880f0ea4203440987521022245c3ab091514662b685188a2b15b428a45138ada144a28bc56d0a2d16062b58580a34f170c8d851938756469a3b9c239232516962d28772a2b7171c8ad517b846a45ea890c23b224147e601f90e4a1d708dc87544bb808612ea8fbc5b90cd147d6314863ca3e7041c02d825aa3e305cc8f7c8010e8b209c3a251ed84ae09742ee82e8a3d718a417451e9805e0ed28f3c5950cd11fbe40387ee8f33209c3cc51e58c5218e28f1c221020d478612b8259000a162412451df895e05121dfc5c1077d43c60d890f0a3bb1c3c1718208a3b7037406c8020876b0e741da51d9801a163c86d51d78b2e005412d51d582ba0cf2244c3ab0911474e06a90f2a3a3067c0df51cf8362034410447eb8e2a159c8e384690fe61fd442088350ffa1fac2bc81e3098947362db85f4a3971c5429991bb0422472640481bf0eb31eb43ac51c783461aec23484fc8afb158c2be43bd80720ef28e2c56f0ad613a28e1c5d90be9470631286230b4d46fe0ae8338a37b2004412c827104946ee2b182110a6615e28dcc415085e3a728b6c5c922d946de77e908d092a42fa244c655091146d66748d55092a34a2813d00b1dae12548134489824a12228d9c8ff115201b444051b1807a0b1486d47738b2e005412e42058f561dca0ccc1fb040a06628d7c00d002a01fa8d6d1a5235146ae008807ea353015c12e51a78ada15bc24251a58bc2177438751a38756046c24451a1875612222f7c5cb009a17bc03c88170e5b1fec396519f806a0634042519d874e175c1ec519ba026406c21b90249d273a4c74e84371d494666839907d086e42128cbc2370bb209628cac0cb05b5464e30580a1052d464638886d6a31f086c05d8104849708d42e3824aa31b16b42f7518b85ce461e318862d0b4d0a3e119808b051d46168c291871d0e10547545187a30a461c2098e8aa3130fbc2d683b4a30f10648c2ce9b1d2e10ac7415183884e108c20890769aeb35d46ec80ed1ccd35d607780f11ae94606142826b1c9d37366e68de504da38827bbcf7704e6401a8bfc41b082e422a8bec233011e0a3a8bbc235058245da3dac7fb0f6945ee2e48045049145e62e38668848b00f41225177807a092a8bac6a9096a063c0a2838b0cd545ce2df86eb0cd145c6376916f895a19aa39ec7b70f561cf28b6c04521b545ae2c985950d9d45a62c5858d0d9d43562f190d4a2cf04d40df51658b6e17648a4516381aa04128b0c5bd0b6e3d428afd1490e1d45161149144a2bb1a84387515b846a0104124515981ae040a8abc27704d63c2a8aacf2d04ca3dda246c12509190ca61c98328a2a71cac3d851518b7a436a15bc5bd056e453e01e90daa29b025c202477990821de20dec5630af606f48a5c7ff0ea320d43a851498d7e1af42d35147844e451606a8106818f3cbc7bd82651bbd030e0618007018d096e11b825aa287025c20350d5846e435289cd023082a4052853c35b0731420e8539083227241d2853d0a7082e105475150a7a14e10bc74a514184ca3da289fcdff1c321054706513d874e089c083805d01ae0f72084c227021144ee0d084fea273107420a8e84889b15c4070844ca26f025c20451358d8a11f428a51339bfe38642178d7aa26344c4841842d1d4544c621584311d0944be74f90b7085e41fa402c807100944b601d8115004144ae35d81a306d144a636591278c461c3a892c56d0d9a1c3a1ddc0430775448e1158398a2431954092830ca23f03541138100a23b19142d3867f0cd9446e13291198482445e03b91158eca1cae417872aa22718a431d51118d861c3a887c7e910821d02886c27f0481442e38c87aea21309e414e8240a20f0dcc104481b903e206a882c1d301fe02f2881c68d02d20cf2880c01b000e0eea87fc6350e1d43f632986cd061d43ee10881f30af21d6c42087fca1f31d244038828a1ef12d40a250f58c4e18ea879c62905d543c63608514829716f41234145829600240a250efa1de0aac1548d80a1df35b41568db88113025405e40878112001404350ed8d3e1c3a08bc3a9022d43ae2ec833300be097208bc60b0142101a08ac117022a082240ac23504891dae40a876a889b18cc22650e98ae211323dcc5bd0b8e423a38cc7190f71205641688128f9320743e444bb874a12ea3b7c82d0edd1f760af82088e471c8c3ee471d8e3a20523ddc71d0f75439e1618e728977171425d50e5874a16ec1dd44bb89760ef2871c4b321c30e941de50df905a1daa86ec3a50775436e11a824a8e6f200c0b3c81d0e6d02de10d80b703bd05860b181670041056e0b28161004105660ad81590041436636081ab0a29435e31d85b70c794356031825c8ce31e7c42088308cd719c42c6866a9f8b434c72982af1f89434e15582a9053a3982868ce351e6a0a9c78b50cf846e0b7c14850cd9ee23cdc1568e44a19710ac70a4241845e0902864c45f08c2114c52950c7807e0efa862c03b0291) (ReplayFast.packedGroup 6 0x47fc97bd2050dad4bd62b383910cf60bf4979c32925e31e74380525d8e2649728edd1db05d54bbe1d583a90a254bb607082eaa5d719ec19452e98022050277ec1351df9489691281baa52f4a5c3e852e78e9a1f5a972c51725c707fc87452e1a4ca070296fc7570f4d4b763a2873ea5b7063c0a252d9a4ca1b5a96bc03b0179480629c9200a5ab0e443cf872706d2053417d833ca43307fc28b419d81c24862095c12b03394b4e15f9112a5a3087c2c052cf807e0efa966d20523fd4b2e0ff8106a59300e41dc52c78c3618ea962c0d1020944e689c9002a587171c12352c1806e170c86d52bf819a03da95ec5bd0be94aee0a781768f971cec3e552b98fea1f3a95bc57d23de05e295ac41720114ace342870ea5630fec957c62108754ab6327870e85b3188416c52ab8082436a954c71d0ec94a9e3048298a54b059c4018576a54714e4389857aa543067c35a836aa53f1804149529d855239723eec56f0fb91f0e3e18802a53704ec09c8020a5330a2c1b551fd843e16040ee91fca52f1fb4263529580de03e2949c21700de4a462be91ef02ed4a3e01f83b88c5b0b94175862d052d4a360cf928b83824a263a887ff0aed4a1e3b487b6a50b1cdc2be52838ef21cc227fc6bb07f613fa940c0cf087949fe3668518833b06740df527d8c7e49ee1638108a4f318642d35277817202d401052758a32145c23b855ea4e70f0c33d927182aa131a937ce3f1cba0a74736526d807602fa935c0d3020d49a63a9874502e5499e3f9874ea4cb1d6441e5263834613fa930c05704b5497e38985350c1e4976903857aa4b707841b552598bb2096a92bc5c1076d49560cb8086a4a7087c2a98580a4a3189c06b863d21ae484c227524f8b86091a926c1ab0a2d492e2f183da820707fc08152498d6613fa10cc219027a077a923c1b30d9a145a922c12f037d490e1b5828905d1490606a82e8a47f00dc124523da296070291dc0d523d548e6379857aa46f059c07c52358b7217d2919c19f038148c680284231cdd48be019922d812e0312915c4211cd148a60e0914b0af5489e01b91cea44b1d443a1522388a6424e1fd83c3212548861e183f4a43f45fc041521d832e486e0ee8108a43318cc17442db8c420b6a90bc7cd087948562ec91a8a427175c2fa521185820912907c5bb076d48360b38754a4171c8c3d944fd8d6613f2904c4171e99481e36c920590221ffa901c0ab018638d23aec2731e650816102875ca3db01048e7c5bd0491471e7fd8ff5235b10bc73351958ec21ff28c4c21d073145fe029805504111d6e392875aa2cb088c1cc47758eea0aca8abc627089d4556007807ea277189c31b51318d661fea897c0cd01f1449e313863ca23700dc40a51098e2614e48ff51058c520b9a87dc36b0f522022424c79f06d1211e0928655061d21162b190fa908708dc8f647eb8cea1faa2f7c3e90bdd210611b91ac837b08440de483f804e446a41ad15722a915e638a8578906744c4897482f8ada473a416c565238d209e20e917e903f00a48c446bf8d7e449a40ec3952329201e11b91648ff7159489d47f9806644123d6c5af22110b661ca82d88af7158c2bd43c7873e0f1a1e6c39f07990cae1c9832a84a708c412942518462094216dc39505b50b561ca82d4864f0e4c193432587260c921b3c39106cd0b761ca82dc85af0e5416b4471874611c21e4c39f07910f2e1cf83ca879f0e7c1e7446d874611b223ac3a308e911be1d1846e89ff159427f443b8ad210ea3a6c7ad0e991ea63d687a88f3b1eb43ce47938f5a1e4a3a5c7ad0e951cee3d6873a83e7201c0f947e5900e1f923abc8070ead1f5640387d48f8b201c3fc4739900e1ce23d5c8070f891d26403874880071eac00147698f561da2397c7ab0e5d1c963fd87248fa720743e947c3903a1f0a3bfc81d0efd1dde40e87768fc7209c3f1478f904e1e3a3f6c8270fd91f0641387c0902320d441947f5906a1fd23f0c8350fc11f1e41a87c68f4320d43d0478d906a1e323bac8350ee91d8642087608e4f210439347f390821fca3f4c8410fd11f3642087cc8f3f21043cf479590821e520d2c81f03491e1e40f878682af20bc0ab4785905e1e123afc82d0ebd1c5e41687168fb320b43ec470190921c02407c8430e0120364238700901721143804761907e1c022c3c80d0b0d1d7e40585868ebb20442c3475b901e161a0f9c75f03e51d363b081f28e7f1d740f947278eb607ca0d2c74d0349055e39f815680071c9c00147258e4a000a390c72100051c7e38f80028e371c6c00147178e2e000a900c2110ac615ec3ff883510661ad436b436587220d921b4c39106d10dae1c8836a8a03159428044fd8aca13f2262c5670989130e2b384c2898f159c263443f8ad210fa21ec569087911ce1d18472a3ff158c2bc45758ac615d22bbc5630aed0efe1d283bea1e315b487843bd874a0ef28d4c237235145862dd9160848b08d4122517d8bf245f28fec22722c545361d4914c891b19542465137875244da87ec23b21f944ae1c8912a829708d40a551438752450a1ddc3a5077544d62b69134a3f700fc86e50e38b76438a86cc54d21b11ee62e487b8a363010440a4249846a0922123c235048d11462b88450852308e4148429584720a52149c2390525431e1d490c68a2315b428843b9874a0ee21dbc3a5076d)) (q (ReplayFast.packedGroup 6 0x33c16c424b8082092a39ed40b1a7104de39e8136a81b15b42b88403080a502c2c5800721ba3482a05c56d0ae245349f38ccf085e358aa04c6bb26864bf2a03c1e30af950161668250a7f715bc2b693faa32719248c953fb8236121a246c3ab091948fe2e1923ea7ef0b0c92752ab8586170c95553e78ada15c49f2c5ff08054f8e2b5856d0dde155a9eac05907ad4bce38986dca4970b1c06150fd8a6a1a5453ad1bd23fd29ce111835d073129c6031924a8fbf158c29885790edf46f434a464f94e229d4539410383ea040a2c2c5d927c90a3e33b92f2808b1e841b44003a7ee00e402280430046002400380051b4236ec65f940d1c22000c71282af0b660a3c3b1824127f60c5c18c8e231bda37e42c285930c06181ca074585997e101c204862721fa45748e18dcf04c2379a147c0390086368408880451b76500424780031c4a50347088009000e1dbc3ec83171bda0a3c20484f508e61904a04428f8b36182c1878dd506c24f9a001c039281a38440228dbb008636840889401091e4fdc004800708ce17fc20484f500061dbc3ec847327aa16143208ded280e50146ea828f06c20c3a001d401000e00e4a068e110bfe102427a80451b7608bc0218da1022232fc24793f70046002c0048005074a0e8c2338763062e37b4a0290fd280e4fec9f18dd51c46160c04584730fbe000ca0585a70c9e43faa07d15d0be9503601c84111c354f8e18b8ded197e4fec1208e230c6a4ab46f393e304c2373aa05c5d90bae373c0288e0aa8130c3c1b0836d2811501614d82af054638946ea8601280950269f38dd4a80f180415e940326b60a5aa02c36d052d500e37793fca8034fdc1db53ff8d8214429fec601057a18729fdc5af04820c5c18c82671bda37e46e7832d27c6165412e53c18bfe101a2d5c5ab27824fe69548240a7ef17042dd863e832b06540c28208a7eb10a477c53f38aae06ac2af53f1835614629f7c70f27db13cc34084eaa7d7141c9f4c4cd0e1d4f9e2fb82a7051d4f96196825ca7c70c64186832d1bf14f863469330a7bf00ec0a493dd802e03129edc26104814f6600b80c0a7af1aa48b853d58226190c23953d38bfe18729e8c6a90cd94f3e354866aa79b12bc96d53cb801e03029e4c009002e02fa9e3c6ef0c394f161f6915285eb0b3417a53c3855e09029e0c5cb07ca17b29dfc5cb0bd94ef632491a0a77712c4870515380520ed48a98076840b17e4102917c8f630a1c01487b70f621cbc38e8079069e46329dcc66d0d1e46329dbc5930c394ed60a8932b276743e40b953b18bfe450a9d7c5bf0dd2199a9d6c50309094eae0268078a753166c33453a7800a00440a353a5809a05b403c53a386160c242ca801104bd4e7e2e583e9273d4e8630580a105314e7e95485eca73b1fbc2635115a22a0902523ca47219231b422b8a4ca737178c031825ea26f17fc89b5399801e02fa9cbc68f09e50f1e2e583c6a72b140c89b539389924e4602c83daa71f17141db538d8e9205ca9c5c4ab077d4e263248666a1c716ec9ba481b8086438a308c81b0c214e1e02285c921c14e162dc866ca7070764862538187d2172c9bfc04d0799468e26491a2a6fb13249bdc5d707b54de62e284b107794dde0048248a6eb00e486e53738e6e4d3a9b8c0370b8e09229b7c05704ad4db61c886b50ec14a1e9438240a6d716541ec84838906134a956c65325594da633b82fd06920c9a9b3c6b50db14d96056820f03814d8e1148580a6c319d434852af819e4aba9afc7090c714d7633a8151098d4bde29086b30e26084497b92a2a5ff085c06692ff0af94d6e0d986cd0a294be638992f8a6b308540378465256d4d5e06880d3004101f603e807b00414d560cf86b506d14d4e1158580a6a31a2c1a052bf842e117495f534f842e11942be534d8cf60554195534b8a7207029a4c151268f19d426253458f321e8a9a1c7a1101d4d0680783e3200d4cfe13d8f32a40b481436e533da67a4cfc7a282771ff14cfe142827f1e554cf66ec8df704f236aa99dc57d266e1e74404512d812a08e4896533984220684291923da47a47fa96fc21125bd42b61a790aca66f0d3c0a7867706554cd69998c070a462c2a999c5210a722c12998c16909a529d62908a74a65f1acc92e532d842a05da995c6750d294ca60a78151179542b60a79320824746144139077085e42b208fc123023e0822993c47709e12cd629a85370a3e2cd2597c5350a6e14bc597532594ce02c453b5323800e003c04253218e2a4a4610a9290a63f001400780c4835306a410452bb80de4aea98ec63301c2113a975c15525d54c6e04a93198c020a5298bc295013202540824a4788aa118c22f8a46a62b192c336531385e602ac71a52df833e1aec291836b25be0702390c0ad041e118c3905285819a083c22e8721a5461cdc07b425581ba0954175430186020bfc390872308e503a610b928501f1039e0cf8391041e03a40dd80e701d64c4639f874502dd03a63a9874f0e8a1c9c074816ea24344840d68308a61f16fc33442538096094a976c63325d94c0e0378176a2434484981830aa61b182414b530b83d20daa984c12d041a06fa983c12d05fa4c1635a819f06d24b7c0df52018e264802981c6530a294c0638190fd06794bfe21d87d38fa6200a97ec2fd22554bee298821525f14bd60aa92f4a5f3) (ReplayFast.packedGroup 6 0x3d561f18f54a4430f0c91084c70fd21efaa4fcb43293e2d023e1c7c30af94f1607893c48c5b0dcc04e862ca93f0f0c5a3549d8e2a4712a4dc70d061a0c2c1b7811d041152660ed8144a92f08448e2549589aa288aa49d1f10af952461e184c6a91f0dfc187548d8cee1a52a45c38b0185522608a8140a90f153c3785485844e0e62a41c39903a6030aa40c6bb232951fe00b80bca8fb07740614dcd850a37328e2d1c50af951ee0998b00a8ef51dc2be54798cee1a62a3bc8010cee1c1aa3ac67717a551ce02c919ca8e30354172546f8436041a9efc1d927bd51b63ca81a6a8d7424485884171d5d51a602592e7282b505403b546185960bda88ac05907b1069e4108694824f069c09343a1804e4452102c3a104094ade10a92b68fbf1c443ef45b18b624e7a997c521265d4bfe22e92fea69708449a552fb8e264bea95dc21325753bf629f8efca5271194949542da8c65182450c21111414f0e291942ca66300ac9e151e98b5a47a2958c0cf256113fe0d184fea3c308d48f045798ac615e2951c68d26614436013910c89071a1424151a3894a468a40fc21125450e761ce881ea63700dc8a842bf857e4c6aa33c0d722ad43662b690d8a8cb07d40ff8104a8c70bc417788d8a8c3216c176885ea8bf4cf413a82831b6d51762818408828f00d40c68146a8b716e435291c2a8b3174c2ea870ea8a3152ca2854578cee0ca2a2ac54725a1514e04a809105d11f4e2bd87d30879514623b944f83561452a26c3191b75512e039834b2659512638487050cae4702a23c06107ad4dae008816326d551162ed83d8a67f01741045097a67a41c61408287267d10fe0678621087d381e10d80d3041137ee6fd8e07212e0fa48384e079bf6381c6ff83e51c0137ee6fd9097288a41c26fdce071bf5511684b83f120dd41c68389080a12f0fb484b5443a8860f841ef90baa887427c1f5909884a3173412854419df20c5c822543fa07e0c5c777543da09a0c5c77f509787de0f8c84b507187e20f9c8384e07a87a385c1f08e06a87b0fac1ef8e08a22b099488a8074a8774ab418754398ae2035c10440b383fa02caa1bc237074e178c8a4533189464cc2450c52323fd227e44f88a10b4d326e2b185671935056617e831e816f18ac2d340b38436077c05b80b302b1142604f8509081150d604a8296a8671c1437854318e2a084429191ff1002209434d542f84520412921c19b03fe490aa16c1a1285150ae10881bea85308440e054278e2a4caa8f4c3e123d1509615f80c0a847209434a54218c9619a2125c24b2655507e0968af0a83b1c5499c541b83b243da9e8c5c727a14e9601293a4a82f075c96b5415a1be1ca2a09c03b03ae0502a07c59b0b1a1872a06c0950529431608c81d7096a43123dec72f0f79502e196830aa7f716bc13c85eca7c71c3431e53bb807e4eea9dbc30d06f1464e2539192907f012c41f538d823205021e5c43707954b9e2e6804b04e60942886c5af2219359e2d782408f630fbc3d84d598c020a5a254c4a927f535263a081769a734b9c21d4d2188ba03340744ccfa71a1e4239ec05701090efe02183be8c9f0464187424b904a202a0cccd67033212b46ac824b1a42104c39e43cb80a217441e5424b9a92092c66784110852193a125c56d0ae2453469c840d1ab212ac1254199833205ac2b5856f09d547168de86988c9f193c69c4adda3e247fa0ccd40d1a722b740cc84151a41358e16094129aa30e2c2ab424b8ad615b40ee85588333359c2e2824b09620ef425d81990d524712682c56f0ae24f5256ecadd1ace34142588d209a0b359c56e940d1a7212b42098d5899ff16249db4cf98b8247ea56ecd6315ba4f8c6ac4add9ac6503469c8add0b8233e256ecadd199e503469c91fb19f3104c6904adb895a2b6a56ecd6315ba3564a068d39082e3484676c5c119cb12ac1db4adda81a106c69c4adb8ad615b42ab4acf8c960c3a327d3e71ac50e362588ada849715b4125856b071a1b442ad855709563484a058d39082e2b721c6c24b0c9e358c6728acf07193396327824b0ad615b42ac8d63159e348456d8d39083a2b760ee8cce95b715b42b884050806001c2c590e0959f502c20a8d388e0f209434c464f8ada15c49f38d390c9e2b6c1fd8ace8c9f1bbc125438d89563482125c56b0ada35641c687071ab215ac2b6838d0c9e092c1c38adc84970a6c6b38d590ad615b41c6864f1aa233fc6b1824b03ae3394a098ced054a0c5c67c836d1a09092e14d81fb0402333c0ef82af049633b267fcd590ad615b41c6864f1ace3544a078ced19fe0aa414e8ccf19f2075c1b68ce5062e3412a07c1fb04024aac8d381de9aa333fca0a8d631aa233e414f829d281e333aa0ac29b05560ab46768ccf2827171c8a74d51853616fc3008297000e025486d8ccf055233b256ec56b0ada2a6c2908a9c8e0f2b6c28f8adc871b1c1c1c68ced1aa24fdc3784d51871a33b46ac86eb0b8e358c8bb8431199d0e366ac941b19ca0c5c682941d1aa2124ca09838d282e50546b354139ace506c6728d59062e3414a0e8d51092650542b5856d282550762b7856d091950563309414a8370e2c87b8d66a8330e241255417950608fc54b54158ad615bc278464f8c9e505456c853915b55056291852d15b9504e5688ad30a4629baa08c1fb0731503e8d38cec85b3))) (q (q (ReplayFast.packedGroup 6 0x2764043861f13da04b410680c308a602c43e49585038a35ea3e4ca050b16185c1bf82931412434c1458e332362389a0e2c0b108a6150430781c50e9e1d543e687c9087a0f8c21a54ad8c52189c382861f05de29e45aa8b57042601bc22d80cd295a2b841be838b043a2d4cac283990686564c5ae80af01e61cc43e6843b07f20fecac78b5aab271ad403782130e264a449a781e90ffa200c3cf816706d60a7c07954ad819a084c382861f015604b407987310e661f343a8843b038a06ec1fc851b0336068428b8b5aa947093c7655133810e189c314870522660df41c5821d07320d0ca56957b2ae6528c50f8a17143a286c22995952afe564c3e887ed0fc656645108133075e14ec24e559989c21354abc953b1445564e95892af2b262892acac6b5042a53fe29a92f8a947189c314861f05e201b41098bb517661184a51957f2b2a53fcacbc5b70b865502acac17902ee04cc0a88bb709aa2ee2a7fc0cd0e821d1c3e68167087603cc1fd841b083a2eec2a38e1ca95b0d0c31386290e0a29dc5a08a0316762d0c5a794a508b6084c06594ad2b2a1f443a2817902ee04cc0a894ff1689565695892af1692564e1fc958f8a8e5412a56ca771406084c5a18b4108b652941a180870c3e1c245a587130a6a4a44a568e150fa605341ad83c129d544ce31480870c4e030cac8957b2aee04b4ac78a1f143a114ca528d97236255042dd86352265563e31482f100da2ecc230958eab23030c043862714ee2d045018b4315be529422d958f815a35eaac6c12d103e14e440087ff0e8a1d440b881e92855528e389821505e201b45da8bb1019a14d435a857b24ba1ff440187cd02ce528a75fc2771d7d562e0cf9289a51250aaac4c26d1e29561e0ee8ea4ab0b2d841778a14ab073f941668fb0ab033bfc13c8ec2aaff289c1788bbcaafb4b34979557b93b60bc45465579969a28a41788bbeaaef27bc1788af6aaeb42ec13c8f6aaae728ac1788bc0aae31c54ab6556fa87a50fc1f48f1aaadb14e4902881eaad71bbc9a955699d860aa471755679e3603ac717547b825a51eaab2c06d215951a6a349492aac708542be87ff0ea204b4a4992b703d203ac0dd540987265022ab0c35b0d59557e8a591fea44b067c912543da87a3dbaa20d4411ed5541e02693810f7a01da78dd5071b75395e11f94b49c6f3c6c71b829d1cad3c6e154829f1e3555760cf953caab70a7c71c55358162067ca9a54cda99a0822aaccd7b1d420fbc7425557825a05caaaac1332a65554e0979532aaa31c4c29891fe821b4cb494887410dea043294bd29708794d0e9a18366aa9f0544a9d910fa21e05daaa6c3af0a7a3a1aaa5d443210954ee0a8953aaa9307a40de55479e9e09dc7005541aa820a1413c8db28e57053ca2b471b80ee1cac38d5545842248caaa1c5170a2206b48d055419ece09dc70b553f829e54f60969224aa770f0c33a84c6aa7320444115537842a4ceaa1fd43f1eb54896106922502e554d610892298a6e48a2a99cecf053a3b0a772c3af0a7a04bc772553187de0fa47a4552f9b663d341f78f66aa5b04b40e1552b8cee0d3c34c55298a761b72a93c82126555496096819f25bb4b740b955238242082287cd0f902ed548612087670f0e0be2993d32709e50f3e2e883cea22f009c88683e9009a445aa8fc17721f21a52a51d4a301e554760b4833eaa3735c472d83e91cbd546625794988c2318443b34fd387de3f4aa8bc2170afa1cde39b80f29faf3f447eb83e31ba15456a2592912a271d0437a95118f2a0caaa87c121299954363c287650481542e09695098e22540aa83cda1062e37b2a82d4cf0a2d37ae3a787f309fd070e0e181e10389210650d87050e1a286418582fd1f1221046f552f1a5e24da2a81c69b10521d240bcc17903c605d2a80c135239553fe26a8b46a9fb07a40df54fb88ce126aa7cc4e3169553de9ac8b409f9b0bf47e654f590621b52a79c79928ad53c629c881f22960712a77c3d901ba0b92a76d4d300c618cca2254eb89e613c424f84d2a9d30a0c1348f12a9cf539c6fb826d1b7d539e142826b1f1d390e14082691b4538ce7198e42a9b712ac1dc4f51a9b63d42a72cf1f05423d62a57c093295d538e4238340a9c329fc0968ae6a9bf0214a50917ea9bb00cca5054db85423c72a6cd1611b720fb47b454d787d238eaa6ac1b306f1534e031825aa9a3368c1368db6a94f017ca534f25a95e0822721cf25053e390aa1acf69199e0ab4a1a8e3ea5cf1e343cb476b8b9a4b9c3b585eca90f50347aacdb905423692719c2ad054238ca667cf6905423c8238fcdb31eaa3d32316c705290d0696a608133199d04c60ff862d05c904363f49490811b382c71183e11c0901a638880cd0ad2084c34a882910421d243ea81f326da1d840b981770876043404686b3025a04c403481a50e3d533e0d981ab071d1e4e03084cf07b51c063c98700a99b0dbc18754cb8f1e1d4aa64c2150cee1c54a6254c7826a3b6aa62c76f0af951a60129468a9870bf4a2b54c182660c82a5fc7110d2952f68758208a977015c02a8340a9731c54a5bc2150af952d603985e91b6d52ce1cc94850446021aa58c1d7018552be0e680bca95b2cf45a594ab829e4a42a54c2cd1675529e199825ca94b01bc0398a02a947107421d528f89564a3aa50c093039a03128aac00722a9) (ReplayFast.packedGroup 6 0x2dac067950d08a62e1aa86c14f0c3e543426b8b87252e2e7aa86cb990a7604cc77c94992171507e2f986270c5230d45ae85cf08a630b27eac4550b9d311638985f30c7e1834a86479d86c60714ae7879d05da5214314858b17520d7c3888c450b7e1704ad28af106fa0a4c5bc828b1fca3f54211841f1cc607747f44c458c4e2e442c48629044e47cca4283430b1a1c2431f8b870bce1a6c41488230fde1e34a9d8b9f02d243bc1a084d305f6211c18f837d283d1e763148627186a15a46288711290a0d0c11385890c3e1c2430795a50f3a2c641be91f316ba308411f86b50daa20dc418878f26da0c7433a82fb0f923112ae7c3632b9e0bb4ae952cda59a4d9aae9c6272947183ca9482151726115492f86b516f60df4a518af2aba342f41558f6aab9f0d8c31386292b6f183c10a9529186e115492f86b518460df4a518b1aa86b0a4ca1a829d05563f8aacbd0cd05425034793552d816254b27eec3fb1fb91e763688c510f3a1c441be95a51631481654387130c1e14d42ba8713240954864089592a52f0f0c33d9296a9e3127c28c54cd8e265432a51c0b129e1521e27895b709e543be386870929a60f641a0801100ba533269ccb8905da30ba1b1d52106c6189c53b8a9f0be6173cae08a9286c707141b1948526c64f5c2c48629045247cc07286271a7217cc270835b09b618fca4c83d50b82521c877958917662f845e281332945521ea43863e9a7307141b193630b1218a411491f32a42189c30f8b4d177e2fc41ca80cf17d2565c2dd85bd08a634e45fc95cd875e3d341308f949a7315a426a85430aa22ffc6028b0902a20fec0d0820d1a71565e3138bf1169a563622985ceab03526409995808b9f18fc2e186290b123eb4930959686c754840e286270c52162411391f306c629dc54a8a9f153a2a4c2f984590c7e170c7d643638b1218a40e2822723e652141a195210c4e16a430f958d0be618fc2e1954f06c63eb42e7558d8686189c314861f0e122d345df8bf118122fa403980cf0e26085422c857d25221ff40a6814f02a21f345e88bff087a0d041e093e12b1a211c1be8b08ab97503414a8099020157260a78910ab8f09e4ae2c2611b9556c6a50810092231c4c94846798a5214d460145cf8c3e2cec5a18679019e244426b85ce92232cec5a18b4b293e033c38982150fa519e629a8b4a8b9f2d2c5a28713042a56c43e9436386862a4c5f38bb312222f7c5f48b410ac61c4c10a8535072a033c1ad857b0fa62f1440087fd029e093c3cc87790f9a1c9c195832505ba10ec1b185cf0cf20812ae1ca95152e13542a18a990806424c54d55c188a62a52aa7d54f08be114c5f7505da0ce41741f09054ab6b16fca2195b4ab7f12842695589a886423c1f29072aa9f2f9c22a8bde8edf1dbc2ba5521aa9e18fc2de85bb0b72179c38881c501ca189c314858b0b521624a4282272a420d0c2c091f30a363ec434d882310221b74abec429081e108483e91431d19537e3868073210644fc01994deaa9f170c2df860d0e22071407286270c521624a4282272a420d0c2c091f30a36521c36e8837104a1a6caa790ef9686114c5a04fada1de3eb2aa7c2792b115486abe81c501ca189c31485a90b12521411383430c7e47cc2dc85bb0b7a5484adc954f1f61548654a8a9d152611647d85477842251da7d8d0851ed63ec401882612a4156f65a18459168156ee2f483f6ab731c4429a821521fb4be437c90fcab6f11dc9f0557d8b8616dc0e286270c52162411391f32afa29dc54a8a9d152611542f48fad9ece09847d6557d838a03943068627290e54a4aa7cbef08a62f9aa94c7112a1937560848dcf281a0b346ea51f3a4c247caa86c535042a55f2a43c5c30b6e16fc2d495752b6a3dac17c80312a1943be13c826d1e1d3c4e142826b04ee3c4a6e9d48721dd36e68778db9281a0a746e954958e2254a2869d54f292938ce8698e32886b14ec1d78434ab6b16fc2e09084ab67199431647e180de0d5422b80cd042604cc1d781790e821d0c3a387cd0fc2059c957849d083603ca97dc2150fbe1be497d55b1842a1c4c2be88010fc604cc29892b707c61272ad7c54d24994d6638a9358aa7354e436e55ad85160bf47e755ab943e115451355a98de60daa7e6c28b1f99569e106812d27674ecc34a55a5816204b4aca55a38cee4db2ad0c12d13e9374605885371ba1567e33b94089cef39dc1508e54ab3b1c44a11c5410c1e1b7441ed423106d1e761aa8c171842566c0a794570f3a314c30786b5107a1c4436a559b982e0bf461055998e22565630785410386499436e54f1825a53c2ac9c7150c1e14d436e558f8e2a15f20d3d36d034d44ce3ca9132aa932fe45ed85332b15526e186949b2363005c00880e2851f1c445f78bd9179e15a435a82fd029e0a3a899c79f064a0b341b34fe18a3614f4a19866517ed3d568f885769c4f04b410994f101d656326e8c12d06aa1c54aa494929ad728c41768a0a838b44cc04386270c52162c0e282f3047e0bb44ee8a31146601cc2298d6b06fa0e2c1498a3f0c1e565c7aa8dd324220a7c6c04d6b93e2030c09680b11ada46c46b541c5a266021c31386290b1652b45028a0d141607141be838b05262824ac2828b08a6183c6e88fe30b6e17047f083ef1fa11f260b48340838b18a489994ad140a189c50680cf1416)) (q (ReplayFast.packedGroup 6 0x2a4c313858b191f2a5c54a838b06fe29a40a28a91026a067c6468a9d26c61514ae0840315360fec7784c8d88b20844299928898bb02c499c4c0781320a52316c363038a189c30f94850c5a301c62e85f306b6136c31f86170f3a323c646845305da2e5262ec1c5180e4d8c11386270c5216342c48c5d0a9e31be27791f31ba531763148627038a0d8c3168c07290a4d8c9eb82270b16162462e863f0b7616f48f9879d18de13542a183d50806328c1768b951746488c5d34ca397e62d3c22994de98df328c1768c6e99472fcc5a78bfb08a6573262ec5c30b6e189c0e283630c5a301ca42936327ae089c3ce8c8d05da2e542298c5c991b189c5f9958d169d31be5ce94992a1931762c48629038a0d8c2c585cf19462d3a603c62d038a089c1b186270c52162c2c48c070be618fc8f985bf0b86185c7a885cf240a2d3a603c1c5044e189c314858d0b12301c8f98dd309e1301e1b18627180e317463e84531919317622f845518dd301e316862706c61e742798c0705da2eac2c586290c4e0d8c31681c5290a1e742798c0705da089c2c6858918b93d466e882ed175611545ca4dd1981611545f94ca3a3e64812647c79d191e0bb45d18b9522c22dba647cbf326522f4c60080cf252d300e5f78bd91806318e27f92b925611e4e3c9812d1612532457c4c5d89e20d0c38282151ba20df4a28829308063d44631851f0aee1ff43e692b1191e532462e4c63994653246314f5189e21c240b48b9516fa2e9c87794eb05160fec28f8fda9ba308545d68dd115e9301e382861f0e1230346058bf30e2a08542be88010ffa1fb43e6953b25624a049578c01180e0f041fc8477172f14640fe84d2955704cc5754793842a3d542bb81e9029e1ffc3c98af88f3b2fac1768b8a8c5b0d8c31386290f3a179c2dc86350be62e5c55584d50c5a312461c8c3118aa2d840a8867508a601cc9104aab838a2e5c9b185890c52089c3ce91f30b7a17cc2dc83630c4e16342778aab1ba7089ca42870906fe0d7c0b490ef29c6134a555cbc115562d825cbc79d0b7a18d42dd83630c4e18a42c58b971fa20dfcaa795cf052608fc7a88c2700e60f7c6e9947329c9309e6168455184d2e5e2c5862906c61e7431a85bd172e0dfca1a95389fc70aac7f14b978b1218a40e282270f3a16f42f985bb0b7252141a183630c4e16342c5861f0e122f0461c8c3118aa2d846298b970e2a01cc10a857d215a4c843fe8c1b03de05343e690ef29d610ec20990b89fa330e4618845918a51e761b181c50c4e18a42c585891fa218fc30b8c390f3a4d8c26a854307aa31242018c4f244630c23cec6270c5218fc30b8c3918a611543ce55b5829e512aac5cc2d186230bc10a838b1ba22c42a9ccbbd178208541c5837f15ee2ec429b812d2b153f461b186270c52162c31f85c30b82185c5e08c43187230c422983af172d2aae6219499026608fc761479d8c7e185c31485cf16c11e4e3a8942a86c70714314858b06c61e749b1851b0f262aac1768fd10bce16e431a85f30b7a2a24a9c9484ab2f033ca6cc155252d3f460e2879d0f260d8c555863f0b8616fc11486270c52162c2c482ed23e62a0453f845324092aae3c98629038a1e749b1851b06c6162ca4293d706862aac2f386350be616f45588f4dab2e5302555c1c50f26189c3148aa70f3a4d8c1b1858b0b1218fc2e185c1154a114c5cb83af155213542a183d51556100c8498aac972f3d3414e82a9172e3f427acc6d724ca06fa5cbd40d1d091e4e0e2879d26c60d8c31386290b16187ca4293d70f2617cc270835b09b618fca4c85c31eb20bb4a868b96a2c3033c0a79296972f2e5c5c68b8116d205440678453252d3d6631f85c10b86162431383d50c523d642e79589047e30a40998ec29eb3189c3148b552b9e56d23c9c1c50f3a52149b193d706c6189c314858b0f26179c31a85bd2bb2183c2de8f5905da2e4c5c484532ba13d662de858916be30bc11f94d91ed2458488a83df1eb1568ead18830abb34f5c28d9539aa72565e1559596aa730d0ca604fe39fc60a747b454c18e2254e434d47938f2607143ce863f0b825214114936306c6189c314858d0b1247cca6095d705da2e4c2298b88abaf30dc2298c2ea98318fc30693d70a36189c31494c0abab2d9c2298b64ab9f2d5c2298b54a9831c441a1835f29820bb436e88370f1e209499595cf09aa0f54ac48b82ab9f1c242778169068243bc17d9589063e04cc5c054c18e22530426a83d50dba562441b8c2b2b03209499554c18e2213bc0b486dd21de20dcac4878f16aa30a411f94c0aad35264ab482ed2a1a2e6aab4cb5f2b023102a86c1332a665034ab44793838a1e7431f85c3290a4d8c9eb822906c618a42c5858923e61e4c902cf6b2b060aa4a068ea48f27173c31f862916aa189c2c6858906be56d43c990ee9fab1154553479d8f3a0d8c314950d2b0e17cc3138fd505da2a0422a9204957f115422f8abeaa1b1e741b186292a1a561e54382ed155d54363ce83630c4e18a4a8685b90c6a16f4ae782ed1502561c53f55cf954e2a94ac3c4592ba154363ce83630c4e18fc30685bf0b863f541768a891502115429a95711ed642e453382a92b0d3f56313862914f23f54553541f800a003c10d80c4988b1ad41b3479d86c6071431394850f3a17cc1ad863f0b7e3114a0f82ed1722) (ReplayFast.packedGroup 6 0x1e747a88b9515ea033c10885370fa60f0c26c8ba297ab1c545b4c83d2b251f560e2822307320d0c1ac80b3108229cc31386290b1a162c33587d506fa0a4c1858b6916de56b45be4b698e2a2da4ad68b7116e6114c94b4b698e2a57545b4852f19451f560e2822307320d0c1ac80b30c4e1f52493c7150ac6189c314861f141656145068a0708b219dc34a8829104220149b6881f124d210638a85630c4e18a430f8b5716aa2d445b084590cee1a544148821100a4db440f8840971b2e3417982ed14792e365af82ef1425249e4f6837d14111ee65b78ae30f722d9a420cae106fa2d4a3eac715040a19dc3ea86951052208c40288112376564c57a47d5971a2e7457587b988aa1eae3079570840b2dbc5b48ae3016204d4aca40b38c5216240e2822307320d6412c8a730c4e163405982050c2e0e2c1bf830b0f721eac5df8b4d17a22c245ed8bf9049e04d417e818f1d891eae31486270166081430b838b06fe1eac3dcc7052b6619945de8b072a9e1bc47f0854918051eae0e2822307320d0c1ac80b3040a0e2c1bf86290f221634185858904b21eac24e82f10f7217a47d885b90b8e1bb478993631082093c50c47b9978a2f5450e824f05fa4d8c3768f8a893b2edc5d78bb315ee12745d847ab977a2f9c5e78bd90bd2093c17e8f8b0b723e223c8cb4b167a2d0456f8b3f09c62d1424ec135075e14f40ac849d0fca1e4233cd57f1695081605986290b120714111839906b209645398627040a55e45df8c0917d22d345e88bf126c6093c26e916f07aa2ffc1b1c3c31f4108163d5861f0c52189c0e2822307320d0c1ac80b306c619e42d484e3072a302c5f38bef124e2f3caa787110bd215a40678677049e1a4c41488210faa1de49b68761255e4a0416e86b1078a08123d5c1c5016653e41b1467989c62ef21b1c6290c4e0714539822307320d0c1ac858904b21eac335861f0f723ec45f58bdf17c20d8c38885690a760df433c4fb185e218a42c481c504460e641ac82590c4e162c2d485e922c2093c7dd85bb0b7a3e6c7d883ed2443065c6e7516194322f1c2298f85a62e560a1b1cbc515fa2f84127813506c51ee630f8b4f16862d145a087110ad20ebc29d90ef22c20df44148adf0fca04d424e47ab8b12096459d8bb5176e2ebc5e08bb30bd20ebc38884530f7251e441487ab07ee3c4c2dd88348b9f04d47774363831e3b2a059c6290b120714111839906b209641a18a730c4e16342c587050c3e0d8c059861707160dfc332830b0de2146c2a484030b9e2efc5a68bd117e22f6c602824f05fa0fec7c24abf8bd251da2e7c7150ae6553c2b185cf157e15d440087fd104a1f343f992210bd251e45e18bc709fe2f32910cb4325622d227c3c63f0b7a2eee0c79440957f2f145ea959f17c9173e59d8bb315ee2eec2f4943081670d8c2b981c504460e641ac834314e6189c314861f2a9e4a240598be9181a2f445f88713157e2c241be8bdb0d6a4bd42e74abf819e14d4389861f04221f4c1e185cf89b22ffa059c629038a29cc11183990686189c2b9954f2512173c1b1858906b209642c8858f0b1a162c910837d027a0c2c0598b4f17a62f7412782fd1f0d02ce38a85732a9e02cc6514679978a2afc5ea40b38e0a146c33c9505016620bc2035221a4ce1e745a785e924414a5e29a8ca2a5132efc5e092678a6a481638a8ca28b9f189c2b9954f0ac618a42c481c504460e641ac8259068629cc2c5861f2af229ac38a92670a6a4814562837d052643bcac185b90b9d499e38a8b3b175e2ecc50b86770bd2085c8e25223978a11645e352218e2a2f4ca3b8b0aa40b18a40e28223073229ccabc871506862a9c40f50ef967a2cfc55fc6770d6a4db4418919086c715cc0e2822307320d641a18a730c4e18a43fd836307160dfcaa790ef0a5e48145f48bf117b62afc58452058e2a15d4400882522c31a6c34a8677178a17a459e50ef97c22d145e48bf9160217a433b8715292d0d8e2b9858904b21634335954f06c614bc8778b4d17a2093c8b08fb706fa157a8b0cbd106162f6c17e8f8aa1df1c542ba8dd39002209434a8aa728e90d8e5fd8bf90e260d8c651caa70ae9323657f845915f931be1788b3e958b55dc56f4abda99e0de2557d5790e2a29ac5428531154e15e42ba8217155b287c22c8a1c954f20043ff882510221a5437c9190950b28841788b4494d755cc5a747fb8ac6187c5db8bbf175e1c541c986770d2a20a441088050ec246ec57b837d07162ec435a8bc08c5b118cad543638a6a14bc5fd41c586c6071465187050cca1bc42a4851b2b6618b431386290c3e0dfc3fd8ac5159a2abc56c8abd019e0fec22984ff257210ea3fdc36319461c140e2866506fe1bc42aa85490a361fec31686270c5229ac1768a6714fa2a14992828b25bd29ae5538a6b155a2a8c05881a109fe499ca1441c586c6071465186270c5216342c48c8d045218fc2f98c6e991b1fec31686292b0e0d8c1bf838b0ff618b43138629191a0bb453f8a6715022a0c55f8a7c991b2a9c5528aa914d62a8c55fc135033e32321b1c7fb0c5a0d8c3148abe99471fec31683630c52185c55fcab305da2a2a3fdc62d06c6189c314870515422a3454a8617194656cc3328a9d157e1bc428d85490aaa2a6c53492b107f608443e787cd0fea1ff491c87fa994718b40e283631542)))) (q (q (q (ReplayFast.packedGroup 6 0x308c27182fd1882575c0c781351db1055e02781c504460e642c68359040a0dfc18586290b160a4c1c5861701660d0c313815705e60bb411f8251055a0bdc2f482ff063b0bf433b831d078a1e2c0f48abe878b0c743c5878d0f3e208c1b486f30d250bfe111837f0716185c1cc8c21161e138c9b18c1f0dda063c31f8135075e16ec77542f7985a2c4460e84e326c60bf461486ed031e531a156c3591822305c6098b0d09c64d8c60a86ed031e04d42298ef884a30e2c128415784460e642c6835906fe0c2c2c582930716185c2c482590686055c38082f705fe0ab45bc8b7326c61bb4229958285ff16341ac837f0616185c5b593632baa1bb47c3415796ba2d4c5a88ae109c62d6409a80b10a7a0564a6581c2809f071411183990b1a0d64102837f061618a42c582930716185c0598a730c4e013c0a982ed183230dc6178b1b18461164108819f05fa02c429b95450e9e1d443cf87ff24720da20a9cb5f16da0ab45bd404f8166054c1768715038a088c1cc858d06b208141bf830b0c52162c149838b0c2e05ac31385a90c3e1c0402782ad16e60714111839906b202cc102861706fe18a42c582930b1a0c2c0a9870108b2187c2d4862702d60e2c38a82ed009e19dc1a18ae504225312027c3950ac62b8c5b18b6711ca238c108828b033e033c22c857d0ffa1de43cf87cd0e4e0b741b583652502013c35c86b705fe0f141e181570b0d1c061768b65055a2dc217bc2ed05de281c50482ad85160bf47e682ab055a3c641228e5482a702cc30f86290c4e0714111839906860d64102838b06fe054c38a8617047e0bdc2f4870128f220a441088050f2a1e0c8ff851b0c7e16e4a19478383c60844a2b82fd161d1c066098b0d181e1164a9a42f79822307433b82fd063a1e2c3c6879510464da4136869284a328b451782fd13e2030c0588e7682a71c545ab8b5316a22b8417e867704221c0417b878316aa437c22c91c50afa20043cc93690652054c128470184221c54066845d01562d549a791c52a2e1ff41f49216840b02cc3148589038a088c1cc835904b229cc313858b0f5608145c6870105da2ea45c98b8926c613748b7931707aa2e841e18fa1059a3f62380cc5116be30dc6179363047e13740cb916f07aa1ee462342058c5207143d580b3040a0bcc176822307320d6453986270b1a162c2c4823f0f3a1c046188c3918a64d8c26e819722de0f5462487b982120f0c1228f5a8e03162c2c686290c4e0714111839906b21eac10280b305e60bb411f879d0686187c3dc837d10821c44acd8c21186a305c18e83910d6a15a433b87008f73162c2c686290c4e0714111839906b21eac10280b305e60bb411f879d068629cc1c787b90bd21f8c9b1851b032e45bca6081090c1a09147a647e38e22088c1cc835906861c1430f8c35182e15a41c986770d26208441187610f1a1acc18e8c4b05f6533c1bc940d052a0264417818102011ee66168b1109c630a405881352b311e761cc83430e0a187ca4d8a3b146228fc5168a330bd21c441c986770ad21a4c410882326da1d843c68a2f0d660c841be8a3913e2533c09a8379146a0a5405085432a09081631481c501661eac111839906b229cc313861f0f7208141be879d17562104ac2479d8b160bbc2c4825906861e743f186770c1e20f4420d21d26c520f63888b790d6a20f436a47e396d657545b4479d8e220e545068a07141215a433b828b0d6a0bf49a14205838a02cc3d587b90c52088c1cc8a730c4e1624102879d17562e5457a958526c645bc26e84e3031e0f545d187e31739081605981c50f561ee417786290b12088c1cc835904b20d0c53986270b161c444208849040a19dcace8af115d2114c5b44bd5878605549ce4b69a6c645bc7c2420596d6138c10248498e220bbc50389ed0cee508a420cb871ad62b9c9b1916f09c6065c0c793171702042409a82452a651ee6314822307320d64313861f16ae2d445b085690cee1c443dc8ae106fa2d4c35a936d0c1e53d23dcc35916a219dc1a187b88fc70f0c2e747b9ab3a2d823d5c0b3038a088c1cc835914e6189c31487ab0f720bb460c8c55186e30bc38984590c1e1f8c29a8b1b06fa308c35a82fd26ce497c41881e110911f8e22c87132ad91ee631481c514e602cc3d5822307320d64313858d0b162e4c5af8bad16da2e2406784590f722bcc1be829306162dec14582fd1f951ee638984590c3e1c2429c8211103e1f4c40083c107861f8c5d0815f09a613642338b9b026a126a3d5c0b30f720bb438a8573038a088c1cc83590686189c31487ab06fa21046188fd1183630942f4867728f20bf48e2882103c62afe3ca945690831eac1be87b901660bb438a81c504460e641ac83430c52187c55f85e910821a6a55fc7150ac6304460e95a32b25249e33b81a68f5702cc3dc82ed0e2a15cc0e2822307320d641a186270c521eac6188fd118362afc58e47ab81661ee41768715038a088c1cc83590686189c3148b690f552106a9088228f5730446098b0d08b21eaa3eac5350ae91ee605981c504460e641a1835910820bbc38a85630c4e162c382861f124e1f543dc837d17aa2dbc5be867728122e9c0c2854b105e101ca824bd58e2a2f545b4c67716d12f5638a95d5252d1ee63ea81c504460e641a1835910821c542b980b30c4e187c3dc867717aa) (ReplayFast.packedGroup 6 0x13c0a2947b0cd6126c98b87e79d9e47cc1238b6329523b2a24dc20b071e19aca3d9123068618a4382870906be2b145428a6b041a1c4429f93b512423014182865708ce126c3f387590e963042602c6250c4618a402782511f124702280c3fb03461aec895850108ce0beca244bf38a9244d2490c3ab074e4f844904bdba29e436c01b8108851f0cf419d816504b5082e314804f0e0a0a3c546888d111e2a7c54e862723821c5454a820b07160dfc5348a910422067ca808a970a6e11542bd87fd0f9a4ac49578a9b12570fe42a4884084170a3c5508627152a2a7454f820b290a0d0c29a845524090a3e1059485068618a41478bbf18120e543138563042a2fc4067892b17a2053c5f98c0d07160dfc584952517b52fce147820b290a0d0c604892b17a2053c56e8bf90e2608543148bbf0e0a187c3168b0906fa2f6c17e86b525ea44cc5ff87fd28a247fc2908c0495bb1c4c56e492b8c520a3c5df862717e2033c60482150ac6013c3128623072a082c113948506861c24495838b06fe2c245ed812d033e47cc5f98bcd17fd24ae147820b290a302410a8343181a18b4584837d17b61ad4a7f462d8e2604b4651428f841652141a186290c5a2ef4313839517de15a4067892b179e053c147838b06fe2c1c5ec820d033e0bf4a79873e851f2ef41ca94850686189c6058711179e19dc0a7861f051e0df4ad38b06944b080c083492b8c5218b45de862717de033c2b4804f125624a48e083950c4a188c10594850686089c384931723e630045ec8a2507162c1c106812d033e2fcc5fe8bcd82a24b725b1cec304c23b2a512c20b290a18b43138bef0ad2013c4958929238218a45de83950c4a188c11383430c3e1c24605871109e628941be8bd90d6a47cc5f9824b17f928966058711160e0e3c106812d060a4ed45fe892782d211e43c9c34129a64f82316c62d0c4e553a316c20b0c5a521438a83430e0a249c3c9838b06fa2f323c9d4c90f2614dc57c49278e2a187c512838b06fa249a512c21528f6524c0a78bc916c62be2316c20b290a0d0c3168a250716189ca4283432b723742125c6750495300e1018104944b1adc5124c018e0a1c241828e7706812fce0b483410fc64f841ec911500ba041a5e0d4cf226928963138c8c8f57306ca4246b78e2a3062316c20b290a0d0c31286270c460854ac787ff0ea21ff43e6804f0e2a18a430f87ab0d6e0e2c27995b917822fcc5a78a2525021c1c1e0862d1801289649889330b4d1ade10594850686189c10a958f0ffa1f3438a8629009e187c56f8af715fe22cc4588707019e10f48e08b0307821adc9f047aba90a0d0c29b8c02841718a4abc86290cf213cc7ac839903ee07d41058715009e1c1430f8709144a276c446888f0c46189c31291c1152a117497f857d0f560fe43fe83490f3e2a3c19e82fb0fc60c1428c8a9122562a6a3d5c627152a11743148a8d019618943118399043a29a40fb81f504161c542b1804f0e0a187c38492ff0afa3e141fc87fd15420dfc548819f1e9a2a3c19e92d50fc61aec3d54a25873208740fa8715009e0d5431186251eb627bc128812d144a304a7adc399041607d410e86250c4e188c1aa81f70e2a013c382861f0e123e147c38f5b06fe2bfc57d845d25fe563ca6483f90ffa2be43cf833d05f61f8c895851916093e1e5858bf308ba558a7c2c7150e0a187c3688f1915fe117497f920507f2146ca829332944b146c2918a249eb33e143148f5107160d0cadc8f589f0b3e147c34fa1920e0bc446e4f89a8c624127c3c6291ea13e163148ac518371c5460d4f5b8166558a7acc62914d53d5e29f8f58950b2a145db4f51aaf629da78cc7111e313d3617e88010ffa1e643cf9369059a0d9278cc211181d3b160cf916695bb0854099853115b939de0fe83789cab19743784bcd842a15f4a648801179a2094a28942717952f365e98bc3179a1ad429092f8999f1e7c97e4ca38a72304a624c03b0281306e1a18c19825a305e29b8c12924f08544938bfb182e2f4a493c56325f62f244938bd6982f053c33b88e4982708348ff88010ffe1d143a88c11a9fa05ca607c53921f9300e10a812d037e07a47aa4beb8d6a20c436b47f58fea203a5d0d35704112da61ec93e096cf2d3c1c58ade96c7085409687010a6646ec0f491c8944b44d451240b78c5e02da5a9c57d2b0220025a8c533025e15dc8f7817091c705a447193e0961f003400d80c495c711f4a274abf8902513a496c135015a38ba48dc1552921239609993b291c719541a0484988fa195a420c47d0a2120f601d8142905f51a4a3c47e384760eac32a85a68fab0c2432b47b98a3230123d5c51915351e76496892f0b4d1e2e494892b0b4d1e0e48d891d0b4d1dbe019808485ff19ec0aa87050e121fb43cc82fe8e0f19d40a882150afa4a4440082850e0d1c0610a812f23e246ea35ccf5707c63d3a35bc47909e51a6e09995028c5b11e49f043c5829e0d0c38287090d52136c0bc8be30e8219ec1e24587a8f62a5c09a8a68878b1e543f482ff898a4bac23382fb0cad0bde34d86f50d2d0ab6376866a84a3218442f85a6840b517c140933c838b3f8c66741578e261f520a9c7150a5e1dba059c5730c59013e0e286270c5216342c58a7304460e641ac80b3040a185c1c5837f05260c2c027815702a60bb46288c191636)) (q (ReplayFast.packedGroup 6 0x52141ad8a990f8a2a3a086d4850686069c1ad85730c4e069c314804f2a9e15cc128810d029e0e4c10a85630c4a189c311861f0696093c2618bdf0936033c32d84d717c60bfc3e888010e7e10ec2bb819b0a3613e489a8be48987053c03995148937245448985a6869715cc1288bb300e6126a086c62724462f145e3807309ae4ca40868bca84a3189c30f8b41167a1fec26b8b46849702cc3138623034e18a4382861f04962a3453b8a95152e2a4c0678c8f08b252141ad8aa106862a3c3898531049e15d440087fd0ffe1e643bc881105ba1b5c14486f90d6a1acc1938a9115360bec55e424b8166521402781a7048e18a4312824b04b20d0c31386ab04a20d2c2b9954f1f59126e2b98baf2b9254e21a5c2152b7a2cf4099814f1eaa2b742998b6684a32d145db8bed17c22f24127807308b2053c94895132659092e1ad81a68167189c0d38629016619e412884e11ea25294891835b0f720d0c542813302f21d043f484db1cee19ec48d869716860bc45da40b38c523d4431381a70c3e15cc05987b9029e092c542825109ae39dc3fd867b28960d2c3a087950fd20cac939824f1769092e31487b9029e08543138251294a2ab41258b5106864624562425189362eca125c215294a2ab44888b5114d60e2c56240b38c523d4410a82510c4a189c31181a7009e1c24853835b051e07dc10e87e3060a192c19f8ac5071e1ab4a69812d0c6a4f84a198e770a360544059959106a23d52105cdc704ee3c3a0b8c3c302a24a043e887450f821fb40b883f3092a130a0d3c24b0416069c26c8bff0c4e2fc43148bbf04460e641a18359169a2f44127867b02aa4d343cd87ef29222fa2556c46515591f7e08491fb1bf51f16067845929b1092e0d3820b09c6092a24dca1d05e22d02125c6290416088c1cc83590c4a0964313804f048e069c30f84d9032e17d41ea849b0f8a1f7c12587fb96962cec5a195bd2b2d1f7e5a38bb91e2617a41278dca8f8b2f1c59e8bcb07863c4c2f48e0889372f145d98b41049e3c4c6e582791b45092e78985e92b8a36da0d3c24b034e082c5f486250c52013c89195790bea18fc26e8197227a126a3c8d4411e360f9ca1f4697943e246c511449dab12552a24dc109259e37ea125c1a70c4a188c02785f504964d8c18fd3c70c7d092e314820b034e448c1a1861f063e0e2c1be8a6b09ba092a18fc6290416069c89183590f7219dc312804f0bea0964123849b04a20d0c2b98ac5063e1a5ca5f8a6b06fe1e4424e82f10bd2287218fc6290416069c891813506b21ee41a187050e1220a441187e50f1a056418f8c6f05f60dfc3358a6b0cae14fca7d47b9975e2cf41788a1889372edc5a28be11792093c78985e9032e372a21fc21708ba15f20d3c6250c4e082c314804f04460e641ac8259048e069c6048bf1177e2d34111839906b22f44127843f16120e2c3358f1504ee488221fcbf9042204d421f837f2a9211645f4443f8cd61f120d3c20b04460e643dc838b06fa126c1ac83430c4e187c21f8bef179e302c5ec85690cee1c440d3443f8416088c1cc86290c460df41c5866b0c4a0d6412c81970686189c30f87150ff62abc3ef8b4f17a62f7433b824f087d1f7e38a85630a6243bc0848dd503ba09ac7db47b98416126c02782230732091c314862506b209641ac83430f722c1c57b8adf15f21c5412786770d2a20843ca936906562bec0f1837f0fbe2c2a3dcc359068604d43dc837f157e2ef45a58bcf17b2093c0ac92e726d12afe38a91bb2a0220040cf8825291a2f0a3dcc135068619ac3dc8b4b0f8b063c5b147b98e2a46ec2998dd28937088c1cc83590c52187c5fb8bb7168a2f242b18715072a093c33b849b07160df45fd8bd70d6a4bc224dc629176e088c1cc835917922d141278343160208445e486770e2a303c5fd837f17ae10fea3693688417082c21f849b091e189c31286230c522a4c26a83d51ea24d8cae095c2893710fc54b8627152a013c447888d23822a7c105870522460d0c24d838b06fa2a84548853b0e221ad436b8837107620943e2932b09fe2a6454d8547157d126e105843f0936448c9b193d714d22a5c0a281350fcd126e21f8a69152e189c54a804f13b6051409a849b055a115c77c449b93b629a454b8a93076e030c056954c887f082c24d8f590c522efc3138bf10e0a448c5f484d517fe10fc584855126c655e221fc3c302a20d0c106843f0e82555a21fc0cf0ad20e543e687e90e4e10fc261819b03420fe423387b89eb3126c5fc862904163d641c5866b026655e49b181db0fcd3d6624d8bf9161204bc1058629028a55e49b182ad0fcf08ac3148623262e189402787e684971c446378e7707221ad4125449b9eb2126a125c56704953d66027862307163d3630e862518211fd62b484ff0d761fd224dc20b09363744602c54f26a5094602786230c4a09443148fa1180931be50d8c6f176137463128623009e374273bca23168e0bc45dc4dd18c3a3042651c1bf181b49948c8449b8416126ca3d81450c52188c1bf82930c4a08ac891804f0e120d7c1238793181a2b1456f91f316c53036123947b22463034646d36318371bbc608c5f50c7d303654280c318191e4e336864b0c9213bc0b48792981b3b3c7618c0d059a3b2c19692611b42559c13b8a02981b24b450b449b841608ac31286230c52) (ReplayFast.packedGroup 6 0x694a4282270c4618a4059804f021a4d8c98b851b27ae37441c5837f0df215140a28bdb0e02555458a47018c4e02cc3808c33187a307c6f5952c8e03554c05946f98a9e4d8a1dec47d21e20ef21e2c1f7180506961e281a501660bbc17689d8878b18a40d280b313ba0bcc53c41a58c5202cc0d283c5171912063389366834b18a40d28b8d016506961c5810d0c520dfc29980b32246030c6028625009e1c240d282ef05da091c1af89ed141e282471987930a7a0a2c3778fe8878b02cc0d282ef05da18a40279585048e188c31285f5010e282c1e2837d0c3a14cc5048e330c1e0a2c8fd8db91fa63faa1e2c7112b4a27b21a5ca3105e62d52128c4d51855069631480b30c4a013c12385f5010e0694179823f296a28c20d2c0b3295a2812086c6f9034a09441bf94850686189c1c5810d0166013c38287090e020f1458f88cd119e2ca45928b210cee0bf48e0872b0f361e5c3f787a112364bf45988b3326d60d2c24087d4878b04b4383819f09e60f14096820d0c4e187c384896312ca316c62c91c10162114c0dd953d0e9e05340a887cd18be4a0423c83c109a51c1e1068627072a315c4be897f18ce053c8e08569019e05cc3a08727033606846348bf309e51c061bf8627071602cc17683950c3e1c245c88af116f215a4067820d025a0a2c0cf80b103761d3c3bc879f05ba0d9417d8727049a05341a046f98c5206941289485021a0d7c38a821506fe14cca4283430c4e0e2c05982ed009e1c1412386b715d22b9445688af0516470437c813315d6197422a857d0ffa1e7c3e687f30a024abc4958aee8df31c5437c81451d6654cc15586eb1d991be63138ae9042a189438484550afa524c3fe81e902a21e7c576836505f6249a128c10d04a20694086838b01660bbc17683550e2a30644f643638ac6520445041a58c5204340d283628cf31acc29681a119450d8e313862301660bb40278705048e2eac5c888fb11fa47041b1837d0a662de4145867905fe18742018ba50c1e3f7233ccb990cd619e21b1cbab0e225694578425181660bbc1768a10834b18a408681a504a20e3c29980b305da013c12395d316fa0a2c1b1866b173a19e67938133055254cc0eb8e6286c7013c31286231202240c2d38627172a02cc38282ff0c3a100c5d38e3307f6147c0ee8fda84a302cc176825086371c5487e425186fa189ca518af4834f08741c741a5821a1eac1aa80b305de013c1288715042a04b46078c1314b2220c442851b0a4647045e08a60821b18a40868627186a069c1c58b19025a02cc1aa820d009e252c31286231292169c382870906fe091c5ae8533184208fc0cf81a50cba02c40dd87530e9e1e3c3cf87f30636140417d8849189506960a28eb32a660a843758ec0821b069c1c5862906c6189c1aa8b13021a2c3422a94c8821b069c1c5862906c6189c5898355009e22dc3128623116a169c38a86d101661c2433c837f048e2b84299810d08aa1c1c58b847927c2562c2fa91151cad0436570823f044e0d5445a8215162a051409981a52a66053408685308cf30e2c37c43bd880e14421b1c3550d6d069e0278629034e188c1b1894b0c4a25242d38627186a2c6462980b30e0a091c5ae823f09e60bfc30e84031896183c1fd8f6286c718a40d386250c4e188c059804f0e0a091c279836312a6254461c8b1d16c2169c1be823f05fe18742018533189e38cc28f83fb03ba3d7a1b1c6272b6d069e0d39485036e0d0c31480b3009e0e3c1de820d06c50ef61de8c528a6347cc1a043638e2a094433c8f1912a625448e0812d1826146c2918363189d069e1aa86290a62069a34bc5392abe4d2a298c0b30d2e1c0410a80b3009e1cfc1be85310e0a1e0c4328863145e470435a82ff25f2148451c47838c4e1c1417988e111be2d5c8e0845d05fe48142908b5a8e7f1be4059469781661a5c380ca3b05e62d7234bc20d01661c54607853196c20bcc51f41a78c5202cc34b853105e628ec0d38a3e8a6314c45ae46f993e20bcc5704697946a0bcc5ac467998861c5460742518e2a0942299c605052514c65ac92fb16c113e60a8867509870d54472449b825a2bca1e2c2fd025a053c10681732a7e1d0c154878d06350ef638895a486c711f49ad434b8cba13ca190c2152b1e20044128715029e4cec41790ac84a31c040f4825085ff152c5714251825e472a125c51b0979069e10a87130a6247fc3ff881110021e3c09992f305560c820b8c45b042601bc0b84175a88a1f8c269410d8c9619bc2d3801f291d02ce0d38a730c4e069c31480b3021a05d4270948506b60d0c5f78bbd16962f9c5e784d7049e2ff49a6867b17aa1e6a0bac10d0166189431381a7009e05d454a8a93153a4d8ca4293d709b61aac54c83d50fbe0f0c1de944320e505d60599485021a02cc3128627034e18a4027835b048e0964128824b05fe0d2c039835b0686189c311817526c61aac18f41758e0a187c5f78bbd179e033c099814f049e05d43a087430ef21e543a882dd064a0a2417d82fd17b20df41bc837f160e066c605820d0a7e06fa1a5cbb717da2fdc5e49363049e4f5c26d83d506c62fd217fc1a717ce2f845e281330d563c4c1e2424b816604345a5824b168909463128623009e1e0c3c5824b82664d8c9eb94990fcd04360598627034e18a430f824b021a2a3454a8a9309ae))) (q (q (ReplayFast.packedGroup 6 0x23e0288231011e1d6a3aec75d1bc630ac6d3475d987a1d747824c3d84fe09947bf4c399bc609f46d34c3780124f72615c27f04ce36f2604cc09200630ac6ed4c09981230ac1ef8ddc981330246ef4c2b87ce0fb47ff4c2784224a2a610d3e109e1306e60d8ddf20420fbc8014c1b98360fac1f88dda9837378c1f690069833283c0de8107287201721d0c04b0741304e6098de31bba0f846ed4c13a6820fa41f78ffe981f13cc274815f09a5302e82a8df507de419a5dfcee707da36725cbc23b177d195632a8b9698130f8c8064c05a01240441f18de4980738cc0594c01881e10848004bff8c0a4c5a3c7cbff0f1e401c1ef900e97ff400c80683e120412ff627995bf09e12fee82e83eb07ca41425fcc00b003203125fbc1a10a4650aa3c7c3e507d63ffa23fc1ad08fd11f623e855e82b31e3c0ac4bf589c605223e1c70d0c0a0a643e1809904112fc6a2b81e906d12fb62a486f097cb085c5f24827a30a048c4138431085a41ea5f4c45510e52f960569228977b0c2400b8bbc97c70bf40f987a726a92f7673e80eb1be92f661fd8e9480d30d5433a815100d12f5e42393e097ab465421f4bd380de05e23cbc15121f24caa395c53f24890116096814f069e0bf40cf80e70e561bec0228796977b0c240088bbc979f00cc05f4bcb904252fa5e4c2c70c7d2f1e33b94be9787085cac74bc18a6e4d925dfcaa100411cde39b857a977b038c5504ba1a79231225cbc12509152e0e842909907c6386a1e7c051079d2d9e01980808fa71c4c3e94b5d842e2d725b0c805087d2d7638a846523892d6e38a8459292d2a6e388856715352d5e17e935484a309446144b538eae070a5a8c39903ee0cfa58ec00527312c6e9e4830e96331c1472a4b178e7e13ba48dc91b08aa117c4c54b0d8e0a1c245cb4ae387c24efa562c3e1287d2afe1a19484957b12f42794aaf8a724b32550c70d023a548a380c20d0e012a6e33a936d10424d8254cc229152b035c08247c3813a29621fac7c307e92a362518514950b176c1ee447f88fe1462540c0d7089511fe28b847f0abd0196069806494d7009c88c4a6186aa3c6252cc605053128e629b928a9467176c1ea4a31934e114c4cc4a258476169c1839276941f07dc512492b825a4c12493c239046a0b2248dc9a508a6265a489c66528652396301840690c7192c8bc443d878610f43e887cd0fda1ff4a0394908fab1c340bac09301220822086c10d044605d43c9c19707310d2e2318455141905d63148793021a05d411180b30c4a189c027870d063e17d48fd834b1bf51ee63868533180e441a3c9c10d02ea013c05986270c4a188c3c984d909ba17d418f82470f720f6400290e121925564154952e8f2717d431f831f04460e641ea8dfb0faa1e4a424ca1108b228323fdc12106de0c223eac4e3076d017602e83d88f730edc6fd4793863e091c1ac84e9031e12c43c8861d21ba0dfc004830886970f541ec815f000a003c02e8f24863f0d2c1778d6a82eb05d402786250c464d8c2fa831e8e0f181414a43bd85fa4baa0e2c18f1e3505d602786250bea18a408680b302ea521469c81970c4a189c02783bd0f260f520bad485032e07143128629290a0d6412c804f048e188c313822101661c14ae58793077a1f5431f8107021207fc0ba80a30fbe0e3c38386ef283a450c3fd85171f5a2e123c9c6250c4e08841d383d9000a003c00980d32b621ee20e2d485032e189c31283d50c5252141a1804f0c4608840598705077a07143ea863f020e04240ff80a30fbe1c1ca0e87930ff7187461391430dde0bb428b8b848fbf0e2c30e47d5970e0bb461647938e2a08445a9470795ce0bb458843bd809e1f7a0e2cb8305da30aa0d2c4591465043608681a50c5202cc02786250c46089ca4281c526c647cc98b835f077a1c1c8e08c0118361e4c1c7470791220bb444443bd91260bb444541c5816618a408681a5009e561c12383bd06fe14cc1bf838b0c4e1c1c11386250e0a1c3438491f3038a1f5487f8fad14f2299c53e853705163f7a1dec0b30c52043431395870e0e013c12386230c3a0ef41be853303891c1e7ea82ed08aa2a021dec1a5016604343149485077a561c1af86230c4a52141a1822723e64c5c059804f071e300438382ed1122224c2d3470794ce3c6454543bd95620bb454441bd83ea4b2a086c0b3077a0bb40d28629009e189c311810d037a0e2c1be8bad0a661e4ca518ba8837b043431380b3077a0bb40d2804f0ff62bcc5c9812d0e0e1be41bf8ba916f602c429b952d08aa0a2c0cf874f037a1e7cad4482f8c4618723fdc7fb028a043431280b3077a0bb40278af3173617d45c4863f0dde0edc77247fb8cd6051408686230c4a02cc1de82ed0c52013c5798bad173617d412395691df905d631186250c4e1c1438481ff0406034c0ba83788fcf005c0a147d58dde0712086cdd10c4a06940278c8d02191ee6313870d0e1247040b0936b17411eae256849f28911e4e9b181dd17b618747194783842a0d5418d4701825a19e2280c7110a6a47fa1dec1a50c5202cc02787050c4e188c380894f129a30dc8e08dd107160dfc58d8c23041a04b40cf80b103761d3c3a8879f0fe61ffc3c18c410cba1404626854907791e0e106853d09fe31343c18c510f1b15149b1478388aa15da39fc55126c51c1e3118f4c8e03) (ReplayFast.packedGroup 6 0x79c0f886f717f64b3c26e8115132231e45618d3f22ae11041aa93b3025e2c8c31b9253099f16e433343d38c5e0f4422741158c4e04520e5cd2d07d60f946874115a59e137424792cb17f60ee42b0844f03964e1468f8d4f07da04520e5c44f099a1584387860707a64b3c26e83eb07e2346465981cb2446133a0e5c57f0452346c0408493006a337208accb9092a12446718d57006a15fc26781150396050a967c48f25962fec27983b92596158c2b289c302be488422783d11a7e13341d485610e1e181c966c5a71a1b16e431b4bfb877215942b186a909be136c3528ad913862fec22783d11a7e18da684cd0d07d634225fdcc7708824e3c9f08bfb068e3182965c3b925731584958c62720a14a5e91090509a7f0ea42df8d3e9a770ee42df85c5252234ec2058d228d0b1b1438790e90d0a10042d35291881e108468841ad835a0082945c1ff0886146252fc46114bd4a269ba810894bb035c52e52818892112c384927f8406134a93cc1ff0a3149ce3608518a433112422587052431144e28885130e0a4b8a933d1c127dd49960d9927e99fb15a42b189a5134615848e0870e932b2654230887c99ef112487484c907a207fc3628518961b2c3422446c58d8a1b242d34cf599ee33d41668cfca48b465431e5239844a1602696cd2d07be347a638cc7108c2295a914c5611f4d488e04f8408a4431c2422084d2a43b13248ab44cf899e110c1044c7f8ad215942b18c8709aa31fa90bc3ed19711f9e00387e69ad3175434285a69acb189c3874d5f98ee29762308a5c890b132424f850328ba166c2424ccb884a10a4870803f1995354e01f8097017d34fe2ff85a699a3109c6684d2f8bfe4f1a693c5690ace158c89d8c8499df10846ad4ce781ae335631390e8997b025c01043b98772485c69343b9877215841f683eb07be108c20f8421081632f46b28d2f19aa357c6b48d3f0bae51cc220939127d644da1dcc3b919ce15942b392171a4e00bc211841f0842102c66a8d5f1ad234fc2ff93951aa6044424a846f0e461ecc1da85b5234e33ba90bd2170b8235a4214842519aa4a3c6af5217876e47ec2558cd5084e357a905c091012e43a21e3c5690ace0f1a8f8d20b0965472e247920e896715942b3811108dd0ee68e58d270772472c2598d26a3df01341e443bf89660efa8e5c423083e10842058cd51abe35a469f803b03b20b1c91651198b6a4f6a3d8c027018a02fc14d80e52231094e2e6804b0f5e1ec486f8252a39315149a951bb8cb2197c05b4fdd8d061c3a7d8c61524f13a0e91d8fb11fba444c86b914528a63a0c300861ca2c3018c8b051958be617c42d351858c4e16040fc844ea2f3013c86b516780124f628acc00b003203023aac59d0b1e18720b7c213025a02b40e187530eaa1d140b3816f03de03ca35cd1592a621ae28b1d2ad281545862f183d8a2b336dc6d683e11b5d45061ba930ca0f718a4879907b05cd44f62c9858b0be944ce956830a94db2b9c0368a6ca20f52f487950fd801e036487cc25d21e5426608b9099080d43be0368f1a8c9b1944326870ea1a31a14387865109a54326163947ca13f170486e509981b20ba2841ce9d1d56104c746507b81b20a5a15ac2b50295417e8ce85d700ba018c879505d8bb20972338c6b5254219c48c8500fa01e444a829c6ab2425403e314900f0c79414632386450e1d404633484e10cdd403e89186290b6e4d4c35591c328060b9a7ffc6a705593fae10780ab03813f8e2e3866e9fc31b0c1bc42db819e0b6a7eed23b25a63ec27ecc621049e20727eac61b0c7d19f633f867d0b4d3f4e15d923a9fa3080c2274fcd84264c0a7e5c21b01ae04147e580d728ce189c874863b0c7a44dc2eb939321b13f2e06b946e9f8b189c06b90d70c764f4c8744fb181aa50ba787c5bb21c13b067608f0f04fa09c47824fad87aa28cc7d3c5df0e1d3e868b5870e9f1f29c4175863314653e2613082751f1d3e1e005801301053e16801901f092e3b4a7bfc59500b93b067fc8ec11e550ee602183b89ec7181c2014f5f8e0a18e27adc7050c753d662f985f122913d5613b8f4c97f741745fd905907be417a3f5c51d0fd539567198e5491c71a344714f518c424a027a6c5b326610bfe36282fe9e4b1b04ad74f138d1a5472241c5e329a5058e0b1848286030e8c1804e8380663a0a787cf7f04c63cca773c1050f1e035ca2245dd8bba53b2760c2671ee93a0e92980c49d03420c704ce09084210a42078e829cfb3a0473e8421085239ea73ece7d085e4152740d06920b6108c7404e9b881e414a74ac42d083e39f273bc0090022021272bc41f081a400272ad0d118d23f141518e729c7b00e4a6d4e0f8c06100a704ce090822108c83d4e099d16102c74d4ca39f5a328a6f5c00b002602126eec059288937560c082089ba700e49c54dd18b824dd26e5c5db088244526e3c057046136e629585371925368e71f840b1c7935ae8b182309a73109c216900299473cbc81082671ef5323e114915896ef06840cf8b76991b177412c4c4b819e4b723aecc4b0eb931be6ec8ff904e63dd2634d0d1054a3f12633cb3d169629dc8568b4c98bf3ebc8a08e1898af3fe47fa83ef1bb1314e0398176989f0fbc1f1909e989b43c49e04c4b9e26571ca684c3d84f636f2615d13f08161084707475b88163e9a118c5dd04b5)) (q (ReplayFast.packedGroup 6 0xf4c352921287a702dc0af821b0ac615a46368cdd222a16542b38c85099a07042b28c8707720f4c33386c119f90f4e0af80b70436158c2b48c6d22c2159c64283b90d52137c7898d09159a0d1c62d421b87a612c41dc415f8ad2158c05b84410772086c0af81c10ace321426c84df0cd911062b180b70ad231b42b38c8507721bfc0f381f10dee2b342208c8b09e612c49518ac319de316a220c563016e15a4636821b165207042b38c850772135c3528c81039604bc9bc90e10086337c1f38ca482bf158c2b48b290ace32142b28c870c8e192432293e109a6316c0fe815f0a2a2b342568c81181e04bc35491df09a1086e22085690ac602dc2b28c870436152c640854d038226944d18567190a0ee42b08a4718da0ebc222859b0d92199c26f9266888b02dc222914301764a4430e8d22888b02dc2228cc11a46104430e8d11231e026c2034445885210846604441816e15a42b28563190e086c2a583d3a71e0ee210dc3d303820ee49dd83b907a612ec2b48563016e159464381ab0436077a1e9c3b9016e15a42b28563190e297c0d581c1134a268c4c883d10b260f4a10dc21b148d0f4e3758669238249121e8c6c51a7e145a112d2e10dad07061dc85b90b8a162405b85690ac631b40e5911519b9045693f844e816f0ee495c83d10382089408a83b90ac6110422284ad1362111c05b8cf70802169c3448d1907a5111e1dc85bf0b7244ea222c3ab07520e9c586444187a2089408a83b90aca158c2568c9287a3070411283b90aca15842b18445138612dc22383d10882414468744478aca04542b18225088a324c0e083b90dfe079c0f886f725463184223865b09b2327c63b8ad9069212c4561951e888f089422285650ac6130c4e189c5016e111c22744c3877215942b185c50b72072c63b44b789860ee42b084b70c8a359225bc225088a34ec2b185651386271405b8563088a08942b284b6898708942b18565088a1c1425bd0e9088f297463b44458382111428984c9243111160e08225088e07fc2228d190e06132c28a44478802070411283b90ac60f4c22387030e0a191c36084b7001608e411b8591132a274486e923b1646252430e918f119a150467a44b787520ee42d38d3f0b8a2c8a223c5610772070425b83d308020ea426184470b4e17144c84447844a04542b18446898715841dc81c1096e0f4c11281150ac634fc223c447136112de324851503fa4a5a223c1c10ac211dc28a81fd24422fea0e0c225022a0ee42b285670ac6325c4de89bb192207042238c9d0cba1b0433280b725ca10042d384b72452113a25bc5630ace089408a8c910772111c64e8565192e070436081ff1519111e0e08115044a158c2b38c910aca325c1dc8447166226f44dd862709860bfc0d584b70da219a42f8863c896f1b142d384010a2d111e1dc862709861b4411285630ace26ec4de81b70d22111c334838f0c7618f42f88fb0888f158c2b383b9044a159464b86d10c4e1a4426181c1137626f49239125080219f433441c18772089408a85630ace32442b28c970a92152c31386911662327425b851b13761bec0f681e70dee1b5c41d875726ca070452d842308521044a3391271a4634442eb8d3e844b0ee49a984ad044a04542b3844714ae035c1149467224e175c9c88106888f159c08a822501ca31c2112d353077212b49a983b909b60ab208ac447022a1f94347848f0c5e160411284ee8c5f18bc1dc86e921e9297e3238649289d1f963f2862f888e1a3c31747e5822a123c2b285630ace325c36083b90dda1bac3f289910b8a431c6658cd11ab51f96aa186490a25111e08a848f07721bec2b2856103da079c37b85670ac6111c64b89bd1376326c3f28b31026a3d5c64e86c12376196432f86ed14be550a3f2c5630ace111c08a8c9b0772123c2b08565192e26f44dd8c790fca4ac43374c798d8246ec32f8f2514bf100488e870e8fcb0ee42df85b91a4d1a462b0905089a30d1c66d4499a5b24d92223c115091e0ee42b08499088e13bc91c8627224e41442dc85450ccd126608a85650ace3264223cce3077104562b2811501ae1344223849909b6297c63c44998aca158c6af44478ac61594268844718ee134408a84470931130e2df8d0c893315942b18a5c888f123c1dc938f088e04540fc85810a36137426880df01ae080c1dc86ff0dee449c2f3869110521f942618ac309320f7c0438cb48933126465984670102134c940800b0c8a1a24687cd3f21e92b0e1f683e71a1d130e37f856503ce07c437b84c31585111e08a81f90b021a3c24783b90ac2111c26690510e1e4ebc36f8d0d0ccd337666e92171a3d134608a81f9091e0ee426884db0b02151433544d1822a189c68c84cb0c4e045468c84d1089210041d486890d021c0c2b083b920a2035c0ff848f0a2a4ebc1dc8563132a4b32268c70309a24a2a68cc0d7040615843878d19074e0f442218563132a34ec3624d1989a614342244cdd87d60fc46594115822a337436085610c4e2fee9f4844e93232fec4c84cef869e547a66ec3b919ba338e352912699bb0ee4247938f0c4e045466a848f0772158422784cd164616fc828866696472fec591453f8a7e4b643954bfb883e10946914b238ac21c3c283899199de346a317c48f0aff19ac1dc411599aa48741dc848f25960f4c9c786ff0aca) (q (ReplayFast.packedGroup 6 0xac44f1846306550d9654182b113c6403c5548ac1052229bc03882f1010e0d9454b80ab018635ca1b2c2b105ae2b54115808713c6403c55482f1158201c42b59123214e0dec55b8abb049e0bf46de8dd7191a458a195c29114de0e241bd8ad724022aea16bca830562278c1488a6f05ae2a5c0559397201e2aa417780c313c62b0404380711ae50c9e17780cb01ed0c9613782730d310b7622e881e85af0a44537838906f62b5c55d819f0d6a1c441488a6f0562278c10782d705ab02b411242b388c62f92158c2dd15aa0ac454b838915ae0b5c541948506f60d0c55d86b5232220dc412832505ed0ac616a828924760b54554828b15760dfc56b82b10c1e0dfc56b82d705ba2b54388829114de1b7441c8777056608fc54142dd85ba2b5c1c48a9705aa0a2491d837f15520a2c55d42dd95060b541448227052229bc16b82dd152e0dec853839915762adc1a1819f0d6a0bf41b487a30f3e1e64418923b1552093c19386f50dad0b761488a6f0da22a0c16a8289044e0a6c11f923b0562429c5548ab7049e3f1456482db06561dea159c0b10c1e0aca16ac22705aa429c16e866b09022a5c1b28aa915060bb411f8f3722360914084448185ba2b5c16b82d5044e0a44537837b214e2aec3388ad486cb0b7456b82d705aa089c1488a6f214e2b54335867115760dec5418a97047e2b5c16b829106ca3db4807855e85bb0b5416e8227214e403c2794365a236091488f42dd85aa089c8538a8315aa0b74192c5e915810b765418389152e0b7411f8aa905da0dfc2998f1702963f0a16eca8307122a5c55482ed06fe08fc16e93f70c260a4c78b42dd8c72052c78b913d05250b561488a6f156e0b5456b948506fe0d0c55d819f05fa0b741b242d78522150453742d5864a2a5c541823f15060c9454b82d7156e089c16a8aa9049e0d9c7b98f0517fe4fdc31d4367991a465c31e432b8162183c3ba4325a90a0d0c55b829114de0dec55d92a105fa0b763d187a50f321dfc54182dd05aa2aa216ec24f064a0c9c0f786fd05b90b5e15882d58c520354175863d242a451a158caa905da2a0a148c21d07162b5c1488ad5070e0e64853837d15062a5c1a18ab715760bf435a82d515520ac417989e3201e48ec56982890c1e14d4389848085630e2c56b829115aa08745418387152e0e641a190a7156e0df455d82fd05aa2aa411f82b105120b5c97e8ad10ada18a417482e701ba09748b18589048e3ca216bc2b105120a4456a837d157608748538ab705fa0e641a187a7100a0e2c56b8a83070e2a5c16a8aa9033a2b24807923b15a6278c389843e85630e2c56b829115aa08745418387152e429c55b837d15760bf435a823f06ce1e943bb860f05610b5635a82ed049e0a2c16a83670dfa1e943bf82d6854f16242ca866e85230e1c54b838b15ae1a3c3358a83047e0df455d86b505220bcc17689e31552403c91d8ad305123f1429a95930c1e2b2441884550f3e496c92e42919e6e4fdc0a58815048a40c48f280071cea0a9c1488fc685ab1ad414582d503d607bc1b5934506550b5614586b505aa1df43bd87990f424c2c195426384c609946ec4631987a3dd2027d123009e294c1af404fa6a6294c26d8e7722461aac3548551090e37ac964838714ae087c2b581d103ba0df488d863122fe0c24042800d0c7a51240278ee7204e2e045f0823f1321294e52991228dff1bfc7578e8d08423a92529d3530aa20e1c8fe9253043e0d6c0ee837d14a5297667f85f494a718c41e2810515324b242b58e8119fe294a4c8cf2f132238d252dd00b1cea108c8124a5394ba13bc529805d14b6195632a93e094bb01642778a5327c21954a5d4a5b868235ac7d0926094af076c9a94a538d061a3427749b1884e10947454995932248247ae49918822108c7a546ff8dfe108c3f2c42f21791bfe848842921091a462ff84088cc7167c2c8861c89a31084268465ba0760c5c77546478b5a3dba240c48106cd19162c483da8c632a6496284048c5f18a4387457f8d060cf22b0c5bb242515368e086388a4f005c003814089a30eb44198423083e3aa2266c6a524690d3638a85e9069a093ca3c91c51042078ca8844c38ade15c40f8438d871a133468e803f09a2130a289c027048113462668d1d23f20e32266c571071a15b4266914d1a6d13362058d44871b3584666838d1a6e10446a2438da7ce3574217838d1a39130e386909f0c7112de76d8495208d111e1a482fd0cee1ad45e587950f3e2fc20acc2fd26aa04d40ac87a2888b120c0709160888314e410892f887a7149c41643b983ee0e6210dc6630cb6169a0e5c6310e1d06c68e0863c82bf084491e40b78ace1bdc0f381ed0aca15a437d83b9016e057c0d88c8318fe137456581cb164e4d4c29f86ed1911072e2b481b1016e15940af85671906136c26a81cb077107c62eb83d48397494c33541b183624d4c0af41b182be02dc1dc85690ace150c9c781b109b61a9463581cb27aa33720d8c15f0a8a150c2bf41ad836206b20e0c0331979057e0af81c10ace158c2b480b7190a0ee437f81e703e21bdc6369161043613241e984ad09b2135c5668c8b08823374033951f06860d3c7898c5a888315a42b28563190e4d6c8b08c6d134a268ca3985d70d8a145428881bd20be294c61a93a100de32ac65482cd19590f4e0af81c10772) (ReplayFast.packedGroup 6 0x1c4c39b806d04d609dc4478e3118da1692656c633123224cc2d0858f0b3a165c942900f0f1523e60db801b001a02f41038633201e476447c8cad11f923e68ec81b70036003405e851b11f232b447948f98156083c2c7859d074a0ea422e88f905e639ac734861d082a39ca47cc3a90756240c40f87ff0ea248cc9e188eb24ca23e2672c8a324ca225a671c3a9075625ac932899299bf07ec1c481b71955337690693c29957006c2ce83a907560dfc3738297195649e48f54cd192ca4f844de4ccd874a0ea47404be987f62672103c207201e21fa103c20710b233346688be906f648044354be98c662fa2666c207003616740068861017a333414b8cdd0dde0e3a66ed1e502963952666cccd0ffe081c42c83ab0752499443d837f110a1c4c4504ccd840e216443083ab0752499443d81a11999336e0cf930899a30e244424ccd8ea2146c0589428840f146c1038ca98b3a169451cc38706fa41ea103c21d040e429c440420790ba0d4c1c58c6d110a215410a831a83f728e40fd820718da0e9c1d593e1201e13c2103c867040e07ec4408677201e21fc38a863310e615a42d0801f074e0ea41c58a9310b221ec291948f06fe21ac17e9409207a10e48204207910a07ec440900f10fe168400f858f001a0ea41d5820724ca0dec1be887b19522164186866921b6084433c8f6d062e412a103c867088e21aa0fdc6290b42163c00d859d001a29cc0fd8ccd10ba46bc2d2824921e644143ae81ff040e1a84977915d16460dd41c486ce999b07ec00a8597073207e487c41fb8c52168400f859d06b61a0c85381f503ee07e40fd92ef0afe47ac387948f06da1b3a660ca7310a928e66608a38999747642d0858f0b3a0e942cb83a70f3a23fc4cc86b9847e1ae2660c387071632f62c7801b0b3a0034060861d190128e600d800d017e28e265ac8f90a4623f2659c8b927c2231a51ccc8114722a4c30d86e506fe32ae00f8015003616742cb907b052e06d412e91eb03f2081c1018399066a4772549c3a907564ffa51cc60d0c66163c2ce861d06f618a48078cb3057a28e48f588d503fe4bbc6554a39841e18cc6598a93130e25fc9978a3912f6066c9774cb388c6115c4d24a938c6632cc4d289ab0d6a2a4a659c19f015a083c1d48a3913a6150464d86b51d2e1d3c1fd879f138a490c9774a39815a083c51c4cad847e4c4a655c8cf1196085c9974ca9995214b429c89c49953233c29088ca993f3aac70f80eb2055326e05692329933075c25e4c97826a3d5a649c547190918ce31983a707520384228444b874e0ea42254c8b8c4e1122644c703181d321e24984911b2132160d592ee990714ec29289ca99030e941d48826935b4afc94182d892bb25749f089ac98ff0d6c341833d03ee429a63cc5890b2a17c42a64c71833e084438a88a110021ff43ff88250f3e1d4489581bf062a4caa636c22306b20e62635c6e30e1d318611390a68d0b1a141958086891719342454377a99e0ddc8b54c5b8c7618f461ec5d7239930d61af948497ff0d648df434d8cee0d320afc19f0a6e02c40af4bfb95ce48045b84bf196e2111c5c54be586f60a625f0c19715091a165eb86850c790fd62f483f49657147c29b852f16551a1634285d717ae435c2fa4a938a72084492e492b97562de457882fd041a15044954a85950a53a454945058a0a1b3a55dcbe104c22aea5f0ce4f04f238c25cec5350a5e2e721f9c3af07e51a1668283a717ae18f486b863b0bae51cc9c880d719ce137c2ff93231bd61a142044bd78c4e37722fdc5fb0bfa1c3a569c5b515a52f2e2fd860124812ca6210840f1e952c9e2c593a8964745043874b0d8cf60544887927095b310548304ad78c92122a56ac6590cbe169a569c031250e0ed206cc0d9013e0822568c2cd1cb92b3623f855a959712e4a4c4a6f8c0229ba564c2bd26312b0e5618f0b04da3d3a561c27904c23e5a560cac104f209847d24ac19ec209b47864abb84da390255bc45717212a5e06b80d1080d2a4e5428f0904da3d12546c10d0c792a1613c8f8895071c2431e4a6f9ab20a4c04c82ea94bf0544887935c94a7189c5424991816618e241cc8391322280c03989da932301c40378a7690732d0450e806d15251f2634687c88f4b3fcc18b8ed68cb7196c7a9467185fa4bf49a292ea88d701341d187190e2e11ac9c044a7894e19c237ec42f0dfa10a481c477f8c0e141c204477d8be619f23bbc25d232e016c17446fda8021dd425886fc8eeb12aca0046fd8862412a36cc5bb19c919c6324866f8a06122a2c6cbd7220512062c5859b0cdd0d9613f91168657088c3c942d78ade4aca158c5950b1a17d20f2c5350db103ee1b7831081eb03d40f280fa85230b5c15889e315060cac54b82f3052229bc055836515a62b5c29c80c30abe39ba16bc4810562278c541832b152e0bcc1488a6f01560b5c56a86fd0ce21dd412282470c2e171c756828704e6399c72391e506b647823bac2b113c62a0c1958a97047e0bcc148920314dd1bf61958a97150608fc15889e3052229bc88d86fd00fe003c05e93128dfb0ac44f1829114de0cac54b8a8300664c4a338c32b152e2a0c11f82910562278c1798a6f015619c41228d728ce30ac44f18a8306562a5c1798da689030ac44f18a8306562a5c1798ac1010e01c40a58369847e369a195c36515a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249448787110aca111c0d1890b1242475c33a932b10421e7c9b6836b059e0b4c7c14c99874a0eac0ee8c988a0308542804cdf8b1e165c2fa4cd199a205542c7800d21b61684334801f002a165c1d384af22ca0d640cb825f061a17d43ae956f11dd334611185a10b1e19a41cc83a50756063c25e4cbb827a12f2659c1bf13152d7622c81bf13552d6e33a83a707522d6c5ae89ab15022212656c3a70752424a655c54b190932a61d383ab0cea19dc66846939102269c065869298d3159c2b289b88e7f06fc1d383a90e7e4d8c46188bf0a86135422988cb2126231a46ec0cd019623725f2c3a9075633925f1c58f0b3a0e941d4861d161e3a024adc3a70756256c9f0899e979b15cc2784681874e0eac0a8814f0d012f1e33b868096af0e9c1d588f727c2239a52fc3a7075619d433b8cb292c326e49f089609473112444e498d81ae11424bbc6b50d6625ea4a2c2611b8525061ca8155129523e61e18f5091eb2714932897e91d72f9416448dd934a18cc4a54897931a154445f483782aa2512415c3a728ce02b443f480987f644c23d4c155126d1e9e4c19265138d1e96106930484030804387433b8d060cea3cdc155128111d62b3856508e91d66178815512791d3e47b83c311e51d362da82408d2718cc4a7468192d24f844e045a58c1a31a22bcca851d810e4e1c98395126d151628f8c62887349fc228420787520eac93941bf874e0ea4645415582aa06fc10342898c523a0a103c00d051200541038085223d0da645e831b91aa111c45c42079fa6081a144c207002a165c636825d28e2521415d8197223d081e31480d505d600542cb825d18da035431482eb001a1cf4587911e83f7151454941bf82aa0e1c00d859d06fa0a5c91d415583f605540df8323040e32a44574207802a16742cb825d147200542cb825d21e607e41cc858f001a092480785a1003e0c3410386331186233c22e8289110e46bc1af814100da1d743538f1a8513403c46781f907320d0c28d8a7311a2481446a8389195506fe0aa81fb0b1e006c2ce800d037e0c6c144918903ba0df41c3829721b610e41b444f9866a09721b4c90b06b2223a18dc1bf07160a264438c6d117106fe103816b037e0c6c8d7836909f20d6c14444f9871622bc03683510dda37e21b4c38b11a10c6e0df82070426146c1d383ab05124f841c588c7115e0d540a8806d02ee1d144008579201e233a144c38b117106fe10386330b42163c00681bf21b60a24347866906360da221cc61d1ca90c6e1aa868f0b1e003486d816b235e0c6c48588e706be01b411f8daa86371c441aa82130a360e9c1d593e1087201b445788f709f20c6c47a855111f910e62c7800d21b6168400f83a7075232ec7088e0b1b7608bc21c823f115e076c1be869288730e6c48c8921087210dc034436986aa084c0b58633074e0ea41d589ab126625a406693e1138246bc481815100da08fc179817714be36c43a38437246d0a260df816b040e46bc144806d23660da44574289851222bc47f836991ce087485342898b1e003486d835105120bcc1b442898b1e003486d85a1003e22cc485892f06b636ac0ed837d1b1e0c3c18b8de8837f0dec0df8387117906fe2d0801f06f60c3c0df8c7f05120b761c388d0851306fc1d383ab27c20a241c388d485130d5428d86b50e22464441b8825070e4cac46341bf870e22e20aac1fb040e146c31985a1003e00341d383ab036e083c66f85a506f605540b58289061e050416e874d12b6255c2b480cd025a0e440cf86b5037e1d3c3ab8727107605340a8919112be259c34084d28e9b168400f830f02d6083c319858f074e0eac9f08c7f235e19a43a6806d236623cc47588f706aa15a40668391033e04b45e6474d8b1e003412481b702d6007c0a085a10d270c3c78d42dd82d616842c7800d12d231fc8d78903049219a4877428982aa081c0a7820f0a3604b41a39269015a070a0aac5a506f6081c3198155019a26ac4b7889d14e60a2422389a682ab16941bd82070a3605541448895235e225c0cf88ab0d6a083c0db85a1003e163c006830f0282092463f88a90cd21c4478d822501d60b563d28f368513083c28d8a73051231b44b3896912ae1c4435a82d48513007c1d483ab033606840cf897b12ae14640f9c35902ba4c020aac63303e60dec00a859707520eac1918155033606840cf897b130e225c28c8a730d5e1c144c187110cee46441a4825d106e0b9c41282bd0d26179c8f241f38ac6159c2b489a5113a13744cf415586460dec1078633002a165c14488091056055453981f30eb20b7412e897685bb29cc47c8447139e0b744d341f390560e4c0f9879b0f4e1d343acc98713060d245e3474d96ae27541a494c282ab0e4c10788ab112e2f8c2d0858f0b3a165c1d383ab029a055444f84d30d02111c454428987260c8c1bd820f0b4200542c7859d0b2e0e9c1d587590f521d340a6815504ba25dc46e8897113e4a8426982890e120b9a46ec0150646165c12e8a7311ba163c0068249002a165c04185f509b21d7447a8ec511d525de00a858f0b2e003448188ab14e6092404185f50eb923e6539815509ba23764bb8447137d1cde1d483ab0342067c4929265121d169610388f9036e006c00680bd0a3602b446e91d90c6624640668933041e16842c7859d0b2e32b4807878b08ba) (ReplayFast.packedGroup 6 0x4f41d383ab137a4f8426c8965114e0b440b9820d05b905ce1d48ce7134a0d3c0a78369138a15944a081730f2a4cdc12691d31296033c39381a10346092c46741738e8205cc09682dd8716233a168c4d9114e0e9c1d593e112ca0d3c0a78369138a21fc10982d10e824aec4cb42d190fe23742b289410e4e10fc0d1824b870a25fa10cc13d05a2086427185a10b1e16742cb824b07121e2a125c29b05a2138c10c899706d600542c783a5001a0e9c86d8cdf01061ae447e4219887a117c38a843d04964d3c4018167043204f41b484c107160b72260c21701560c9c0aa8c5d128d0b7638a843d04964d3c4018167042e08640578155064e22da125c36b027a0da443d82dd10b21a041bf886a84330dac10c824b10c108661b5813d0036003410c8555017e1bbc66642198e2a10f41b5813d05a20da400d800d04962494656851f123218cc2258907019207fc1ca80c1074e0eac10c88b3015a1cdc4228ea709823a3a21ec36b027a10f44378bc31006059c10b83691326006c00683a90712245406080af064e24f43198bd9131510f6231886e86d70b44271843d132e0b7421e82d1027a0da42d0858f0b3a165c0aa838909c61e2c1bf88cf138a252c4bf81a10d760a2c1b587a3104a2afc17b85e911f910f609e836902aa0e241bf838b087a1c5433a85670cf2232c45988bd116e068c35d828b06d61e84407861f0c42153c46146798e2a19e4340815f12491a062918c708cf325ec62e890e8a9f0e9c1d4898c89f71c54450443f919e250443f81a111ba1c9a21ec391072a24ea1b4c54915250b4616882dd871604f2168c13d05a2007c1d2800d07520eac0a084bd07122c3c3758e8085a312fc09e854f09e1092e1c4813d8b42163c334813d13aa092c455868106aa0b44499815512a60e541b489c10ace10f421f82dd13a615442a188d5139604b40df81a1189626aa21fc13d13aa092c4558369179910f600f83a5001a0eac25e838702810da61aa83a707564f8426a89691336274c5ae94c885a70e9c1d58675178d0b46169829b003616740aa8295027a254c2c7800d21b6275412588ab06aa1684334890306be0bb411f8f17053605544a9858f001a436c455801f0516261c168837d02810b461d583a902aa254c145898724ca272c1d393e11382159c481823f23ae1a041d284bd05ba0b44096837d11a90b461ca83a907563ae47588ebd09f60b4496e42dd842a08344e9855111a90b4e14d801b0b3a055414a858f001a436c09e89d5049622ac1aa8399290a087405e8e370ea9092e09e85a10b1e19a44ea824b06a6240a125c4d9138219d41d283ab09c6274c4cd871516ba0b4c5ad869911aa092c41442d38bd2240a09ec2dd09b204f416989bf0cf631b44b342d389b219d433b8c6d12bd04f6169892105ba136427186790e2616842c78669087a1cfc4148805027a0da4349843f08ca32ca349c3a5074e242c4374369874e0ea4540891a827b1c4c1d283ab0aea207c28d84bd027a31b41bd8368887b248416e84d909c619e438989bf13321fbc3498621019e10f2349c2d312420b7426c84e30cf226643f7889d138e16842c786690f4e200c0b388210e26158c1ca89a7110e2204349844b03fe225c3b088a313061c8417888fe8e431c841c088d0914714d410b87f30f3e068c1b5926324ba0b3c20e80f6913b0ea41d592651956260c90088d0912f0ea41d586af0d6614644e34887874e519a3f7c3a7075211943f747a78e260e9c1d487a68fdf11643f788809043248416e84d909c619e438985a10b1e19a41d383a90ffa208439f89990f4f4d3c44087a708b21fbe54089a68f4f1c4c1d283ab0aea207c28d8cbb11a11cfea5f834322c919e61ca89cf137a32a438885670e7e19e441094bf06a623f239fc2cb0b1e00341d38621134a519c225857103fe07e466f824923ae23f490f875c8cf30ea41d5876126da1acc47a42dd92420e5416985a10b1e16742cb87a705ba22a433c8711297e208439f88a709aa227c2b387ef0ec24db45f247ef8c4206fc44e473f8cf252fc4108711072a0e9c1d485631e32221c65588a30d661d8430f862114710b7616987a70b42163c3348b5705ba1cfc10a83870e22007c1d2800d0756050452f84bd297e146c53a473f85a62d5c16e87a70b42163c334848f003e0e9400683ab16c6050452f88cf097a52fc26a88971052231c3f7874902a206fca9d873f1f9a27da5b1c38705a52d5e2d0858f0cd2003400f81b702820b4c3d3812d12420b2c8eb8b631dbe003400f81b7028204b42c78249041a0d7c1918b5696c700542c783a50b2e00341d389990bea02146fd4b578e223b5c9da8b6316ad1e9e1d483ab068632644549123070e273c4688713042a14e409691ff0ffe1d445fb91d10f4d32661a183552246229c1c3888708821ad45f2c6b317c924862d0858f0cd20e941d38155127a242e66f849c8497201409e824b0ae9223e0aa894e8cf316842c7859d0b2e0e9c1d586750cee227c9f0889485a733442d0858f0cd2007c2ce83a50b2e00341d582d3028212f4485888f0f3a22cc530820d025a1e2c33c85431249242e2c7800d05a6436c00d859d02aa0a542c7800d0c3a031472a47559f7e3cac1518e6685a746242c7800d21b6006c2ce8155052a32ac2d086690b2e0d0c1be897719321d5472a879d120e)) (q (ReplayFast.packedGroup 6 0x1ad42d0858f027a040433383a50752052433a824b03460d8c169907c86c70ea416992490fe620c485484210da50b4e1fd81bf12b505261d383ab27c2013c10c85a10b1e04f4080866718d214ec38886b5072206fc0a489a102be1d84310843e82bf1c445f541498a761c441c88149133e1fd43108836829314ec35a83a507520eac23483d3211242ac3f9841510621b4a027c101074e0eac02793e11382050c46a8219027a26dc21c814913961fac416846913a61fdc3f693490aaa22aa0a4c101027a26dc0a188d508720e9c1d5804f27c227042b3814904320b4c1c88c9302be274c4d5871506c510e628d8c851905013e080814311aa052410c82d30722013c6498c8513a6146c2b1871502be26ac1b1c4550aea1ff43b0862102aa254a0afc1010286235464983a907564fc409e843909d1013e080814311aa04f44db89cb02be274c29289cb02aa06fc4a989ab18c6115c96888850aaa013c90d415f8202272c4b48219027a26dc28e815f199e1ff20afc7150aea2d744cd414987520eac35786bb27e2272a0a1c1430d6a04040db813d093215742a285a10b1e199c10c801b001a057c4d7814902e705cc1b19363017d0d8e1d48e97037e2fa20b9c0ad26c621d20a4c14304321c440cf813d1366084455786970c1a028c0a4415f8e220e941d483ab215e42fc84686d7082e12545a9883a828704040db813d093215742a2839104320b4c4e586bb0286274c38a84fb06c61ff430f87f309fe26ac2a7815e828704f44db81b7003e0e940068173028622ac772899a82e704f44db89cb09ba05cc4cd455589ba27041d283a7037e26ac4cd8453075e0f0c83745458a8214f44db4499836e006c00683a90756126438187090a3214442a2858128c912661d483ab0932146438285548b030314163863a8aab163c2cb85f50c7915160db85a10b1e04f4080866700360e9400683a7075202fc0df854510e63a4c8cc8417084642a22a2c1bf015a146c0cf85a10b1e04f4080866704320e941d48e810c1a4d943ab883b0a8a26dc38893668a8b0ea41d28e810c1a0e9ca4a8e931355126624c81f50b02006c00681b70a8a02fc1d3856d0b42163c09e81010cce0e941d4850b1d0243fc24e8a5b10de1d64477454583fe1264080858f0b3a151430e82c7285d15162c7859718211266080813d074e0eac192415f803600340db80bf029218340cf8101043204f40af89b313a621fc29e87110931057e0cf871504220acc5578884829304f408081b70abe3202080c15f0756436416e814902be081c0ff81f503f604f4080879309e505260af83ab21b207ec10c813d0292233c462885908c6297c0a98353115d05262a2801b02be00341d590d9017e081c0cd81fb043204f42d0801f0b1e19b40a4892d2a0221fa2a2c15f040e066c0fd8219027a26cc43a843d8e2a0aca0b9c3a507560ebc0b9908708d206fc4cf434d875e22fa0afc15f069a4d4a1b4c219027a0e9c1d58368869b057c92983a507520b743778e8082bf086421e89c5069a1c540af838b1195148e22c843f82aa251a21ec43d043204f438a851f087e04f42d0801f0b1e0e9400683ab0716156433684c1829246da22cc463042e2f0c057880302ce0c9a21fc389123a057c1c588c4887b04f44d9852506c216842c7801b0b3a165c1d481550532252c0df89a507f60e241c5878b0ab20a2c7ed43698cea19dc4ae434d87122492168c4550a89092e1d383ab0cea19dc4b0421985a20e9c12583ab0432271c1d493f10e0604f4607421985a2092c09e84f51aa20e9c1a694670432269a125c34d05a204f44da83a7049615644e39467134e05cc4cc424b87520eac932898304960b444e788d104220d3409e89b50a5e0e9ca3389a708aa4a32125c36911a216842c7859d0b2e02c4125436985a2273c4688211069a04f44da852f074e0eac4ea95510ffa519c3f989a71012271c192cc8906490d3616889cf027a26d429785a10b1e006c006888106d2199c1a688d1017e157c0568eaa869b22041a6859d0b1e16842cb83870f390da6440834d0b3a163c2d0859704950d3616889cf08c604f44da852f042e15dc4018167015e0c9c447432587520eac28c93f30a210b4609e89b505a206fc4d3813d0b42163c1d283a707520c944e381fb0cce4662192c1bf134e0e941d483fb146241d2168c3af133108664cc813d136a05ce1d283a90a4a0fec1d79076827b05cc09e85a10b1e16742cb821904970e243ce4219853605cc10c80150b1e165c00685f5010a332a10cc173027a0da44e384e3139e26643f78155129e0e241c5892f06fe23444c182110342148c35d828b21f615da0b9c17318da0b420b9c219049605cc16884d9131e0c944af88f7069a20da192c3a908ca116443b8ce7133d0c864ac806f10cd0b462c785970bea092c1d382d107520eac940813d12364f840b98715043200541d2800d0642020421e8dfb1002226c4ac8825069e5232190c3a5074e03947ea8a8d0f1e226ca5c87fd0f9a20044128715113625644c5814f069e19dca9b952b215a0dac19280250642541c7a84439874e0ea41d587030e0a10e221ed4b9178621521b5c21529250b761c48b0e85a313c4125c219027a0da42d080150b1e16742cb800d0752138c26a89b9131e227c37c81bf10ee02044cf845b00de0fec70641738432) (ReplayFast.packedGroup 6 0x1ae0a494850292005400f859704ba013c1d386a90d56055c477889b12b2474c035893d049e057c7ce82851ef1057e8e9893d074e519c4c5801f12b2093c427804f0d1e0e6c1d283a907563ea47d98fbb1f360ff41ff85cb0b5a17ac409846b0ebd055e033804f0d560e941d38dfa8293055c44581491135055e0ab886f00da23ba0abc07300de21720a4c07110a904f615d91408247006c1d383a91be237cc21b8df481930f7c6fa401b809e006c1a194851982013c539815523ae00341a19485002a048c041801b1126222c038804f027a006c1a183991b7a07dc12780c9112904f600d8343009e0554a428a7310aa224c178888a8247006c44d810194e6013a00dcabf003503ce055828b1ca5023e13186308037055400d801f811e013c2d0801f061e31fa00dc08f06860d1c00a859704be007c2d083110036167414c800d02d602044ab832110ce256449b918901e61ccc3a888b9033e084c425816b003e0e9400683a707520eac0a0812d1b124c246c38d951b32364c6c681bb051a321c27b805101520c02079c0cb042605ac00f83a5001a0e9c45c8141025a36246c38d911b260b341ef80f881931a0c19f408f86fe0df41bd8be2809f013c1d483ab019206fc04784f524ca25bc2298ce2811f023c06485a10b1e04f4079866703e6057c08083a9075615740918149084642ac0ab8e9c82930e941d4907c824703cc09e808f019216842c7866703e6057c080855d074a102c20781488203006c1d2800d0752460c080936325a2102c05f8e8681e703240df891b01e6032409e85a1074a0ea409181a3084605cc70493af1d3905ce0d1808f075e03cc027817312d5068e0649253074a0ea40d182dd1c11068e1d483a5024603cc09e85a1275e41f2091c0c903f603cc0df804f027a16841d283a90816104409181731c124ebc74640f381e6032400d83a5001a0ea48c1815f24a64d8c05f8e9708163a1a0afc0c9037e246a0abc49503b23bca0a1c60d086504061d490ae8193032409e85a10b1e19b41d490a88193023c027813d0b42163c1d280c9020213d40fd866702be4212080c13d0b42163c1d281010cce050c0ab90bd082a42120abc58f0b3a068a0a1c3a505a63a92080c04f019206fc091813d0b4204042a98173199a055c30d93af07f6232c0a1892482e7154c00d800d070603120abc1bf0aa6230c09e85a1199a186c9d78919028702c4752412392f60fec4b74101a6c603cc00d83a5001a0ea41c280bf02461bac0ab40f3811e013c09e851b0a4a14f40f98a9312f60e1446540c9811e04f4064851b02862a4c0f940c9809e0ea41d580c924ca25fc08080f282bf0ebc671410187560ea493290d9040e023c0cd804f02be22f2079c3ab019204f41d383248193023c027813d0b42163c1d280f3019227146718101075e05ca064c0f3011e013c09e80c912fe265c1d7821904960e142ac424b932e0e9ca33801b074a00341c288cf017e20acaa64219827a16842c783a502e7199c2ab908c81931594079844b01920e9ca338633009e086409e85a10b1e006c2ce800d07561c542ba87fd1006059c08086670aae303c274867327c20e4c65e8173014602fc1c0898712ee21ac14c893b0ec2085c07b82cf1fd105ce1d28157a11a105c7554101889607fc1d38633027a168400f801b0b3a0eac08086c307060a541bc8173061904061d394670c66013c10c886b1276116408040f3809e04f419180f312de268418d82190e2a04f42d0858f074a092c33389ab0d66055c846424b809e25bc047813d0b42007c2c783a5001a0eac3368385098103ce02783fb12f60d341bf821904961c542ba8801104a272ca5f8343290a03ca1a6c04f12f604f418dc31b0ab103ce10c87150aea200c0b3887b0a4624940668217009e25ec09e85a10b1e006c1d2800d07520e0446580bf015a048c079861b00ce199c64f4323938a0fec4d2431b870a155a169c417210907ce2a2853b087223520b9d3e109d1057ea808218828714bc29289c482030e24487408f827a023c4db804f06fe25ca047c13d009e25cc047837d1189023e047813d009e25cc36883ab075249944d78529003600340db855d02e5023e09e804f12e61b441d583a924ca155c2d0858f027a1b4433383ab0752013c4b99265135e14a40f9404f843204f41c88143009e1c4404788c506d2040464989af0a5206fc4ce87f50c421e6a080c08f027a050c10c804f0e2216842c781010cce26cc29a88c5074a07cc169815f02930524848415f874a0ea430681dd02bd0b4e35a83a902ae0b4c0ee91b885a70ea40a490b082af14d42058415240e055a0f9c58f0b3a0e941d490af211a105c20a90832186068e163861c82bf51ac8dc907d083a3a320a4c58f0b3a057a047c2190202050c027814906360d8400f85a1062214ec2c7813d0cce005400d859d07360e942cb83a707520eac0aa829904be068c85790bf211a42748258fe91f6e190c08983b1076617442fc808e8347163c2ce83a507520774740815f870e18720a4c1a302920e9c1d593e1009e14ec10c87110d6a050c2d0858f027a0404333839103e6324c463856702be1d8430f83a5074e0ea422488c3069a46620f9c3a707564f8409e84e8834705241d383ab27c208640a1813d003e0ea452f8c9327e207cc27641498646013c29d82190e22))) (q (q (ReplayFast.packedGroup 6 0x152c8d045998cea19ec4c082d312a9164603e86210e26158c1ca8bd488d7085c35a846b24be245a235c6b50e26158c03e8395047608dc31086b90f02203416c828b0b22247c3e4890908d623622c8c5a30b22167c2cc86750cf61e7416989088d731c4c5b041e180fa21c443e885f10d21c4c35a828b05b21e043bd88050f424a640f0857c8d2f0e1c219431b815a083c03e80cb01ee1ccc3a88541246507ee34b831b03f60e2421941fb8032002c0fd861b0d3302fc49341fb80fa1a640658f87047608d400c8239001602f434d88ad11e2236410780ab01ee1cc439987790ea20b6414588e91fc2066c71a81fb1cc91a6e11a8237018d1a667c38235046e031c42d431b8d2e168c2c89011047608d418d94408d2f0e1c00c859f080e45642c8800b0716198c86e8e8080c3018499f460b8142182c14a42dd8d6a0b720aac05902a91a4e04a94248d0317fc2e085d721ba001400383db081218bc31890fe88e70444239467f8e121ab233ec6090a41176e2ed8fa6801b003456a4679801a31e2323c00d23b518ce006877c8437003410d43d1801a0f420e0c00d038118c600686c48c5f00346b4454d801a15320d6c00d035906c600681b08c0b00347ac45e5801a19f22d3c00d232916860068fb08b3b00345cb4597801a28922c7c00d0f55160600693568aeb003494d4559801a44b22abc00d230d155600692768aa700348e0454f801a462a2a2c00d100d14b6006915e8a4700348a4415b801a056a0b0c00d02c1008600680208a4300342d3451d82964fdc31c44ff89fe0a7494e44ff9e420a7c71f42ab8556433227dc2e10592300a155c2a905563aba27bc7050c7913062c885990be90d8e355948484df08441b1426384c2098a129c26f04a512663608bec88f300c488c446b85e23f6222ac067212d0c9623c8324889700c43a640fb824203ea21fc5b50c8d10e6258938e886f15ac3174433a85a01f209ec09502790ffe05b8ce087fb02dc68a43fb816e32da1e9c0b71a8d0ee605b8d42876702dc67943b1816e340a1d5c0b71a150ea605b8cea874f02dc66343a5816e352a1cdc0b71a650e4e05b8d40870b02dc6a64381816e34aa1b4c711154d0d8e3898aae86c30d5434d435d875a30aa1a7c20d0e550d3630287b8864b16545b443238a7a36e2190c34f25750c760478f051e5609bc6d3431b803a002c5fa814086231f242784301862214e418043119192148446643018a5a270a169c23b046e0b4a16ec19f192d0b4e1ad833a854b08ec11b8bfe854321b40368898851b4804480424b846e08e488242199e763d0418a8eba840f01c4039885280fb08e411b910500f907ee18b81ba836704b4036817880fb081c482807d0712254203ec207120a01f41c388b480fb01f40fd893504960d1c448407d8496224410681fb126a01f449c8447260e05644a681b3127d081e46f81fb126a01f449c8219040e07ec49a824b00fa24e41af821883f701f449c85a3047608d42c8823704721f244a1828d06860d6c4a688df0cea07ec4a886690d6a1c44a5f882310221b541528905047e3c9c1508f36854b0a341ad894d03f62544388807d12721ad41a1823b046e1f244a1867504962244a5f882310221b543068151070e249c45a80a32ab907ee0fd824b112208ec11b87c912860a3446f834302a201f449c801d046a08e4005823f071622d40a0812d1d663ad414f9224851b08ec11b825f87720ce2125c23b046e092c5ff8934849729cc03e89390b4608ec11a8239129a092c17e8447069240dc7e48f3912a245cc1c49035054a241210cc2fd0431092e4a6807d127208ec11a82370686237c17e844712a20e24482823f063a3c1c1368f28843308ec11a8345047e3ce2103c8df047e01f449c823b002608d411b800b06b60d7449a82fd1e0e3ca413580851b5107ee1c48904836714e4270894880fb0df41bf837b120a08d411c8bf90cc63952027c1b3009d01ee006822103f601ec03e9277258907ee006810923c6034c93b41f3843e15440ef41bf8dba1bcc36d40d781ae041a0d1c1d9012e49b20afc5b50b5a3cca0abc67f0bc904de0178111026e0ed20aac0390105048e31381018d5618f2064c0c91cae405c20590048193405480f8413200501ae00686c70d964652027c23b04721b341bc401f82d21a34a75401b9cd640042179018802b196c562943c801b007c0358101019200542cb825d0036013c006815710ce020c0aa812310ca1aac1278dbe82af00542cb825d009e00542c7800d14e65214042815e8247013c2c7800d14e646bc0ab40c981ca04040358015003e013c1d2800d074e020c06489590246068c3558c128347006c6ec412385e21ea2064c00d002a0394041810100d6007c00d80c90eb23764006801501ca020c2cb825d009e1aa40aa893d049e373a064c06b001a005407280830036013c1d283a71bf61aac6f780c91be104060358015003e165c12e88e702462174477810108b606fc479410191de006c02781011116053c7e682130e8a20040d188fd09b606fc47b874f1619068e00d8573122215dc481851b07162a4c65a88ae8247474c47083a728ce23cc0278015074a003447781a3010a37ec355812283470e9ca3388f30c42013c26f84e711ee1f1447e41738c421f12035c10100d5057e355815784921d720a4c35d2909) (ReplayFast.packedGroup 6 0x11ac2fa457580d60a320e3c1c706320c4c76c41c79dba0c5c81941879092116c2328b9082f700ec0bd818702ea15d405f81c7074511c60848a0f1bf606f4163944508e24c7a365ce692006104480046c58f1e377460d46bf8d7618fc8fc90e302111aee67c85c125111ae689c86af9802406420590088d37306460443f58e2a085c03883f488a3088406a820888031004364927908a11a6626c801e8aeb004c0ba803b0aea02fa02fc05f00b6082203cc04d050e0fa40b6802500f11a5e0e382088d0312e49c1467b8c52089ca4280d523a619ec104852d294e18e42c4859306d619f6372861c8cf748eca42862906e602742b68d59052e4794350913c8c9b0cd4199856d0bf7027410445ef8d065582220c6b50881176e79b902f04fe379a2d2c2e114b1029e63f848d082619f2030c0a700c1168e05385da80ff029c03f459f814e1a022ccc0a722651646053948881b3029c06c4571814e17ea245c0a7091515be0538c6a8adb029c591456b814e43b20cac0a70329072e05381ca8ab3029c868454d814e50ea296c0a7220d05d6053817489d3029c32644c3814e4142254c0a71f5912360538fdc88e3029c703446b814e5162219c0a72221104e05392ac8353029c0d4440d814e156208fc0a7023d0e8e053917e871b029c35f436b814e469218dc0a722b90b6e053852c85a3029c87f42a5814e44a2146c0a70e1d08260538208844b0d0c8388205187107ee0cf86b5044907865bf8b55170e2dc41688b8483a7029c03083d88333015c92c41118d56470a053c0a727ee1c3431d40a7a822074c1c682d305b633c421983c106360b6ca0881d3071a15ac2b7870b19d200b405384ab022206640f08c0f09d61a3c0b58197082609fc2f7411183a60e34255856b0ade1aac27440a785b633a401681fb022208bc21983c107460c6ca0881d3071a10348da85b527c60a3420982a5009a0ed43d7871706d62b4c8a9829b01ca029ca3e8cd686d70b6c1b544338866130c9f1443385b634c2209c2db197d103616d8d2886d709dc680431b83a60e342339193095207ea180c36d071d0b6e0e9838d0dda2b6a16cc00525d10b4e0ed93cc854b32fc69483e31a610a8613593c4828300d40a0428d832e0a320fdc56d0ade07ec2468d54851b15ac2b786ab09e108fe375861c847300cc11ac0c1045b003c041420782a20daa0fdcce91a0e0c5c67841d3a7c607ec2b8856d03a6100c10391f91a26107c69a4207998a109c69a41fb881a106c209870d03f5074e38681d3081a106c20981fb9a2e07ec66441d383a617fc69a8427198a107c689870d03f747e431e41e5800a4f2a0f0c5af19e1074e0e981e103ca07ec69e84131a4907ee21584191a2507962c5859f0b3647e42a641e183c2334c20d8d3c83c310c420c8cc483a7162c2b68571229a101488081d31a4a10c466141d3885610b466941a18e264a4a03fc007001e027403f81911ba904ae8f9941f04b5022615d81d3011103ce088849508e100662dc86a72841004e00986270032130431e401994e63e1c00c80f3040e0a82079c85b11da01bc4444019803208ec00e823500163c6c6f38697028102f621890088033006400940a9842e03da00cc62700321a9431e40198b4645cc31d40138026006422b8461131102960968e28809f083c2a08c9a803321c4009845310d9004e0fd81e1002603cc00c804f06f625f2027c29b00fa032c10b804f07120dec4b689850c4214e440f87d30ffa1ffc3bc87cd0ea24abc09588e905e24a1416d80a50152213403e822d00a21c943b8917d05b20bc4474404f86f622ea00cc0f3002607840fd807d003224a44be88cd0156013c1bf820f064e270c4e8873303420c043a88fea803300640f0800b017a01f40798013046a08e410b81e5116222ec177804f06fe232446985a5265d079610b807d03ca08fc05583270e621ccc0b387cd0ea2200c40f828d12da26144bc92af07f214dc36094290386066c09a85170a9225c2146c04f06fe272211fc90d009e248a0f2c1e5121a0dfc97b893083cb085c03e80ab19ba0c9a079c01303c207ec42b887d10d2013c43c837f25ee220a009c1e103f6004c079823f0026078400c800b051a0e2434c860d054a1ccc3a8881105a6234c35a871303c90b4e0cf8bc0854b085c03e80cb01f203dc15280ad11590a96033869a851b08fc00981e103f623341c4831b13a108fe0f081fb00fa08fc17888ad11f601f411f82f100260e24146423f802607840fd80f390ae21f41c492011105004e219801303c207ec03e885710e221f442f8211033e0a2c16c87810ef620143d092990de615f2009c1e103f601f400989a312522334145820f01560b649418326802700640f0800b017a004c03e8239118203cc48b4013801601f400e8013047e22c4169878105b623641278909054a0504446807f025a01b46c542d38e7202b495f423f847e01f20f0c1fb00fa1a5c1c3837d071607844418931130a26a44e8823f851602bc4d641e186fa0e1c34b81fb00fa0e5411d822d046e078411f89a310a224a44be862105160b643bd87a1188a0bf44b187c9054a0b4c4dd88a500d2273211fc37d070e01f411d8235046e11ac486859112ea1f244aa88e9049e08fc782459186fa0e1c235896d0b46007400c859f097e16642c886af0d6625e4203924d27e2)) (q (ReplayFast.packedGroup 6 0x39aa017c02f1d69029e3868ef880fb05d4a0b4049809201f411a808680fb01f4024c10d0fde012203ec07d05360124086809d8d561b1a03ec09d009204341cc81f923d6029c0fb912300fa18d42db823500260a6c0a582a3100e38dc1a88855032a0d540e58b8d034b104c2d341958bfe43a4523409d821a01242db829b034e069404e83970a5a02640ca8d58834f06940868601009218d42db823500260e640fb81f921e617642908413034e072e345833c834f0694024829b021a16dc300819505550696086829b009216dc94f819586fe4ff209ec68b23a902262db861c80fb043402486350b6e08d414d81a528a61d34a0b8647011201f41118c6d0732065406e905d0f460df4925407d889a417c8649353039618d42db8013027a1f7c8f59105073207fc10180dd0db6417427c807d054a0b442b881a70d9d072e2ea85d9039504f6300813d0a420b5c3e984ec83971fe40e541a5853a0cac0d2429d853608d43a781a4834f1f4c2ac84ec834b0a6c0248235021a19f42db864721924d4c15f801319f20c7c0d285d7034d069608680490c6a08d414e8449030e0bcc17681a51475069e31a85b7239a1aac34f839905b615d40d347f9827a4412044c0890732429c406884d20b91f7e10e924a8c8f17fc3ef924a85d7080c87582ea86eb1b8423542ef8ada001c007801720ba191a086d11302190aae14b907b0bb243f2086c29b021a01243fc8049053604341ba846b0296133415540a7846a0bbc17982ed13b902260fc80130be617c431491eb21e6029c044800520b9043608680490d56205a428ca1300de2e223f5c7eb1499043614d810c85df08d453c82ef13b1205e14d82352905203618d813d05cd1ffe34583408fa7130c3e947f9829638ca3f7c29b0f6b29cc363473d8f222b9c5c48f1917150436086863a88fb09dc1358f1086f311f42ad4235a90a0a6c024873d0b6e18d43da86a1046a0c6a152c7ff054a0cc41bc47b580921cf43d0c29b0d8d1e768e193508e7b521414d80490c761aac0864725a9ba06f2363c5b7227a17d4392861c8cfb16f48a744718b72130c33443cda296070a165d43f0cb60f8c78d429d8e3e0a747eb42a98b7a45da152c28d054a1b1a11ac5710cf9012614d82cb009200cc11a82a905360124165807f80661dbc07f94a107450126165868523ea0a6c0248087063e088c5398399021a446c31c807f08e1012631f804905530cac165429fa63202740688208809347d4165868505364b049918ac9290a519c02480390fde18f4151810d0d52108c3ce88e51b4501268fa82cb0d0a0a6c9609323159211c4a428343044e519c15487a10b9637ac73b80670e7a02142c0829f00920e8ca178b5516fe29fc0cd8b871ba20e540678569042a1fbc2d693bf1026205c38c87b5079a12fc0a884eb2622123c8f4474f80661d3a304c40b1d2d11c671982cb1ba211c21bac60906e91d3ea57915516ce1fe41d146cd8d9a5352238c7a10fde0f84154c80d053a0aa472d407fa6321804603807e818b05d406243dd89864c3a14fc7a1157609e4136829f1e050b2e31f8471002647d414d885107161bbc37286170c260dfc12380c305260c7c16585a307ba1d3c3139353148e0a8a42aca07068e2762429c4d707b520be26b814487bb0a6c546406180c20f72407d10314e11fbe407829d055239621bac37505251e863d0829d0552397a238c4710c7d1cfe63287ef18b111c6238829b071620ba238c63f02120a6c90888510dde1b941bf8bf9186e4d8c11380d7276247d414d81bd0e7e18f4083812b0a2e16043ae803f08e20782428c29b105f18f48bc882e909f01841ed484d800a52bc02f484b80be095a404c70306e20d02373c6e705190b2e40482a9053e1e8440683e91b4901f631482cb00fa184c30b86e510931a2c14648458e060dc419e483b872e1932416c82d05191dee40a8247000a1dea41bcc37189120c6165807d051a0bac34585e104b920b634684f0905718a4165807d0bca0a32410c36b04b9207e108820f1421203eaad8f1c901b38ec14f8f1e9013546c14e87a129ae35b2403c0ef01e235b414e8d708fff17f4363c6c70a411fde8d491d28d130b5c34485208feb50f432d83eb28811fbe2238c7a8fd727d452889e114c2293a3e9c4e909790036006867e8f8b128c9e843d98b460f62345c68b0d0e14823dcc6e105191eae303828c8f531a7414647938dca1e4a3d3c65b1e360fbca1e47a394de0b9a3d0cf23053e39023cec29d0552398a1b9c0ef01e2360a0cac2e9032a02761b9809d1ab11e6e372828c8f271a8c146478ba20613c235ec61d0d7a14823c0c5e50d591df604f93c08ef7162412e44f98bc213e219bc413066e15c429047718ab6157c31894f08eb31c0c3564755aa5e1d546d683f11e9d1d561f583ed1b6d1d3e2f282da8e9b00fc06046f386621bca39fc5890b2a06c20c8c191030205d2082c2210209064e8aa81838306064c104473982320082099c739026604d44eb473993c604b44fc473786323cda395c3191e5d1c2e38595aa8e4b1b9423547218c62144238bc7090c751c3e0da82088e1b0c647b5470b8e1a1c2c5ef470d955a116c5f7470b88ba2f9a08ec11d041113fe98c87070c750a8e93780a309fe3cbc1518fc08de7104c186450f8a1e080236dc6310a2d1b5636081b48da7) (q (ReplayFast.packedGroup 6 0x45bc8c881bf0d6618345a4863b0a86515405985228af31aac1af41cd844e073431f80c50c7a1894059810900fe03145a08cf90d35073611381cc8adf0d0c03f80c514ee2d341c586ef15be4d8c0968b4b0e2a305a291d49928f63b5a228caa106110a762f692a908950736062807f0c7e073431e8b41069a33e405986c4839b13dc062807f28ca2a541d1863d168202141ec80b300721e3a03fc07f290906060478f2b1b5609ac784407f853a060403f81cd0bb243ac11081bd08a10b5e604919b17bd073614e814b00fe08840c080d7053a073489e810905ae031435f91430c7602cc35780c685af0a740e686c6853b01fc636867b05ae01fc110818110960a7412b42d783021f543ae42aba7ee1d72131c6291919023e047826304ee09d46df424586e20c2a0c0c18129090736539807e8303065c03f412b80be096a03fc07f03021e841558a0f0a461c243128629025608a43c686f923e630642778655068104ae03f81090a46091406280b30c5218943d09251025615e203fc1810f420aac03f82890f1a1be40e68dc717ae13bc32a87c8839b4d8c31e863b21ae37ac16b856e80ff01fc0e645238f4206520e6c18106fe0aac3d0867b078a06543848dc717ae0d044238c20832b18f4363863a83030aac062874d0e12188c31286290166189c0c0819526c608a40848a0f228647cc60c867d067e1a6c5ef93d7233506560c0874d0c4e031405986290c4a042429192110af106063a686270c461c2415593231cee37aca42822703020734a1785810072065431a833c832b37ac73b82ab0e9a1c24a42822703020734a178581007218a46e3911b018a02cc311819519450736155874d0e12521411386db030303f43b78181297607341b7838e8db70aac3a694850e1218a46e38627018a02cc1e283410db60064aa790248db71d343148dc72236189c06286da8ff3103c6fe447d88fa37241308db48e9b18ec31e87a10e991f5631f91a702111f4e14687a786e215323d0cc6105551b6eaa78ca28af3553c06342ab986a0d8c15585790d5218f431380c50166474c27f8bc51766093c7c144ff818a18fc31e80b309fd0aae11b8367247618a48898bcb23ea435c36d82aa8af318fc2bc85c317b513fe35d86c4869b2a54a33834d01ad073e360828c80c34d8c2eb8061109e073c27f479387ce3d22392c4f10d1a2ff2331c9131632154a28bd44709064d441ea423599fe18da062c29b046a493c06242bfa0fe460c74342a5857e096214fc51f0a6e2bba081c535020500860ad8021041204841a042938ab613842ae41e1932a1c9471c410588163a62062c0c5046a0a6c331838b17f2041408440c5818a089c853948502920a9411a829b0fa61bac30986170dde1b941bf838b0f2620ac9b18627191a0a4c0838109037a1d7454b8c37106e145c18486bf0f4e0782149c0c5046a1f4c30986e50c2e20aca4287930c4e0a6c1bf82930292012414f8dd10f411f4e14d80c5044e429c1528235281e1f4c3ea87f9071d201e5738a7f171618b45c347f9844e47d431e84f7020e04240de8623180e30dc9db47d58fa60a6c11a940f19fe3f143ea47f794fe2e2c5b28b871702053c56e47d586fa089c1528235009247d431e84f7020e06c48f98109037a188c54b85c10eba077428b8c1b26c607823e9c29b046a503c15281b10b820a6c11a8cff018a089c85387f702924c8c56482a50c7a0a6c0628fc50292012414f87a1a6461f4a0d3ca83036216fc35640c5834e088408282a5046a012414d80c50cc633fca07948506b23f14987863d228e06c408481bd141e32343ea88e50b82074c3ae8c1b0f411fbe26c9256818b069c1108105054a08d414d86eb0dde1b949b1948506b20dfc1c580d723ea18f408481bd141e0d9c3ea88e5186e145c062875d061200fc01d87f503c11f7e29b852f15d51d3e5d2852b15e10896112933c834f04143a7829b034e08a4144823526c61bbc67f940f0cc6041415282350092042460d80d7036247cc60c93b10b7e1d743d0d19b16fd1d3e3a78234834f08d40d381050e9f33e408441a7820a089c06b82a5046a1834024829b0cf6306c31e81090c4a4ec48f9875d034e1d3a14ec00505391d3e5c38a7f171254a45c546678986199a081c54115e101861148103191e0182392c9951b451c1e74a9065084639fa0c1c6291b8d041608280fd05361c940c18105053f0a6c03f4105846a012414d874f0c4618a41e287070442041435f829f152e1e82383c74f0c52189c024829b0d7e4c8c38387d391ca1e8608682a28eb7065c2bc474f854a18f236dc5e50ae90a9611a86db0c6a16dc14d82a50ad51d362db8a5c8e1b20d46ed46db8f4208d611a863e8d17302c34583f107da4162345cdef07d637da33ec03f29b64d8a00fc01f09e10c7e258866a846b08d418f46478eb63e62317c35d1c05114622891f28ab30774916452d9f2a10547d14523844e47ca27fd31f07b506061d1820903021dba226c197069b01643b7433d880e3a0218fc29b02120f1498d8e55222618ec27f834d04424c8a179c5c521b9091e12388150b16001c20342ed95160d545d642dba1fa0a4a16bc6130df218bc27742bf8c26185c2918848854b1b942fe861c853b528408142358d7e012487a863b0c46450c35c41a78dde03220cad42f152e043636584230816) (ReplayFast.packedGroup 6 0x521400a834111c60c1417d864b162e01ec24e80b4804303fc01086ab2245008601082ef00c2008405c82c700c218642fa80ff051206641e29351030902e60308021058e018401086190bea175407f8635051206641e282d100ca0cfc0cb822e804303fc01080b90c760a241148a0f0ba61c5c8f9834100c902e607f936300c218ec0108109017608a40838623152e3d6c0de80d30476155409285190aba138c87a87170d7e174c30f851b051203148f980650bea16f42d48a0f0452052409284d305f6179c07283030d72088417c87850eca02e489f80b50a261c7a05cc0b508a62e3c5b98b9315362e5205acb8b16e22b9c53f94e10f49008607f82290512066403092270306034407e80b501721c5c2608021030901960329122804352ec01040d180c203fc31d942f01a20a24164837b14b1060e91382b101fe18ec1148061030602d407e80b90b3a543c1d1418381fe18ec311828900c250bc06882be81ff0e840308183058e03fa21fc42b203d0ce680f8e1504ee3d9207fc63f044e01840c28183057648ec05a80b901fe13040ad847f0b1203fc0c287170a61060e0c181088397072c11b8338830710fc07f8185078a2a0c1a081830c7911fe3ce85f4887f042421f83c501fe061423f819926a2473223fc43f00c218648e191d2887f03fc1e281850e2e0d040c1863a874331840c242bf85920b2c14c40ff830a31840c28c6d01fd088615f82210c8e09ac31742bfa27e317c135852c81ff0afc87a80fe86cf0d9c739922b1cd90d9e1b39003085e408a1b3c429084640221a6c415216d0c966fa82771e8103fe07f948484432ca4207827704c2371207fc06106f6211c19283890032089c11080bb01724e3407f8185016a0afc11d8f5b020e18ec23580d30b02188c4728597159a16ec55e40ff830a018405a823b0172056c07f80fd0a460822192c2bf0c7d0b5e007825a85970db416441a5847618d40d242bf80c20b1c110c221044e2a52110c22118da0612149c27920cd0886a42818518c2088203dcca300f60432117ce770f4d08860308185065a0dec08481851cee0c3c2a68ddd11c613c20f8c4f1064a13ca06bc70701ae109c73d41af84022ce429d8b2c830b0194a424157802e06bc9db4141a9ce31ba091cff71fea108c73340d78e0e415a032c06107120056030837b002a01948d3863b0c7e189435592bc80cb0194144836726c6018400a80bb018a03949e682c727ae18ec31f90f50c46189435591f902460d7c0b582b10bea0c2c2d480d71c4a3ef41d08f7081af55f4a20407b99462b042058ac280cb01ec03080150176055c355837b01ae0b040a090f51fa6089c09191f901720d7c8cb818f030a065415884c1057e0c2c03291f7059501962eb81f103a61364032820108f9035e06b8b36840314f42a08c94832b2dac5d58ba9088e2de20abc63f0283018416380158212048c00a863e8247065c2bc4015802a4d8c0848dd300c22a64a1780d127820b0c30c93fd27ae065c069946506be0e1c34786ab09c2136c149863d09ee02146f5919f27aa14642a98023091219043fa943d287e196ca20839f0b9610fc21185eb1c8a204c40c822f1cc61d7c3b485f90f5a39aa00ac015032e042206bcb39163e111c590401586be1aac06b80150211035e06b8060802b0d7c355863f044e0d341af807b032a4dbc73b806106f60c2400a84d727aa05046f593230d461aac30c8dd105864f0409184d70d521aac03d834328ca06c43fa913518b2319463a867118ed048e2c781570245005699186ab00c2005431c86232592101c28040159cee050435486ab1ba20b0c2af82210d0a0052091c7710246080215fc73f18f9088663e8b251dfa31ca0d6c6310cad048e285855a81af48ec15e91e480f701841c4807a80cb157c2ad84d9035a07c4032407b8916018427f82bb2476465c16b84c102460b1c90882bf0442035c89e914301760ac42b9834300f605247ad8acd08fe2cd423e837b0c760c2c2a985b9031e1cf2280c55f104d11f623e8de11efa099479844ff857e0422245c63f057e0bbe93d806085af29cc09142bf832e048e091835e839b1f0c164411f823e122a091c1231bd60732091c123039b1aac0b9d27d00c1048e3559323032a048c2b980610c7e13dc31e86bb0c3218942a988e5058e51940b992750d521dc459a81cc82e715cc354877109d605cc0e6d0b9057e460c3044195870e01820b9c51b10822cd2030c061290905268ce947324d501fe344828c80c30184113807f00ae06f402f407f844e018411b807f09f248ec31480d523ea1934177407fa3e6496427b836a80c301fc06291d3039a15bc1ac8b3b167a031403f838b15be0dfc59f819f02922d3411085cf16862d040ca80b302e62d2c9b184e32392137427f82ad0656483c707806105ad05cea8081730a01173e6738a9501ae3f2c917456f839a01fc0628fc5169e031403f8149169a0d6459e8447167e0df456f822106862d0478c8b4b26c6138c26e84ff055a4f341958b45293e01842e74501968e13645a241cd839a474c1a1807f018a2cec53b83950af21404355856f044e0e2c87a837f15be2d0c59f820d025a067c2b480cf25ba05445a387c9108e4f842eb81d30a470ac4a874501818a01fc53b85e706862d3c3558b4d05ee20a44118805102214045a593630a36))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc6ef44ff9c0a0fc4847445fa17642141f78e1a88bb113c06d869088b30a7c3a74429989a4f921d1d043082e39e21bac6e30ca214121a4d07908223a221a3c53d0a762bd2191cb2b06450bbe292853d16650a7605680f484df17fc911421b84b20dac361825904ae212c1b5800f00221b5205cc0b9068e0d545e8408d811a313c83983e9211d061e25a938483030dd4266400da2ca00320afc0990bf50506004947e81af035c3c98dac81af0f7c1f68dae80f704642a6406b816618ea006d123001a01ac03d8015002606141c4837b070e061c30686190c2a0b0c1638781044a10a40c080d6801b01ac006807b030a0e6410e829d009200540a08b3d169629dc5018adf029e158c096862d01ce15bc5a7400d80f606140068187002a01ac30d860d06f60e1c161822502be060642a818108c611fc1a394cd16dd061e035863e801b01ac006924f073208740af8c1b0689057e112801518ae057c298924b1ccd0036035807b26be1ab400a80130cf218e4311821b001a0e6410e855f018602f20c0cb6b068e2a1a006c0150026188c312800c81832c1c4f7845d15fd01ae03d818500f61a9400a8399043a06041a281870c6a09bc02480c110aa01ac2cc829d0c360b0c2c7806f01e211fa14ec04909a101ae00a801300d60dec27f426f830e18d403d8181068a0e6410e86a50be200540098c090d3e1e6c2ba838f05860bbc0a282d910a5061e03d8181068a0e6410e86a5002a09bc0608855002a18ec87a80b30712061c1bd847f00de386a137c07b03020d141cc821d0d4a18ec87a8c09288a001416c91cf07e9060603d8399043a1a9400a834903020a74163826e853b012441c8df8830318d403d801500260a7434f879b0aea201c1c782c303010d261a480490732087400a90f50b520e241bd83a3100e0d2c6fa847f00de2854508862d13d90e8e0c092111cf90d267fa8ffb002a43d47fb834b030248448d640c185020302091cb77037503061348dce81732a3c1a48a9e80f701ec2788f13074101ee060868b00f603040a080b90246186c1c38806824700541d140b98182050400a804918ae3fd46ec8f751ff2282c5c38b890b5a116405c40c180f60304091826f8aaa09ba091c0c10aaa179c00a812309e23c4c14e80491452276c5138a19042a19dc22f949c853b3fd42e78dd8824703042aa8015143a012409140c180f60b1c03d829d002a030402483a389e23c4c1d1429da34e0602060c07b0c6a00547fa8dd91fee0fb4523920b018200f40c0852c82bf3fd47ba8ff91e56057c2e6829c84df186c3068015070e0dec1618181142227b450a826f1411173e1f68ff68b53005431d90f501661c2c7fb43a387462d045a58465140501ee31d90f50c4639f48a1807a8813026c204459d88c2117c50843a39072319a104c09b04110a2e570828b15c90e861d183a08a43197433285208b2f05d405f458f9bda0c4c6dd427584ea0a046d9434b86962adc50845818c22090203dc07b20b63a6c82a41b5802206d229fd1610a7d15be1bf8b3e8abb44941c740df889e037c92c431d9e5e377c13d8ff6811f0c740c0808f1c8515566ba8bdd1fed153e23585208a7f3c4c1ea94470bbe0cfa298c0b1015e27b2296ca0b08c62e1a291c015018514660768a0a8a2717643bb41b5801e06d402f450f851e465a285d0671bea09fc7a043a187422a241a48a7a87430d541d0450180be49621a2c501068a0d4455a447988f20d441a98ac6860b0c141a88353153d11e623c8b888a0329fc1a38b6489ff1234268c4d106a20d1454744d194ee0d1c59e44c1823a0c3a1d1c35106a60e8a06bc0d70e0e4152214c4ad0abd0dbe41984d11362422c2148e8686470c8c59641d5865e0dbc1044105884604120e8c1d503a2082224ec58923cd122e05f83870181121e5b28bf1171111fe543840114cd11e61aa8a7e84430e1c110440194fa480454542fb809209e4569412185f6100a08fc50f023d0476090811c87eb0bbc7fe43c585f610221d1c34515710e861a8834716d908861cb837b0e1d02f61108e69017a4012110c221085610b47394221a05210bc737401b8442006a182cb4d06aa29da181c60b06f64e8217dc6030f5505e6096817885f3140c24342f58b2623aa177c7371dad0b2e18b8fee85430a0c13a8f66852716bc9fc4229a10208a485242898e563b4a138c2931e810616341818484970b2c187424585962b3a117c351052108b61178245045a39ca122c429081e39aa117ce6d202a1074811422d88224062114c4171d41088611092b51ce5088620a8220816b02d472684171f45088620e8e68840340bc1388f82837b2e2c5b88b8708822b9a0ccc015010d06161ad8b508307012c15041718c4205c209bc495026d05ce02482f4829311941fa412580922642086c24b0a9d041e02482f881ff194c12240fd84224422069c62b080103460248478818b083429f40bb8e221b7205cc2730ed502ce02480b2816b3e547c984111c95029e59782011659021608686cb202a105c736407b80f6108456c407ba0c6102c8344065859a2812030c0a720d500de01980bf0043001c116401580c20e24010817300c2008431f82c701fe00546308064802b0cac07f8229004218f4a1780531ad6018431f8623152e0f143138ddd0d76186454193630a3637ac04281b1006e) (ReplayFast.packedGroup 6 0x11ac27886990c4e01720a4d16922d617d20a1c75d07160ac48fb41318b7617d4278846b06ee47e40f940c7811e0d7c1be821d0eba13bc34681690f92211c9f085d70562473406390f500b903e61be8a57011e0d7c3ae82b10c9e0c42063c1a90681030610580c680e304c4583814914d2054c0a48a6901822bfc1268b0102622c1c57e841b00e203e40a183f281f305245348131160e2bf40608aff01f2050e1e1821481f31efc3e680c115fe04c45838afd08363d448078af681832bf400a89ef08c20934580814914d22bf41d78071018245e41db832b1bfd03060a48a69049a2c040988b0709ba2c0c33a92390a362bf4038801513de03041d78143201e2bdc56f80cb0bd256ec07c87bf03c61fa426384c5078211a4a008449160a4204283846b099a42120a1c3af0e6a1ccc3e087c707e60fdc1e085e7089218dc1fc8142849b052453484e302622c1a10ac4dd160501c600a89ef00e22bf20a9c4e71611053624686e10a5d04c60a48a69029a04c4584414d849e05261268b0706422c2c38980c1002a27bc0a98149161213ac56f806d15fa0684a55814d15f212341ad81e9908a0e3a074c713034207bc0744149849a054c00a89ef160e0c8458581491606054456f806d06ae24420a4c24d02a600544f78adf049a2c1c1908b0b0e2608542be87fd0fe601b41ab956512222be40f48afd0d1e0c84585824d160e05ac0a483c127c2119c9938b05266a13f2190c24d160e2b7c57e867d06422c241ab85e92972200441282f6864310ec19084d716050c8645880c1049a2c1c56f843b0cc214bc57c84eb15fa085419087410f2a0dfc1de8afa8a5f123430285ee89d70d4456f443b95be15241268b07160208540b580c1116210ec5848afd09d62be429795b489d70d6c341848d086618143ac84eb0cbe3c4ca1b858c8a5f1d14400852f0aed1526126815288770d5c00a89ef00da0934583871528f64ada1b4c1511f990c860a88c52849b2bf400a89ef00de09341159353073249549eb8e1a849b005423089ee8183187c0598afd06d22c2421d80150c4e18a44f78aff15ee152453480c100de084c89787350e621d143f68779064254ec40e8af916060934789834309aa51ec5e945498c522bdc3138aff002a27bc21d836916122bf40598549160e13745818675078623e43e887d70fda1cec26381e300e244ba2a4c62715fe00544f7836916122bf405987151a4201c60388ade887710ec57e436995fa0da421dc41b0c4e2bfa20dc45b0cf50da61b48b0715fa02cc00a86270c5227bc57f8af709ce29a40378213225e1cc43e688f909b62c0a1b4c5730182093e5398a6881832c1c00a8627018205ac4f78aff019a085c059861f15fa01bc897873102ce1f34401843b0aee030c20d80871af5030600a86270181054e33e8b06826300540988369161504c600a89ef0cfa2f0c3fe879f10021e641bf8afb0cfa45946368adf06862be41de92fd0cee4da45818b0502a6093412786c116022bdc2a48477026214521b4c71513de085c33e85350af62b7c1a983688cfb118c33dc01513dd020e00a80828cf31124227820304110cd600480110105096619a82588cbb017c27c46459b9a197222fc48308bd174e8058de707de40ba1cfc64521b90abe7b590bd055e3a921a0c4c10681043e087839f009a1c6a105c5d304150c8e2d183da85df0c8c1774671a12238941f190a08cb7196ca208421209e3dc418b8f008ccf027c203465da05a38841358fb88433430484683ef1c3d071e0e382188b9317249ba4657a6b61dcc14b86c90a2119560eb8ba08c5b107c804455f8ff2380a2adc70d106a36b41308dc086470c8caa341658e121f241a0816514a50c962df940f0cd1033e06580cf143d038e04880e2863b16fc33342a19ae609cc72342298d9a0cc48924105820a08a213ec31d04eb09d4192427184fa0a84138427da0423cbc13e8ff6868f0d1c137452b93fa14d450043799c363a9407590248207040c1bc8af48a1714ac59a8b390a522cca1bcc537175506b62ad8379035909be2af826f0c590d2613c82851b090416082834884f7142c13d8e1704fa36ca13dc28704f63d9a06bc0d70e3d17ee58e85fa8a5714dc29541878d4a061a1bac5fd06e90ab625c82ac847708ec39c4653802a004a2cac3450fed0a9611b82a4834f069c31f433784760cda1e8c5bf07a109be07880ef1af9082613782090d210a3e2ca8687051d029e1a380a6823b0474184452b8a8214aa001cd7b0006384a326c3e92129191e17092588c5f543c0ef462d9bc203b4737462b894a3082308c0092355182619883710519180e07f94408bf7004c9e481c08a2f065c0cc4075804e01d227fc10d2735117e3e4851687af117c27f83eb07da388a086c19d021903767c780dd01c20f5a2c4cee31dee0fbc6cb410d821a45842c494ee8bf303ac74245eb9e6e3e0c1328de68bbf03c40778d768a5714ac65045d384d609846d9456f8ade3b8a172d44121724484172445185aa03c478d42e3a746166417184508b9f2e2c5fd8b868b5324ac5b5458f821a120a2b7ce2b082e3bc22afd01f1d3e03ac70a4555800e09222a6c7150d290c8e14282791b590bbe796900704fe376a172cb2b05de0c8a086c19d22c204347bf82e48a4b1494918901e8a4b34e4734841f1cd91416aa08f2f2042)) (q (ReplayFast.packedGroup 6 0xe2126c0b30a49089e31e86270d89087e00a861b291508566bd8dff082e3832103c4ef0a8613c20e0c79b071d063688183371e25060e0c682d10dca060a0c6c5d50d3e47320c1c635217205ee352847082db4d4c2784161a4b200320aad08b1c3a0f8c84d413d8e26081a093c4af0fcd04460ec8055895e4f249c14053831a18445b384f3107a0154029821f0d2d03862dc86490aa5034628f85291755028e0968aaa81430fc428c40958e060dac12c408388ba4f92040c5fd0d7901de2db801500260b4423586330be9015e00a818b02fe165a028d1c3001900e60518f3d00723e2c8228051209a099c2e680771bda009c1f8805680ef0054028904d208a01dc1f583e52076055481f4077802a028c79e8077005a00ac76d817b1cf101de01c8f8b00a241342e680a31e7a099c02bcff300920a4c9fd40518102015c072805121ca40ea028c0a31e7a00e47c5904500ee37b42118e7907da16d4025826500a2454c41f848f083e0a6c9ef904a81030144822803b008639e4211903a80af014404080572075020640d805080ef0934028801500af411420f840b0846412c82181a31cf10146028848f00ae410c03b920f207501de76d9045096e125c82584210846140c82791371cf1015e8228057081640ea02bd1cb00a33fcc028904500723e2c0518f3d00ae40ec2da81830d0a37b202bc05121c6015c82185bb208a47ec2088e7880af00e47c58ded208a03c42dd80a31e7a09848fd8e790212004c2cf904f044e3d32028c0a31e7a3b6c016904500723e2c81f85d100a23fcc0248261010640ec04085b3209e438c6f680f107ce01dc394871921be0f2ca02904300ae3f3a040c0a31e7a411481f8ff3009200e47c58261010640ec028808121c637b2041c3df15a5020602480f105cd01d62e680d10eca1c742da826107de17b202bc11701424bb45644039807203940518f3d1fe601d48268057209e020481d904501de0fac73c82fb083e102c8259043034617fc9ca84b68103015c82780391fe637446f680eb0429015e01c80e501463cf47f98075209a09e40248057010240fc82280ef0b5639e4016840f1db6410c0eb8d528103015c04080e120850206031803901ca3fcc11b904501de03c473c8ded007e025c0e085fb01020e7c0b092c908f6049a02bd03b0842411201cc0a31e7a3fcc03a904d04f216bc02480951bda00e481d844b0eca1c745718685207d00e604a8ded00ae00e404140e1883a106473c928f209502560518f3d00ea41347f9804906ca40fc88687670f0e09e4a30848280eb03846f680951cf23fcc0518f3d04ee01d43c4813d207603ac872800528c2496203ac13d207616ec7f980951cf203846f680eb01463cf413b872d05d240fc026807510363b6c0b6811085d304f481d8ff3012a39e40708ded01d6028c79e8277046e411420890430b3e413c7aa82278ece1e1c083413d812a39e4211904481c3438c81d8199242a025473c8237085e413c1d185b70a2e17fc09e409586623fcc02480a31e7a09dc04a80e1207e0134113904f19f20b1c16f903b20962b4c24b853d1db6075c038422781463cf413b80490b6629ac07291f920762b4c20a842b091e410c82581dd03464f2425b866f0b364e52070c09501463cf47f9827700922d0424184450bba0aec1744095864240fc031809509f2120c22285dd05d2514c15d856c812b0c8481f80630bb20f6c8b080a31e7a40dc881939b09fe038404a82bb06323b6ca0b822708190c861f18320866337b4196c057064700cc041417b82f60662190d1f920750c462d7827f273e4432173c3e714d504460889036854b1aac8e640a381460b0c16082a5209d028e8b6903b014639e401e91a7209e10ac20a904b0ab2410a051c0a322da40ec217842d0746413c82585c31a5d0b7e00a90c8854b1bf473c425d8b7a414a12ac2cd16a906460c89154849b438c81d421599f239e204fc09f032501fe03f83228113031c0598215049a0d7c18d85fd0111093e5d982f1143909363da82148263017c82e40c7a49e0054059804918da0d6c0cc83dd018e20e471182791b75031e636819906b6493c0598131065a031c304838e826316dc12680b306b60f746368199249e04c48e180c682630124038801503320d0c927813102520b64293925925ae03043e48373144628ac51489db02a219d4388820d276504c60cc8015009204c2126c0b318da0664927824d049e1d7416f883a849f1804059835b0ca616dc1758849238620243d1424d8166095417384f90ae2022410ac0b30c79082e195819883e7082c1bf81f284170054059820b06fe29ba105c04914060e2c03880b305ce02b40618b3b2ad62d2c2318ad11c9907ce05981f304160ba415285e10f35082e30b861301664a7c14b800f1062151427b41f383fe07e432e879a83c716e435284ad03c6133a0a3c4b5028d04e678984830b19049e09c812683c71b7c261854e8397072c12e800c83a306340cc41a98b6616020b4c62f22ce0c3a0a9c5bb238505260cc822482871aa498a40f98ab603041f683df01ae251460440c7870e03e40638143002a04c402482d4826320e478d40c7818e03e4047835f06fa0e1c1c5875d06620cbc42381490ac2134c098414986fa211c047835f065e0cc43ae838b0032031c07c84bd0aa2152c0e88149051a) (ReplayFast.packedGroup 6 0x52dc37a821327da0a7460a814f25761d043a3879502ce0ca48978c330c4e10cc17e8c1e853b0d6c6ec417780de084c40088030e8a059c0bb81ef04d103d61508aa9002a28d414c8c2900de118426d8c3b06d21d1c0b3829d01ea2c540578387176d0a865398299988230a403b8aa9002a28d414c8c33019a116c15082690e6a20945ac85e906ae0bda150c077155201245db8387028a0e243358b15025a019214cc29900ee13ca14cd1230c4e30a400a8b5924aa435c31e90f518b6470c1db93f701f1017e02f882080733d1c032831700710a46360846a850709f40b0d1cf22f600140b0426d8562133a0afc15f053109a61099294832306445e740fd825a14e471380fd01de0f3211cc3890185080675f8d9c832f00f40cc875b0522065c9b8803c832f065c1008ffc832f00f40cc8197007a2a1411c937120da08e41348fba847300f40cc8197007a06645f082a104da0a0c7248015058208e2150c03d054248fc01e8be103310a8601e819917c209b414182911f220a842178f8c8543172401e42918a2e00f2139c07706bd00f63ae803d04e60a449fb842f0c890a4601e875d05220a14135917b1f2d0a4601e875d052209b48bd8dc085231d748bd8e0084e709cc01e875d052209b49088d6e85231d749088d7e84e700f43ae9211230100f63ae8273007a4844738403d84e600f43ae917b1eee4fdc217902c84e700f43ae8273052248447234291807a1d748bd8f7704e610bc9fb8f8084bb19243e2403d855637946f1875d052200f412e82a085231d7440a8291058235ca148c75d0492170c6f2825da2f610bc6ed411982321a0206fc627263a037a119c0ad15cd07d61aa932a82b340842e5900c82ab16cc2d7902c821f0a4409a8a6681e3146c5bf8b5517022e2c5b28b7118c605645c2854715cd03b632491a2811717642874023895a050a00cd17b003242440a585bd0d4e0e2415886688033489c15480191b02108c70c40198d5616f48e1802304ba0064154917b244e022c08780f11ce603b4811410f8d56133400a82c50939022e35583e3180a133400a8e911f3e03ac24e826b071627b2011c6ab04ba473c01182a922f616f491382b505c9006600c91ed03e900660a591cf00460024154917b0b7a489c12e86ab056a0b948b880192386052c154917b244e022c6c090e71d1639847288e9104d60adc1f1876d0e5a04b49d5408b8372387484d81551fce3ed481490490466022c13580eb021d0b967128eaf214219c47f6903101d601348e18fbd04d6505415b40f181d603c47514019959e0e0c00c42c5871627d2133c4c904cd0ade02685d104d65012133c49f05f2005c24242659416115c5bf426394da27d212ac589177e16241f8826683eb45ec0fa85171b3e097477683e30d5616f48e18ec9002a3b541358a0b01d638b415b8ecd220a09520fac25d0d56145c77491a71b2216f48e180151d8e07d47718ed10bbe09ac50541f583ea098c1f3917b1b21098e8bd8ee083eb45ec77141f38666212a012c2651d7600946d941d38e121bca0e6c0150d2507161d686b8823f07d408f41b386a206ca06dc6270892113c8c280db09d20f1424f84cb2759055e33086f0828329441788c3081f70dec0e6407780ee18fc8b2818f14e605042dc80fb0dc21b4a0a0c0fb0712052c1bf807718da088c00a863b222643d40358bbd05a903ee1958c6d00ee18ec131862521ea29cc8b28223002a0ac42fa91f70b7616f40a080fb181245e40c7837b06161e4207dca3303a6137407d815706962eea0abc0c10ab60fb40e2414194e601dc31d86250bea16f42dd82b123ee31b403b90f514e600540a08b7f1416121c1bd806b06610506636807722ca063c31d82630c463d6c87a801503e60b54185830d06da0df41bd815702820cf20f9d17906f60c2c172407794e631b48b293f703e60b14158913d0b6e470c03b91730656063c07f82d505cb3c6c13582771e290b1616281f383e645949fb8a7318da005431e82b1227a01dc62d91730656063c07f87911416114430141f3a7ee29cc63686350c4a189c16281f3066e0dec30c848705ca37441dd90dd0fde00241ea8309063e1e42172cc6d14e618d416281f322ca0cdc1bd8487070e189c31293f704460cac0c78dfb1466074c26e84d9064219ac9f982e4866f189c3118635002a02cc30e85c10b7e089c5058b7f0663115c81243218c4e0ba600a8a4683e7186c1c5801524961bac8b282c503e639d4173c53100e202b450142c5a7ee0cac636875d04c618f2152c5d705490a4e255935284f317049e942679b3a0fac6c84265804e00b46cb40a988ca4dcc054406580ca3c0413293f51c5d09961328eeb23f2019431f426580ca3c042108ef880cb3b5c032820b1b4209ac14282811d963bfc76f80a18bb20a92032c20b1b42005476b804900ca280c0788ef880cb01947178cf91dd6099477c40658142082c6d08ed701d6099c15e8ecb1dae0054767910500c902861058da11dae03ac1338619002a282c05082b922f6163c77583e31ddd02861338619002a004c76180a11dfe176431a91c30b42104c355803906263b7a050c20b1b4200540508ef884cf082c6d080151dae01240758a0284cb09942108f0084cb09942118e2e84cb099400a82c51d863b5c1058da101e209dc505426587da082c6d042598626))) (q (q (ReplayFast.packedGroup 6 0x9846c341ad954a04b458841a7869208020acc1cb0c3218540ac86290c6a065c646835b034d056630c8015002618542f2861b070e18f4080828d0d4a17c42d381a5224618c40d68158839700545398199009202cc8bc81010c7a448c1cc869f0be21c2c0fb857104ea06948a8917b000a072a0d3c6830d5a005400984f7034e20ac325828e838f08341aa9556817302e47fb410f8a6a2e92051c0a3021d06e6355863e83270b6c14b40bf807602fc5d04189885610847b24185871608e20c0c52b0a6e1504531417f863201920bed175204902e618c8ed2807302e4180803882eb1a942dc82b1030219a20acca470a16060a0a3c05706cd046623082690f9610d2089c27704d63ac2085c0150dda1bac08580ed06dd042e325837f061e002417940f183723b4a076c38b01da0e0c06140ed8c960e2c58d40e786d6096a06dcff11e6a0c5c76a400180024b7205dc00101cd02de000880a813f0004393403180021d82017cff71da605646ef900d26fe1ef49d2402d805a00bc796402d806200b476840918122408c316902881230244801842520090246210843e8103493c0a5812480ff01f403f40598a62016203fc5ff0c4e23940079143022e005403f861d04f2170c04f86350c4e02cc36286250c52005404880b7054501fe31388e5001e511403f80070c6a189431480150c32437404080bb1bf60e1c1bd825b016e065c00681850b9e0d0c27080f08177005404f40818c4e2394003861921ba01fc28d86350c1a0fe404040918c6a189c36294450c4a18a400a8091016f096c0cb826481233cbc810900d0622377a040c627001e51143128629002a096c01081971bf62d545bf8b891716099495787cf102202ea03fc62711ca003c00385ff2286199c20186350c4a18a400a8013288a01fc30c85a121ba44d4010825b1bf6065c5058b81070e0d1a03fc5ff0c4e450c13c824c80fb17fc00a80130c36185c377807d0166189c2a9840311ca199c8a18bf3000e4384292407d8c2e186c2ff801500261e6c2f286c70c79019e2df823e80b302b4038405389464ef2014ccf9005218f416380b3224e4ec416f80c8805318d42b58015002617c42db82c7010100060148001070a175c266400180020e02014c00107020164033805300fe02dc08583a907a609ec1d5818907fa0fbc08980db0726024424883ff00522b4c00a817f03160a6c03e40db870a03b406d411387a601640c483fd00a60ea408583ab016e0e141dc84ad02260e4c26480ed0912071a089c09107fe0c4c08c410b856e0164029838507520f4c08583ff01220e4c25184c909120c5c1d8410b80b20f4c1f78053075201fc1c2818f01da00a4a0d839309220ee2049c07709dd016602c83fb00020e04226807e80b30eac0298059194e01fc1c28319062632948628cae80b300041c080590125036e18c83fe81270c8c03f4091892a47c41ce40298b5a00a41da87af0fb201fc2b2856705f633ec237810b2825014e03f8d63070900fe0488093032500060c4800100fe0e141fe8393007e162c2df83a5082a0e6c2159395077100fe000839303120ff406d83fb007e0f8408983d2807f036c1fd80530e32204c03f8001072606241fe811307a6172c0a3918d0d1e00fa0a3c32d032d00fe1c284a3271200fc37583a4807f0e14251864900fe105401f4113870a128c03f86a527121bac1d2838b0569036e1c280010726128c0c483fd078201fc2b2856307c6044c1e986a527121bac1d28415073610ac04b83b90a0631dc06d8404822706241fe82990e32204c1f1838500020e4c25186490b964ee41c2827f050e0ea412e83aa80a706241fe838505560a740f3403f873610ac04b83b90a0605f49d6400180fe000401f82f3070900061fe8001092212540a381130fb61eec029414787fe046603f8385076204641dc400180021ebc38c87d90966014a000c3850aca159c0ba84b308de11b4000810b0b0619041da83e107c6051c65281871971051e1ff8147070905d63ed87bb02ea014e14e82ab00fe0e140f683d30d4a516c00a8cd9096a014a0f6c299194a07b465c83e1054107b61c284b50b721a948ad9175262a329c6588313195d05d60ba87db0f760aac1c281e78766516c1e9407f874e0adc154807f058a0e1437483ff09721bec0f681e70dee159c2b18acb055a076c26f84e7193a2cc47ab8c9080ff0e9c15b807f055310bc1d2407f80fe0e4c15b83ad05520adc1c283a705ca105c1cd42e58bfe517400b84a680ff0e9c15b8385092a12cc39187b3085e0e942df82c5082e0e6c2ff801500260b941e9839d23d20fec1c0809f1b9601643bf807e85cb1ba425686350d4a0c72162c2b7075a0aa215bc38508720ff2150c3c7056e32e2089c643022611d20c4c439070905f626583c482eb0f8415091e8817f02fc0be818902e90ade2b4856723dd0ad620a839b002a17ea155c5690ace0f3a154c3a7077210b41fe42a1a2160f1a14ec3e1078d0a662b48567009a0f8c1e4422f809209dc120409f8136027a0bbc3db08861f720b3c31b227903a60748049176e005414c8387162a0a840a28aa9025a0dec60f8a3516b20664036822f194a363c073835b029e3052074c0e9054208bc5ac40f586864622074c015146a03d461f84630542005414c8c2901ea30fc51a8aa900de03a46218177010e) (ReplayFast.packedGroup 6 0xc4ca0c8f2e8047400c02690210046012a04bc0970d4a16e490793850192192c7f783151fee358c7ff8524812f04a4026902101a2400c0118097009503462e29387019304a47978289062e3fdc0a18fee809b145c02640978d524f5c031d0031e5e3b4c80f83171fde192c8b9842b2045015e9eb8f84809b01349bc9024809b03fc801804b26e24092025c04b03a20342025c3ad01a209c479785b51bbe306c025804d1cda042429281db0a6208cc535404d809609c41d680d11836377c79785b50076075c3d88057012e049c064404b9bbe012c0268f7b201a435424185e300c608dc1d680d101a603cc07880150316057408880850bfe03642848177278103ce29280c900764ec40e6819c81e3546406840d3875a07140488367095e025c0ec803b034608ec0ad8147228a440c2bf84ec81a30a247fb4079a2b64092011c0231da640949558d6306cd008e09480231fde034c18a8ff6804704a48018ddf073a1edc39780231fee094c03c8f7b201a29c4812864b0216034426b8fe2804740942e3802301e1034e76990031bbe0e743d787d90bce306c801902501a612b4078cd6301e1034e812825d203a16b49e8864101e612fc9eb825d203a047c0b581371ac6034a08fc6a926a613b2078d01f1cda14948b682c301e1043e24a93872005034e09480d3020f4f5c80f40ff82ea409207ac3151fdd03c6218902281ab19ac03240d381e239b2068ced305120c5481288631fdd033e8b5846a818f15ac36940b3a802020e05984ab0942017c3139185089e07fc04180d3226a031c0ff85150e06080c00a801300be169c03b8bfc8107017c313844f191610242c9858b0c0e020c066c56b0be9020e02f8c8b0c4e020c31f40c78c7e13dc288851503fe455c3be40b385260ba201fc03f0915027e0ea84c0811733e48fc863e8113385432690b4810303440878ba680d32e745d5853b1731017e034805f19f218fa02fc77500be170486e800500d2449c03494450c7901a6034920e80bf020421c8eaf01020224213805e8113020421c90c281035004034860d0c7d01f62ce852c80d316ec2eb90e50bea001426b937a80bf10e485e402b847a0abc85e8ea5005642ecaba8d670ece1e1c37f8431217238f41bc810680b716e425d805080b329cc0cc40498cd600e60a2806480030164891803900ee0d7c024800100b22d048078b3b224601dc53b801514061aac27084db224e2d145a3817116850166024800100ee29dc01c8b3d029e00545018b4b00b22d3c02d834303422d0202dc001009201645a78b4b00ee29dc00a8a03231203f4038405980920e2c038800100ee29dc096803909a22cf40a7801514060dfc05d8b3e80730124000807714ee00e4038838b043a03d45a790a7169a0164adc8b4a80b30124000803900e20df459f8391043a429c5a6838b169e01dc53b80151406235c46d900f00b62cec5a1862108ae01a45a384d5168a1f845a040398092000403b8a77002a280c10980b3036e00e45a7812d00be0d0c1bf8b3f017605445a3868d039e2d045e987430ea20164091405f8092000403b8a7700722d3c09680151406194c0599123169605345a683050e2a53da01cc6d1036e02cc01c90a7091a0d6c0fb81e880730124000807714ee04b436881b7002a280c10980b3169a0c143888701276a2d245a3868d0ab90006000808106fa01dc0cc806b016601241bf805f06be08040a4905d0a2605ec16c803880bf017c03b806b016601f41cc81f7108a20b203ec0b306fe022431d405f80ee01ac059912306be0dfc02f40018092000403880b3231201ac03b835f0716017e063863a800300540db80c3002a01ac02480770002017c54f89db15222a740cf843c80bf005400080b30c7a012403b883900be02b403580770332052c6b682611ade470c2dc8d8280bf01ac0248a29144e0d5c35b400180ee01ac024900f00b601f4000805f145101f6024957a80b743d436391268003083489180b30a3a0d0c807822b00ee012402f8a171436287c067819f000220e486981e68003012450b8395041a0d0c0cc81b7016628840a2812f0002069c0e5815124b214048cb80950906288c02d811f27c1017e10691230686403c0db80b300920bc40368bb5176203341c8819f00be053c0a88baf17721a341c7838d051a07040e784d50dce100c7af920f104d017e04f8d48807b017c5398199007a1aac53981990401017e539819900d61dec02f9189073208940fc86a500fa0fd202fc77b14e601ac1cb808b06fa017c07f81ff00fa035207fc3970ef604c4354806b14e606642ed405f81fe1fec02f408b872e1dec03582e30116035635482d481171aa41cb806b14e6022c0e481990ef604c42ed408b85c61dec11b8199071e086c04582d51bce0b6403e8821219e035437294b11caa20e2045c69d0f72196432f855680fb0b6429388212282210a035c06b224e05640fc8363002601ac53981990d56189c2f990f519aa113c2ff807d0b3e1a7c0d293fd001a067404541598d560e62035c1590c7e29cc0cc86ab03da05843558a7302b246240f6806b06f600540cc808f22c2465c92c8c7f00220b645678283047209dc1408eb71e7e0f9c0d64239847205fc6fc42399b5651346c24201801a45b404741ed82b2444a0f3c049049d06b60d682f12b4227820e5c1131b0a)) (q (ReplayFast.packedGroup 6 0x2f4c5c340a98152010633080410712492c0008e7481532a1c23b8b9f02a200dc05487f10e96071a054c46708ee4d245cf409780a62bc4037c51b26a5014e28d8537053e1f7c360809714ce01bc0ab8037115a0054378866313da1ee4231867306aa014ca5c406f94ce005430d89ed00020b9c0618ae7002a01bc0438d72812f14dc57380150156186c17380010a360a7c29b87df13da118c27280370e2a085c054857d012e07bc400846708ee1fb49a38aec8157146c14f87df09ca1b0437886650da618fa04bd3ff08524d6c878861b043e000417380710cae06741458e52811b209405b407b805218fa02dc1d305a9015e0c7918880a300540c8404383fa07ca020c6610931009e013822e8077005402b403780822d340288af301622e2401d8ba9002a403c5098b5f041e11841938733102200dc5d6860f0a8206fa01bc04300822d340288af3002a284c10780b11712118401d8ba9201e2d7c19387330ea2138c5cd80370a7a070a021c041169a014457980150162030c000804280a32e240208b4d000200ec5d4807707162a245d6860f002a403c5098b5f015e032c08c8b9b0aa24b42020c04101ca0e241c38af300ee2a245d6803b175208ac5c4885107320d0c230854102dd00de01d8ba907162bcc09a803709c62e6a021ca89010e21446b9403b808600ec579837b16f6067c0288bad0e2600541598a1280a30e24021c0151426118c5a6803b15e614dc05580010422010c95280f6808700ec57981eb184d00ee1c38b4d06fa0e2c5bd8bad0d6a00ec020c015142500ee10b846324bd00de24d8a88806b193c0b4402b99fe0f42005c015006d00261c3800925b612bc015804300761492004c03b0082002c1648035001200140288225011e191c82e912300f60e6415882230179014601d800b0056010c02d8051238e11e409d838906f6448c0de4051808600ac0208051001600d401d8009011a092c32585d2811b014401a802b0086304c046880f04bd023601a802b00a2010c62b805b00820e8409f83890cd6023202dc051001600ac0208035008600ec02d8c1301720e1c04b40b9800e001406e82f507b5018e407833a80b70014004803b008600d4020802b0016014403191c700f6016a031c2c90e0a19fc1228c1b238e016c19d82e101cd016e539834480a300ec020800b059200d4021800500a2191c006405180760104005802b006a0024028805b0562092c04640518056010400486a50d3e0142005c0350086002c00640518fa60232005d1230172010c01a80510c6a15ac2db802b0016001c00285d920ba0054318818d0d224dec03180108173010c01a802b183600d40208225005600d401d80110212449c132408d9ffa096479b407d8496166c15f402b805601f4000800b000a023430c80b906b60d641c38145019218d462d862a819318f40d8862703e102e60158001070e4f349a9408d807600ac02182d306dd00ae03e8001008200d4021803b000e0e1c1c491230172081408480c901a20234164836f06f616942e7807b0eaa45c401540d1a24e0d2a046c0c9000201f4046853f09060af40ce40c9806a010c006408d808200d405c820500020e241c3807d06f6448c01a80430b9e023463690f68173448c03e8001008200d4021803b001200141cc81f7044602e403d82b100a202f6125878a81731c243828635067e13ec073409789be20ba028c5b700a101f60208035008600ec002807d012e003482e825709f618e204bc07d000200d402180050732003415e81f9108501f603b835f0d56010c000809700ee0d7c0358387028a005430d8343006a04a48ba93cd09c2135c403807d06f611fc10c80b90a6e16a204bc0010082010c01d83870592025c9e6882723ca0c0a05ccaf115da04f457a409780ee15e2049c627288901ee63f848d06e201ea03cc6290c4a189c16b88e480c7322c52340578c52189c8d84053a37a1532026c6ed0179012e2a0802f8d6a30348e840238bd2542200ec0010023008c031848f005e004481286a5099a09b41488ad68023018c0268023091e00bc0088009003a046c0b1804b227a3c3c7c2902501c2078a026c023091e024c025c02f0d4a4092008c5d709924df41ea80112342194415886270ad500be011804b005e01347978ed3091e018c264848905950136011848f00c600bc264848900963b4c812825d01ea3fda017c04b2042008c031804d1bbe015c812825d005e0a1c7fb402f8046012c02b804d1bbe408480683e900c609742e3802f097e4ddc02940579da63cbc18c8ff7204a3b4c24780d100ad012e03c817d009603248014023812e3b4c05c80230193010c1799024804705f401140b9812e3b4c40d8063094a034c8124097a04a025c7978063094602e42df85c50b72408c8018023085e0c5c9e78e6d1fde005407640b980c6128c064809780c64094251864904ba171c8bd866d0d4a008a031c097204a12c403184ad0a4a469c0484063812e409425a84b1095a3cbc05c86a900c5030606086ab02a5025e812901d012e0364078810f1da503c625d90030922407c02092ab1596076c0a340d981b23fdc79780f11da603cc35285b9262a0c4c7f740f3809612ec80140f19e5e036409480b881b3025c80e91751da6124c0834097812e3b4c25d80d3a2ea008c35291751fee061c325866b1fde) (q (ReplayFast.packedGroup 6 0x240ba805f00065104034800900b244f400a83350042017c02e800300fa0a5202fc0090033489c02e81610006010c00c917b085e00d202ec0032225011e2f3800880873a94020c175001100ae001863a801318fc001c0410056006c00180090416003406f912305d10026020800900dd0106020800500210106001820b0056011c6fd402b803600ac8b0805f00b900ae1058627224e006c2db80c7187a17f40d2806321aa000c00640098036448a002c015000201dc1c3800500120dec1c481bd00ce0102004c043005600041c4800900d9010e0358043149e0bc4617406d80860502015c04300020e1c58882f113e90026388800500020e24004837b068601dc01589e11482083409682dd011100ae3888001071200241bd804300ee0bc41078aa5183a00ac16e8250801301ac0218001070e01dc3f582f1185e2a946168b1114c230c2002c0050086000403b8087070e448c1c4837b22f600340de848323c201ac03a40058086000403b8087070e0024891838906f600140de806b011e13c409c919680130004002806d0036010c000837b072e0aec00482030132057c07d92a702cd0026036800105760e5c1bd804302ea01dc04383870012025c035835f056244f404f815f1e3643ac1318277022604b472280eb13c101b600d800100ee0e1c1cb8095001218fc31d81750c4a025c035835f056201b404f865a812f00041c3807729c20192020c00107120dec1c3807714162e2c5b8803729c22b9c1078041005d0256000801b0592010c1c390f5163a038a021c04300020e640fc91eb057a444a049c0ad037502269da8a4909aa292a042c12d0175020e045803480ff100c202858b0aa901d62c684f0800710e4001406d8b7617d2030c03522f600d403680610a0901b601a90e30a2e09c2030c0c104f90176105800c806b007401a8004808f05d45c140438036444a01ac1752109000e01a80431ba2022c2e0925721ba12840014043a2f6495c0238043003612ac02e8f4308aa00a202ecf6d1ede0a1c0144047877e006c907917b01060182021cdd1003608f40218047241e020c13e40478036010c11e84548087495c01484ab0106006c83283bf02fd00260048590807f432c70c403ba27e0d742af402b86ae01b4388820f0f2d006e015801b06f6186c03b800526a60a94355803b04e500ae00d801500020274015935319da449c0088197044e0992015c01b0456403c021809d000200549a98ced007e0e2ca2a802b04120794042403f80364d4c37780150186006c807935319da02542b88001045633fc0958509010900ee2db86d30bea033c1ba93e1040d006e01d801b003900f601e82728077006c04e806e806b170404183b68037001403b801e801f1b4406a400580ee001431f86190c7a18a401f8035070e025a002c63f0c32003c86e8005012618f2007c00f0bba18f2007c1970332003431f861b09ee003c89384a907b2135c9d3801a801f18fc0cc800d0c32185430d84f7002a004c139863d02ca06c42d18627288a1f8ca10832f060e017400788e504421c841eb8074806b2f2401d91f5006900ee0cc803b0c7d00d60cc863f002a003401a8047141600a413780750c7e01fc08040758c3645bc1c394e123be0192023cc8b007e066431f8619002a01d4023803b814200a401d80b3011102860148015141633b41374047801200d4023826516aa282c15c8085016a085416680eb1cb901d686e8035049209945058085020a02d40f0821500ea17e204bc62709ee005424180e700f2001458e82d921ba00d413294e10add00fe0cc863f0c3213dc00a81970c7a0e1c0738079163a001486e824905de1414211840b010a04141428d7880670054019803e8037025c00d80a2812f019c00d86ab014e0d6c00a80870b2a095401d8ef51df60fc46cd4067803613843548039814600e201dcced0c7d006e00d803b070e46240008015020218d40688010807706e48c4401ba6a6448c1ad84e107160e1c10e854706fa52640ee803b002a021c00080971072019c16a851d249e006a033c2a709024b0c03381931ca9025e0008d8b1bae0c5c6f392c31b4d00ee01d8598806b37ec01a94b280df0c8431e40358a2e37ea00fc0350c521aac175913d00de0ba482f909900220004963838706be1c94a43801f0a16428c83f8183069901be01a92ed0142444a01ac6ab006900ee184803b023900d61588015072e01bc1748011000200d41bd84c123620c3a037c62721ea316c03782d10cf2322c278850d022900d600a80130d5644f41c3835f07120e5c1bd80350c4e025c62d90d71fa21ffa01ac2b1227a117ca4384f10d9e00d43e440978906037a040c01500261a842ba406f8baa473200dc0010c52189c7078533003645ec72a406980220b240004057965e06ba01ac1b501cd00ae12d8231046900a6020838b0a3600a49a980688053010428d92d1008201bc29a80150a3602040d582ff043a00ac1be81df070e48440008b4b006a183c16a80db00520c92015c2ff1422004c02b865503560e1c0008b4b0c1e02bc73a802b1ce501be020851b25a2005450a8041070e00045d584630021014e1c380008083010403781028083146c029809700de116429e8b99002a2844056804100ee2a1a020c6c102d602a428a8041006e0d540cd812d103e28440dd87530e8a) (ReplayFast.packedGroup 6 0x900ee0074000801100060054007801f045a10dc0024001803600340008003022e001c00882c9004600ac707800b28aa553a000c01700ee000c08b800700220b24011801900f2239404d85270002065c009803c800301c400080110142029453b4013802600040ba82d5071e0e5c0ea40198026000c00882c900320e3c040822904e5005e03b8003022e001c00882c90002100c7b184051c1e005c29380130242008402d400780fe091c01280070486239420385930d92033400c4025a39e0022011c29b0046052c00440238022000c72a829b00ba182a008c011003900863d48b26803b448c005801b05d10036891800c802b000c38b400f80063d6a002c001070e004c014800f05e2001400190f5005a2c4a002c029001e0bc40108001000a315403b837b1562308c1a88085033e054462381b301fa1d0c628875109aa0d3c0744005801e083c01482f1000201dc1bd800515663094096819f03661d0c3a88092800b00041bd802906a60054414800505ed005603b82f10eae1d240d9804f1545003e01480210002008c007806106a6004c1bd802f00f900162f48004801f003c00a8077002601b200ac021001e005400190f5000a00a42f4835100e60004002800b08a6007200ac013008d003e014802300420004007807706f601541a8800500e60052007c029004600041a98711001e0094096820d276a0dec025808e804b00a41a980010e2201dc1bd808900b219d4a9386b5072a1e7c01882cf2541003e01483530046008401280771e32017c26a8145013a003a012c023025a1c440148353000a17a40399502804700a40108001006a01dc009837b007e008c0128033013e1e0a012c0870026008c010803500861ad43888077007e0e5400190f5004a188401b8027000a13542f4807306c201a201bc7110cea02340fa402f812e111c35a819f010600bc03183592246110403a402f8e222984096820d018a01d49da80e909aa0192014c02900020e1c00190f515d20254016c00508b6002a014c021006e000401480770026448c1bd802d005e00e43888a87032a0d5409693b502722e7a01cc021006e00b438a8a610a72019c53e840101de07ea017c021006e2a2c02682ed16fa01140428b6f02a204e45d1402980420d0c0db8037000201dc009837b00522a2c0268b7d025a02ec0248151174613545d59359000900a603b802d00020dec0098343036e008401b8711005229f4530812d276a2de402484d516e900a601080370e2201dc016802f025a019c01480ad03f500be010803700ee00b4014802e805b08341078066804301ac00580030072001200dc00321e9004600d80530021006e008808b03ba006c0484011811600b401080110a460b04028801b0d56002c002913d01ae00e413b80f90076037c8a1402d8042026400d90f5233900860108051005a022c9eb83d6805b0014008c02100a2028c29182c10536006c020805700220554045802d048201bc9eb900b1bce40bc80985b1206101be020852300ae0044051808b004201bc0288c1a80df0a6c00d93d720162b4c8189027082a099c80d40118116006c0ba80112061015e29182c100ae0082020c0210a460b040208057a7ae3cda020c5230582028c01093d70081004600884212015010604c80511bce09fc2f5902f0b0a0b5201cc45308c243d4037402180421aac03d40218012008402080a30116014429182c10132006c1c4911324b201dc1398039097a211c3e4816c807300e423e935300ad00861bd8522802b0054010401d802a0072051c015017d028600a82e6813f00540c0409d802a04ca04cc0151639025e00a8a2e812b00544f6408f802a290a044c01513bd021e00a89f081070054516407d802a28fa03ac015147501be00a8a0c80db00544f54069802a27e2033c01513b1019600a8a3680c700544ee4061802a28f202fc01513cd016600a89e480ab00544f4404d802a2852023c01514c9010e00a89f2807f00544eb4035802a27fa019c01513f9009e00a89fa804b00544fb4023802a2802009c3890026000c0128175024a47940118639004e45b402640279caa0dfc2994013800600940ba812500ee0054009808710720e2c31c86250c4614840a285871b1500960048003004a3d6c37840258712000401180030db20d9a011c0150309008609685410042008c522402199b61d4c3a28178803b0e241c38a552a1627da00cc0030c710036174800b801a01640308029001205d400590b8801b002c0068003003a0aec0088083003216d4010842b1fbe00cc01f8339004e1d9c3c3800507c64254086848302e63eaa010c011000642dc014827704c238641968fae8033020c005800d000606247b4400b803207740058009004205d40324021802a015200cc02500110036004801d05820062005c00d00420774005402580b2017a006c003001a00240ba90bc801b007402182c10576077400a8b1d000600240458025001a444c92c4025811600d420a800902ea019c2d980110252009428d801d0536011c1a186ab1fca386c85485f704ee009c03181a9006e1d8c27a85030e220bdc3ec90b31046125423988110d621b5a033c00902ea3daa031c00321ea4532021c009008610bc02fc6d90069016600481750086000c3f2402183a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33261 : (runProg 6 (evenMask 217) (s33261,get4 s33261 0) p33261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h58 h84 h88 h90 h94 h96 h100 h102 h104 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33261 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R Z7523 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),Z4767,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,Z5407,Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6845,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4044,(R Z7751 u104 104),(R Z189 u100 100)⟩,⟨Z987,(R Z4929 u84 84),Z987,Z987⟩,⟨Z2121,Z5819,Z2121,Z2121⟩,⟨(R u127 Z3050 127),Z6980,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4250 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1242 26),Z5081,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2321,(R (R Z6400 u58 58) u88 88),Z2321,Z2321⟩,⟨(R u63 Z3247 63),(R Z7172 u58 58),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨(R u94 Z1534 94),(R (R Z5270 u84 84) u100 100),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6729,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3542,(R Z7318 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R (R Z7549 u88 88) u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z789 79),Z4792,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1936 38),Z5450,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2826 63),Z6881,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4100,(R Z7796 u58 58),(R u65 Z239 65)⟩,⟨Z1080,Z4951,Z1080,Z1080⟩,⟨(R u108 Z2164 108),Z5865,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3106,(R Z7019 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z449 65),Z4292,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R u26 Z1314 26) u30 30) u58 58),Z5134,(R (R (R u26 Z1314 26) u30 30) u58 58),(R (R (R u26 Z1314 26) u30 30) u58 58)⟩,⟨Z2351,Z6560,Z2351,Z2351⟩,⟨Z3323,(R Z7195 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z622 15),Z4632,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5301 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6747 u58 58),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3591,(R Z7369 u58 58),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7608,(R u65 Z69 65)⟩,⟨Z887,(R Z4839 u100 100),Z887,Z887⟩,⟨Z2015,Z5492,Z2015,Z2015⟩,⟨Z2912,Z6914,Z2912,Z2912⟩⟩,⟨⟨(R Z296 u102 102),Z4158,(R Z7850 u58 58),(R Z296 u102 102)⟩,⟨(R u94 Z1119 94),(R Z5014 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2204,Z6063,Z2204,Z2204⟩,⟨(R u127 Z3153 127),Z7051,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4344,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1393 u95 95),(R (R Z5198 u84 84) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u38 Z2368 38),(R Z6631 u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3432,(R Z7231 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z695 u30 30),Z4692,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1765,Z5326,Z1765,Z1765⟩,⟨(R u113 Z2573 113),Z6769,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3654,(R (R Z7404 u88 88) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3988,(R Z7660 u104 104),(R u65 Z129 65)⟩,⟨Z971,Z4897,Z971,Z971⟩,⟨(R u38 Z2043 38),Z5643,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3003,Z6944,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z346 79),(R Z4196 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1168,(R Z5058 u84 84),Z1168,Z1168⟩,⟨(R u108 Z2280 108),(R Z6143 u104 104),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u94 Z3210 94),Z7128,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4452,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R Z5221 u84 84),Z1447,Z1447⟩,⟨Z2401,(R Z6700 u58 58),Z2401,Z2401⟩,⟨Z3467,Z7269,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z726 15),(R Z4741 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,(R Z5375 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2635 113),(R Z6802 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3708,(R Z7471 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R Z7529 u88 88),(R u65 Z21 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4772 u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1922 u102 102),Z5413,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),Z6853,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4054 u84 84),(R Z7758 u58 58),(R (R Z193 u84 84) u100 100)⟩,⟨Z1023,(R Z4935 u84 84),Z1023,Z1023⟩,⟨Z2133,Z5831,Z2133,Z2133⟩,⟨(R u127 Z3061 127),Z6998,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4262,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1282 u90 90),Z5086,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2330,Z6455,Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z7176,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z603,(R Z4558 u100 100),Z603,Z603⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z5275 u84 84) u100 100),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2525 113),Z6733,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3550,Z7329,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R Z7562 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z793 79),Z4797,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1940 38),(R Z5466 u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6887 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z258,Z4116,(R (R Z7802 u58 58) u104 104),Z258⟩,⟨Z1088,Z4959,Z1088,Z1088⟩,⟨Z2169,Z5967,Z2169,Z2169⟩,⟨(R u108 Z3113 108),Z7032,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z459,Z4298,Z459,Z459⟩,⟨Z1364,Z5168,Z1364,Z1364⟩,⟨(R u38 Z2356 38),(R Z6568 u58 58),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3351,(R Z7202 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z647 79),Z4646,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5308 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6751,Z2541,Z2541⟩,⟨Z3596,(R Z7376 u58 58),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z7628,Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4861 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2024 u104 104),Z5498,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),Z6920,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z4170,Z300,Z300⟩,⟨(R Z1125 u88 88),Z5029,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2217 108),(R Z6076 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),Z7066,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4354,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1398 26),(R Z5203 u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2380,(R Z6644 u104 104),Z2380,Z2380⟩,⟨Z3437,Z7248,Z3437,Z3437⟩⟩,⟨⟨(R u94 Z703 94),Z4706,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1787,Z5345,Z1787,Z1787⟩,⟨(R u113 Z2577 113),Z6775,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3675,Z7411,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z146,Z4002,(R Z7671 u104 104),Z146⟩,⟨Z975,Z4905,Z975,Z975⟩,⟨Z2084,Z5698,Z2084,Z2084⟩,⟨(R Z3013 u90 90),(R Z6949 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z359,(R Z4206 u84 84),Z359,Z359⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5065 u84 84),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6168 u58 58),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3220,Z7135,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1470 u30 30),(R Z5240 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6711 u58 58),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3496,(R Z7276 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),Z4749,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1828,(R Z5380 u100 100),Z1828,Z1828⟩,⟨Z2667,Z6806,Z2667,Z2667⟩,⟨Z3716,(R Z7485 u58 58),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R Z7537 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4780 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1928 38),(R Z5433 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2775 u56 56),(R Z6862 u58 58),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4062,(R Z7768 u58 58),(R u65 Z221 65)⟩,⟨Z1070,Z4940,Z1070,Z1070⟩,⟨Z2141,Z5839,Z2141,Z2141⟩,⟨(R (R Z3092 u44 44) u58 58),Z7007,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4273 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,(R Z5092 u100 100),Z1287,Z1287⟩,⟨Z2342,Z6539,Z2342,Z2342⟩,⟨(R u63 Z3265 63),Z7184,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z608,(R Z4570 u100 100),Z608,Z608⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5288 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6738,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3569,Z7341,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R (R Z7566 u58 58) u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4803 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1944 38),(R Z5472 u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2850 127),Z6901,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z267 38),Z4126,(R Z7817 u58 58),(R u38 Z267 38)⟩,⟨(R Z1098 u30 30),Z4964,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 Z2176 108),Z5983,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3125 63),Z7037,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4310,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1371,Z5179,Z1371,Z1371⟩,⟨Z2360,(R Z6600 u58 58),Z2360,Z2360⟩,⟨Z3392,(R Z7211 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z659 79),Z4658,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1729 38),Z5315,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2547 49),Z6756,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3633,(R (R Z7382 u58 58) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,Z7643,(R u1 Z104 1)⟩,⟨Z940,(R Z4867 u100 100),Z940,Z940⟩,⟨Z2029,Z5504,Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z6930,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4184,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1141,Z5037,Z1141,Z1141⟩,⟨Z2229,Z6095,Z2229,Z2229⟩,⟨Z3177,(R Z7085 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),Z4366,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1408 26),(R Z5209 u84 84),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2387,Z6664,Z2387,Z2387⟩,⟨Z3452,Z7255,Z3452,Z3452⟩⟩,⟨⟨(R u94 Z707 94),Z4718,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1808,Z5350,Z1808,Z1808⟩,⟨(R u49 Z2610 49),(R Z6786 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3683,(R Z7446 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z160,Z4018,Z7738,Z160⟩,⟨Z979,Z4916,Z979,Z979⟩,⟨Z2107,(R Z5768 u100 100),Z2107,Z2107⟩,⟨(R Z3017 u90 90),(R Z6956 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z372,(R Z4222 u84 84),Z372,Z372⟩,⟨Z1188,(R Z5069 u84 84),Z1188,Z1188⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6232 u58 58),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3224 u128 128),(R Z7145 u104 104),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R Z587 u44 44),Z4486,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1480 94),(R (R Z5248 u84 84) u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6716,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3524,(R Z7292 u58 58),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z737 15),Z4753,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1837,Z5395,Z1837,Z1837⟩,⟨(R u120 Z2678 120),Z6820,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3724,(R Z7499 u88 88),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R Z7544 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),Z4786,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1932 38),Z5441,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u120 Z2792 120),(R Z6867 u104 104),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4082 u100 100),(R (R Z7781 u58 58) u104 104),(R u65 Z232 65)⟩,⟨Z1075,Z4946,Z1075,Z1075⟩,⟨(R (R Z2157 u44 44) u58 58),Z5855,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R Z3096 u44 44),Z7013,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4284,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1302 26),Z5098,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2347,Z6547,Z2347,Z2347⟩,⟨Z3318,Z7189,Z3318,Z3318⟩⟩,⟨⟨Z612,(R Z4584 u100 100),Z612,Z612⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z5294 u84 84),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2533 113),Z6742,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3575,Z7360,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R Z7590 u104 104),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4808,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,Z5487,Z1989,Z1989⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6907,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨Z285,Z4140,(R (R Z7829 u58 58) u104 104),Z285⟩,⟨Z1109,Z4989,Z1109,Z1109⟩,⟨Z2181,Z6019,Z2181,Z2181⟩,⟨(R u63 Z3139 63),Z7045,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z486,Z4322,Z486,Z486⟩,⟨(R Z1388 u95 95),Z5189,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2364,Z6620,Z2364,Z2364⟩,⟨Z3397,Z7215,Z3397,Z3397⟩⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨(R (R Z1760 u100 100) u102 102),Z5321,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2569 113),Z6762,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3642,Z7395,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,Z7649,(R u65 Z118 65)⟩,⟨(R Z965 u84 84),Z4888,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2035,(R Z5613 u100 100),Z2035,Z2035⟩,⟨Z2992,Z6936,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z340 79),(R Z4190 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1153,Z5047,Z1153,Z1153⟩,⟨(R u108 Z2272 108),Z6107,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3201 u30 30),(R Z7100 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4432 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1426 96),(R Z5215 u84 84),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2396 u102 102),Z6692,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3458,Z7263,Z3458,Z3458⟩⟩,⟨⟨Z715,(R Z4734 u84 84),Z715,Z715⟩,⟨(R Z1814 u100 100),Z5359,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2624 113),(R Z6794 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3697,(R Z7460 u58 58),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z165,Z4030,Z7745,Z165⟩,⟨Z983,(R Z4922 u84 84),Z983,Z983⟩,⟨Z2112,(R Z5781 u100 100),Z2112,Z2112⟩,⟨(R u63 Z3031 63),(R Z6970 u58 58),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z378,(R Z4236 u84 84),Z378,Z378⟩,⟨(R (R Z1208 u32 32) u56 56),Z5075,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2304,Z6340,Z2304,Z2304⟩,⟨(R u63 Z3237 63),(R (R Z7157 u58 58) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4494,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1499 u95 95),(R Z5254 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2477 u44 44),Z6723,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3536,(R Z7311 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z744 79),Z4761,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z5401,Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6828 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3739,(R Z7509 u88 88),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R (R Z7524 u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z4768 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),Z5408,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),Z6846,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4046,(R Z7752 u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z988,(R Z4930 u84 84),Z988,Z988⟩,⟨Z2125,Z5823,Z2125,Z2125⟩,⟨(R u127 Z3051 127),Z6993,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4252 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1273,Z5082,Z1273,Z1273⟩,⟨Z2326,(R Z6423 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3253 127),Z7173,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4508,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1535 94),(R (R Z5271 u84 84) u100 100),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2511 49),(R Z6730 u58 58),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3545,(R (R Z7319 u58 58) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R (R Z7550 u88 88) u104 104),Z35⟩,⟨(R u96 (R u79 Z790 79) 96),Z4793,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u38 Z1937 38),Z5452,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6882 u58 58),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z247,Z4104,(R Z7799 u104 104),Z247⟩,⟨Z1082,Z4954,Z1082,Z1082⟩,⟨(R u108 Z2165 108),Z5868,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3107 108),(R Z7020 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4294,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,(R Z5152 u100 100),Z1341,Z1341⟩,⟨Z2352,Z6563,Z2352,Z2352⟩,⟨Z3324,Z7199,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),Z4634,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5302 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6748,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3593,(R Z7370 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R Z7611 u58 58),(R u65 Z70 65)⟩,⟨Z909,Z4843,Z909,Z909⟩,⟨Z2016,Z5493,Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z6915,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4160,(R Z7851 u58 58),(R Z297 u102 102)⟩,⟨(R u94 Z1120 94),(R Z5016 u100 100),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R Z2211 u44 44),Z6064,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3154 127),(R Z7052 u58 58),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z507,Z4346,Z507,Z507⟩,⟨Z1394,(R Z5200 u84 84),Z1394,Z1394⟩,⟨Z2375,(R Z6639 u104 104),Z2375,Z2375⟩,⟨Z3433,Z7234,Z3433,Z3433⟩⟩,⟨⟨(R Z696 u30 30),Z4694,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1770,Z5340,Z1770,Z1770⟩,⟨(R u113 Z2574 113),Z6770,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3656,(R Z7408 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,Z7665,(R u65 Z130 65)⟩,⟨Z972,Z4900,Z972,Z972⟩,⟨(R u38 Z2045 38),Z5646,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3005,(R Z6945 u58 58),Z3005,Z3005⟩⟩,⟨⟨Z349,(R Z4201 u84 84),Z349,Z349⟩,⟨Z1174,(R Z5060 u84 84),Z1174,Z1174⟩,⟨(R u108 Z2281 108),Z6159,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3211,(R Z7130 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z551 79),Z4454,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,(R Z5235 u84 84),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6704,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3488,Z7270,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z727 15),Z4744,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,(R Z5376 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2636 113),(R Z6803 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3710,(R Z7472 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R (R Z7530 u58 58) u88 88),(R u65 Z22 65)⟩,⟨Z758,(R (R Z4774 u84 84) u100 100),Z758,Z758⟩,⟨(R u38 Z1925 38),Z5414,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2745 113),(R Z6855 u58 58),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4056 u84 84),Z7764,(R u1 Z200 1)⟩,⟨Z1025,(R Z4936 u84 84),Z1025,Z1025⟩,⟨Z2134,Z5833,Z2134,Z2134⟩,⟨(R u127 Z3062 127),Z6999,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,Z4264,Z406,Z406⟩,⟨(R Z1283 u90 90),Z5087,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2331,(R Z6467 u104 104),Z2331,Z2331⟩,⟨(R u127 Z3258 127),Z7178,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4560 u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z5276 u84 84) u100 100),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2526 113),(R Z6734 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3563,(R Z7331 u58 58),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R (R Z7563 u58 58) u88 88),(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4798,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 Z1941 38),(R Z5467 u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2846 127),(R Z6894 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z261,Z4120,(R Z7807 u58 58),Z261⟩,⟨Z1089,Z4960,Z1089,Z1089⟩,⟨(R u108 Z2173 108),Z5971,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3117 108),(R Z7033 u58 58),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u26 Z465 26),Z4300,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1366,Z5173,Z1366,Z1366⟩,⟨(R u38 Z2357 38),(R Z6575 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3352,(R Z7203 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z648 79),Z4648,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),Z6752,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3613,(R Z7379 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3922,(R Z7629 u58 58),(R u1 Z91 1)⟩,⟨(R Z915 u90 90),(R Z4862 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2025 u104 104),Z5499,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),Z6922,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4172,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1129,Z5031,Z1129,Z1129⟩,⟨(R u108 Z2218 108),Z6087,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3165 127),(R Z7067 u58 58),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z511 u90 90),Z4356,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1402,(R Z5204 u84 84),Z1402,Z1402⟩,⟨Z2381,(R Z6647 u104 104),Z2381,Z2381⟩,⟨Z3439,Z7249,Z3439,Z3439⟩⟩,⟨⟨Z704,Z4708,Z704,Z704⟩,⟨Z1788,Z5346,Z1788,Z1788⟩,⟨(R u49 Z2597 49),Z6776,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3679,(R Z7416 u104 104),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z155,Z4004,(R (R Z7672 u58 58) u104 104),Z155⟩,⟨Z976,Z4906,Z976,Z976⟩,⟨Z2099,(R Z5762 u100 100),Z2099,Z2099⟩,⟨(R Z3014 u90 90),(R Z6951 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z365,(R Z4208 u84 84),Z365,Z365⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5066 u84 84),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z6207 u104 104),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u94 Z3221 94),(R Z7136 u58 58),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z565,(R Z4476 u100 100),Z565,Z565⟩,⟨(R Z1471 u30 30),(R Z5243 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6713,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3498,(R (R Z7277 u58 58) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),Z4750,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1830,(R Z5381 u100 100),Z1830,Z1830⟩,⟨(R Z2668 u56 56),Z6815,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3718,Z7486,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R (R Z7538 u58 58) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4782 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1929 38),Z5435,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u120 Z2781 120),(R Z6863 u104 104),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4064,(R Z7769 u104 104),(R u65 Z225 65)⟩,⟨Z1071,(R Z4942 u100 100),Z1071,Z1071⟩,⟨Z2143,Z5843,Z2143,Z2143⟩,⟨(R Z3093 u58 58),(R Z7008 u58 58),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4274 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1290 26),Z5094,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2343,Z6540,Z2343,Z2343⟩,⟨(R u63 Z3267 63),Z7185,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4572 u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5290 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6739,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3570,Z7354,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R Z7571 u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4805,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1945 38),Z5481,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2852 127),Z6902,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,Z4128,(R (R Z7822 u58 58) u104 104),Z275⟩,⟨(R Z1102 u30 30),Z4965,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2177 108),Z5991,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3127 63),Z7038,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4312,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1375,Z5183,Z1375,Z1375⟩,⟨Z2361,(R Z6603 u104 104),Z2361,Z2361⟩,⟨Z3393,(R Z7212 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z660 79),Z4660,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1730 38),(R Z5317 u100 100),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2548 49),(R Z6757 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3637,(R Z7387 u58 58),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3974,Z7644,(R u65 Z115 65)⟩,⟨Z941,Z4879,Z941,Z941⟩,⟨(R u38 Z2031 38),Z5505,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2956 113),(R Z6932 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4186,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1142,Z5038,Z1142,Z1142⟩,⟨Z2241,Z6096,Z2241,Z2241⟩,⟨(R Z3198 u58 58),(R (R Z7088 u88 88) u104 104),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z529 15),Z4368,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1409 26),(R Z5210 u84 84),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2390,(R Z6671 u58 58),Z2390,Z2390⟩,⟨Z3454,(R Z7256 u58 58),Z3454,Z3454⟩⟩,⟨⟨(R u94 Z711 94),Z4720,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1809,Z5351,Z1809,Z1809⟩,⟨(R u113 Z2621 113),Z6791,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3684,Z7451,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z161,Z4020,(R Z7740 u58 58),Z161⟩,⟨Z980,Z4917,Z980,Z980⟩,⟨Z2108,(R Z5770 u100 100),Z2108,Z2108⟩,⟨Z3018,(R Z6957 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z375,(R Z4224 u84 84),Z375,Z375⟩,⟨Z1194,(R Z5071 u84 84),Z1194,Z1194⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6267 u104 104),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u63 Z3232 63),(R Z7151 u58 58),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4488,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1481 94),(R Z5250 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2454,(R Z6717 u88 88),Z2454,Z2454⟩,⟨Z3525,(R Z7293 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z741 15),Z4756,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1840 u44 44),Z5396,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2684 120),Z6821,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3733,(R (R Z7500 u58 58) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3813,(R (R Z7545 u58 58) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),Z4787,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1933 38),Z5442,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u120 Z2794 120),(R (R Z6868 u58 58) u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4084 u100 100),Z7792,(R u65 Z233 65)⟩,⟨Z1076,Z4947,Z1076,Z1076⟩,⟨(R (R Z2159 u44 44) u58 58),Z5858,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R (R Z3097 u44 44) u58 58),Z7014,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z441 65),Z4286,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u26 Z1309 26) u30 30),Z5100,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2348,Z6555,Z2348,Z2348⟩,⟨Z3319,Z7190,Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z4588 u100 100),Z618,Z618⟩,⟨Z1659,(R Z5296 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z6744,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3578,(R Z7361 u58 58),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R Z7596 u58 58),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4809,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,Z5488,Z2001,Z2001⟩,⟨(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128),Z6908,(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z287,Z4142,(R (R Z7831 u58 58) u104 104),Z287⟩,⟨(R u94 Z1110 94),Z4995,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2182,(R Z6025 u58 58),Z2182,Z2182⟩,⟨(R u63 Z3140 63),(R Z7046 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z496,Z4324,Z496,Z496⟩,⟨(R Z1389 u95 95),(R Z5193 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u38 Z2365 38),Z6623,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3399,(R Z7220 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R Z692 u30 30),Z4678,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5322,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2570 113),(R Z6763 u58 58),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3644,(R Z7396 u58 58),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3982 u84 84),Z7650,(R u65 Z126 65)⟩,⟨(R Z966 u84 84),Z4890,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2037,Z5628,Z2037,Z2037⟩,⟨Z2994,Z6937,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z341 79),(R Z4191 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1154,Z5050,Z1154,Z1154⟩,⟨(R u108 Z2274 108),Z6123,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3202 u30 30) u58 58),(R Z7106 u58 58),(R (R Z3202 u30 30) u58 58),(R (R Z3202 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z543 79),Z4440,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 Z1427 96),(R Z5217 u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2398 u102 102),Z6695,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3460,(R Z7264 u58 58),Z3460,Z3460⟩⟩,⟨⟨(R u94 Z716 94),Z4735,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1815 u100 100),Z5361,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2632 113),(R Z6796 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3699,Z7464,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z172,Z4032,Z7746,Z172⟩,⟨Z984,(R Z4924 u84 84),Z984,Z984⟩,⟨Z2113,(R Z5784 u100 100),Z2113,Z2113⟩,⟨(R u63 Z3037 63),Z6972,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z379,(R Z4238 u84 84),Z379,Z379⟩,⟨Z1235,Z5076,Z1235,Z1235⟩,⟨Z2313,(R Z6379 u88 88),Z2313,Z2313⟩,⟨(R u63 Z3239 63),Z7167,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z593,Z4496,Z593,Z593⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5256 u84 84),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2478,(R Z6724 u104 104),Z2478,Z2478⟩,⟨Z3538,(R (R Z7313 u88 88) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z746 79),Z4762,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1873 38),Z5402,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2727 113),Z6839,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3756,(R Z7510 u88 88),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7527 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4769 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1919 u102 102),Z5410,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6847 u58 58),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4048,(R (R Z7753 u58 58) u104 104),(R (R Z191 u84 84) u100 100)⟩,⟨Z989,(R Z4932 u84 84),Z989,Z989⟩,⟨Z2130,Z5824,Z2130,Z2130⟩,⟨(R u127 Z3056 127),(R Z6994 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4254,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1274,Z5083,Z1274,Z1274⟩,⟨Z2327,Z6440,Z2327,Z2327⟩,⟨(R u127 Z3254 127),(R Z7174 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4510,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 Z1536 94),(R (R Z5272 u84 84) u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2518 49),Z6731,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3546,Z7324,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R (R (R Z7551 u58 58) u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),Z4794,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1938 38),Z5453,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6883 u58 58),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z249,Z4106,(R Z7800 u104 104),Z249⟩,⟨Z1083,(R Z4956 u100 100),Z1083,Z1083⟩,⟨(R u108 Z2166 108),Z5959,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3111 108),(R (R Z7021 u58 58) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4296,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,(R Z5153 u100 100),Z1362,Z1362⟩,⟨(R u38 Z2353 38),Z6564,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3325,Z7200,Z3325,Z3325⟩⟩,⟨⟨Z643,Z4636,Z643,Z643⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5303 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2539 113),Z6749,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3594,Z7374,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R (R Z7617 u58 58) u104 104),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4847,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2019,Z5495,Z2019,Z2019⟩,⟨(R u113 Z2940 113),(R Z6916 u58 58),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4164,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1121,(R Z5017 u100 100),Z1121,Z1121⟩,⟨(R Z2212 u44 44),Z6072,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z7055,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z508 u90 90),Z4348,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u26 Z1396 26),(R Z5201 u84 84),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2377,(R Z6640 u104 104),Z2377,Z2377⟩,⟨Z3434,Z7235,Z3434,Z3434⟩⟩,⟨⟨(R Z697 u30 30),Z4696,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1771,(R Z5342 u100 100),Z1771,Z1771⟩,⟨(R u113 Z2575 113),Z6771,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3658,(R Z7409 u88 88),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z139,Z3992,(R Z7669 u104 104),Z139⟩,⟨Z973,Z4903,Z973,Z973⟩,⟨Z2048,(R Z5668 u100 100),Z2048,Z2048⟩,⟨Z3008,(R Z6946 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z353,(R Z4203 u84 84),Z353,Z353⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5061 u84 84),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2284 108),Z6160,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u94 Z3212 94),Z7133,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4456,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1468 u30 30),(R (R Z5237 u84 84) u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6707 u58 58),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3489,(R Z7274 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),Z4745,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1824,(R Z5377 u100 100),Z1824,Z1824⟩,⟨Z2645,(R Z6804 u88 88),Z2645,Z2645⟩,⟨Z3713,(R (R Z7473 u58 58) u104 104),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R (R Z7532 u88 88) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R Z4776 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1926 38),Z5417,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2753,(R Z6856 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z212 1),Z4058,(R Z7765 u58 58),(R u1 Z212 1)⟩,⟨Z1037,Z4937,Z1037,Z1037⟩,⟨Z2135,Z5834,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z7000 u58 58),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4266,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1285 u90 90),Z5089,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,Z6483,Z2338,Z2338⟩,⟨(R u127 Z3260 127),Z7180,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4564 u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u94 Z1546 94),(R Z5285 u84 84),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2527 113),Z6735,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3564,Z7333,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7564 u88 88),(R u1 Z43 1)⟩,⟨Z811,Z4800,Z811,Z811⟩,⟨(R u38 Z1942 38),(R Z5469 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2847 127),Z6899,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4122 u84 84),Z7813,(R u38 Z262 38)⟩,⟨Z1092,Z4961,Z1092,Z1092⟩,⟨(R u108 Z2174 108),(R Z5975 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3119 u128 128),(R Z7035 u58 58),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u26 Z471 26),Z4306,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1369,Z5174,Z1369,Z1369⟩,⟨Z2358,Z6591,Z2358,Z2358⟩,⟨Z3357,(R Z7205 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z657 79),Z4652,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R Z5312 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6754,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3620,(R Z7380 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3927,(R Z7631 u58 58),(R u1 Z92 1)⟩,⟨Z917,(R Z4864 u100 100),Z917,Z917⟩,⟨(R Z2027 u104 104),Z5501,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6925 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4174,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1130,Z5032,Z1130,Z1130⟩,⟨(R u108 Z2223 108),Z6088,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),Z7080,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨Z1403,(R Z5206 u84 84),Z1403,Z1403⟩,⟨Z2384,(R (R Z6651 u58 58) u104 104),Z2384,Z2384⟩,⟨Z3445,(R Z7250 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u94 Z705 94),Z4714,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1789,Z5347,Z1789,Z1789⟩,⟨(R u49 Z2598 49),Z6777,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3680,Z7421,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z158,(R Z4010 u100 100),(R Z7686 u58 58),Z158⟩,⟨Z977,(R Z4911 u100 100),Z977,Z977⟩,⟨Z2104,(R Z5764 u100 100),Z2104,Z2104⟩,⟨(R Z3015 u90 90),(R (R Z6952 u88 88) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z366,(R (R Z4214 u84 84) u100 100),Z366,Z366⟩,⟨Z1183,(R Z5067 u84 84),Z1183,Z1183⟩,⟨(R u108 Z2291 108),Z6224,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u94 Z3222 94),Z7143,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z579,Z4482,Z579,Z579⟩,⟨(R u94 Z1478 94),(R Z5245 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6714,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3505,(R Z7289 u58 58),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z734 15),(R Z4751 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1831,Z5390,Z1831,Z1831⟩,⟨(R Z2670 u56 56),(R Z6817 u58 58),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3719,(R Z7488 u58 58),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R (R Z7539 u88 88) u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R Z4783 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1930 38),Z5436,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 Z2783 120),(R Z6865 u104 104),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4072,(R Z7778 u104 104),(R u65 Z226 65)⟩,⟨Z1072,Z4944,Z1072,Z1072⟩,⟨Z2145,Z5849,Z2145,Z2145⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z7009 u104 104),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4276 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1291 26),Z5095,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2344,(R Z6543 u104 104),Z2344,Z2344⟩,⟨(R u63 Z3270 63),(R Z7187 u58 58),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4574 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5291 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6740,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R Z7355 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7576,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4806,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1950 38),Z5484,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 Z2886 120),(R Z6903 u88 88),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z276,Z4130,(R Z7827 u104 104),Z276⟩,⟨(R u94 Z1107 94),(R Z4981 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u108 Z2178 108),Z5995,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3128 63),(R Z7039 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4318,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1376,Z5186,Z1376,Z1376⟩,⟨(R u38 Z2362 38),(R Z6604 u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3394,(R Z7213 u88 88),Z3394,Z3394⟩⟩,⟨⟨Z669,Z4668,Z669,Z669⟩,⟨Z1736,Z5319,Z1736,Z1736⟩,⟨(R u49 Z2551 49),Z6760,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3639,Z7393,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3976,(R Z7645 u104 104),(R u65 Z116 65)⟩,⟨Z960,Z4882,Z960,Z960⟩,⟨(R u38 Z2032 38),Z5508,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2958 113),Z6933,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4188,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1150,Z5040,Z1150,Z1150⟩,⟨(R u108 Z2269 108),(R Z6099 u58 58),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3199 u30 30) u58 58),(R Z7093 u88 88),(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4422,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1410 26),(R (R Z5212 u84 84) u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2393,(R Z6672 u58 58),Z2393,Z2393⟩,⟨Z3455,(R Z7258 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u94 Z713 94),Z4732,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1812 u100 100),(R Z5353 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2622 113),(R Z6792 u58 58),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3686,(R Z7452 u58 58),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z162,Z4024,(R Z7741 u104 104),Z162⟩,⟨Z981,Z4920,Z981,Z981⟩,⟨Z2109,(R Z5775 u100 100),Z2109,Z2109⟩,⟨(R u63 Z3024 63),(R (R Z6958 u58 58) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z376,(R Z4228 u84 84),Z376,Z376⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z5072 u84 84),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2295,Z6279,Z2295,Z2295⟩,⟨(R u63 Z3233 63),(R Z7154 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4490,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1482 94),(R Z5252 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2475 u44 44),Z6719,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3528,(R Z7308 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z742 79),(R Z4758 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1843 u44 44),Z5397,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6822 u104 104),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3735,(R Z7502 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7546 u88 88) u104 104),(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4789 u100 100),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u38 Z1934 38),(R Z5444 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2804 u102 102),Z6879,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4092,(R Z7793 u58 58),(R u65 Z237 65)⟩,⟨Z1077,Z4948,Z1077,Z1077⟩,⟨(R (R Z2162 u44 44) u58 58),Z5859,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3101,(R Z7015 u58 58),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),Z4288,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R u26 Z1310 26) u30 30) u58 58),Z5101,(R (R (R u26 Z1310 26) u30 30) u58 58),(R (R (R u26 Z1310 26) u30 30) u58 58)⟩,⟨Z2349,Z6556,Z2349,Z2349⟩,⟨Z3320,Z7192,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),Z4624,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5297 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6745,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3579,Z7367,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,Z7601,(R u65 Z67 65)⟩,⟨Z864,Z4811,Z864,Z864⟩,⟨Z2002,Z5489,Z2002,Z2002⟩,⟨(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128),Z6909,(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z294,Z4144,(R (R Z7832 u58 58) u104 104),Z294⟩,⟨(R u94 Z1111 94),Z4998,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2187,(R Z6027 u58 58),Z2187,Z2187⟩,⟨(R u127 Z3151 127),Z7047,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z498,(R Z4332 u100 100),Z498,Z498⟩,⟨(R Z1390 u95 95),(R Z5195 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2366 38),Z6624,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3420,(R Z7226 u58 58),Z3420,Z3420⟩⟩,⟨⟨Z693,Z4680,Z693,Z693⟩,⟨(R Z1762 u100 100),Z5323,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2571 113),(R Z6765 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3651,(R Z7397 u58 58),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3984 u84 84),(R Z7653 u104 104),(R u65 Z127 65)⟩,⟨(R Z967 u84 84),Z4894,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2039,Z5631,Z2039,Z2039⟩,⟨Z2997,(R Z6939 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z343 79),(R Z4192 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1155,Z5053,Z1155,Z1155⟩,⟨(R u108 Z2275 108),Z6131,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3203 u30 30) u58 58),(R Z7111 u104 104),(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z544 79),Z4444,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1439 96),(R Z5218 u84 84),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2399 u102 102),Z6696,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3463,(R Z7265 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u94 Z717 94),Z4736,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1817,Z5362,Z1817,Z1817⟩,⟨(R u113 Z2633 113),(R Z6797 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3703,Z7466,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z178,Z4034,(R Z7747 u58 58),Z178⟩,⟨Z985,(R Z4925 u84 84),Z985,Z985⟩,⟨Z2115,(R Z5785 u100 100),Z2115,Z2115⟩,⟨(R u127 Z3045 127),(R Z6975 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z380,(R Z4240 u84 84),Z380,Z380⟩,⟨(R u26 Z1236 26),(R Z5078 u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2318,(R Z6387 u88 88),Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z7169 u58 58),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z594,Z4498,Z594,Z594⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5257 u84 84),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R Z2479 u44 44),Z6727,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3539,(R Z7316 u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z747 79),Z4764,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1874 38),Z5404,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2731 113),Z6840,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3758,(R (R Z7511 u58 58) u88 88),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7528 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R Z4771 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1920 u102 102),Z5411,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6849 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4052,Z7755,(R (R Z192 u84 84) u100 100)⟩,⟨Z990,(R Z4933 u84 84),Z990,Z990⟩,⟨Z2131,Z5828,Z2131,Z2131⟩,⟨(R u127 Z3057 127),Z6997,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4256,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1277,Z5084,Z1277,Z1277⟩,⟨Z2329,(R Z6448 u58 58),Z2329,Z2329⟩,⟨(R u127 Z3255 127),Z7175,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z602,Z4512,Z602,Z602⟩,⟨(R u96 (R u94 Z1540 94) 96),(R (R Z5273 u84 84) u100 100),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u49 Z2524 49),Z6732,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3547,(R Z7325 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R (R Z7556 u58 58) u88 88),(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4795,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 Z1939 38),(R Z5465 u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6886,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z250,Z4108,(R Z7801 u104 104),Z250⟩,⟨Z1086,Z4958,Z1086,Z1086⟩,⟨Z2168,Z5963,Z2168,Z2168⟩,⟨Z3112,Z7023,Z3112,Z3112⟩⟩,⟨⟨Z455,Z4297,Z455,Z455⟩,⟨Z1363,Z5167,Z1363,Z1363⟩,⟨Z2354,(R Z6567 u58 58),Z2354,Z2354⟩,⟨Z3327,(R Z7201 u58 58),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5306 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6750 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3595,Z7375,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z87,Z3885,(R Z7622 u58 58),Z87⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4860 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2022,Z5497,Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R Z6918 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4168,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u94 Z1122 94),(R Z5019 u100 100),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R Z2214 u44 44),(R Z6075 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),Z7058,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z509 u90 90),Z4352,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1397 26),(R Z5202 u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2378,(R Z6643 u104 104),Z2378,Z2378⟩,⟨Z3436,(R Z7237 u58 58),Z3436,Z3436⟩⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨Z1786,Z5344,Z1786,Z1786⟩,⟨(R u113 Z2576 113),(R Z6772 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3672,(R (R Z7410 u58 58) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,Z4000,(R Z7670 u104 104),Z141⟩,⟨Z974,(R Z4904 u84 84),Z974,Z974⟩,⟨Z2083,Z5683,Z2083,Z2083⟩,⟨Z3012,(R Z6947 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z356,(R Z4204 u84 84),Z356,Z356⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5063 u84 84) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2287 108),(R Z6167 u58 58),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u94 Z3213 94),Z7134,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4464,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1469 u30 30),(R Z5239 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6708 u58 58),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3491,(R Z7275 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z730 15),Z4747,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1825,(R Z5378 u100 100),Z1825,Z1825⟩,⟨Z2647,(R (R Z6805 u58 58) u88 88),Z2647,Z2647⟩,⟨Z3715,Z7484,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R Z7536 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R Z4777 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1927 38),Z5431,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2773 38),Z6861,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z213 1),Z4060,(R Z7767 u58 58),(R u1 Z213 1)⟩,⟨Z1048,Z4939,Z1048,Z1048⟩,⟨Z2136,Z5837,Z2136,Z2136⟩,⟨Z3071,Z7005,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4268,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1286 u90 90),Z5090,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2340,Z6535,Z2340,Z2340⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7181 u104 104),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4568 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5286 u84 84),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2528 113),Z6736,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3566,Z7340,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R (R Z7565 u58 58) u88 88),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4801,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1943 38),(R Z5471 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2849 127),(R Z6900 u58 58),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4124 u84 84),(R Z7814 u58 58),(R u38 Z263 38)⟩,⟨Z1095,Z4962,Z1095,Z1095⟩,⟨(R u108 Z2175 108),Z5979,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3124,(R Z7036 u58 58),Z3124,Z3124⟩⟩,⟨⟨Z472,Z4308,Z472,Z472⟩,⟨Z1370,Z5177,Z1370,Z1370⟩,⟨(R u38 Z2359 38),(R Z6599 u58 58),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3359,(R (R Z7208 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z658 79),Z4656,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1723 38),Z5314,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2545 49),Z6755,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3632,(R Z7381 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3934 u100 100),(R Z7632 u58 58),(R u1 Z102 1)⟩,⟨Z922,(R Z4866 u100 100),Z922,Z922⟩,⟨(R Z2028 u104 104),Z5502,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),Z6929,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4176,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1133,Z5035,Z1133,Z1133⟩,⟨(R u108 Z2224 108),Z6092,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3175,(R Z7081 u58 58),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),Z4364,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R Z5207 u84 84),Z1404,Z1404⟩,⟨Z2386,Z6663,Z2386,Z2386⟩,⟨Z3451,Z7254,Z3451,Z3451⟩⟩,⟨⟨Z706,Z4716,Z706,Z706⟩,⟨Z1791,Z5348,Z1791,Z1791⟩,⟨(R u49 Z2608 49),(R Z6778 u58 58),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3682,(R Z7422 u58 58),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z159,(R Z4012 u100 100),(R Z7734 u104 104),Z159⟩,⟨Z978,Z4914,Z978,Z978⟩,⟨Z2105,(R Z5767 u100 100),Z2105,Z2105⟩,⟨(R Z3016 u90 90),(R Z6955 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z369,(R (R Z4216 u84 84) u100 100),Z369,Z369⟩,⟨Z1185,(R Z5068 u84 84),Z1185,Z1185⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6231 u58 58),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u94 Z3223 94),(R Z7144 u58 58),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z586,Z4484,Z586,Z586⟩,⟨(R u94 Z1479 94),(R Z5246 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6715,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3517,(R Z7291 u58 58),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z735 15),Z4752,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,Z5393,Z1834,Z1834⟩,⟨Z2671,Z6819,Z2671,Z2671⟩,⟨Z3722,(R (R Z7494 u88 88) u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R Z7542 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),Z4784,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1931 38),Z5439,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2790 120),(R Z6866 u104 104),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4076,(R Z7779 u104 104),(R u65 Z227 65)⟩,⟨Z1074,Z4945,Z1074,Z1074⟩,⟨Z2154,Z5853,Z2154,Z2154⟩,⟨(R (R Z3095 u44 44) u58 58),Z7012,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4282,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1296 26),Z5096,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2345,(R Z6544 u104 104),Z2345,Z2345⟩,⟨Z3317,(R Z7188 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z611 108),(R Z4576 u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5292 u84 84),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u113 Z2532 113),(R Z6741 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3574,Z7359,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R Z7577 u58 58),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4807,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1978,Z5486,Z1978,Z1978⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z6905,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨Z284,Z4132,(R Z7828 u104 104),Z284⟩,⟨Z1108,Z4984,Z1108,Z1108⟩,⟨Z2179,(R Z6003 u104 104),Z2179,Z2179⟩,⟨(R u63 Z3137 63),Z7041,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z481,Z4320,Z481,Z481⟩,⟨Z1382,Z5188,Z1382,Z1382⟩,⟨(R u38 Z2363 38),Z6616,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3395,(R (R Z7214 u58 58) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z671,Z4672,Z671,Z671⟩,⟨(R (R Z1759 u100 100) u102 102),Z5320,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2568 113),Z6761,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3641,(R Z7394 u58 58),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,Z7648,(R u65 Z117 65)⟩,⟨(R Z964 u84 84),Z4883,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z2034 38),Z5594,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2961,Z6934,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),(R Z4189 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1151,Z5041,Z1151,Z1151⟩,⟨(R u108 Z2271 108),(R Z6100 u58 58),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3200 u30 30) u58 58),(R (R Z7094 u58 58) u88 88),(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨Z536,Z4424,Z536,Z536⟩,⟨Z1414,(R Z5214 u84 84),Z1414,Z1414⟩,⟨(R Z2395 u102 102),Z6691,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3456,Z7262,Z3456,Z3456⟩⟩,⟨⟨(R u94 Z714 94),Z4733,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1813 u100 100),Z5356,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6793 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3688,(R Z7454 u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z164,Z4028,Z7744,Z164⟩,⟨Z982,(R Z4921 u84 84),Z982,Z982⟩,⟨Z2110,(R Z5779 u100 100),Z2110,Z2110⟩,⟨(R u63 Z3025 63),Z6969,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z377,(R Z4232 u84 84),Z377,Z377⟩,⟨(R (R Z1207 u32 32) u56 56),Z5073,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2300,Z6335,Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R Z7155 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4492,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1483 94),(R Z5253 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2476 u44 44),Z6721,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3531,(R Z7310 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z743 79),Z4760,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1844 u44 44),Z5399,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2707 49),Z6826,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3737,(R (R Z7505 u88 88) u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7548 u88 88) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z788 79),Z4791,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1935 38),Z5447,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2806,(R Z6880 u58 58),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z4098,(R Z7795 u58 58),(R u65 Z238 65)⟩,⟨Z1079,Z4950,Z1079,Z1079⟩,⟨(R u108 Z2163 108),Z5864,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3105 108),(R Z7018 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4290,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u26 Z1311 26) u30 30) u58 58),Z5123,(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R (R u26 Z1311 26) u30 30) u58 58)⟩,⟨(R u38 Z2350 38),Z6559,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3321,Z7193,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z621 15),Z4628,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5299 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z6746,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3589,Z7368,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R Z7604 u58 58),(R u65 Z68 65)⟩,⟨(R u26 Z875 26),Z4812,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2003,Z5490,Z2003,Z2003⟩,⟨(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128),(R Z6910 u104 104),(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4152 u100 100),(R Z7839 u58 58),(R Z295 u102 102)⟩,⟨Z1112,(R Z5013 u100 100),Z1112,Z1112⟩,⟨Z2189,(R Z6028 u58 58),Z2189,Z2189⟩,⟨(R u127 Z3152 127),Z7050,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z500,Z4342,Z500,Z500⟩,⟨(R Z1392 u95 95),(R Z5196 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2367,(R Z6627 u58 58),Z2367,Z2367⟩,⟨Z3424,Z7229,Z3424,Z3424⟩⟩,⟨⟨(R Z694 u30 30),Z4688,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1763 u102 102),Z5325,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2572 113),Z6767,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3652,(R Z7399 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,Z7657,(R u65 Z128 65)⟩,⟨Z969,Z4896,Z969,Z969⟩,⟨(R u38 Z2041 38),Z5639,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3002,Z6943,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),(R Z4194 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1167,(R Z5057 u84 84),Z1167,Z1167⟩,⟨(R u108 Z2278 108),Z6135,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3209,(R Z7117 u58 58),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z545 79),Z4448,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5220 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2400 u102 102),(R Z6699 u58 58),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3465,Z7268,Z3465,Z3465⟩⟩,⟨⟨Z719,Z4739,Z719,Z719⟩,⟨Z1819,(R Z5374 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2634 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3706,(R Z7470 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4036,(R Z7750 u104 104),(R Z188 u84 84)⟩,⟨Z986,(R (R Z4927 u84 84) u100 100),Z986,Z986⟩,⟨Z2116,Z5818,Z2116,Z2116⟩,⟨(R u127 Z3049 127),Z6978,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z390,(R Z4248 u84 84),Z390,Z390⟩,⟨(R u26 Z1241 26),Z5080,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2319,(R Z6392 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3242 63),(R Z7171 u58 58),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4500,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5269 u84 84) u100 100),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u108 Z2493 108),Z6728,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3540,(R Z7317 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z748 79),Z4766,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1875 38),Z5406,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2732 113),(R Z6841 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3759,(R Z7522 u88 88),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33261 ok33261)
