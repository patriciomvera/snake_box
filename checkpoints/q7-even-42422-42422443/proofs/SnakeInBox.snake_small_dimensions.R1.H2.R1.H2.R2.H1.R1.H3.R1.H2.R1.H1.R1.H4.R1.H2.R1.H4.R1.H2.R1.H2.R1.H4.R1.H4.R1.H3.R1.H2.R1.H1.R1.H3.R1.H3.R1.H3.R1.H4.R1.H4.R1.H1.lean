import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s39714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304157569216) (lf 7231862348601457147924) (lf 57349)) (node (lf 121506572230797) (lf 819750800632234030) (lf 121506572230797) (lf 121506572230797)) (node (lf 12550824107) (lf 819740899189112860) (lf 12550824107) (lf 12550824107)) (node (lf 68725718491165) (lf 860280998322323492) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 8707691955289546227748) (lf 79790579942186610048679940)) (node (lf 11342749829) (lf 117660831105100) (lf 11342749829) (lf 11342749829)) (node (lf 118211393151111) (lf 927833890268758056) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 882810542673657912) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398537) (lf 3342691) (lf 936846584397054000) (lf 44533509398537)) (node (lf 3288686629) (lf 7822203192758487072784) (lf 3288686629) (lf 3288686629)) (node (lf 8781650092566125297862) (lf 981884780365316150) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194321) (lf 6051198663690790535176) (lf 16175194321) (lf 16175194321))) (node (node (lf 10268893331) (lf 963877532305375248) (lf 8117504248913009967172) (lf 10268893331)) (node (lf 16443187379) (lf 6715398552731947221016) (lf 16443187379) (lf 16443187379)) (node (lf 16443416787) (lf 105012487651336) (lf 16443416787) (lf 16443416787)) (node (lf 16846250203) (lf 8707529812508821061644) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597579) (lf 3522833) (lf 1062930883168043028) (lf 1597579)) (node (lf 221199) (lf 1080959579020197934) (lf 221199) (lf 221199)) (node (lf 2072769) (lf 981870486714155036) (lf 2072769) (lf 2072769)) (node (lf 193520221159456) (lf 1062954526426628132) (lf 193520221159456) (lf 193520221159456))) (node (node (lf 2885804043) (lf 3506497) (lf 8117513238520078680100) (lf 2885804043)) (node (lf 100616656707719) (lf 1135023667417153620) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291233316286277107722) (lf 9297978763947629002798) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040960235) (lf 945863686705791044) (lf 16040960235) (lf 16040960235))) (node (node (lf 936828446616682632) (lf 3424633) (lf 909835981346619440) (lf 936828446616682632)) (node (lf 61026184060967) (lf 837748703581650960) (lf 61026184060967) (lf 61026184060967)) (node (lf 663629) (lf 954868679756578880) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 8707601867903835865096) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428900450345598984) (lf 878304192119652376) (lf 8707800062571324244042) (lf 10330428900450345598984)) (node (lf 31339772796951) (lf 8855256894083166552088) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577650887) (lf 1062954524547579912) (lf 16577650887) (lf 16577650887)) (node (lf 16980599005) (lf 7674593209172499939340) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 9002920916466635718676) (lf 11074084997)) (node (lf 1826959) (lf 100066497855542) (lf 1826959) (lf 1826959)) (node (lf 11806492703664705568800) (lf 8855220874082240544808) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 990896932791222314) (lf 1990887) (lf 1990887))) (node (node (lf 1946296333) (lf 3457357) (lf 1062940778772693030) (lf 1946296333)) (node (lf 31339370061861) (lf 6715299469142098378768) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710789) (lf 927837185985052718) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 1062972120894373958) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161207443) (lf 3506559) (lf 1062964968028782640) (lf 14161207443)) (node (lf 35737416622121) (lf 1134986279256686608) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 981890279936835648) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 828737101985349640) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269787) (lf 783715955829489692) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 83570937397272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388745191309338) (lf 1004411577950584844) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007727) (lf 936825693676109836) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355786375) (lf 3522857) (lf 7674611236765148987428) (lf 13355786375)) (node (lf 10805780625) (lf 105564055633984) (lf 10805780625) (lf 10805780625)) (node (lf 5704884293) (lf 837761897721184296) (lf 5704884293) (lf 5704884293)) (node (lf 1941733) (lf 120959097602096) (lf 1941733) (lf 1941733))) (node (node (lf 3154239499) (lf 3359067) (lf 1098971775351783466) (lf 3154239499)) (node (lf 828755251310133384) (lf 9297861653864642740240) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344237589254090412032012) (lf 8855419035764380090414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 1098993770618060882) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408787) (lf 783715955024183312) (lf 8707755016679445807160) (lf 14295408787)) (node (lf 1466419) (lf 7084252369413516525592) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 119854821228620) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515448) (lf 9002839845076273135624) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627467) (lf 1134996726765027356) (lf 12550627467) (lf 12550627467)) (node (lf 12416639145) (lf 7822176177757792567324) (lf 12416639145) (lf 12416639145)) (node (lf 6241869901) (lf 860285395295158292) (lf 6241869901) (lf 6241869901)) (node (lf 1958079) (lf 7674737324360576057356) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 747678905225494548) (lf 77978150488493595035746308)) (node (lf 121506840682645) (lf 864786796906020910) (lf 121506840682645) (lf 121506840682645)) (node (lf 16845856939) (lf 8855274910680699322396) (lf 16845856939) (lf 16845856939)) (node (lf 139103053717661) (lf 860288694903832612) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 84122371432581) (lf 3211577) (lf 7748515306650433257508) (lf 84122371432581)) (node (lf 30239724216359) (lf 13087211596) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 9298113868637915480104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175128745) (lf 909832140437930040) (lf 16175128745) (lf 16175128745))) (node (node (lf 82209907429036952849072140) (lf 3408241) (lf 882806686598234160) (lf 82209907429036952849072140)) (node (lf 7315218469) (lf 9297942718657935556624) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092016033906830) (lf 954863184614424630) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952529) (lf 6567707497755597504520) (lf 17248952529) (lf 17248952529))) (node (node (lf 12282159251) (lf 89619862323216) (lf 8707809066472044118084) (lf 12282159251)) (node (lf 12013838485) (lf 7600842268271616311320) (lf 12013838485) (lf 12013838485)) (node (lf 16443482325) (lf 1004403881100640264) (lf 16443482325) (lf 16443482325)) (node (lf 2072701) (lf 6567779557548658819084) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3293461) (lf 7674674278363839266836) (lf 872488965)) (node (lf 1319063) (lf 1135002774548742190) (lf 1319063) (lf 1319063)) (node (lf 1564735) (lf 8855364982673246896156) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 105014500917286) (lf 843877) (lf 843877))) (node (node (lf 10403029131) (lf 3227973) (lf 9003001990056021557284) (lf 10403029131)) (node (lf 6715398561535624495238) (lf 1135024766928781398) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206509461643) (lf 7822257252446690033710) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 1062957277017636932) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3187075) (lf 1062958370958917680) (lf 1204243)) (node (lf 96218744414351) (lf 7822284257551779889168) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448785) (lf 105561169952832) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 6789149491433807593480) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893321) (lf 107212584878104) (lf 8707854105766852788298) (lf 10268893321)) (node (lf 93696104730989123407855638) (lf 837753098675372056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1004384090159480844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653533) (lf 6789167508031340363788) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221601413) (lf 3522847) (lf 9003001981259928535060) (lf 13221601413)) (node (lf 2214830097) (lf 864793393975787578) (lf 2214830097) (lf 2214830097)) (node (lf 17248559289) (lf 7084369471799921393704) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 105015306240048) (lf 1925315) (lf 1925315))) (node (node (lf 5167620109) (lf 3457359) (lf 7748515307749944885286) (lf 5167620109)) (node (lf 10920724715757726105608) (lf 8855121781696298680336) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59928551710733) (lf 1080959575597350958) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416036) (lf 1004418179181199434) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7748434236364146507923) (lf 95668450910254) (lf 1099008059235991600) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 8043735258429244735504) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410953392339) (lf 1135012667536113728) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 936823494652854280) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107144219) (lf 837759151358033948) (lf 6107144219) (lf 6107144219)) (node (lf 35737953558553) (lf 8855419023669752184856) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 945860934504169484) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 1098955282677366796) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 828752495148138532) (lf 13355901063)) (node (lf 1335331) (lf 954870336271843392) (lf 1335331) (lf 1335331)) (node (lf 46734412128261) (lf 7896071247040891846696) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 134153237332016) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956871) (lf 3318163) (lf 7674674290458467172394) (lf 9731956871)) (node (lf 7181033515) (lf 7084306408210998558736) (lf 7181033515) (lf 7181033515)) (node (lf 44535523139655) (lf 9298239972726016966702) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 1098999268176199772) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876933) (lf 837748699420712976) (lf 8707800052675719594040) (lf 10268876933)) (node (lf 11289920815357227327522) (lf 702645112806801432) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672045651) (lf 138546787582028) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056315) (lf 9002902895471056437256) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 837761900606865448) (lf 1286173) (lf 1286173)) (node (lf 101717107875993) (lf 756690507358601244) (lf 101717107875993) (lf 101717107875993)) (node (lf 68725718605901) (lf 1004410478975811604) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 8117477196528920117260) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 765693303735009300) (lf 1335429)) (node (lf 121506572181645) (lf 927837191689322542) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227823600260169882) (lf 7896071240443822080028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 1004411579561197604) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 6198790635083801870468) (lf 3440955) (lf 7453376408669798318116) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 963883583041880142) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436399625) (lf 9298239969427482083368) (lf 5436399625) (lf 5436399625)) (node (lf 131956832239784) (lf 990896933730746424) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 114908697059469) (lf 3539313) (lf 1098979471933243440) (lf 114908697059469)) (node (lf 7315267597) (lf 7822239221555506102288) (lf 7315267597) (lf 7315267597)) (node (lf 62127843434573) (lf 8043645209526441345082) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852679251) (lf 6125057697579801018376) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905047) (lf 878287699444989976) (lf 9003074065242245660740) (lf 14429905047)) (node (lf 12416491669) (lf 8855220865286147522584) (lf 12416491669) (lf 12416491669)) (node (lf 16443416725) (lf 1004411577682149384) (lf 16443416725) (lf 16443416725)) (node (lf 14020102025499227619420) (lf 7453223273088327909388) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 7748515297854340235284) (lf 1409392645)) (node (lf 1269911) (lf 864791194952532022) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 1134992876326813724) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1062954526560845862) (lf 942187) (lf 942187))) (node (node (lf 13624270987) (lf 3375433) (lf 6789167522324991524902) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 1135026965952036954) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 864786791067549742) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 909835989198389318) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422740499) (lf 3416479) (lf 990902974870536240) (lf 3422740499)) (node (lf 1071961176664260774) (lf 864770301345923088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965201) (lf 9298086860234290741312) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867123) (lf 9002758780282980319240) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 101715094446217) (lf 981891931351760920) (lf 8707854109065387671632) (lf 101715094446217)) (node (lf 101717107859607) (lf 7600923333064909127704) (lf 101717107859607) (lf 101717107859607)) (node (lf 14363033752) (lf 860280996711710732) (lf 14363033752) (lf 14363033752)) (node (lf 16980549869) (lf 8117333081340843999244) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 7231871364596804927524) (lf 7231862348606289805445)) (node (lf 4362346521) (lf 927848738104918074) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 819747499211669544) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 108864469516336) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 702640716170477700) (lf 3293523) (lf 9003001991155533185062) (lf 702640716170477700)) (node (lf 11342766245) (lf 6420169578360718196752) (lf 11342766245) (lf 11342766245)) (node (lf 59929625501773) (lf 8043708253324154880046) (lf 59929625501773) (lf 59929625501773)) (node (lf 138554573168868) (lf 945870283775557712) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10182981046451145187346) (lf 119857706909763) (lf 8707809056576439468082) (lf 10182981046451145187346)) (node (lf 4362477585) (lf 9298140877041540218896) (lf 4362477585) (lf 4362477585)) (node (lf 120410819158163) (lf 981901273039798348) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 1098953083654111240) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107127819) (lf 89620667269148) (lf 6107127819) (lf 6107127819)) (node (lf 66524279136281) (lf 9298239960631389061144) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855771) (lf 1098983321835044876) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056439) (lf 7453313345080875483148) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1677795335) (lf 3506479) (lf 936838887815643172) (lf 1677795335)) (node (lf 1351843) (lf 1080969474624847936) (lf 1351843) (lf 1351843)) (node (lf 125357547602052) (lf 9298023796645367906344) (lf 125357547602052) (lf 125357547602052)) (node (lf 15369543845) (lf 1004411580500721714) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892706443) (lf 3473761) (lf 7674737340853250474026) (lf 13892706443)) (node (lf 102816082649227) (lf 8855193839290336739344) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920481182758551566) (lf 8043618185729653817398) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 70926084186161) (lf 6272523563778688778248) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14295474325) (lf 864780748316999696) (lf 9003002001051137835064) (lf 14295474325)) (node (lf 12282388627) (lf 6862945483724127797272) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 860264503768612872) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 8707800026287440527368) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164982626875818004) (lf 927848736896958504) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115288604825) (lf 7084333436405832597532) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369941) (lf 1004417076045676564) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 8707800028486463782924) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 891794094777827348) (lf 1335431)) (node (lf 270363) (lf 963865988708352046) (lf 270363) (lf 270363)) (node (lf 1532061) (lf 9298023790048298139676) (lf 1532061) (lf 1532061)) (node (lf 1827023) (lf 945860936114782244) (lf 1827023) (lf 1827023))) (node (node (lf 756688309946753158) (lf 3375425) (lf 8707773020082839044132) (lf 756688309946753158)) (node (lf 88859811120682653817520134) (lf 1135020368882270286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 180325276221448) (lf 819750794793762862) (lf 180325276221448) (lf 180325276221448)) (node (lf 1925227) (lf 1004411581708681284) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817677) (lf 3342709) (lf 945863679390810160) (lf 114909770817677)) (node (lf 1351139264657915916) (lf 9297978747454954586128) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 5436465169) (lf 1080966172667117626) (lf 5436465169) (lf 5436465169)) (node (lf 7718199347) (lf 7231862342004387381256) (lf 7718199347) (lf 7718199347))) (node (node (lf 31338296188949) (lf 878297595049787416) (lf 8117513257211776352326) (lf 31338296188949)) (node (lf 2007189) (lf 7084369463003828371480) (lf 2007189) (lf 2007189)) (node (lf 1540295949585793046) (lf 945860934235734024) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 139105067245789) (lf 8707601870102859120652) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 9002902902068126203924) (lf 4630683653)) (node (lf 1237135) (lf 963877534855512118) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 783718699239850024) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 860288695306485802) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 882796790993518630) (lf 7453250302387237781643)) (node (lf 22542605918217) (lf 138551552344184) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140427) (lf 8043645202929371578414) (lf 51132727140427) (lf 51132727140427)) (node (lf 8389533805) (lf 1004418178912763974) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3383707) (lf 990906273405468720) (lf 10403094675)) (node (lf 3288719401) (lf 963849490866470928) (lf 3288719401) (lf 3288719401)) (node (lf 131955422773392) (lf 8043744292016778559552) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724918087124272316500) (lf 8117333079141820743688) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10805780617) (lf 1134996726496591896) (lf 9003074078436385194076) (lf 10805780617)) (node (lf 135801968320663) (lf 9298023787849274884120) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 860288693293219852) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 828739301008605196) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 765702099828031524) (lf 4765048839)) (node (lf 532513) (lf 1080971125435793466) (lf 532513) (lf 532513)) (node (lf 1630403) (lf 7600896320263237877800) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 114362027737136) (lf 7315693605) (lf 7315693605))) (node (node (lf 85771571798148) (lf 3408215) (lf 891806189405732906) (lf 85771571798148)) (node (lf 101716168319113) (lf 7600761199080276983824) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132458639373) (lf 8855392014166615818286) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 990907379560972370) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321931657363) (lf 878285499884830736) (lf 7748515317645549535288) (lf 86321931657363)) (node (lf 62126769446953) (lf 6198808653873847435288) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605092909203) (lf 981902372551442508) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 7231952413996934955016) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 963877533110681628) (lf 12550643867) (lf 12550643867)) (node (lf 66524279021593) (lf 6862945485923151052828) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029609626) (lf 860280997248581652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 7674728317161321299980) (lf 2023663) (lf 2023663)))) (node (node (node (lf 22541666230281) (lf 3195187) (lf 1098968476816900132) (lf 22541666230281)) (node (lf 1351717) (lf 1135012670153392192) (lf 1351717) (lf 1351717)) (node (lf 5839118407) (lf 1080956277062467624) (lf 5839118407) (lf 5839118407)) (node (lf 2023655) (lf 990896933328093234) (lf 2023655) (lf 2023655))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 9003074050948594499626) (lf 7600842263877932630150)) (node (lf 1053944579064422562) (lf 6862972500923845558288) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912858300559) (lf 8043645207327418089526) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991998988336) (lf 7748263089678137262088) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3691192343) (lf 107212048007184) (lf 8117477227315245695044) (lf 3691192343)) (node (lf 102816619585683) (lf 7822176175558769311768) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 860277697908342792) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 9003001974662858768392) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 1080971124227833896) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834533905444192282) (lf 8855220867485170778140) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8389369885) (lf 1062954525352886292) (lf 8389369885) (lf 8389369885)) (node (lf 1056833) (lf 8707854071681992327180) (lf 1056833) (lf 1056833)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 7748371182666264117268) (lf 155653)) (node (lf 14832345243) (lf 878301994572759086) (lf 14832345243) (lf 14832345243)) (node (lf 12550824091) (lf 819740902141902876) (lf 12550824091) (lf 12550824091)) (node (lf 139103053766869) (lf 105014366699556) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 84122371432583) (lf 3424567) (lf 7305793448880598712356) (lf 84122371432583)) (node (lf 15369314469) (lf 119859854393420) (lf 15369314469) (lf 15369314469)) (node (lf 1035945575865442498) (lf 9298086847040151207976) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 1004410481391730744) (lf 16577781959) (lf 16577781959))) (node (node (lf 82208726765350394861289480) (lf 3244397) (lf 945853783786012720) (lf 82208726765350394861289480)) (node (lf 3288686605) (lf 8043564121643404345360) (lf 3288686605) (lf 3288686605)) (node (lf 8191291231262545068174) (lf 1080963973643862070) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248952557) (lf 6124985639985762959368) (lf 17248952557) (lf 17248952557))) (node (node (lf 10268893319) (lf 981874338628845584) (lf 8707800059272789360708) (lf 10268893319)) (node (lf 1466533) (lf 6862972505321892069400) (lf 1466533) (lf 1466533)) (node (lf 14295916693) (lf 122604673695752) (lf 14295916693) (lf 14295916693)) (node (lf 16846250171) (lf 6125057699778824273932) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3178773) (lf 1098959680723877908) (lf 1597587)) (node (lf 188431) (lf 1080971124630487086) (lf 188431) (lf 188431)) (node (lf 16980123805) (lf 1080949679992700956) (lf 16980123805) (lf 16980123805)) (node (lf 193522637176864) (lf 1062972118612672548) (lf 193522637176864) (lf 193522637176864))) (node (node (lf 5033287691) (lf 3522881) (lf 8707809048879858073636) (lf 5033287691)) (node (lf 127005875314855) (lf 981902379597906006) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385788735498) (lf 7084387489496965791790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 1004418178778546244) (lf 16846266603) (lf 16846266603))) (node (node (lf 936836693155233932) (lf 3449251) (lf 936857579513495600) (lf 936836693155233932)) (node (lf 91276186993368266130636814) (lf 9297996761853464100880) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583965261) (lf 963875879145537600) (lf 7583965261) (lf 7583965261)) (node (lf 16577880275) (lf 9002749773083725561864) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330428900450345582600) (lf 864780748853870616) (lf 8117513259410799607882) (lf 10330428900450345582600)) (node (lf 31339772698647) (lf 819738703118647320) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430036119) (lf 1098983321566609416) (lf 14430036119) (lf 14430036119)) (node (lf 141304224719085) (lf 8707610877302113878028) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 8117513229723985657876) (lf 13221568645)) (node (lf 8191210140627507527822) (lf 107214598504502) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705503264) (lf 783718702192640040) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1892547) (lf 1004423674591936554) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 3359055) (lf 1098969576328527910) (lf 42333143965709)) (node (lf 26940786647049) (lf 6862873421732043227152) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 954858784151928878) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 1099000917913403462) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013756563) (lf 89619861889040) (lf 1098993765584617520) (lf 12013756563)) (node (lf 26941189333009) (lf 8855364976076177129488) (lf 26941189333009) (lf 26941189333009)) (node (lf 50033618231379) (lf 9298140903429819285568) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461525) (lf 882780298319101960) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946378259) (lf 878297595318222876) (lf 1946378259) (lf 1946378259)) (node (lf 9076653868811560468630) (lf 1134990677303197720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 909832137485139980) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 945832893065068556) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 8117333094534983532580) (lf 11208351879)) (node (lf 12953329817) (lf 107215269232704) (lf 12953329817) (lf 12953329817)) (node (lf 6778626117) (lf 864783492532666408) (lf 6778626117) (lf 6778626117)) (node (lf 2007269) (lf 122610311200816) (lf 2007269) (lf 2007269))) (node (node (lf 3154239495) (lf 3391835) (lf 6789203553321033809962) (lf 3154239495)) (node (lf 1400875) (lf 6420223621556246741008) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 981880384332185646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943823) (lf 1099000918718709842) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321931657349) (lf 878297594512916496) (lf 7674755362948341383224) (lf 86321931657349)) (node (lf 32439284424723) (lf 702645109854011416) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 1135026961187029068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693419988264583224) (lf 7748515291257270468616) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 14698111115) (lf 14698111115)) (node (lf 12416639129) (lf 7895963154052764991516) (lf 12416639129) (lf 12416639129)) (node (lf 8389369947) (lf 860288693830090772) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 8707754992490189996044) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 7231871355800711905300) (lf 1106053)) (node (lf 10805813389) (lf 878307492130979886) (lf 10805813389) (lf 10805813389)) (node (lf 16845856923) (lf 864776895462899740) (lf 16845856923) (lf 16845856923)) (node (lf 138553297944788) (lf 882810541331480612) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 92918464454789) (lf 3326265) (lf 8117450188125295378468) (lf 92918464454789)) (node (lf 56628003282983) (lf 138549404860492) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489704943750) (lf 9298122875837170237480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175112361) (lf 936853738202202168) (lf 16175112361) (lf 16175112361))) (node (node (lf 82209907429036952849072136) (lf 3457393) (lf 891813885987192880) (lf 82209907429036952849072136)) (node (lf 7315218445) (lf 6863008529720864587792) (lf 7315218445) (lf 7315218445)) (node (lf 1712209) (lf 9298140897932261146678) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 6789068426640514777096) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14429642899) (lf 107212048367632) (lf 9002956971651933814852) (lf 14429642899)) (node (lf 1515685) (lf 7822203197156533583896) (lf 1515685) (lf 1515685)) (node (lf 14832803989) (lf 882810539452432392) (lf 14832803989) (lf 14832803989)) (node (lf 68727329366109) (lf 6789140486433576091660) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 7748461254658811691028) (lf 1409359877)) (node (lf 1319055) (lf 1135014320159031342) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 8043744272225569259548) (lf 532543) (lf 532543)) (node (lf 942181) (lf 860285396503117862) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3260741) (lf 9003074047650059616292) (lf 11476770955)) (node (lf 8486322024707362447522) (lf 1080983770423492698) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314768011) (lf 8855274920576303972398) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943787) (lf 1062972120760156228) (lf 16040943787) (lf 16040943787))) (node (node (lf 1812111379) (lf 3219847) (lf 1098987168514752560) (lf 1812111379)) (node (lf 131403384971431) (lf 7896071233846752313360) (lf 131403384971431) (lf 131403384971431)) (node (lf 925777) (lf 1135012667535753280) (lf 925777) (lf 925777)) (node (lf 16309182643) (lf 7231871349203642138632) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416393367) (lf 927848735823216664) (lf 9003002010946742485066) (lf 12416393367)) (node (lf 93696104730989123407757334) (lf 8855274908481676066840) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150809) (lf 860277698176778252) (lf 14430150809) (lf 14430150809)) (node (lf 17249050861) (lf 7231889365801174908940) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 6272640672762163413028) (lf 11074183301)) (node (lf 4362346525) (lf 878307492936286266) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119008) (lf 819747496258879528) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925283) (lf 105015708942384) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 3490127) (lf 9002893904764476096550) (lf 86321394720907)) (node (lf 10920724719606218145800) (lf 684626316250775568) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 51132727140421) (lf 95665565302830) (lf 51132727140421) (lf 51132727140421)) (node (lf 131957302051044) (lf 1062960575552520266) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1220629) (lf 107214597963811) (lf 7231952437086679138354) (lf 1220629)) (node (lf 4362477609) (lf 8855391997673941401616) (lf 4362477609) (lf 4362477609)) (node (lf 133605092925651) (lf 981897974504865868) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023543) (lf 945830694041813000) (lf 2023543) (lf 2023543))) (node (node (lf 3959644179) (lf 878304192388087836) (lf 3959644179) (lf 3959644179)) (node (lf 66524816023607) (lf 981868289704280088) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 990896930777956364) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 8707664920497642422284) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3408175) (lf 882795691481890852) (lf 13356032135)) (node (lf 303139) (lf 963877535526600768) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 8043645199630836695080) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 860288695843356722) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745239183) (lf 3375457) (lf 8707691958588081111082) (lf 11745239183)) (node (lf 3959775243) (lf 756683907336044560) (lf 3959775243) (lf 3959775243)) (node (lf 61028331806791) (lf 1135002771931463726) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 1099000919389798492) (lf 16040714415) (lf 16040714415))) (node (node (lf 117108257235077) (lf 837759150552727568) (lf 9002947957855609290808) (lf 117108257235077)) (node (lf 11289920813158002606098) (lf 9297861658262689251352) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995624981) (lf 1080977168320561230) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615731) (lf 7674755336560062316552) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237020685) (lf 878304193193394216) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526441) (lf 9297915703657241051164) (lf 12953526441) (lf 12953526441)) (node (lf 51133398229021) (lf 891817739512496148) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056893) (lf 8707773006888699510796) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 8707628896098669903892) (lf 1597573)) (node (lf 14832345237) (lf 927848737299611694) (lf 14832345237) (lf 14832345237)) (node (lf 1581243) (lf 8043645193033766928412) (lf 1581243) (lf 1581243)) (node (lf 138553297895580) (lf 909832139095752740) (lf 138553297895580) (lf 138553297895580))) (node (node (lf 684626317392527492) (lf 3506491) (lf 7674737337554715590692) (lf 684626317392527492)) (node (lf 88858040197222780681601030) (lf 981897981551394894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383241) (lf 1134999473396580392) (lf 5436383241) (lf 5436383241)) (node (lf 15436906664) (lf 1062954527768805432) (lf 15436906664) (lf 15436906664))) (node (node (lf 114908697059465) (lf 3178869) (lf 891820483057057840) (lf 114908697059465)) (node (lf 7315169293) (lf 8043600150440423374864) (lf 7315169293) (lf 7315169293)) (node (lf 44535523155985) (lf 8855301948771138011194) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 6272631650169745866760) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026202252887867526) (lf 756694357796782104) (lf 7674755370644922777670) (lf 7896026202252887867526)) (node (lf 16443187349) (lf 783709906099617816) (lf 16443187349) (lf 16443187349)) (node (lf 9003002017000365523092) (lf 909832137216704520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020102025499227553884) (lf 7674584201973245181964) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 2483134469) (lf 3473689) (lf 8117450179329202356244) (lf 2483134469)) (node (lf 1269903) (lf 878307492667850806) (lf 1269903) (lf 1269903)) (node (lf 1581247) (lf 6715398561528040243240) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 1098983323579875366) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 3424585) (lf 8707628905994274553894) (lf 11476885643)) (node (lf 1384489) (lf 131954482544752) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 7600923345159537033262) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234301610) (lf 1004413780866187334) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422773267) (lf 3506557) (lf 1062960569982206000) (lf 3422773267)) (node (lf 1071961176664260750) (lf 9298023783451228373008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132505178595473) (lf 8043735284817523802176) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867109) (lf 765686706665242632) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268876937) (lf 1080971123154092056) (lf 9003074071839315427408) (lf 10268876937)) (node (lf 135802102669479) (lf 8043645190834743672856) (lf 135802102669479) (lf 135802102669479)) (node (lf 14363033752) (lf 105012756086796) (lf 14363033752) (lf 14363033752)) (node (lf 16980549853) (lf 8707628891700623392780) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1105927) (lf 3309861) (lf 7674593222366639472676) (lf 1105927)) (node (lf 270361) (lf 954870335869190202) (lf 270361) (lf 270361)) (node (lf 614467) (lf 9297978760649094119464) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 122608834625584) (lf 1876069) (lf 1876069))) (node (node (lf 79174300680324) (lf 3342675) (lf 801734195516145706) (lf 79174300680324)) (node (lf 101716168335497) (lf 6715317483540607893520) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132727140365) (lf 8855364992568851546158) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 1004418179583852624) (lf 1957999) (lf 1957999))) (node (node (lf 10182981044251920580612) (lf 13087211555) (lf 9003001997752602951730) (lf 10182981044251920580612)) (node (lf 7583834161) (lf 1080943083460100112) (lf 7583834161) (lf 7583834161)) (node (lf 133604958691475) (lf 1080980466318344268) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880279) (lf 6789203534629336137736) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 107212853313564) (lf 6107389979) (lf 6107389979)) (node (lf 35737953443865) (lf 1134990677303558168) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675210) (lf 860277698713649172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 7674674273965792755724) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2751537159) (lf 3178801) (lf 945846087204601892) (lf 2751537159)) (node (lf 1368227) (lf 1080971125838446656) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 927833887450169384) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 909832140035276850) (lf 1892455) (lf 1892455))) (node (node (lf 11745222791) (lf 3490145) (lf 8707755008982864412714) (lf 11745222791)) (node (lf 129205167055019) (lf 756683910288834576) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920481182758518798) (lf 837769594302578742) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129722499121) (lf 630578717843881992) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295408773) (lf 864770297789153296) (lf 9002902928456405270596) (lf 14295408773)) (node (lf 16308953267) (lf 7084306412609045069848) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045637) (lf 1004379691844468744) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 8117513223126915891208) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478164982626875817996) (lf 963877533915988008) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 864792845495894168) (lf 783712102170083356) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241820701) (lf 945860935041040404) (lf 6241820701) (lf 6241820701)) (node (lf 8658034753) (lf 9002947933666353479692) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597575) (lf 3375377) (lf 936830091722620948) (lf 1597575)) (node (lf 270359) (lf 963877534318641198) (lf 270359) (lf 270359)) (node (lf 2072763) (lf 927827290380402716) (lf 2072763) (lf 2072763)) (node (lf 8657805393) (lf 1004418176631062564) (lf 8657805393) (lf 8657805393))) (node (node (lf 756688309946753156) (lf 3408193) (lf 7748569349845961801764) (lf 756688309946753156)) (node (lf 100617059377319) (lf 981901280086278228) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 7822239238048180518958) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1004413780731969604) (lf 7315742795) (lf 7315742795))) (node (node (lf 114909770817673) (lf 3252619) (lf 990899676335603760) (lf 114909770817673)) (node (lf 1351139265060569100) (lf 7084387473004291375120) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 7583965263) (lf 1135009369000869946) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 7453223270889304653832) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 819744752580083736) (lf 9002956972751445442630) (lf 31337759285257)) (node (lf 1098979476094877844) (lf 819738700165857304) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 14430134471) (lf 1004418174752014344) (lf 14430134471) (lf 14430134471)) (node (lf 16980599029) (lf 9002749775282748817420) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 7748542319452104507412) (lf 4630814725)) (node (lf 1564823) (lf 981884785264377910) (lf 1564823) (lf 1564823)) (node (lf 1581121) (lf 7600842277067709333544) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 882810541734133802) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3244363) (lf 936839987327270950) (lf 1155085)) (node (lf 31339370061863) (lf 5756068777307456864272) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162635) (lf 8855301942174068244526) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194637) (lf 990900782491205702) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 3408255) (lf 1062963868517138480) (lf 12013707411)) (node (lf 4362477615) (lf 981863889644388368) (lf 4362477615) (lf 4362477615)) (node (lf 131955422773392) (lf 8855401031261475225664) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936101522781798484) (lf 8707628889501600137224) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12416458905) (lf 1135014318682636312) (lf 12416458905) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 927825091357147160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 882810539720867852) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 882782497342357516) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 6789167521225479897124) (lf 9597689991)) (node (lf 10805813401) (lf 107214866939962) (lf 10805813401) (lf 10805813401)) (node (lf 1663171) (lf 7822257249148155150376) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 122609505796144) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3424599) (lf 936842186350526506) (lf 1171471)) (node (lf 12416524453) (lf 7822122127965194256400) (lf 12416524453) (lf 12416524453)) (node (lf 59928551661581) (lf 954858786567913518) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 1004423677276291154) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876947) (lf 734172510832263184) (lf 8117450199120411656248) (lf 10268876947)) (node (lf 62125695639569) (lf 6420169582758764707864) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929206034056162730178) (lf 1080981565829988428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 7674674271766769500168) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 981891931620196380) (lf 14698127515) (lf 14698127515)) (node (lf 11511056563710617518104) (lf 7084306414808068325404) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9224371956382669815962) (lf 1004396185324437524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 8117450174931155845132) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1677860873) (lf 3277107) (lf 7674647265562168016932) (lf 1677860873)) (node (lf 2751766533) (lf 1135014321366990912) (lf 2751766533) (lf 2751766533)) (node (lf 6912860231) (lf 92367030419496) (lf 6912860231) (lf 6912860231)) (node (lf 1892551) (lf 1004423675128807474) (lf 1892551) (lf 1892551))) (node (node (lf 1187857) (lf 3228003) (lf 828760191729549360) (lf 1187857)) (node (lf 1053937981793255562) (lf 7084333429808762830864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405666967751) (lf 8855301946572114755638) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323012656) (lf 8117197971152999383048) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5838675991) (lf 927848735286345744) (lf 8707773037675025088580) (lf 5838675991)) (node (lf 8929061901273685835922) (lf 8855193843688383250456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262509879364) (lf 1004392885984198664) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980598971) (lf 9003074032256896827400) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361557) (lf 107213658980392) (lf 10537361557) (lf 10537361557)) (node (lf 11585104751532957909034) (lf 783712105122873372) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68725718556749) (lf 1062972117538930708) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050865) (lf 9003074034455920082956) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 8707601874500905631764) (lf 286725)) (node (lf 88521223348365) (lf 837765199141748782) (lf 88521223348365) (lf 88521223348365)) (node (lf 16845856947) (lf 7084387479601361141788) (lf 16845856947) (lf 16845856947)) (node (lf 121510733455517) (lf 122606552743972) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 92918464454791) (lf 3506487) (lf 7453367401470543560740) (lf 92918464454791)) (node (lf 1026913085091496068) (lf 131952334995532) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 963883583311200390) (lf 8855392010868080934952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 891817741928415288) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907356971112272592904) (lf 3285391) (lf 990889780730806320) (lf 82209907356971112272592904)) (node (lf 7315267627) (lf 8855220860888101011472) (lf 7315267627) (lf 7315267627)) (node (lf 8781650092566125297806) (lf 100063611813942) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177937) (lf 6272559592575707807752) (lf 16175177937) (lf 16175177937))) (node (node (lf 12282175639) (lf 981891930814890000) (lf 9002947964452679057476) (lf 12282175639)) (node (lf 1466517) (lf 7084333434206809341976) (lf 1466517) (lf 1466517)) (node (lf 134705007206611) (lf 860285394489851912) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846119099) (lf 6272631652368769122316) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 8707664924895688933396) (lf 7158066364012550996100)) (node (lf 10551816850932691550222) (lf 95668451344430) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 2072733) (lf 85769960652828) (lf 2072733) (lf 2072733)) (node (lf 1585337443753263136) (lf 1098983323445657636) (lf 1585337443753263136) (lf 1585337443753263136))) (node (node (lf 5033517067) (lf 3547567) (lf 9002956954059747770404) (lf 5033517067)) (node (lf 100617059360903) (lf 1080981571400237142) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 837765193303277614) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 990899682979577924) (lf 15906726091) (lf 15906726091))) (node (node (lf 936836693155233928) (lf 3506553) (lf 945864778902454320) (lf 936836693155233928)) (node (lf 91277957943850287122169870) (lf 864770298393133072) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448785) (lf 981890277923455040) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 747672308155727880) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 878307490654584856) (lf 8707809069770579001418) (lf 84122774184073)) (node (lf 30239992635415) (lf 9297978751853001097240) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 1099000913752653832) (lf 16577650839) (lf 16577650839)) (node (lf 141304224719069) (lf 765688905688498188) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 8707809040083765051412) (lf 10000375941)) (node (lf 1318945) (lf 1135007172595253302) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268019740704) (lf 9297942731852075089960) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892515) (lf 1062954526829281322) (lf 1892515) (lf 1892515))) (node (node (lf 5167521805) (lf 3408207) (lf 7674674288259443916838) (lf 5167521805)) (node (lf 31338833158153) (lf 7084234350616960499728) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625469003) (lf 963865983540887598) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091621) (lf 1004417079669555274) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161240211) (lf 107212852977692) (lf 1062970465587003440) (lf 14161240211)) (node (lf 35737416622097) (lf 927820696129224720) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438002440724053245970) (lf 1080969471739166784) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549861) (lf 891787497708060680) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946378251) (lf 819744752848519196) (lf 1946378251) (lf 1946378251)) (node (lf 1515577) (lf 8855364980474223640600) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 1004413776973873164) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889000144529899582) (lf 990868890009862156) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 8707628904894762926116) (lf 13355835527)) (node (lf 12953329809) (lf 927847087293972544) (lf 12953329809) (lf 12953329809)) (node (lf 5167947781) (lf 7600923341861002149928) (lf 5167947781) (lf 5167947781)) (node (lf 1876165) (lf 129755190755376) (lf 1876165) (lf 1876165))) (node (node (lf 5301985295) (lf 3473755) (lf 8707664936990316838954) (lf 5301985295)) (node (lf 3959808043) (lf 6715371526736136437776) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114897932) (lf 9298140893534214635566) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 1062970471157170268) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537345173) (lf 819744752043212816) (lf 8707773031077955321912) (lf 10537345173)) (node (lf 63225878470707) (lf 8043483061248158040088) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 131949449314380) (lf 1744981) (lf 1744981)) (node (lf 1693423836756623416) (lf 8117450172732132589576) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14698373275) (lf 783718705078321192) (lf 14698373275) (lf 14698373275)) (node (lf 106115288719529) (lf 8043537106642709839900) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241869853) (lf 1004403881905946644) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 7674755338759085572108) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 7748380189865518874644) (lf 1138821)) (node (lf 14832378013) (lf 95668450983982) (lf 14832378013) (lf 14832378013)) (node (lf 138001260109995) (lf 7600923335263932383260) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510666338460) (lf 1004410480049553444) (lf 121510666338460) (lf 121510666338460))) (node (node (lf 92919001325701) (lf 3359035) (lf 8707745998485074772004) (lf 92919001325701)) (node (lf 30239321546759) (lf 138551552344140) (lf 30239321546759) (lf 30239321546759)) (node (lf 5436399685) (lf 9298140890235679752232) (lf 5436399685) (lf 5436399685)) (node (lf 16108011748) (lf 1004417078461595704) (lf 16108011748) (lf 16108011748))) (node (node (lf 82209907429036952849055752) (lf 3482023) (lf 936849882931986480) (lf 82209907429036952849055752)) (node (lf 3288637453) (lf 7084369458605781860368) (lf 3288637453) (lf 3288637453)) (node (lf 5436465229) (lf 1080963974181027894) (lf 5436465229) (lf 5436465229)) (node (lf 1990771) (lf 8707529810309797806088) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 1134996725959720976) (lf 8707854102468317904964) (lf 12282159239)) (node (lf 1515669) (lf 7895990173451506008088) (lf 1515669) (lf 1515669)) (node (lf 16443416773) (lf 1004410478170505224) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792889672658419804) (lf 7231862344203410636812) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 9002839851673342902292) (lf 2483101701)) (node (lf 1564833) (lf 837769597188259894) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 9298140883638609985564) (lf 516155) (lf 516155)) (node (lf 876647) (lf 860288695038050342) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 3293509) (lf 765703199339659302) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 119859854639194) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 837765196256067630) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 1098986074036666436) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 3375485) (lf 936859778536783920) (lf 3422724115)) (node (lf 131403384971407) (lf 8043645186436697161744) (lf 131403384971407) (lf 131403384971407)) (node (lf 663569) (lf 8855365002464456196160) (lf 663569) (lf 663569)) (node (lf 9224480056519836713138) (lf 7674593206973476683784) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520954912905) (lf 963859940656201752) (lf 9003074068540780544074) (lf 88520954912905)) (node (lf 93696104730988573316399126) (lf 837753101628162072) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1753300) (lf 1004392886252634124) (lf 1753300) (lf 1753300)) (node (lf 17249050845) (lf 7305676342096147333132) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 747687701318516772) (lf 13221666949)) (node (lf 270365) (lf 102265520750650) (lf 270365) (lf 270365)) (node (lf 1597507) (lf 7822239234749645635624) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 107764957872176) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720901) (lf 3162451) (lf 8707800042780114944038) (lf 86321394720901)) (node (lf 10920724719606218129416) (lf 9297843639466133225488) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59928820162629) (lf 1135002771931103278) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554573168874) (lf 1062972121162809418) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 46731190542357) (lf 102265520676922) (lf 7674728338052042227762) (lf 46731190542357)) (node (lf 3288670225) (lf 954842293893496848) (lf 3288670225) (lf 3288670225)) (node (lf 118211795902611) (lf 1080977167783411788) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 990866690986606600) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107127827) (lf 864780749122306076) (lf 6107127827) (lf 6107127827)) (node (lf 31339772715033) (lf 9298140881439586730008) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 1004423672578670604) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 7231952416195958210572) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7305658333200028598407) (lf 3440943) (lf 891802890870849572) (lf 7305658333200028598407)) (node (lf 319523) (lf 981890282822516800) (lf 319523) (lf 319523)) (node (lf 125358554259650) (lf 8855301938875533361192) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906676901) (lf 882810542271004722) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892722831) (lf 3408225) (lf 7674728333653995716650) (lf 13892722831)) (node (lf 7181131819) (lf 7600815242275805528080) (lf 7181131819) (lf 7181131819)) (node (lf 61028197556295) (lf 7084387493895012302902) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 5460866824533992112136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295441557) (lf 837748700024881168) (lf 8117513249515194957880) (lf 14295441557)) (node (lf 11289920815357025861650) (lf 6420223625954293252120) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135158341) (lf 9298239990318203011150) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615723) (lf 8707773004689676255240) (lf 8389615723) (lf 8389615723))) (node (node (lf 10477894764999764770828) (lf 864783498371137576) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953526425) (lf 6715398554930970476572) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605853) (lf 1004411578487455764) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 9002920912068589207564) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 828743699055116308) (lf 1138823)) (node (lf 14832345229) (lf 954858789453594670) (lf 14832345229) (lf 14832345229)) (node (lf 12953542813) (lf 8855301932278463594524) (lf 12953542813) (lf 12953542813)) (node (lf 1827035) (lf 936853736860024868) (lf 1827035) (lf 1827035))) (node (node (lf 756683911430455428) (lf 3522875) (lf 8707755005684329529380) (lf 756683911430455428)) (node (lf 88859811120685952419553314) (lf 1080977173353726030) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 180325276237892) (lf 6863008546213539004462) (lf 180325276237892) (lf 180325276237892)) (node (lf 16108011688) (lf 1098983324787834936) (lf 16108011688) (lf 16108011688))) (node (node (lf 88520417976457) (lf 3277173) (lf 909834881834975280) (lf 88520417976457)) (node (lf 1351106279309082636) (lf 8855256889685120040976) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 663631) (lf 864793391090106426) (lf 663631) (lf 663631)) (node (lf 7986896979) (lf 738665108900970504) (lf 7986896979) (lf 7986896979))) (node (node (lf 1253401) (lf 878294296514854936) (lf 9002920943954426413126) (lf 1253401)) (node (lf 1351829) (lf 9297942723055982067736) (lf 1351829) (lf 1351829)) (node (lf 1761367) (lf 936853734980976648) (lf 1761367) (lf 1761367)) (node (lf 14020102025498824900700) (lf 7748371178268217606156) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 9002893894868871446548) (lf 4630618117)) (node (lf 1564827) (lf 107214598144054) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 6862972514117985091624) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 105014769352746) (lf 1892581) (lf 1892581))) (node (node (lf 13624369291) (lf 3457353) (lf 801731996492890150) (lf 13624369291)) (node (lf 26940786663461) (lf 1135039060579942512) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 7822284274044454305838) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 936857586962661446) (lf 1941613) (lf 1941613))) (node (node (lf 5570453523) (lf 3539325) (lf 1098989367538040880) (lf 5570453523)) (node (lf 1071961176664227982) (lf 927820693310636048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16107839694) (lf 8855392024062220468288) (lf 16107839694) (lf 16107839694)) (node (lf 68727597867093) (lf 6789167505832317108232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393365) (lf 89620399194136) (lf 8707854110164899299410) (lf 12416393365)) (node (lf 100617327796375) (lf 8855301930079440338968) (lf 100617327796375) (lf 100617327796375)) (node (lf 1753240) (lf 122604942131212) (lf 1753240) (lf 1753240)) (node (lf 16980484317) (lf 9002776796880513089548) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 8117315080136474017828) (lf 2617319431)) (node (lf 4362346513) (lf 963877535123947578) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 7084387486198430908456) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 111063492804656) (lf 7852630117) (lf 7852630117))) (node (node (lf 85771571798154) (lf 3424597) (lf 828755793683021866) (lf 85771571798154)) (node (lf 12416524455) (lf 7084252365015470014480) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162573) (lf 927837188803641390) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211023) (lf 1062972121565462608) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981046450943836164) (lf 138549404860483) (lf 7453367412465659838520) (lf 10182981046450943836164)) (node (lf 7583703057) (lf 9298239956233342550032) (lf 7583703057) (lf 7583703057)) (node (lf 133605361377491) (lf 116556286296140) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 8117369107938839773192) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 927848736091652124) (lf 10537361555) (lf 10537361555)) (node (lf 66524816023593) (lf 6420223628153316507676) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 1004392886789505044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 8707691942095406694412) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1677795333) (lf 3244337) (lf 990882084149395492) (lf 1677795333)) (node (lf 1400995) (lf 105564055994432) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 954855485617045544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 936853737799548978) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706439) (lf 3514795) (lf 8707800044979138199594) (lf 13892706439)) (node (lf 129205167022219) (lf 9297915697060171284496) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912858300615) (lf 864791189114060854) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242064) (lf 6789032397843495747592) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7822122132367603810436) (lf 878307490117713936) (lf 7674755369545411149892) (lf 7822122132367603810436)) (node (lf 16308986035) (lf 756688305382555672) (lf 16308986035) (lf 16308986035)) (node (lf 51132995510293) (lf 860268901815189512) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 9002956938666584981512) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164980977407000588) (lf 981877088682983464) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1531963) (lf 7600842270470639566876) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 990896931314827284) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 8117513225325939146764) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 945837291111579668) (lf 1204363)) (node (lf 270351) (lf 981880387217866798) (lf 270351) (lf 270351)) (node (lf 16980074653) (lf 954848888547278876) (lf 16980074653) (lf 16980074653)) (node (lf 6241787937) (lf 990896932388569124) (lf 6241787937) (lf 6241787937))) (node (node (lf 1138699) (lf 3440961) (lf 8707800041680603316260) (lf 1138699)) (node (lf 96218610196615) (lf 1080980471888609364) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 8855256906177794457646) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 936856487451033668) (lf 7315742763) (lf 7315742763))) (node (node (lf 720655664502898824) (lf 3375481) (lf 1062957271447273520) (lf 720655664502898824)) (node (lf 1433647) (lf 7600896307069098344464) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 9298239979323086733370) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 7674584199774221926408) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428900450345598996) (lf 878301993096364056) (lf 9003002008747719229510) (lf 10330428900450345598996)) (node (lf 1499191) (lf 7822239225953552613400) (lf 1499191) (lf 1499191)) (node (lf 16577650899) (lf 990896930509520904) (lf 16577650899) (lf 16577650899)) (node (lf 139105067180253) (lf 6272640659568023879692) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 8117477200926966628372) (lf 9463472261)) (node (lf 1826967) (lf 981891933365026870) (lf 1826967) (lf 1826967)) (node (lf 35737953509409) (lf 7822203205952626606120) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876131) (lf 1004417077522071594) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932939) (lf 3375437) (lf 945847186716229670) (lf 42333143932939)) (node (lf 26940786663433) (lf 6198790635077291409424) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 864786794020339758) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501029) (lf 1004423676470984774) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161191059) (lf 3441023) (lf 1098992666072973360) (lf 14161191059)) (node (lf 3288719377) (lf 1080943082922934288) (lf 3288719377) (lf 3288719377)) (node (lf 131955422773392) (lf 963875881427320896) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250566740) (lf 9002776794681489833992) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12416393353) (lf 756694358065217564) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925158) (lf 981868287690899480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072694859) (lf 1004410478438940684) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 891789696731316236) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10134560903) (lf 3424553) (lf 7231889378995314442276) (lf 10134560903)) (node (lf 10805813393) (lf 1135009371618508858) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 8043618178033072422952) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 115461539381296) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154255887) (lf 3473751) (lf 990885382684278826) (lf 3154255887)) (node (lf 11342749833) (lf 8855139796094808195088) (lf 11342749833) (lf 11342749833)) (node (lf 59929625468941) (lf 9298113871936450363438) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 1062964973599031378) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108257235091) (lf 878287698908119056) (lf 8707746009480191049784) (lf 117108257235091)) (node (lf 62126769446929) (lf 6715317487938654404632) (lf 62126769446929) (lf 62126769446929)) (node (lf 8043744303020015894674) (lf 1135024762163740748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1112522164304265398) (lf 7748461248061741924360) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12550627475) (lf 1080971123422527516) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289750265880) (lf 756690504405811228) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 105013292957716) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 8707745985290935238668) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2751602697) (lf 3309875) (lf 8707664933691781955620) (lf 2751602697)) (node (lf 6778331173) (lf 113262784528460) (lf 6778331173) (lf 6778331173)) (node (lf 5302181895) (lf 1134999473396219944) (lf 5302181895) (lf 5302181895)) (node (lf 1892519) (lf 1062954527366152242) (lf 1892519) (lf 1892519))) (node (node (lf 26939175837705) (lf 3260771) (lf 882803388063301680) (lf 26939175837705)) (node (lf 1053944578863022218) (lf 783705505100316688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858267791) (lf 864791192066850870) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132188794928) (lf 8707493781512778776584) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 3691175955) (lf 954870333050617872) (lf 9002920942854914785348) (lf 3691175955)) (node (lf 1515699) (lf 756688308335345688) (lf 1515699) (lf 1515699)) (node (lf 14832804051) (lf 860278797419986952) (lf 14832804051) (lf 14832804051)) (node (lf 16846315739) (lf 6051198665889813790732) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 1134999476013858856) (lf 121506572230805) (lf 121506572230805)) (node (lf 11585104751532957909018) (lf 9297942725255005323292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51132995575837) (lf 1098983322371915796) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050817) (lf 6272631656766815633428) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 155659) (lf 3260675) (lf 9002749779680795328532) (lf 155659)) (node (lf 10805813397) (lf 878304193596047406) (lf 10805813397) (lf 10805813397)) (node (lf 12550758555) (lf 837755297698627612) (lf 12550758555) (lf 12550758555)) (node (lf 139103053766813) (lf 860285396368900132) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 92919001325703) (lf 3522871) (lf 7674728330355460833316) (lf 92919001325703)) (node (lf 1368103) (lf 131954482479180) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 954855488033030184) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 1004411580903374904) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429028706310520840) (lf 3375473) (lf 1062947375842476080) (lf 82209907429028706310520840)) (node (lf 2885984269) (lf 783705508053106704) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092566125265038) (lf 927841586850152502) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347153) (lf 666607514862911496) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14429659287) (lf 1080971122617221136) (lf 8117513256112264724548) (lf 14429659287)) (node (lf 2007219) (lf 783709903146827800) (lf 2007219) (lf 2007219)) (node (lf 14832804037) (lf 860288693024784392) (lf 14832804037) (lf 14832804037)) (node (lf 9298289549712696230074) (lf 738667307924226060) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1089541) (lf 3277077) (lf 7231952420594004721684) (lf 1089541)) (node (lf 1319067) (lf 107214061633582) (lf 1319067) (lf 1319067)) (node (lf 138551351525532) (lf 1134992876326453276) (lf 138551351525532) (lf 138551351525532)) (node (lf 193522637078560) (lf 860280998456541222) (lf 193522637078560) (lf 193522637078560))) (node (node (lf 9597722763) (lf 3178821) (lf 8707854084876131860516) (lf 9597722763)) (node (lf 127005875364007) (lf 117660831383638) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 7600896323561772761134) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 1004423676336767044) (lf 15906726059) (lf 15906726059))) (node (node (lf 936836693155217544) (lf 3539321) (lf 990900775847247920) (lf 936836693155217544)) (node (lf 91277957943849737030778894) (lf 7600923328666862616592) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965261) (lf 1080969471202000960) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 6567788562548890320904) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268893333) (lf 89620398833688) (lf 9002956974950468698186) (lf 10268893333)) (node (lf 65424633258023) (lf 7084387477402337886232) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 860268902083624972) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050869) (lf 6567806579146423091212) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 9002956945263654748180) (lf 11074117765)) (node (lf 2214830105) (lf 1135014320695902262) (lf 2214830105) (lf 2214830105)) (node (lf 12953526433) (lf 6863008542915004121128) (lf 12953526433) (lf 12953526433)) (node (lf 1990891) (lf 1098983323848310826) (lf 1990891) (lf 1990891))) (node (node (lf 1946263557) (lf 3440975) (lf 7674728331454972461094) (lf 1946263557)) (node (lf 31339370061833) (lf 684626313297985552) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132458688525) (lf 981880382318805038) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416036) (lf 945866985240674378) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161436819) (lf 89620667195420) (lf 1098999263142838320) (lf 14161436819)) (node (lf 62126769446959) (lf 9298086833846011674640) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020455122562727954) (lf 9298239982621621616704) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549845) (lf 909801896485978120) (lf 16980549845) (lf 16980549845))) (node (node (lf 3959660571) (lf 878301993364799516) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558569) (lf 927825094175735832) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 1004417075508805644) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 1062926485121531916) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 801730896981262372) (lf 11208417415)) (node (lf 864779649611399312) (lf 927848738507571264) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 55531042086981) (lf 7822284270745919422504) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876133) (lf 129757338239024) (lf 1876133) (lf 1876133))) (node (node (lf 9731956875) (lf 3490139) (lf 7231952432688632627242) (lf 9731956875)) (node (lf 3154468875) (lf 6862945479326081286160) (lf 3154468875) (lf 3154468875)) (node (lf 1695823) (lf 1080959576134516782) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1062972122370768988) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108525703317) (lf 878301992559493136) (lf 7748569360841078079544) (lf 117108525703317)) (node (lf 11289668611578869858322) (lf 8855139800492854706200) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51132995625029) (lf 1135039055815114828) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756607032) (lf 9002893888271801679880) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 8043618171440365453450) (lf 819747502097350696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288719513) (lf 8855193845887406506012) (lf 106115288719513) (lf 106115288719513)) (node (lf 51133398294605) (lf 882810540257738772) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067577) (lf 7748542315054057996300) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 9002758786880050085908) (lf 1204357)) (node (lf 10537312397) (lf 107214061273134) (lf 10537312397) (lf 10537312397)) (node (lf 138001260044443) (lf 7822284264148849655836) (lf 138001260044443) (lf 138001260044443)) (node (lf 138553297944732) (lf 891817740586237988) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 92919001391241) (lf 3391803) (lf 9002893903664964468772) (lf 92919001391241)) (node (lf 56628540153895) (lf 954876383787122766) (lf 56628540153895) (lf 56628540153895)) (node (lf 4765294601) (lf 1080956277599633448) (lf 4765294601) (lf 4765294601)) (node (lf 131956832239784) (lf 945860937456959544) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 79724190736521) (lf 3506545) (lf 1062950674377408560) (lf 79724190736521)) (node (lf 7315267621) (lf 7600878292670588829712) (lf 7315267621) (lf 7315267621)) (node (lf 5436465229) (lf 864793388137316410) (lf 5436465229) (lf 5436465229)) (node (lf 8255348851) (lf 9002677715489687502856) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429642887) (lf 1135014318145765392) (lf 9003002007648207601732) (lf 14429642887)) (node (lf 2007225) (lf 8043564126041450856472) (lf 2007225) (lf 2007225)) (node (lf 14295802005) (lf 891817738707189768) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025499227619436) (lf 7305649320498383061004) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 7453367392674450538516) (lf 4630585349)) (node (lf 1826977) (lf 878304194132918326) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 9298239962830412316700) (lf 516151) (lf 516151)) (node (lf 942183) (lf 882810541465698342) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3342661) (lf 6567806593440074252326) (lf 11476787339)) (node (lf 8486322021408760414342) (lf 1135026963804553306) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 9297996778346138517550) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 1099000917779185732) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 3391869) (lf 945866977925742640) (lf 5570207763)) (node (lf 855780147877691534) (lf 8855301925681393827856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965201) (lf 927847084408291392) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 8117315064743311228936) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 963877532842246168) (lf 9002956978249003581520) (lf 10805780629)) (node (lf 101717107957927) (lf 864774696439644184) (lf 101717107957927) (lf 101717107957927)) (node (lf 14363033752) (lf 860278797688422412) (lf 14363033752) (lf 14363033752)) (node (lf 139104664527069) (lf 7674611223571009454092) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 6789149506826970382372) (lf 13221798021)) (node (lf 2214797329) (lf 107214866579514) (lf 2214797329) (lf 2214797329)) (node (lf 565315) (lf 8855256902879259574312) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 122608700391472) (lf 1597603) (lf 1597603))) (node (node (lf 702640716170477700) (lf 3277139) (lf 9002956955159259398182) (lf 702640716170477700)) (node (lf 92919941079177) (lf 6198808649475800924176) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 7822347324439237607470) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554371817700) (lf 1098989372571549770) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10182728842672787832836) (lf 105564055560256) (lf 7748515314347014651954) (lf 10182728842672787832836)) (node (lf 7583703081) (lf 9298113855443775946768) (lf 7583703081) (lf 7583703081)) (node (lf 133605361361107) (lf 1135020364117164108) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 1062924286098276360) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644171) (lf 878307490923020316) (lf 3959644171) (lf 3959644171)) (node (lf 66524279136297) (lf 1080947481506611224) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 1062972117002059788) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 7305739392490930634764) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1122313) (lf 3457327) (lf 909817289648767012) (lf 1122313)) (node (lf 417827) (lf 981891934036115520) (lf 417827) (lf 417827)) (node (lf 116561454579844) (lf 864783495485456424) (lf 116561454579844) (lf 116561454579844)) (node (lf 16443547845) (lf 891817741525762098) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222795) (lf 3440993) (lf 8707746001783609655338) (lf 11745222795)) (node (lf 32438747488267) (lf 7822176171160722800656) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322785372643846045710) (lf 7822257256844736544822) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1974385) (lf 6051162634893771505672) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 878304191582781456) (lf 9002956965054864048184) (lf 117108525670533)) (node (lf 12550856883) (lf 6715371531134182948888) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 1135039055815180400) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 9002920909869565952008) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127537679366701088780) (lf 878307491728326696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12416524441) (lf 6862972507520915324956) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 909832138022010900) (lf 6241820749) (lf 6241820749)) (node (lf 8658034801) (lf 8117504218126684389388) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 882786895388868628) (lf 1204359)) (node (lf 8117288054694580748428) (lf 954858784151855150) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980123835) (lf 864776898415689756) (lf 16980123835) (lf 16980123835)) (node (lf 1827031) (lf 1004417077119418404) (lf 1827031) (lf 1827031))) (node (node (lf 756688309476966532) (lf 3350935) (lf 8117477209723059650596) (lf 756688309476966532)) (node (lf 88859811084653856798556166) (lf 113262784872526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 180325276237832) (lf 7084369475098456277038) (lf 180325276237832) (lf 180325276237832)) (node (lf 16107995304) (lf 891820491177246788) (lf 16107995304) (lf 16107995304))) (node (node (lf 114908697043081) (lf 3309941) (lf 936856480001851440) (lf 114908697043081)) (node (lf 1351139265060618252) (lf 819734305072136208) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 7583965263) (lf 9298023806540972556346) (lf 7583965263) (lf 7583965263)) (node (lf 8255332403) (lf 6789140484234552836104) (lf 8255332403) (lf 8255332403))) (node (node (lf 18143619751945) (lf 783715955561054232) (lf 8707800060372300988486) (lf 18143619751945)) (node (lf 2007205) (lf 6863008534118911098904) (lf 2007205) (lf 2007205)) (node (lf 1540295949585891350) (lf 1004417075240370184) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 139105067245805) (lf 8117306059743079727116) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 7748524305053594992660) (lf 2483200005)) (node (lf 1826971) (lf 927848737836482614) (lf 1826971) (lf 1826971)) (node (lf 1564855) (lf 7084333443002902364200) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 860285396771553322) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3490121) (lf 828753594659766310) (lf 13624500363)) (node (lf 31338833174565) (lf 138549404860536) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921925) (lf 7896071250339426730030) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 1004417079401119814) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 3359103) (lf 945870276460675120) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 954842291477512208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027440272) (lf 954868682172563520) (lf 14027440272) (lf 14027440272)) (node (lf 13724936103172250681444) (lf 7674611221371986198536) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101715631349897) (lf 107212585238552) (lf 9003002015344788996178) (lf 101715631349897)) (node (lf 135801968418983) (lf 864774699392434200) (lf 135801968418983) (lf 135801968418983)) (node (lf 1736856) (lf 860285394758287372) (lf 1736856) (lf 1736856)) (node (lf 9445872513900345131228) (lf 801717702841729036) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 8707610890496253411364) (lf 2617368583)) (node (lf 270353) (lf 981891933633462330) (lf 270353) (lf 270353)) (node (lf 1614019) (lf 837761894768394280) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 122609103093808) (lf 7315693637) (lf 7315693637))) (node (node (lf 85771370446980) (lf 3359063) (lf 882798990016774186) (lf 85771370446980)) (node (lf 11342766217) (lf 702640711807500304) (lf 11342766217) (lf 11342766217)) (node (lf 59929625468997) (lf 9298086850338686091310) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 1099000918584492112) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981046451145187332) (lf 734170311808974864) (lf 7674728341350577111096) (lf 10182981046451145187332)) (node (lf 35737416572945) (lf 1134986279257047056) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410953375891) (lf 1135023662652096588) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 9002812823478508863496) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 954870333855924252) (lf 10537361547) (lf 10537361547)) (node (lf 66524816023577) (lf 6715371533333206204444) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 860278798225293332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 7453367388276404027404) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2751537157) (lf 3162419) (lf 1062939679261065252) (lf 2751537157)) (node (lf 1466531) (lf 107215269593152) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 981877083783921704) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 945860937054306354) (lf 1958119) (lf 1958119))) (node (node (lf 13892968591) (lf 3539297) (lf 9003001993354556440618) (lf 13892968591)) (node (lf 837765199679471754) (lf 6715398548333900709904) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405666967755) (lf 7822284278442500816950) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312605488510795824) (lf 7453115184498247565320) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 89619861962768) (lf 7748542345840383574084) (lf 1237015)) (node (lf 16308920467) (lf 7600815246673852039192) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045589) (lf 1004384089891045384) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 8707854069482969071624) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875768844) (lf 981891932425502760) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 32439015923739) (lf 7895990175650529263644) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 1004423673115541524) (lf 6241755165) (lf 6241755165)) (node (lf 8657969217) (lf 8707809035685718540300) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335435) (lf 3490065) (lf 990873288056373268) (lf 1335435)) (node (lf 221207) (lf 981891932828155950) (lf 221207) (lf 221207)) (node (lf 1581213) (lf 963856087936237596) (lf 1581213) (lf 1581213)) (node (lf 193522637176912) (lf 1004423674189283364) (lf 193522637176912) (lf 193522637176912))) (node (node (lf 5033271307) (lf 3473729) (lf 9002947946860493013028) (lf 5033271307)) (node (lf 127005338443943) (lf 116561319755860) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 819750797746552878) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 1004417079266902084) (lf 7181262891) (lf 7181262891))) (node (node (lf 7674566190327676371080) (lf 3408249) (lf 1098986069003108400) (lf 7674566190327676371080)) (node (lf 26941189349415) (lf 8855274904083629555728) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434513) (lf 927847081589702720) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 8117306057544056471560) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330428896601853558792) (lf 837759151089598488) (lf 8117504252211544850506) (lf 10330428896601853558792)) (node (lf 31339772796967) (lf 8043600154838469885976) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134423) (lf 1004423672310235144) (lf 14430134423) (lf 14430134423)) (node (lf 16980599021) (lf 747674507178983436) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 8707773011286746021908) (lf 10000343173)) (node (lf 1564815) (lf 1080971125167358006) (lf 1564815) (lf 1564815)) (node (lf 11806208975238511067168) (lf 7895990182247599030312) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925351) (lf 945860936517435434) (lf 1925351) (lf 1925351))) (node (node (lf 5167489035) (lf 3391821) (lf 990883183661023270) (lf 5167489035)) (node (lf 31338833174537) (lf 6420151563962208682000) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688581) (lf 9298023799943902789678) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501005) (lf 1062958376529264710) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 3473791) (lf 990907372917112880) (lf 12013723795)) (node (lf 7583703087) (lf 79172890886160) (lf 7583703087) (lf 7583703087)) (node (lf 16107839632) (lf 8855419045659984740416) (lf 16107839632) (lf 16107839632)) (node (lf 139104664576213) (lf 801715503818473480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6789122479188201341064) (lf 878294296783290396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651925142) (lf 1080947480969445400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191374874) (lf 891817738975625228) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007735) (lf 909804095509233676) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208302727) (lf 3506473) (lf 7305676355290286866468) (lf 11208302727)) (node (lf 12953329821) (lf 1135014320964337722) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 8855274917277769089064) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 122609640030256) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301739535) (lf 3490135) (lf 1062942977795948586) (lf 5301739535)) (node (lf 12416524425) (lf 702640714760290320) (lf 12416524425) (lf 12416524425)) (node (lf 100344827939109294114947140) (lf 8043744282121173909550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194319) (lf 1062972121699680338) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108525670547) (lf 756694357259911184) (lf 9002893914660080746552) (lf 117108525670547)) (node (lf 91882494649641645491159056) (lf 6862891440528599253016) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8929188018558074372242) (lf 1080983764853276748) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693423836756623476) (lf 8707691939896383438856) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14698111123) (lf 107212853674012) (lf 14698111123) (lf 14698111123)) (node (lf 12953526455) (lf 7600815248872875294748) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 122605479002132) (lf 6241869909) (lf 6241869909)) (node (lf 1958111) (lf 9002893890470824935436) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2751668233) (lf 3326259) (lf 7674674287159932289060) (lf 2751668233)) (node (lf 10773348921001831055364) (lf 116561319460940) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 8855364989270316662824) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 1098983324385181746) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398541) (lf 3309923) (lf 891810587452260400) (lf 44533509398541)) (node (lf 8633913991695749628042) (lf 7600842263873569800208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 9298023804341949300790) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194349) (lf 9002641686692668473352) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838921751) (lf 963859940119330832) (lf 7748569367438147846212) (lf 5838921751)) (node (lf 12416606357) (lf 9297915701458217795608) (lf 12416606357) (lf 12416606357)) (node (lf 14295916741) (lf 860280996443275272) (lf 14295916741) (lf 14295916741)) (node (lf 16846315707) (lf 666609713886167052) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361549) (lf 1135014319756378152) (lf 10537361549) (lf 10537361549)) (node (lf 11585104751532957843482) (lf 7084369465202851627036) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725718556701) (lf 860278799299035172) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952513) (lf 738671705970737172) (lf 17248952513) (lf 17248952513)))))))
set_option maxRecDepth 524288 in
private def p39714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc0a692d524be4bba2afc45d0abd402e805900d0af24322805c5710ada402a97bc5f325954bd621c80eb24154bce1388041257618d406c52f184e219f493a800b055d4bbe12581c703e14bb62b89186a5cf078c073824291b31fc4973854311c2238c49c893111d62364311821b0b2d4bae3308692a5d31fc42f992d5049a23dc0f88841914a2102965c25925954b9e0e987730a8616fa972c261037d11ce0218472a5c7185c2d652e18cfa1a4a96fc6dd0db6194296ec437030a0eea96dc1d500494b6612685f30fe2188c3af92d791de24864918920a5ab09342f9862293df27bc96a8b7307962dba96ac3d707a231224f7c3d9079e0f545cc4995a5aa26541eb89eea5ab0f641ea89a4a5a719f43474fed8982136c7f652918ce24a42960c127114d433e824918f0ade46da865c7c90fa21eda2afc72b0abd33f667e92c0a01f403c867856f21954b4688f90230ade450a2afc1470abd4b3e3fd923d256e1942966c9fb14ee0f4c4db52cb8ff2188c964d24510254b1e321801b055d4b161138231037d33f667e83d30792314267ecc6f079a33f2961c22f047a06fa23ac04f08e94b065d18b7d078e2eda95fd2b725754af630b85b0a577017c15752b98c2a185c2ad52b78d0a1a043f1436b84de0daa95ac25b037d4ace22e813d0abd48f63fd923ca56311742af481991d22062957c03f0366025a956c3c1030a063404b52ab88b219ec24352a9a2e645f42749184a54f09cc33e82aaa54b1ac405b82fc866b10e419a52a386624a8637486e50ca14a7e5b480c115953fa67f4929f1fb613047fc529f9fd24a7c25f8fdca53f13147f4cfeb1fd2135c7eb529d9abe178c6b3529b898e130c8c64035806a4a6632b846a915b23a4456482991d220a294bc3d90e714a5622784d903d6487c91c9293915e20ae44b882aa523013c06c4f659ee63de42b68f64a51f18fc3208786a51b18dc31c8786a3af1a1c8eb528b8cc219f492e528981d6048a221c7eb0856096422152878dae1ae437c52858fda1102941c7f50a621892940c6670cc2423293fd06b0de6421a43bc823024f24a443b4121824e08ac090527d81da047a93dd27b0cba19648c8527ba11a1954847505185860af48285279a0d60ae485c5277828e158a1d4c42f075149d633380d8a48710ac921527388b2019407b848aa4e30ebc8eb526f8cce49b602380d8a4d702b4257526983b6075c25752678c2e1b44932c02503aa090a931c89910d324e443452618c4a07bc92fc8ed107324c441c525d8eee1dd4328525b84ca49660758124850b41c485d82b91e910366138828481ab035400680d8855b09cc1565257815a12c28ebc27323ad468689d84c122593f967f2918324a245d27f2cfe5098613047f84fe5a342136c7f252558d5a12c4256801f0efa1942225c4330895494e0e485c0a4a313242608fd88a0b186407b8504a49f02b4259524d8efa153c2eb51b1a362460c26c8ff0a363135c26e8fd8a3033fbc8d884db2301492e33086a50d95492612c9243248f1894922c8a111e723d4479524384b21112920c045026e009291fc4350f0648f636d87e288e30134238523b81d6099408e52398af204b40aa523787a60f3467a48179256205a91ac6e10e151dee3bd87e2a4671fec3db52318f6a1b32917c78b0aee1cea916c1e902a948ae913820f026e043c0675229880e090a454c8a91207246c48152278416045406748099012245439d52258eb606441df48b9917224a44255223804200342385221835a0694121521f8cb600e42bc846aa43b1c0c37f87e2a43715c40978154a43309341128623108624e4475521788aa1c440978546a42b0554909c851104f2414413521182f61d340d08765106a23d4492520f8dbe1c2a906c22b04520cd43ec83c0a4171b8419a5209885e05e43a783ab0eca481e4408939123948163bc85d6a407480c187830d1df9480e77783111e41026e05580ce8133026c0058098a3f7116c8fd52018cfa0b541d88067055d47ee35880b709610016002800323f504de09c8137048514163758504a3ff10e419951fd8c321bac28451fb8e260daa8fcc18507c606fa8fbc6190a0947d68ef8242a3e724a445c48c1921a23028f8c4c52235222e0c38242901f203c44548cf9012233a43dc80910f547be22b858f08dd216642c892b10f147b64958858a3d7115c3328470865f10e41974029805e00b4014802723ce47947c651e988ae11ca8f3c6670cca3e3242bc92910ad479622b8470a3c723c440ec90d1039478612e80cd042d1b460c5818f00491b3636886370d9906260c681890049477e0c18181004947763bc81db0bad476e06e834502154766330870aa3af01ac15751d5911a24e449648138856110a408c6d70a4e1fd406e82570c4a23ac47888131022238440e890b0b82042426486f8a3a702140458024a3a3030408151cfa39a3e9418990dea39b0c3c18683011f65472e7c39077061641628e4c27306520bda7cdd0ab20f20c447cd51c786260c3c7e451c58f9a1f2c22c845b0a1145968e2916509b645528e2c4c9098645728e1c5730ace45ba8dfd1bf14e625d41a48a0aa37f46fc5118345130d470629585210a5a2cf28dfc34706ba258a8dec06300ce090a776d1bd1dda00a40168f7c9ddb46f478080331dd946f60158031006e3bba8ddc2590881) (ReplayFast.packedGroup 6 0xcbc19a86e505f94e7e0e3939d83e620e44768620a73721544575399a3c6189a9cbc86910354e56230849d22e94e4e047826127064e4611c81bea71f1dcc24e85c0a65f110499781a0a71b0394279538b8f0a176a9c4c26307e2112a9c3c5db0bb21524309538588f21d440bf8598a707023c9c0c26102394dfe0c283bea6fb3e4c7d783011f814dee1a280dd26a14de602280d0a6a3204c9a88108a6ef03a4092537581be041249ac7931083210449a537383a64dc63b983fea6df0de41dd536d830a0f029b5c05f05594da63f585f50d7e4d9e9738624a6cb19f41565363837a02629b0c1db0bb14d7e36a84f0a6bb1a1c244411f8466047a998c76f0b814cae12d8167042d46ee99886f8920f1dc48dd86d705ca241c434888d26560c929adc1e50f0a176237ec3ff05c647fa37bc6fd0f7a1bda9acc24b26a54d5e9a69355914223cc31353538fee204a9a8c81f11414d3e07591fea69b1fe4409534ba4be07ca9a4c0eb26494d1e3fc924710254d163318692a687071c0f95341a236133c7e2533f807a4cf605680d6a67713347dd533983e64cde92f8624a66b20fc0f953338f72204a488c8a312214cc69938626a65f20d4450532d88f2125a995c22107fd4ca694d8094a64f23cc48753258dc247fa991c6eb23fd4c8633d8692a63f199423648218216208437d483d821a207441e531d8cce4b8298dc8cf11554c664828806a62f1dbc2df53158c464b9e3c992cf922a23b2966c8a111e64bba95fc8fd11d54ab640688eaa547097c225529b80b6017412148479016211a94cc6610d1d4a56131844aa517042437c882190422442943c6df0a0d4a1600a8090a4a71dbc9295279a0d6196c83c52618fd649562fc8622a4a315b480b52499de63d3c1858f32a47b242c37c52398dc20cc244ac89511ed48be13992cea457011491548118bc22042199c273066523663a688d8a44f10dc956520d88724a8a904c273257d476e1269260a0a3414493c51d18fe2188a8ddc7e9250d46c632a922ea30310ac92450c987a2482267ed1b1230127be12491d0932b0d2c86449418c2a4b9a49fc4c9253500d626d80348eef1ddc91e493d932a4b3249dc9ef19f924e6139928a926310ac942492f889e4a62495c039252924a63ff870a924708b4906491b89764942486c03d244d23d622d925491d300e491c436784de0d9a222c42b08890c9621883248947114c25148e784aa476a1d5c42f07550a661368298852b09b414a429784da0a5a149c26d05250c8e2188322893f114c24f43ad885e0eb21fdc42d07f50c9e218832684ff09ac13f436d84de0db21b4c26f06d1229621591ba888310ac220443f885610fa235c44f08d5151622a85449087229442148a3914a228a44ac8a51129221e452888690c322944304821914a2082112c8f5044920fe47a883e919723d446548b791ea239a40fc8f5103d225e47a88b6906b23d441a4009912e002242ac89710a921fe44b887e901723a440548d191d22342485c90d1215232648688c8916b243445a486f921a21ba433c90d10cd235649188d491b7248c46d48b3924622ca48ac931125d238e49888e2917f24c445f488f9262223a432c93110c923f649c88fc901b24e440648e19272238246bc93911ad230e49c88c2911b24e4446488192722202482c905122922ee48d88ba90eb246c43a48899256222247cc92911f1200e4948802919b24a446647c5927e1f1249bc93b0f8924064a087c491ff24f43e248fd926e1f12319c8fd0c6523ee47d863291f323e43194849920218ca423c8ff0c6508964238224908b2114112484390920892406c8430449002640680089017202c0044807900e0022402c8050011200e401800887f310b41fc43fd885a0ff21ffc42d07fd128622984a08a8f11542a352fd8c2a4bf2977c25925dd4bce16792f2a5e30b44978447388ae11ca902c61524094aee13992ba88eb115c23a52818cca4a02938c68724e14a0e12b9282a6271fe4921531184ca4a22934c45b24d149ae22d926aa4ef1cac93b524f88b6493a90fc44f243d495e22d925688e3115c238524d8c2a4932905c43924154b1e02491e4a3bb181c8ee51ef809a47ba198c43906610cde21c83368a13186428442f784ea0bda17dc27505f50be613a82f88ba718542e9446f88ae11ba236c45708d912d622d84b4895f116c25744ad88b612b2281c6190a05140630c85008a0f186428343bd886e0ef21e0c43707810f0e21b83c28ab711742ad4411886a1042157c273055d0aae13982aa856309cc15842fd84ea0bf28e4c0af2391158e22e85628abb11742ae42a984e60aa2244c459091116a630b85a8877710dc1dd43bf886e0efa1bdc27706f50bfe13a82fe89171164245448788b2121a241c4590905121622c84848963116c25844b388b612ca2b0c45d0ac1176e30a85da8baf18542eb45d58c2a17522ecc6150bb14ae622e92b8a54b09d4952464f8c9e4b1a912c43724494c3e02491eaa40309cc900530d86d621dc0aa530b824a4c2603182aca60f0674982c8ef1063248c418530385ca4162199c2a9055e1a04199485d9246217246fc8f511bd220e4918882a01f0984092500ba016403a980c829122d4bfe36186c50ca14bf60f19204a5f703cc0778024a5f3004c31d80d8a5df1fe431150c9869a0d3c597500d8ff2)) (q (ReplayFast.packedGroup 6 0x36bc1ca8dd700620e5c71983831c560e2c716823b045a10cc23a94db252249d471780410cb635f40df929703362dcaa6dce31072a375c6d7838b1c5a08ec11f822d08660b746be811d037e38a40cd80fd158938c66d783951bae00c41cb8e33070638ac1c58e2d08ea534c32a8e3129aa389c1818e2888eb199c1cb84748ce3013c33891e8a9b30e5c719865b1c5e535e02791ea88eb38cc1ca8dd70aca15e423a8e2ea9ab10d421c93bca9a71c4c09694d306d621f409388291226054c1eb8738a9a70f2c1e494d2a52f1c4c09694d506d621f4093882912264a5c0a954d5879a0f3ca69c15326021ce2a68c0ab05ed533e01b8153299b484c13f52b38b364acaa65c59b0cf61222a64c719026a1512239c66f0b1a11caa63c90510a1531671883131b5d530e02191e4a983478ca4654bf886e10e402f82a8a50f14cc94354bd885a1dc447e54bb910222622acc641090e1562a5cc27504e60cc22acc5590b5152de3ff9388a79f1ca49e754b58a5a2c32a59c7710f2520461a48810a96319bc96354af8e9a1d7aa56c6d70a5e0d2437d54ab9006208c0a953d181ca4f42a54c74d02f61662a10c25701be508431348dd81be237446b88c911d613cc3de948ca94f07943c285d6a8371faca0d54a581ce03a401241d583ae07540e2c0890106009205ec0bd038a07caa51c1c70ee20ff2a50c7eb0bc618928cfc5e1093a143c8cf549f8ff252329f3c2570a3a4f9aa46c2570a5a189aa30c2e527810cce132843301d65184a4691ff065e1f2c225841f07d60ccaa4ec5f903e5526e0bd94998e9a165a448c8831121525e4478936a92b160c0ba54938bc63582a48c8950c45523e33e82aea91b107ca464887a906221c47b548d84ca03aca3080ab29225234a4783df08961ffc20982fd0c6e4b4a1b8c189004a0dc41df549188264e82a47d48d28c202ac075841327420bf431f82af0016035a920c0ab04ea4902a46c26507d6112ca3087ff01d61f2c19a829f082602ac17e948b8c6e1a32614c52b0a2a30a2a44c24d039217949a5d34b0c4548f6126923ca8c303ac132923b28c20fac22587cb290f0b5c19a547387a251caa42c39b06c20eb2a41c3d102f21d3c1d55481a9023ee41878f8aa9030c4c1889068a8ff3f5418690808b7f1dbc2df547d832216a2a3dc5e316d551e63b79366a8ef094c0d054758e9a1d82a39c17928c546a67f4893f22f2136c8d44141828a05041215461a8c251c63ff8694a8df1dc49b4546d8a9216d2616c5f50bee1784616537183924dc2a33d4670d762f42a35c311214d51a62848534a8cf1afc35c8bbea8c30994075923b28c2112c20983ed07be519c19a805f257618fc17e800d012d519e075832b274251960068015012d518e3f8930584a64c12a30d1ff065e1f2c374844b07d60f7c95d545f8f96112a199c3df06665176005801501ad516e07d80d4a8b30fb40df4b458a52143c5a241d9886a076412154578f8e1dfc3c191d90ca1515603d93dca8a71fd435c876f0bc61e4a9f7c2fb0dc64fbaa28c6eb01ee141aa27c3071c0550360bf940ca89b0b949b9544b8156512635382faa4c7498c192544785f602bc0558122a88b145469754438a2a33529a6c2592699219e44683fe90c70b9418b886310ce21a444f83250f7a204aa20c5210a5a2cfa6b5c52b1aca143c6b5543f869a03047c3523d838e1dcc2f283ff280607ca34bc6010d6e1fa41268527278648f49b346958d2a18d434b543d81be092428e943ba78650e68f1810882d703cc152833482bb05740b58024908b2114084543784ae4e669cc810aa86b00f4067483d849220f40f652ad82f64ab4313543380aa0a62a08c6eb282150c611c83c2a85f01ec0d0542d8d5e0bf2a15c21f07fd50a63b78792a84f17e42fa8c24a84b00fc0495423a536024aa10c4f1283f2324478541d8be2094ca0dc623259e1e42a0cc0df01ba3352a0bc5630b254d9e3f59366a82b4bec19a541388ba116c2ea541181ee0cd2a07c223021550363a883a8a81714149529322a5171fa412486b901824a2a9d5d3ab118d50260ef8242a80f176411991f6a80b0f9422587c90f964ff2a01c83f112524d60e38771126a07ca9d2c6b906aa14c43f59283274a48f647887c124795006022809a8b7f07242df53ff846617629fec29b066a4fee11c83c0a64703dc99153f9807e4a6c01253f7a53602429fad2cf0c454fce1198124a7e3010c23753ef8d6247da9f6c0690b461a0c24453eb907207ca9a3c259268d46868d0911691c7238c47653e9902607cc41f88a0a7cf037c08453e591ae23ac3134379854a0de401253e3819a499a9f0c14b03394f7e0ea81d700494f760bc81a0908b207442253db91c62312410c07d10414d463f69350a7b33f147dd84bf1f7d4f5e261911ca7ab1d4c3f153d3893a4f4636c84f0a79f1c943f153cd8db20c929e5d3cb09b2131c88a53cba236130c89853c9903a23c431053c781ba0d1408453c591d618829e1c5f90fd618929e0c1c7277f1dc41ff53bd8d4e0be27d7c30d1f5d4eee12c87f90c4d222e30b888aa7731fb49dbc8130f26245444d53b584aa0d440629350916b22d447853b385ae06fa9d8c16302b200929d7c6050b594eb617283fea757236c2cc53a980f6042a9d3c25700f64c16313930503414e963fa92e725054e8e024846ea743) (q (ReplayFast.packedGroup 6 0x9dc21a8437086624ec0428edd0e7a054c094812f06f63b4432684b7004a02b4763473d8af2066439e4edd8af2536421a8437243605547688129099a132c1bd8edd1db2551e32386391c531ed4367473d886a10cc0f4870f1c521cf2387c72f29b20d8421a843708660f441eb8ced19ee071c2c985dd03e620dc44683fd29461c3c39d4e9588ea00ec15b827f10a620a442588cd29b23724097856f02a606541c38dd10e221514742c5950b6935d6a9c83852a8e53646ba954906fa00ec13c8475050e3a3c6c380a31d2a123c3318e850cf653daaa4cd7500765364aa58e8f01460e1c74a40a3814609fa6bacde32a9235d4aa5c2df086e10cc0de83f2aa93377411f822d00de04942478deb0cf654dc1878df8aa6f1984a9b554788ea0ad41be8e4aaa7354e46dd5545856a3932051c7110ae204bc22a847504da10a4425885310a2233441489050a8a151c90d81530e721cec3a6817b0ede17b40e482470fce1d94908892500aa22dc112880301461702aa1c05503360202a9cd5391c9954fe23b8506aa7338bc1808e3aaa630ad415b8e4aaa330f2c1eb8b80aa2710d421c9518aa070b8449d54f785c21a4a953ce3b1d7f0c7c7264eb1886a10e435395189d4316ec2504e9d861e0c2471a4da1867a0d4465d4d7f9b020c046bf4d938cc616348f44d8f825e486c39d85ed0a8d11d623a95131b1e36846c94e97807600bc6bc4da1886e10e495382d705a2540ca9f843708724a9c16b95031b4239442478d809b4310dc21c867d05620054005830d060254d46d88d9d841e035a6c9c43708724a9c1688e0b1d3a39326c7cd932a7210dc21c867d05620054029800b254e0acc16b82d12a06363c74b8e0b1b1639347568d9d0cb236847544e9d860254d471d4da18cc61244a9b8e9c9b3b382c7508de69b2b04bca9d4d8f886e10e495382d705aa19f41588017002a014c00582b305a2540ca7b8d8f1d7e35d26c7c03b0cbe08ec11681bf04fe214c4148819115a3ac42358d8f02a6055c096812f03d254eca988d849b1f066c6c78da3091a198c6ca868d0e0a368426b8d9d0b1216da758c5650aea15bca9d8eb10336550c6ce553b886a10dca6c837b0e423b82758c03b0cbe09fc42988190aea3ac42b785652a8654ec10a9530aa873664aa0c39b0cc61ecca6d5531aa76020407d80d0a9ef10dc21c92a705ae0b44a81953e9d6b04b40978e0729b238626c9c43708724a9c16a82d705a2540c6c98eb49d7f123c6f54eb5847608b40df87dd1d6a3aee2d485b49d6b1cbca6c839a9d4300b40cd827f10a6206404080fb01fa034c6dd4d93aa7210dc21c867d0562005c00a805300164a9c15982d705a2364c7058d8b1c9a1974016827f10a620647508eb5010206542c595309d6b03ec07e8dbb04220342750c65d1b1600b413f8851120a214c40c8017002a014c0058eb51d42020407d80d29d43197475d820f032a05d42b28195086e10cc0ba85831d421c4439c83d107ae2ffa75dc1951d4a1f5c11a843703d205d42b285831d42175c38887390e760f4430085ed1a013ad6726830d1b75364e21b8439254e0acc16b82d12a0653dc6c985731d6336742478eba9b27364c017865b091e124c7078ebb1d6a09fc42988ad08d612fc26b8eb12a7a3afa6c9c65b1af2363c6ce803b04fe214c456846b091a12fc26b8d951b263684a9ec6a50cc21c1436554f7886e10e433e82b1002e0054029800b254e0acc16b82d12a0654f4a7b953f047e08b408e865b086e10cc01d827f10a6206445695412a7601ec2c58b1107922ca2aa0c44f1b1e35c424680351b2a3684382853eaa7b15942b694f7042605d40ca953d2a7f383c2478d78aa7b196c01d827f10a6206411f822d023a1f84a9d8d8f1b3212346ca85370c1a170c284553b8102123c72880fd1b7d54e621b8439254e0b5416b95031d02361c2478e84aa6f1c143465535886a10dc21c94ff85f253fc17b55338c7e1b1aa98c21302e954be37786caaa5b04d4401552b8c6a54a631f86caaa4f10d421b813b06f5549601f81b30125548e1ae8349196954862ca81b50b6534261e38d08aa3f19a43d78748aa3b241439c551b8c7e1b3aa8cc0ab05fd545e35880b705fd544e3329512aa2b531c8d8551388ea10dc21c867d0562002c8f255118d3e127aa87cbc12a1b34141e4950b87a234a2408c1d30ee62042a84c65d04fd541e0728224aa0b2b041e58ac4aa0710dc21c95018d0e01ac15854ff8c7e005415854fd8d4a493aa7dc09329f3005406854f78422035aa7ac1650b6d53ce27a91faa9e3170c92754ef8b3653b60308488a9d719bc23654e98b12184aa73c7b529cb085421354e3842a10d421994e18f66109aa62c7b1084d389e0f48e289bff10dc21c8433192e0f445c2447588ea37fca628e26a9bf066c71854c588ea37fc71794d52989375e0248dd6a9bb170c30654db8e3e1d22a6cc435086e38ce0a3872b06f538b635286c69c571994a614e298f12109a713ce27060238a26ebc66123c936be6a283d119f535f6299812488eb36bc023927505ba11d4a6d83951bad11d66d7804724ea0b746be838b1c5a0e0c1ca839708ea38ac6eb8e3300565364a694e31886a10e42198e30a9b7052c6d78e2f1c4e0e2c716823b086a08b421c84331afa06fc0cd8e31974e0b945c24e2f886a10e4a684daf9c62) (ReplayFast.packedGroup 6 0x20604085651c0e11d41cf83c51c4a0e6c32d87130e6e011409e891902ea203c0ca81b307ba0afc6bc42938ada159c71287b31c3902067038475073e02040ca83d71bfe10dc219843519da38bc1728e008103001402285651c0e11d41cc8e250e2615b42b98e191c3a04f41088175036635e474b8055057e38bc700829328b60202149c475073e205442b812705260b941b441338c6e191c3a440058aca374c2b785751c3238741e295408003381c23a839f000218ac32b865b1c4200147124131825a00e40a9887706d5001621a84330f62109c1cc81e91ba604b401c930c8003381c23a839f1b5610dc21983811ba600040ca800519ee0f5c1cc8e0708ea0e7c0228e250e261ce4107891302ea049c094836a800b381c1c08dd30002164471280050b063862002c71308ea0e7c21b8433026a0dac43e812711a2244c2a3873b0e720f5c0b8858b17fe17b470e40019ba611d41cf8dab000204cc09881351c32001470a8b6f0b0610a421b84390866326c67b8b1101ba0d1412a8844800b160c41e84931af100066e98dab087a00047588475073e1c4c1b5887d024e2344456891308d6365426584cd096e151c70e8e211c2638642e194fc800311d41cf80011d2e20f42c88e25000a21e48f688891c060aec149833b07b520f621b81b3173910f66e98475073e36ac21b8439086638545b7843d26f63864017871906d621f409388d11226151c41e8c9b162233dc1cc80dd068a095471293510e7520f621a843702da05c4a938b9715822d740e9883c96df0f1423a8287086e045c70182e105762dbc0b68c4ca6f711d41cf8dab087a386438c836b10fa049c46889130a8e22b42358d951d630e647124d958b721cec3c485e91c3a08442c58610887b11d41cf8437087210cc1cc8e250e260dac09389130e76160c64d8b1119ee03741a2825526a10e067038dab1d6236ac1c08e1908ea0e7ca89843d1c2a1234707870f8cf653ba21ecdab08ea0e7ca89803d1c060aec1c08e19007204b421b850b0e1e36540a98823104a215c093888906d60f741ed862f0e261fcc21e82951c4a4dec2c08b108e1f544c01e84751c060aec01c8053002a018470786750532216c414870eaa4f10dc21c843317322e041a28ac0aa2711d470182bb02960f14143823b045a10dc6bc81bf05c2544a758c14b1c0e11d41cf83c5050e08ec11684371d62045c7018d79037e0b8415d951383362dba758ce07007204b423a839f1c060aec75881e902aa38bc4118e0110ae049c18f9503852a5396317836a9d63380c70a8e0708ea0e7c3f087cf086e3ac4710870b099a1bcc6814eb19c0e052c23a839f078a10d421b843908663ac4700831f19360e6c75ac747084d0e0601c812d08ea0e7c38c836b10fa20a446888ad02aa054c2a3846b03d206540cd85b91af248b408b8e15099a12dc71094fd1c2506660cc838307020e1c7124d95832a066c0498d788e1f05540a981e90336034408b8d78870306641c18dab070238bc7004381833253641c18e190e220e046d58e0b0ada1c3ca938dd3086a10dc1bd800f0252007401c802304ee539475a8e2129fa16e42a388d31056365275ac19929b20e0c70c8711070236ac705856d0e1e549c6e98435086e0dec0078129003a3ad439d8789086646c46b854e59c3215b43888eb50e760b8c227847504da1f5c3f082351c26176c34f9503115618cca72921f0ce61acc25b95371c29540e3c48039104e233c0aa854703d217b43078e1ca9cb113c23a826d115618cc90f8673098219443308e209d6b00e42b68917105236560aa81e901ad1c3ea6c8e190ada1c4432386390e1e38846ca8eb50e76244c46685470b72493c70985bb1c52387275ac6470c721e24367470f8e1e365675a8d948e1f1c3c6cac3851ba51c3e32394d91c3215b4388870f122e1cec3c48d948e1f1c443874d95886a10cc3c58d71a9ca3872387c56f11a222b42a3921f0b7213049278e12870306641c0865b0706382a1c0c199070e0e0c71241998332197c32e83871d590666a6c8475086a10dc1c29539007606646ca8dc91b4e04bc2b7870f1ba21c841c0837b1b72003c00b82b704fe214c4148153032a066c0498d708e1f54e41c281991b2a369ca6c8dc90ade04bc01d87112a0609fc051885310a220a4482815302aa1ce4123870eaa0711d4a7dc2b51b6536566ca873c9d2b00ec74a827e9b2b36542b785792a76366600e800f01a5365601d94d906fa3a546ca827f10a620a406a81e92436055c747819503363664a7bc03d01263b4600a80d29b2b3a5401d827908ea0a1c21a84371b2a09fc429882902a605540ca81e91da20dec320863929ee48b601e94fa9da3003c00e80d09d2b54c423a4d75857209fa0ccc3850332369c39ecddd1c5e0c046ec419988ea35d415b80fb2a7200ec1c294d904fe214c4288829103222b448295431d2a066439e856f070e3b8239ecd9508ea00ec15b827f10a620a439e81529b2b04a46ca473d807609e421a84370e7a540c1bd8ed1025248b2a81c6470e42544c76ece690602391a768c03d086a10dc1bd8ec7803a035a39ec195078a11d414384370866540a0ccd4d90af2487c39e8d99025e1c4490d81530e720664387473d822e15e421a87e10f9e10dc39e8195011e054c34a812923b20dec32086928e7b045c01e857929b2)))) (q (q (ReplayFast.packedGroup 6 0x1a94258462d8c7e0ab2314c5710e2204bc0f5921b104623342a385b90b760c1c7b68f3b08531ac425943f7837606ac12143db8c16076c30943af83b6176a176c09f0d360bb21b3c3af055d0bbe8f6880485db132424f429591a60a3e415815281471d6ca3e40a1a3da2132029c0a300a600040cc828f0736197c01d82ef0cbe00ec2b2836710a622b4235829529c637d417684bf014237ba14ac03b06ce214c4148e2f086a10cc14a83db03d23ad21edc56502aa04bc2c08e7686cf197c74a4295825a197c01d856508ea212c4298127119a20a4456815508d60d9c1cf82b7052a0daa1b3c5650b0216247478e910bd60e0214ac719025a11d414a83670b020b9471f42ef88ea36dc6d38db9025a0e7c15b827f1096049c1b587190b023722147c00100a615940cc82ef1b6e369c1ed8713025a11d4a7d828e85df0004051865f0076014c2b2819908ea0bbc39e83f7085239e4aa58d85057209fc42988ad08d6132c25f8e752a7a39ca214c38f1c5e10a476e443d80ae1d82214c12d1c5e11d4389828f0572552c6bf43f7886a10cca7342ef85de38bc2148e4485df38bc74e42ed9bea135c6fc40a380a61594000819908ea39b46dd8de701460e7c740812d08ea0e3c75687132a8a0a3a051c4752a8a00dc096847505da0a52029c001033211d40298e6d1b76379c7178037025a38ec05182ef1d7e0a521eec65d0e2609fc1b5812710950bbeaa28474852b0bbc425827f0c5618a41b5885905290bbe42b81272a05028e00080a31b7606647368475073e3a04177838f1d590bbe7178e3b0aee3a9410a85771d4a10d421984270f6a0c2475442ed9c5e4a9a051cdbb05de066473684751b76028c1cf8e811c5e38ec0968435087232a41c783651d5a197421c8a17086a32a401b8475051e0a3617682eb05190bbe7178e3b1d7e11d2147c0370cba0f7413f40a39c5e38ec23a843708723afc64d40538002066423a803b0cbe028c6db8da7025a0bbc6d8828f1b720e7c15b827f1096215c093836b0c5e1c3438c82991b92014c02c8dbf086a10e42cd8489256218fc00e82fe851f0a3c2bc83da851f0a3c1edc38f1ba10a3e0cc8db7025a197c01d84750e260f74a7d827e851b09b4146828f108d0bbe17783db1b720e3c1fb8dd087b711d41cf843c85df04b432f803b0ade15d42bc8dc91b96374438f82ef071e36e2177c475073e0adc13f884b10ae049c8f9836b06ce18c4317829505320bbc02980591b7e166c242855b09ce16e42e184a31b85028e21a8433014618b46f085750af239e41ed8e7e8c5b028c39b862d0aea15cc2b38dfd1be6198c38f87490f620c246fc462d81461cdc316856f0af219cc7748ed90cc61c7c40a87488ce715e42b7812d0e6e197c01d844f08ea09b410a867304fe212c093883b1dc20e6caa58da300aa200c05294dd1d9d20ee3d9838f0ade04b423a86632a823a3c3a4839f0e1a0daa339c475056a0adc734838f1c9518b623a8df529c637f431682b51bb918b62b68df30cbe00ec23a827f1076212c31686730cea47cc6f5859b0906122427380170aba16e42e18def014a128a41dc65f0076113c23a826d0e2615b413f8df3109623e434c869f29e237ba40ac7b106123b92407c24b27d11cde7178435086637642ba85791c82391c1edc21529c1028e71780a31bb238bc71b812d0cbe00ec23a83db1c720e3c723871307ba09fc15a8e3487bb10d4219885310a220a448281551c4e1cea1edc475086e10e4219839f193633dc19d8e3481470f7423a83db0e6e361415c8de11cfe197c01d8439091e39bc724831f187a0e6c1e283ef014616cc2cd8e768e6f392423a8439056a0c7c61e82df07350f761ee83f707b60c0473443f7825a197c01d844f08ea09b421a84390e260fdc13f843d051a0a3c1448ca905d60bb442343f78e2604b4425885310a2049c41488ad120a0dac1b688e902a611ac39d8739073e0e9c1fb82470c021f9c0f98765124220ea1eec3011bb90f6e1ed83dd1bc211d421e839f071e378a1eec65f007611d421a843306120f74096843d073e0e3c74987b1084e07a410a81551d22209c25f88ab08d510f621a8437087233bc1728c9a87bb197c01d8475086a10cc73e87b1084e0e3c10a8e6b1cf20adc25f8081810209fa1edc3dd1ce637bc09683db06123b2a1edc65f007611d421a84330f62109c1c781e907b63a221eec30901420f7473e4429860239921eec475086e10e4732831f19360e3c1cf8e9287b7055415b94cc81431ec40504381826a1c642a34369aa0e2402149ce2f1c75028633486a50d9d020642988ad08d5015e4518926800b0db443f88488003066470580011c120014703400989ae24ba002cdab000a10d4219838d071e374c712812d00721c4c02b8917105205540f48009084d015e32d8039086a10cc39d8789084e07a410a81551c3a209c8d888ab1c4211ac26586cd0e0a3852004ce250e26196c01c812d089e36ac23a87d70f9e10a43c4873b1c5e244c48b89191c02049c41488ad06d60db40aa815308d605e41fb824701aa0024406883703e6177426584bf0f6e38547098117015a1a946bc84b1091e13d4707400984da028402b8008800b0e341c78dd30af23892000cdab0002001421a84330102374c2ba8d70810310d4219820f084d00163c482931c32109404083990009) (q (ReplayFast.packedGroup 6 0x123c84a554f81d60cbaaa6c8f112161bd2aa4d5451a8a0cec673554586a60cfc65e554381d6550612e81249f233e4484284c91f193e4626d84c11f2154f605580d2aa7700540495539844e08cc08e5531a32246b42618ffaaa4f045c01e80d2aa3731e435f8c90aa2713dc92b550780c2121aa81c713025a0db2a73c6370c6a539aa7dc25d023953c60968ee8a9cf0cac156801505f5538e19582f89c7315c471c48638676218aa2bc7d328ad4ab612992ac86f309dc1bc522b803a48aaa5fc2bf2a8521663f38858a8f3178ca3c48dd8a322372a10c51d28415276126949ca83b1faca0e5455849e51529d3c52d274d4826a5f9208a8b70cf4a2d49af849a26ba7bbc2571eed3ce62f28f38a9c300dc13f477b886a1deaa6ec4312a0d51661319458a7a703949e9538f83a64e3a9e3c255278d4f9616b93e4a99b1ffc22542a1831a0a8241dc18510754ace2c192b2a78709349e14035889e00d2452c7f9114948560209214a50f03b494351dd8c2a4772a63c3eb084d5286113823302452996532850d14c151f607f81011ddd51ee19d833913d9516e19c895ea873004400992dea813147463954018b8612ca9f4d3a105ed4f9633192e0a7b319dc33c87e2a6f318149bc53cd8e9e0ea29e5c66705c14ede05580a723fd4dee312941f09e54de62a4935d83b6175a9acc07f079a51da9a8c7d90fa61cb496f530d8c8618ec3465301846208a410b4559802e062c2ac44b58d5212d296bc2df01314b3633f8486a57b019412152b98a4214b428a8b3485430a841e052a781be1474277527784ba03a4121521585ba49d28c0c47505720ad46c04f7b8c3203b412149af8bca188a4d6c9ad135e19427bcc6e30ca13dde1a480dd0a6250e49414f6f8ff246027b6c6b90fd21be27abc35326b11c8639087489eab02ac17e49418f961f4c3db41c584c225040e2861528113cf612d9393011e033406591df037d1bf60e082330df93ce60e48f0c9e4709340f84f0f84ae1474a504f0d849a07ca784c24b26853c163f894749e0312ec2748d4c9dd31c4c1b54d598fe2094c9f2949a9857185c30a85f70bca356260fc6170c2a307c2f08c2a9dcb178c5e14ee1841e500276ec037242a09fa71bc6191c6d3b6646b891c9d9f14d476948898fe25222167c2cf0129027e2dd8889013d3b2e10793789d7f15c439c4eb5a3fe0ac2758d4c704fd3ab601b81529d4b191c31c86ce9d4302ac17d4ddf861e377a74ec2110c2a162c3064e9782e203526d1c5811b4516162c28da29d2b14d46f84e678626399a749c5351d3d39ae2c58e6a9d231ed43074e8f8a6a3b12744c13506d939fe3a788fc9cfb1a9c17e4e7984b21fe496684449c1f06d47074e778622377a677c58719dd39d628e80df286d0b4e01f81b105a639ce02f80969cdf0c347314e6b8c2e06cc2d74e47861a393a722d3270df1376e6ed83031bbd39063d8873c9c7f185430c926a9c731c446e1921a9c6f045c29b4e258b0e37d270ec2530fe238663118e15a5ae1d926f1c1e91bc5384e389873a9c1f162c95e4e0782f6094c3f593070c4537fe1ec92109bfb06546e44df980aa200a6fac615042a18326f9c6170c3232a2404c809115537be31a951a9bd719ac236c58708d90a3e14788ae9bc71e243074de18a1e146c5df4dd99776149c5e24dd38f7a18926e8c6170c2a36126e5c5e51779372630b85b49b874c0439d4dbf877e0f041b98bcd85461942422c8450bca17e45e64db981ca4f326aec6170c2a35642f18d5c9b6f4c9c37d4da78436189a6d1c71f2571365609e855c9b0b117493b4d7f8c2a18646b8c6a5095933be30a87b50c1532a6030848496df1fac3ca4b658e9a1fcc1eb8ac1888a285e44e891992421d92469c7ed0ede4eda468d3cb27b121362fa884c90ef01ac9ae48598be21cd4426d1d125ae1d82422d47b16c91dee3fd877a90770fa41e04629825a1c4c0a9887706d9047e113811e809b4c7c42288590c52013c021804d1e0204bc3888565004e00344268f1b096616e42a388d3105620ea426c04f008601347808565004e234241dd21b03d62132314c30716de009c48c8845263e159456088590cca010c00686291076285a5b7c0271232211432e931f0aca2b0442c87110cca010c0068313060e2dbc314c3130cba1c440f5862902aa1b3c4148789122e1cea5b7c56516de285c17e83f506da049c489873b0f121b3c2c38f76973b016414b4b6f8b0e3d52560c043009a0c3478343678cfa0d9a48cc859001a0134021812f026a3c24183883b1e092166021804f009a216478083131e1a0c1c3538f0490b34c7c42c85650086013c01389190626010c183830d1e9e010c3538f32813f027c2638ea092333c6c468c8d11099216642c80430d4a1ac448c4a178b0e3ce248cc31311d30c1c79d4859809e010c35886a51e420c2c789484d8b0e3c7a422c043009e3c8c42283131ef52116021884d1ede013c791931f0aca003435284b30b7221644668381108a3d5a42cd31f00860134787812f004e208c2b2885902a92136021804d1e1e4c7c2b28027109a234604f812f03d6131c2dd8155104647cc46684a1111318c42a3485983d621362c38f78908b0c4c1838f7b1e7a1a9c41d483d91a221f241dc40105f920563da873c900b1de42e9473d8d4e1b3a39bc41b05f919ce3ab86508c5f) (ReplayFast.packedGroup 6 0xa0c78d8085022e043c08a86630cca0b5ca738ea116865744246909526ea090c05491d32456050c1cd54e78c7618dc3f087df2a9e3d5492094ba9e3751f47c1803d0c761f843ef8da105ae508cac5957b2afe3c6aa71c35306aa2cc2957c30520b54a160ee91d29f0751f41d387cb250a56d43f087df132a56f437580eb0cc6199c83294e72b163e0c08d9599048606a49578097001a4e84a5dc40107353e0eaf78f8305762654ade80eb1066048cac9826112465792942d47d074e18ec3f087df0f9600f494289952b7a045c08781152976553cac595990156538aa5dc6670cca56f4375863729ce52ecae895592bc1564e1a9834f2bd54a1601e844b2ad2098c942890ca9c700941218181012d51f61d386370c6a1f2c3ec95c72b26112c114947d2796199c832832b29c60bec2008015077e0ac2af6cce7067a2d4aa3ed5930f9655a4a2a86eb0cce480caf782c72bda2bc429e947cabdb0b1c1aa8aed0a36578e29e8832ab2718d4af195ed2796199433392032b3a574c24791e72b2557b6af695e2abdf520484055edaaaa56f2af1c121132a36849e5832b05064192ae3c3a70f96571cab9c44b2ad255caae6d169060a43a2098c39f0e2604c2ae3c3a70c6e18d434a93cb0cca199cae3959d2b9a3a84af155cd8c6a567433386650656578aae3c6670cca18dca5d95c72b9a3682ae3c32b2b8e124cae84da19b420d4c1aa833f15f557ae28d8c64abd330544448d3eabcf019c15755e596f631b41e48c4eabc7571cae8848f21293c4616382bb1e2157862469094ab873d5405595a78832035a832d5c320c90e9ead383a6a3cf0c448f3556faade048aaefc6bf28f14cbe128932eabbb349c19d8cc8aba357448465095a0be0c1484a55db99d20cf45aa55a9815256a2aead5d52119508ea9d803d2b5254ec3f087df007a2434a1155d9a11a3e642619098abaf01742d455d586223e32ae9cf8f2aaf0c4484a4f83a0ae0c447c15455a8aa0d5419f834f15c52656aab899506a60d545745551ab364a6a841c03d2b353c6e12180ef01a520ce84e83111f250e9e1e286370c6a0e2c4198665074e1bb4ae6850b09f613dcaa883051e36420c223955d1d42571c82e848f20bd420eadd95751a4d3c6e7c890831d423c6c82e55bb86a60cfcadd55cd8cca18dc0908ea12b8e2d0cae684932ba30c1482e43a7871620ccaaa83a6ab9f351467d95b98e9e561a25ac6b91a550e9e34a82d52a9e03ac37583c50c6e048492d81252b6e3d54055824504520984200841b07c20e9c2db85b5096a4aac00595b88de31454ab68d2c896b19943ec85a9212615242be84b5210a14546a643a786a6573437986f10d72414c83d8cff1a920e9cab055cda5023c84249909cab7b56f41a9833f069e30da853c1e5082142168429099211a12fc85355bdab7a31b419d8c40ab9701ac15655bf8a2a34b2ac7c6b90d7631f2419c38b106548a637595bf245120ce34a88332b1e0fac6d0483390660d5419f86370c6a563c37684fb2aa21aec57e558fab1e20ca832d06506063e62ae4d09d16860c447aa8f92aafb03bcabe55a3883e0352419d5a31065571e79095c5860a3c4aae1c311060a3e12a5dd09d16860c441958ea11f2549fe3f9825129752d0e84e830520c120ce93f88328a3314645a1850d167920ceaab83c507c20fbc41955c184a2285a849cf1d2126421a28cc3510a3234b293fd27f2b470fac34a527f8cca0d3c19f835506a62ba457d82d50dd62c9c28b909d062249fc7c995a32b7f4aac005957aab431d3c42c558b8466562c1975455a8aa2bc419c8b04a8ab0cf41a68c40a6eb01a42d184889b433684597833b160948a691495a0906720cc5978ac92ad60cec5a186eb160920ce1a8833d176a33ec65d82570a5a01eca2a86eb1ee220cc6968311103a4dd2adec34b067232eaaabd557132a2bc2ad0c6eb0fc21f7c2459273002a5682914c6eb0fc21f7c2d192cd002a03cc91455bb8d7632c2adcc53501ae0482adbc0eb0dd6554aadac44b2ad2098c04c55b3a402090aab5c2510a2a55aaa3ed47d1f2603f478e55b18fe256be1298626ab5b07fca7cc00b29f156ae2879584ab5307fc06755a785be1a52ad2c1792609554694095511e41568e3f087df0dd64aac00a80f32b4301a4914d3a124520cbaacfc00b2b3556663f087df002a4a6cacc954e9e37123c2608f1aab3b13ec0358486ab3702a40ff80d6ab33101c9d0553b801a54ea841d08321231304848527f9e3a49fc849c48f2125564eac9908cab2f06442da48b188f24cb42cc88d7116156561c29224ab270b84790848f0926425484e84fb2b2301ac95554bba90652ec220558f8dd614eaac6c57f014522d645a8626ab17101c05993a0ab13101c17e55878fe2558250bca1708815616128956aab070964ab05581849a5582abfc23923be55f6055832eaaf708ac105809b065d55e69838626aaef11e42cc557584b255aaab9c25f01a95576aae957184720472ab7c0ed0dd955b69779245114955ae3fc9355114955a6132844aaacf1dcc95f5565842a0352ab1c1410ac5558670a8626aabf0a6c41d555d8c6e18d43f09539023a3dec07586eca12f1d3c3b25085a12e422c2629084a12f130426b909692331d3c48c555b83ca176aaacc0612555555e1a8834d18d955563758534aaa7097429a8124aaa3))) (q (ReplayFast.packedGroup 6 0xcc37086d31931329617c95c906020c3c87a4c998fd60f1466583df08263264652842f2c3956161eb9584ac5b32c4665956b99820f5cab54b6d96da0d2c19c8b8496db2db419d8b72a75711e43a893aaac5715f42ed5627ac4e58a61a583391979589e621833b18dd58963808032ac3f16d4b0f85b685233a8417d80af023900163b682910009588e0978edcac4315fc2d4484d8fce17d4129941b0f7e2132b0fc54901454c2e9b5930aac3b1d3cb0dc771123223fab0cc5f9038e05e490c4f3b86023ceaab7c7e70e6a55bab0bc9152851585617c9613a39a4192b08c5fb08c21392b07c25310b21cd43df941cac1b2c9c2878b24ac172afc19d8ac48c0f181c9b04ae780661a2c5734b45968a2cfab04c40105f1581e3a794bcac0b1b7c29b546f882a108c5c1946f1729580e06280c117e51e560d188410f2958063f88626abfb4f240824ae780661b845738ae3abfa2b8caffc34b06722bea571d5fd15c60cec57455fd869a0d4419e8c3695cf00cc370841f0dbe108457355fb86de4892afcc19107852b9e573834d06722afc57e8ad1161217d435f82530fd6032449a841315f12b9eafc841315cd50262ed857d0c252b9ea048abd15da2bac57382530a1e51baa04c33d04ae502461a946f187157e6622833d15e950262949408abef091c3f385f92beb4fd45b74fef8bee030c7f755f397220ce45bd55f187da4a52af7c34f067e2db299bc5f7266d57ae92f91e6abcb55f49d05337a66e479aaf1d25f0c4557863f88c8eaba7574c7c583011f51574e186830320b5574656e833d17f1573e1818f8cab8f0cfc1aa8b06ab6f1f2c6b655b58fd617c43114ac995920d445da53aba75613ca686c3d707923432acec25d1ef556662fc956caaff146c129954caaf70f2c84b4bc5aaf62f12a44c17b09f54a0606492478bee479a914c1792799479e126934297931fe492388a48b332d9ca448bc889f711e43a68598874f1fd4313432d8fea187a040c14d23cd00ce33084fb0c7a0cb434a8081074e0c34180830f05be00ca040c63d0d2a0cb427d808f01021f2c8c1c5191adb0facab445198a322f1619f8353170914665da833b172113ee31e83a706020c3c34a84fb0a320fac31e8695074e0cb404084fb061e0c0428c83c501d61bac6b68535201e2ed45e290f38a2a55d26b6c4fb0c7a0cb41d3830f01d61bac29a86d3024a0914ab9451984f248a2040c69501020fac28c46f1807611aa28cc5190c7a1a54196957f01020b7caaa86632b6e03ac09282450dd60f14378957507c2573a378c7d30f961bc428a8c290bba17e43db8d6c8ddb460c7b8451981021a5416f84fb8c6e18d4376863d065a0e9c1868301061e199431b84fb1d42048477e92811fb913ee79d851921de123c87a84fb21e5020631e832d074e0c34180830f0d2a0204019c6350dd609e49149507063a0acc329866505ae00cc13c922905ae553c331808501d618f431d86370fc21f7c08a957d1eaa49048e981dd048604fc1cd522985c219941959598810318f4196957f032a0e9c1868301061e09e434a87d924520c34180830f056609e431b86630cca0b5c0408fa31faa473417c82fb0b6a16dc20080b725b60e6c7e5858b073e3fa468140818c6e194c750959321de14842db803b0aca0202914c6370c6a0b8433295991d42048477e8fdd2b3a48a2accc6351e76146487790f5091e56748795593822e3a8487a557f8c7a55fc1d340a18e9e0f443b240339f463f8c01980a0aaff0c3cabdc6d304a655ce295954d8fea5534313556f8bf61e52a73c143048545968b28fd51f9a13047e8546da8da16daa11c4c1125d00ce01d80331fb914e608081a0865b0e9c19686370a721bac8e6947d1b4114e61d3832d04f20c3c186853881432e74050827e8a7318d43328fdd0a72124c9019507091a3f8a96dc19107814a0627d9229891e3f8a864c7ef219147d601d827ea32f005c04945398a7a3fc2196d5a30659146624992808a2f14b43f89496865b368437585390c760e9c34a8517232e368418783012846021c96d86eb0a320cb28cbc301061e368437585391b421bac28c91968a2f368437583a706020c3c34a863b06a60d5459385172452508c04392db0a720cb601e87e10fbe43d4055832d121a47d2914c6eb164e145c29c91978c6a3dc487a832b0cca48a48c1d183091e465a96dc03d01524b6ca1a549784ae189c878d1e302092e7633a8b9c9e6f43b4878848f1e6d51f620982f8a51314d409052818cca43ba0fad3371e71068e0fa821903ed067e0d1821b033d479e0e392e8a10b1dc4a4b4f838bf24f0c92f81f69e37121c079832e874f18dc3e583a728fa3e0c78d956927120a0c84290652a76104c17e50858f9655ca78dcf8328fa01bc1d386370c6a1f6478d828320ca4a04042808f0116198c33282d723ce142c94486ed05f213dc20085b7077a0e6ca73858b210a5772944c3a728fa3e0c78d828325020214047808b2aaa479e33191e70cca419431b863510664a2412e956f05f20bec200801d016e0e6c0ba858b210a14acaee556f8dd6121c24695d2a5033c6ca3e8f830506368437595592ba6479c24695e2a3cf479c94054e786a60cfcaa28c9728e62e12944c6370c6a4a24ab7522b8b6e16d42be85a8a12b3f4c18891689e373e0ca3e83a70c7618dc31a87e10fbe) (q (ReplayFast.packedGroup 6 0x5a406b566982b606fab33c27304e20b82b32c3e3260d24c612b851d0c4d015e125893100ae58ca002c74f02f210c43f382471102203447e9483279a070c00256638c064932b30c55523b9597e28793d2acbb49b406c80410241596e1df83bd031a0ab2b2cc2390249595e11c8122ab73094cadc5655a81a4b7ab29c2b105c1594695a964f830e16b20f7c14b03dd59363e987cb0c121cfc3db485984a6216270cc2530e9e1fbc2fc8e189033206443e564b8d421b22b24c27304ee0ef2b23c6ab1d4159160e085daac8719dc3475641a94a090ab1fc6770d1958e63e59638ac7b1a84365563b87ca55a2b1cc3df2ad158d631388ef124202827bcc6e71ef158ce3f387350ec158c6009802101ad58a62a7935cab2707942135265a3be49920bfc17f2aed51d61f095928ea324843a8872f28e948460379210ab270a6cac955ff8fa61f642a587410e59564e1b983bca80b09dc22e872b0ca1248e1f294050536248aa06c373077d4dee1f1937e8ecf00f404b47518ea205fc3e987d911b6220c3b3530786e64dfa6acc253029a4c1c96a4c5782f63564a3a85712af130f606f8c588f7709d4139954e8ecf165ca06854106c21cb23b1c7670f761d8a61cc5d303c612c261ac74d0ec92d0e23b937a95cf315c65f48c5987a0ce419d8c6688cb564c5a1403388ca231401986e12c5200cc34580330dc22b9c19d846518852b9e019868b118a119463748418fd62102232c0330dbe1b842328c3506762b9a61ac465118a00cc36f86e1186a0ce461bc515196530d601986df118a58d4232c7f1118a00cc37087d30f9630d41a58339196219842328cbf0e8a1edc20d84250bba328c5f890f50c3d11960198c350cc21b8419c834b118a11941a695ff04c232c431b86bf0cce1c04a238c38986b00cc34580330dc2119461b825906761fc446287d30f961f643b5862711da20e4b188ca50d8a1d143db841b084a177461a8bd501923c22b18c7f104b2189c47689152aea17d435f83c5079652cc6198c3506de4dfa61bc0330d1600cc3708465118a30dc3f88c632c62329436296330836109430f8c5521ea2f6ab18c6df18ca1fc436987d92c62187c47788eb11aa230c9c6847708f231a40c385a90b56150463387350af530de3458c36ac6f076c10b56358d16145463256338bba17bc4a0874318cd15ee230857aac6317d4631562f8e9e2c32b12c8f31196187c96a93d10bbe2b5424d8607165957261268ad495cf14542908cc0918b11943e595f0908317d430f446580661b7c37087d30f96210433084650b6e1d0c3db85dd0c0618245738b7703ea0cec5d88baf16c22ecc9e9824d118907d65c28b8716b62e3c3fc8259019207d29fac24d27e94fae172923c95cf1084232c03315ce210423286e10f962e5419d8339177235b45bf484180661a2c42048c5819207249f588c4a7eb188447680c910723ce29edc0af05f5210601986df27ea0ce4420833b18ca4f6c3628c630a2a094c19c833b0fa61f2cb128c670e861edc2ee86030c42572463556258a2a094c19c833b0bde188447588ed118620e49e993d118d6126c3038bdb029a587606481a2ac335804ae4d41f27a54fd601986e110824f6c36286df0c6e1f4c3e586630cca1c043db96270b6e180c304876b095a14847f29585017632e44448bf0a7b7210423280330dc21a2c652cca506760ce46384ca5997e0d2c62248418842119401986df1082322e29085151a9d2106b128ca508ca00cc36f86e10c6e1b4c2db83390cca1a2c33393db1082094c6498c832c0223bc47588db118652249e9938d1916323423b848f0a9251cc0518c52a7b70ce463e53aba71e4f6c9e94ca58066119436f86e1194a10849d54ca58c6e00cc37086ff0cce1c049fa84171949564e1878c38a7eb00cc3708ae70d161f2cab4846519d6311403f947307be32829d5c51519ad4d660bc9358a1eb23b406490ed9072479a64cc0e518b305fc9d54841a10e0c041868c5921d907c642081f098b33a847ec4c57997a1cd465a4c3d996a0d2c61e4c39a1ea0c0484e4b7796ee0cec5d8850f175d2dde5c4850f170d119601986e108ca2ddc3458b6c96ef1f2c573956907d62dda5ddc5210a2a2eea5bbc03308ca589436f86e10c6e1bfc3338c5706722ddc28a841f08262d6461c8b7098af2e2428a841f08262d6c5c18c39ab9217e41268771061e4d9a232c4652c4a2b9c019868b04a61fac01986df0dc218dc369962718720ce419d8c6501ca318c35f85f50a1e188c9bd88eb08ee230c9e8849b0cca1bfc33386ed1fca427418095929873094c3f586df0dc21dac2fa862311de23dc49088a311f230dc65983d90a1e1d943df936891f30f5c498476b99620d2c61c44658f962b9cab480332c4a326462b83eb0bea1afc19c82530fd61b7c32986d318b20394287937b26d21894228876b0eda23b445f847b08ca1bfc333909c88cb09ac18688f909ca212c232827e98b3094c3f58c5918e74fd4a594c598826316262bc33915ce1f2cab4803307d61f2cab486df08621fac63980e5083e0f7c2098bdd1896586462b4c998f962b9cab480332c4a32641f585f50fd6094c37086df0f965874287862511de24849b487bf0d7e55a41e282650c6a4c2c37f86670eca433484e82b51885587635f841f08262fd465380c9126932663e58ae72ad2) (ReplayFast.packedGroup 6 0x2e4421082570dbe2e2428e8b95160e2d6ca378b86960f1b7c5c4851d018217e49e188ed1072479c2098b829263582c19e83511709041658e967d12622b64082833d069e57b45838b56964351848ea94b2960f1fac12986df167e2d142fa86bf0c4a23b448a8b0715be1054a598b20960f2cfc35f85f50fd6094c064893508262c82082d67d069e2c744988ad92bda2c1cb3e8ceb0fd61b7c66a851d049e506466585f5018a1894478881d00f60412581c41f17f524c658c893100660cf419d89711b4225d496f86db0dbe1f4c1298b33164e2c94367960d0d7e580447588ed118624549e993d1165a126c5818ad52c5255bc5944b03964a1afc2fa87e703d20324a4e80d52ade07047fc962b165124c66d08b1900661f4c498896315f6258458492df07ae5664b07956d15a22c042f1962916051e5665f8ae7196a05342ff879492632c643698da10dbe0d446598cbf0fce24c4476891510725084127849b1b421b7c1a88cb3197e1f9c36d80330fa632c436785f50d7e031424e8cb9168e2fc420c94b319452d1e65886bf03d207cc06a956f03823fe4b158cb4963b59f43e986d30842368436f8b19163a2d1c1a88cb30fe224c4a1088ed1072106c6518cb10936031424e8cb90c0e491c5f84b47963a59f42108b191b421b7c57f8afb07ae56ac57e4b1dacfa108458e8b18964700542434b1d86760cf46d0841b16362c742128ad4963b094c36f8b252c1a17dc06495eb2c012c6658c8b0706a232f258cc33d06762cc256cc42100092b4eab389ae800b0f9419e833908620d3cb3e80330f961b4c12987f1000a107c4b6841315a655a41e283df07d60df45eb8beb137a26fc5ec874f2b424b7c3b888ff17c257fc3a88be295a71b7c3e5841f0fb2256c567895d15b24b7c1f5844b0452503456983d10a2a56e24b6c41f2ba235b45f34969a57e189a38bc50f26d100163f8825307ca0ce4218834f2cfa00cc3e586d3000a55a41e283df07d60e3c1be8413178a1c5c36f896913fe27f46418c5319124b7c9a880e502f2153c6218c8c92d31fc419c85f90c4623ac476888d122a518461c8c5b13d227ac62e92df0e67153c9a847178fe210c46488c4f18be1d3c8429460800b1fc4129833d00661f2c64a8413000a0f141e8844b04521c5c58c8b0b0bf25244a3047178fb250341df964925be0d844c7896f294617e4a4840058066104c36f87f1067a0ce421887cb0da62f14a1c800515ea2d3c4c6898f168e2c8c58c83eb25be03940e381790896310c90c822729022d42002c7f104a610c42fc862311de23ac4418921111a51844b4896d16162c743a7922901ca23f43b087170e66001264ac33d16aa17e431188eb08262234a308b1e988717940e49218987317e43f88889062250a21f2c42107c92fbe87a862297db17dc99c453999862fb45f785388b7f16fc7fe4bef88ba116c2e98a1e97db1b7c36d87d3198e49342a78c388b7f0c148024539941a4b7a1f2d67d0f961b4c1f29569078a14e420f841307be2fb45fe8bef085e1d3c3f3961a8a731f2c1f29569078a0d3cb3e80330a7258e4209838f06fa1fc45e285bf194228ac5148cdd25be4d4448c854f11de26bc67245bf8fe2091c36985f90c4623bc47588db11c2310c64a85bf1232280264ac7f1140e581c50145bfa5be4d44aff85410a9e526c2df8cde9887246464d4539848e0f1467487f10bf2188c1ef88ef123232721f2c34f2cfa00cc3e587d907ca0f141e8844b0452097c29c8bed2ba2270c4e096548a731f2c2258229044e09140198c430a722bdc65087f10182104ca4e81c7192914e636d87e10fa61f7c3e587d92c920efc1e092b7280a503496f845b12c6176c0608889143d0f961a7967d07ca14e465386df083e2b445f690ed17e9329e20f8bf88a730f9436985390dbe104c12387f1194e2c2457b8af90bf21dc4217874f257e188a653c7f1048e030465381c7293a32848768cd6a93b17e4af1949c994f325465390ed8a3a56e229cc24719d22c1464e87f10bf205e431188ef2b7220c429c43e58f9643b41f29439883e50e2876c1e921da50e601987cb0fb2104c1ef8e190896592411483bf281a0e0ca1c92df0042033cae950ed848e310e6748b050fe217e40608623082623b48768caa9867095cad043e597f2515412f83e508952f163f88d58869f59f41a795bb17890d3e210967d2afe0cfc1a787cb1866310c6b695449c331aac17c4c33acfa0cfc1a98c33197e1ae45e24c338f9655fcab483eb0f9655a419f834f188a30cc20f8bd498670f141ef8e19186555feae386ef1b4210841298355067e25844b180330fa62c2435c95f5160255fc7bc968515a22bf4b14852728f22c0ab42c6b90fde1bbc6d08355067e17e431188ed122a104ca598af8aaff0cfc1aa8b090d721b4cabf8afeabeb1fbc2f887352be93e06187830d1f015a0e1a98bb6ad030d54565567f806658fa6a6c5150a423532b3ec0332cf71b84b1f54818bba4932a3fd48128fd4cde0649336acf34da469452e9861e0c048094d599ab2087c97456298c0a58a2b3bc7d30fb233dc67c8ced0a9e59d61ba872ca5d30534974567387a256e2b38c3cb147d59be4d283d114653856b00874d1c2959b62ee8592a83f50142d44f2d9e5a0b0c829538d8a2a11e4313941f27193166072851518b1481e9039096acd7))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0496f874d085a1dc43a888fe829b0ce45ac8b71160e2dfa040c7010b6e1b6c019834f010210943674081acfa041436d834f04ba511c0408005029a1b7c5bb87d908ca0b6c1688919070657341de8a6d07960cec5c0434f81020014b3e814d0dbe2ddc3f087d30fbe1f642da834f16422b3490e8464869f1fc4019834f132e26645ca8b5b170a4b7cacc95ff07960dcc5c0434f80660cec4d289a317722d8496f8b072bfe0dd45d3414d97260cec5db4081ab6e0412002d67d0f960d3c1f28339000a0204ade8c8f12da104c210824718be32443f385390c0231e2040c081084a0414040800507ca0cec1a787cb1ada35146a387e70832344c1298d270bea1afc50892cf2965020600283e506760d3c3e581051ada35140198c15010234d40a68d470e8e106c68982e52c7a349c4a080c90c0648f469f41f7844e4fca0a6c33b0fb2020469a87f1048e29cc53880330fa617e458386231a2623bc47688db117e245461c8d3f03ca05342ed849b1a4e032435f95f709c61cbcadf96751ef105362a08549293634ea040c14d1a8e106c0408d12829b1fc496a88ed107217cc0a682470e6a57dc18881f68e671aa492b40058e66001436f83e50676107c20c8d15084a35243b8944504a659e2399c0050dbe0f94082967d0f961ccc00286df07ca0cec08287cb1ada305c1238b47083651146948d15019217dc9cf4b4787ca0cec3e581051ada00146a4803314ea29dc96f86df1a5e305c2db833b048e1b4c3f58b07271a345469e83752bfd1cce19c962717d23204ab484210826091c1ef8c9318c23144a3081c702f253744494005800a109438085b70e662b362da803304e22b34b1892df070657fa5a2c5210a2a347a566c105242a0482399c033000a16dc39986df07ca0cecb3e87e10fa61f7c3e587d90e8e2c845a280bb2c6248743db84650c0615f420d8acd14ca4d4496f836106e62d1c1e88179279a220448e87f1212d2d1e67693eb19f12d163f087d30fbe1f6490e961296431b6c20d82f8963b003417d4ae7808a035c56cc01d02e92b36605850f18191cce21080058dbe0f9419d80330fa600142db8ad90e6629ec53c8d3118324b7cb148d431a56094c64596188e671c043994ac38a9616d2399c6db00660f94218833b000a16dc56c873315861b3c536c10502e22b3401980cb019a59f420c8e1904ba07fc58e8271072e29b422e8ae70b692c7636f81050066119453285b515ce2c0e2908a6295cf1b7c3f087df0fb24b7c36885592c812b3612e94a1042d2b0e38086db006616dc08283e508620cec0028ad90e661b3cb3e84191c32246255fd2cd245529b610792c70b251cce3f386df181a27344e792df04a629b439988eb0a2a5802399c9cf139a4b7c3a086d3297a23f4602876f06ea1ccc6094a6d8e9a1d3c6088bff06e657fa48cc215239a048490a90648a7351840e38b2111260c4499a40058b6e00cc1f2833b000a091c36f853914f629e46988d2b25be143c06485f727ea58046a188ed0a9e20e43a0935123ce0dd468b45398fe216dc01983e5067600141238b070bf2188c47788ed11b6245461c85390fa629b456192df048e1fc42fc862311de236c2b28741123259dc1b993512bfe2afa29cc7d30a722b0e22e845b14de556c525453987a20f143e98a6d0aca4b7c3a085392cee06441b99351157f15042a7949b1a7129b613a827714da429c52445398aca1f643a0940d2ced0f961a7967d006614e467383e517f258f46648abf084632ec1eb8a2314422b0c66c964d1ef256ac6694ac3884632ec1eb85ef2ad92afeb3e8539069e33241f28bf919ce33a420f8cbb04a223e445088f314231f9c2fa862287cb0d3cb3e853919ce0f946748cc9084232ec3cac3d70bee55b21f2c34f2cfa14e467383e519760f5cacc45398a7210843ca85392cfa2c0c3ca967d19d600cc66586bf0192180412387eb157d1e5656c8539acfa1e5429c8cbd199628442128bfa94231b7c66a850f0ff209442fb80c90c4a23b441c8f09083632b229cc7952cfa2b0c1eb853900662b3457383d70dbe1f4cab695ab0bc228445fa8a1319a258a496f4ae78dbe43cc6604acd95861b7c56683d72ada56ac2f78cce959b2b0c36f956a958714e42128bf08a732b0c3f983d7048e110445088f300661f4c6ac956d135e17742fb8538958732c406486df1966091c28785f72c0223b441c841b23ce328a3cac6df2cfa00cc3ca8ceb15862fec6659443197a09449b48771083232b2561cceb197a09443f68ccb0d7e03243008abf926a32b45138a2525be1b7c66a850f28f23e0c671814d06ea336c2a7874126a12aee11496568f2b59f43ca8cbf07ae1b7c66b95ab19991e563ca86df2cfa2aec55f83d72ada17d4b164abf84a61b7c01987d31412282c6598cb117e24b7c28786bf2c5251e465c4abb95760f5cb07956d0bea330a55dcae7196a2fc455d841919452aee3b8941c8f2b59f436f8795199a335c65f83d72b551e563f882470dbe00cc3e985f90c4623b447b88bf122a228c61c88f9197228245058cb319624b7c28786bf0192138c3ca949d0936153cb224105acfa04144988421157e041419e967d12622b3420f8abb020a2afc19e8acb2cfa24c45618ac6960f17e4a308b2111260c4441f91e6958717e43f386bf1642104c5614abfacfa041455f893106aa) (ReplayFast.packedGroup 6 0x2bfc55f53518fa61f2c5a787b6a67312ec2669114a66b43642469327a1ae0c2483550d9a0da0c2486c5307a276436c1849070a5b31aaca234b47800a1f2c6b68a6d0fa61b4c2db87470f6e177430192cb168d4afe3fa8db6a12b14ac84a52ad849a4e7a942c5e51aa1494613882810049491eb2781bea43316dc601d6210b692d765ae8c029903354c2f98c2297df1fd490c4b47883610945b88c81168e1fbc31188eb111a48646588c0b1a1e34941729370968f2d1c3f88bee96bb0f5c5ae522f8022007c06b52198a4e1aec8dd50439b6e0e9a640cd291a8a350460b852727e931ce6408c72a067410c2b690329e4707242f28f228fef1fdc22251cd87960f5c5cd51a99f7243541839068990332041eb966e99e307240e38cf080eb01d40d046f98fee1be2536c6ff14d9460e928901ca2c74c9c37b50f5a6aa4c4a876c6610d952fbe6938c1521da2fbc68950f18fea46ea876cd270bee3052722ce450c4142562908d2693370f5c1e5899aa10b09646dfc7f926ad2f361f096491b7d2e161f0964903224b6ca068bcc92db2e140df896d2cd541962db854d0b6907c60f887929807300c1e48b6898b7316c1bd4895a78622549e04cf3975a0f246794c7398e626da7fec4c322c53fa62c386709e77087c1fc4f098bea1892744c1670b5925a63a689689c2b180c3db4bed84ae2fb26d7c7350be2506a49fcfe9235224fc26e84d922f52fb60618bec9b4f07249564d5980b20a626a1c7e724a934f635b94b29a771ad449a4d3588ee028a1a2d5231a6a0d1466c4b4b96522d2c1a38b009a73095cb004d318bc6304a697c2590c4d345e48a878c9a1b316c0124ce5a1e21892671c7f11c29335e105826699ab23fc2d44b85830a2e12669c1652569333e3a783cb142d332e01e8092998f331ca8283d707a22c32663cb3115960f2458b4ca784ae329a661c7f32b05329e3f8852d2ac132863f885152b013276240806c99371fc403d852d274e088ca4b4c958e263a22646c5150a4229f25aecb6107962d72641cba707962e5a640d66f07962672639ca770792290a62ec5f918e5316e3f087df027e539a62cc1e1250922d645a849698a309dc0a191d2989f17946924c3d827a05d261cc42d15a530de33f848a98671adc9b34c0581da140a5fdc3cb1701285e3f98a16978b03a40364b8d97420f2c5da4b8b9a1a36ba5c4c7f32b812e16033853896ef359c2fc8c2296e30964126825316c12d5e7bd8534969f198cb1f4b4784a62ed25a1c67f09052c86114957095ff08a4b2c4acd849a3e0a536c6612c7d14e63f087d30fbe1f2c29c4a1181da14d24d2c60f0b25231e23c84f3118e230c46d88eb1b4e55da4b6c7e10fbe250605480a7048524de0de844a9233145457648ff80ca121a437cf3b1e4120ee2fb8c74800b00cc0029643000a00cc36e86928f8b02cc1214751867232da29cd2b705610fee8ef966900490f960759555201d0d3e1c18410800b0014b3f432782d2059406b40058dc21f2c002938900661f843e987df0fb20c9c1fd8b19069e20ec1f487510a720f923a8c7d90fc21f4c3ef833d067625d41f2d307245d0d3e37086df0ea20d3c1a883e521e62bfa1a7c7cb27121b843a885390db61b740198a090ca2106c65186e1192e1d3c2178afb0dbe32cc28e80df0fe21b4c3ec948d069e23ac0c388c311fa13cc3b98477197215542d447518f964e24019833d06762c3420d8b1b0e9e1b7c59380e50dba1b6c4ba89710ca21fc421887d30da61f6428a8c591656061c2d58b292c4a24043b98b2d2cc2155456a85a9049a17cc5a143fb800a00cc040434f95f632cc64b8c370f890c9e36d86dd0dc21f2c002938900661f641f7808116320c9c29c834f260e5924328434f8f9600149c486e10066020458c86df0ea214dc01986e108321f2c9c483ef064e1b6c36f86d3069e035436785ab257221bc84a434f8dc20fec1f28cbf192e2fc465a874f069d1d46002803301021b7c29b86d30f9600149c486e10066020458c83ef064e1d4470c86db0dbe1b3c2d592b92b9a21be1f28afb1966325c3e2cc3d196d1d463f883fb07ca2bec65f8c97194632d412b874f297a17c447591d087f71d441a8825907f51d4657d8cbf192e30cc65a453994160d444b143fb96122bdcad08b0087cb0d441bac3cb15ed0c9e36d86dd00661f6419e833b12ea2ccc4b88651260e2c34193837515a90c9e3a786df164e03943f886dd0db625c44ba865108621f4c369841916360b943b887c5126e21bc447832707f60ffc1cf821903a65684596962916510dd63a7833d06761b7c3f886dd00661b6c4b889750ca22ccc2fc8b0716360dd41a78b290e824d44b068b250a9e4fd4596434f8e6a4b62040c3ef0db61b7436f87d904c2023c040937f05420614a0292ab037e16a40a6c16d0b59020636e86e10dbe1f643808080820b07e406b4081811e09841f7900f047203a40df82b102d205b40ad82e1255609c42d685a908ba5292002d67d000a020408295ef2be50416b3e800501021f2c8c18104810359f4002808107ca04143e58b6d2ad20d3c3f883c516da107c209842107be05345ca8b5b17162e0412695a0869f1f2c5b69569078a104c21083df06fa2db420f80330fe205344cb899925be57fc1a743e597260ce45be434f80661b4c3f8814d132e26645ca8b8d1706)) (q (ReplayFast.packedGroup 6 0x10a605b8428838b061c0e2900eac5b14cc0759591241558a6008801f01a546f68de82b0ac331b8490596190661589631f86370d2556cead9920aac43005407782af24151c9e8a2913109923f12391c7270e461f8ab0dc7530fc61c9c2d450898ad24222850c56d214150b6204942cac3303bc17e560fa55619ec47f806b24154b5e0de92d6a3ab47541ff560d8e3a1c6c3f1560b85aa4b82b03c249018207ca774c713026a3ba4b00c83d0a8957de12a8351102557d6330868cabe714fca05554187de1a523fbc35d0fed50be127942ea9fb1fd412b85310c4d53be12e853301da048caa0853301da4a1c36f91f70ff61c2ca7e867b29de4772aa0c53301da55025a5c2170176014a1a2c345169557be34187e2abdb4f6434655c3ab861a520ebc48f223d058e43b83350dd62d0a0acc16302b210e497d824303ae4ec2af1d4b9004a4bec02f8334abaf095440946fb8fde1beaae8c185037d484e01b827f2426053aae5c6450c7a1a32ae3d117227215d480d55c385c219f434655c18c821a32adfcf450cf61a325a9c35116a556eea718d44aab7190447f501faab6446c8a38579203d56e62ba9118aa6718d4a9955b7812a016c0308506ab57122403291f6ab43018404a5583a23644fc2b7901ea0871fbc2959042aaa31fcc87ac25921e9544e3e987c70e1552fe344868b24b9055e32f856f02a304bca67400382ae000c0a854758cf61a42a37c2d50d2922dea66822b24151bd624e86d50fd21adc2f4876f0dea243c45b88cb0b820884278514f825e04b48a754398fea1fac6a353eb805652fa483c33f120d23662ef88d887cb1ad41f252db8eaa51d2914c3d1245115663a98558a5b31d54b3246078ef2181a968c75b25b5313634395ca957f1aa4a8948218a5e20823a2c0612bad1aae9f587450d5634a23a2c3c707aa3412355c3cf19e90206a1c8abf242a1aac13081b3010251bc370870125b2584c90a8c4c81032afc130867725a202043ec810f0d2a1b84a40936d0e8a1a4a355cabf242a50e4040946508365544ac196130d560bf295fd2bf074d560ea1c8abf242a0204a32841b2aa2568436d9582ab4319dc348921528ca106c31b958385fa31327dcd47f221e41a41898fb8a5331ec41cd4c5b8dfe4a623a2c6390e8a0e6c20d8c5a9d77018402e8ebaab03443c88484db1f713f967f28feb9fd6133426a84bb1fad548ea9195832b0234a2ac1c3d507b22eba7eacfd52b06133426a8fccab073f4c26d91569fab45a48ae84cf1fa956061e98bc0a5a32afc0de946f0dc2020455f948125a155fe26584b922294b4621087d925a155c633b86650d2155be165885d113945ee5528aab0a862a727f5cfeb097a133c8bd4feb9fba12dc7f54d4d8a563532ab5c0612599524633594c2a903017ca8252d1a7e616d2803c0b50b9e079a801d0032922401a801c56d0af2400a8c1d48123064b42ab3c66d01b1558626984d9222d557618390d6aab7556c8118573202d556e2bb8575223d554655f8081007a025c08a87e10fbe55427c5cf8b239d2afe55f937128dd4d4eb098c4da3964d4a340c3cb18990aae34082aaaaab33ec1e68bb49c8b1fd4722505b824254e45908b569f17416c1858f8aaaa72dd463183c918954fae63d8c630796312a148c261023a03ac14851cfa1023f5418390eaa397472c18491cea6a73f1c83b830721bd3c4e9f5830b06263c4a37cc6f926a5544612c824d17b52d9603f81a0922309445b246f992221be2052c0a52a21553e97e862e9eeb15cc2b38f74aa8b477c972552396ea31ec1eb8c62a057409c816856d20553c961628f24aa0b1a0415654e7a29215e48104c3d8b0630f293cd2790cba197c88f516fa9ce15e42b7916ea9cf457c2b89158908f016413680a5108d52462b790a4a9034b442b8857922313b1e0078ec6a4db1c4439d5001a11240042b8908e957f0204210943928de1b7c37087012c8e2afc019926d0ed71dac2324c3b867630ea3b5cb450a420cec3b553579e9e4d5678a83091e653d167a2911726ae3d0a7a2d35526ae12347a25355a6aa3d229abc4910926444a55fd46f0dc2591c380943901024c3ca22935724da2afa9abd30f0e02511437096470cce2afe55f9356a8df020434a5447a2760c2486d54458dbe4b34212945ca8871d1c2db54398dfe020494c541d849a4e7294cc6772531506605185b4a81b2bfc0fb81251ef623faa02c5b70b5a061c2d44a858a4214ac54253f387e60df4afc53eb9de20c2477748e99dfa23a47904d0d84ee34329c6c30b1f714cd613092469f1b3e342478f8e8dbb196413f43e58cae49ea040c3e50dc2001436f86dd14da1f2c3e987d90102023ca8385b70e8e1edc20d8587245638641148239266a1c040915335822e485455f930681030f9499a868b01014cd61f286df14da1f4c3e585b70e8e10943db9335259a51749b8c70102414cd63ec922b0e022bfa55fd335157d4d5e7a4911726ab123c8914ff1849a2fba4b6d1092216123c7a046e5a23a44a42478f4e87cb1b9404783e50dca0fbc04782612c7e55749e5842512d920ce419830f1fe20c344195351a0e22d1e1898fc0957f4474894848d22751b9655f8b470dd61ba4a83808b0dca1f2c53687d30fb216dc3a385350f6e48ac55d95c305ae553a55fcb4701d61bac53687d92aa64a249a8853528ba) (q (ReplayFast.packedGroup 6 0x30dc24583350d064feaa29c7c9089550ae95086510d4e47fa9eac34d06a231ba94fcb3106962bca92fc6a10d4e4d3a91ed42d08921f8a910c71f0ac147c69db943496a756eca718b52a37750448fd51b3887203bc05a8242a0571a9c8155185a76e034a8b7c71306d945569db80d6a16f2ba41e58ae4a05739f417c80af06693ff694980029fe703ac19a4fd181da1b7c29991f69f0719f473946f58a221bd2792c6a71ea9125e29583a711de22cc29584969ce70614af34de18eb657e25e9d1491f920c2c8704bcf84c657425e5c5890b5906de12183bf023606dc04c462d89662edc3164bc789ea56425dbc429264612ba5d6c05f007e4dac739809501d648825d1c4f5090d11b6332846c96df170c2b04b6985360cd249bc6df0902141a472c2f701e2545a433c263126d070e0e18bcf2d02070c47248378c2e4f520e1c1c3083620dc5db835115964d245d687f904b2070c3fd842516d2219c91a850b266e2f02433d2a5175a0b8c3da879f1cfa2f0405980c90bb248f45e548378842070a24dc867106d118e1ef82ae8633190431c869283872f1c5db81c306a22b2a0e1cbc10a422f045e98f250d7e070c5b48bc7176e09645e993670ee210645d641c3893603ac8ff82e3178e2edc12c8bd30bf23ff45b782b30a164f0c5e088ed01921afc41c8865117e3e0c2728f0d0632584423181c3299d2dbe5e98bc7176e09647fe8de1176e3fcc09080bb093603ac19a829b174617e48ff82e3050e1fac5e493c31f060f1447788ed0296220c41c8865122a3c3410f8fd10f260c645b787bf04f21cbca424ffd978e2edc1a58b7c9fe7126c7e9c0eb290d2f1e5e3833315953f4635f8bc0978f095c5e9852d178e2da420a8bad0ee24da45e04bc78a5a2f4c0f493c324be2f4c5b485f901f64a7c8f38413175924269e7837a91cb2f3c1999682919719a4365449b9fa62f4c00286e1179e1bac5e3851b0fea1f4c3698fd1176e3db435c890f121223cc46589152786514c5b48bcb082a2eb4a5985dd26c2126c278821d2375232635c8e448b8312743b981d3271e1704472821d119213c27e9cfd316d200142118fd1176d3f4e7e9824d000a1b845e786eb178e146c3698e450d762f027e9c5f717813f463758bc70dc22f3c28d86d304b21be45e086e10d762f3a792c5f5178137862908bc094db0b5c5368334827b2e2c5e7410d807e04f2083c107043a0432421c42f02f2210a6eccde11bb135e623a8d79057a380a407c7ed039217b440748e38bc212742e0c62511c61702775c4c123e10ff63df83fc9dcf0cf406e810897db14a45f64d3d8fd234f2448c0c90d7e0c6a436c7ff2ad121ae3b882e510d6088411183ff11220eaa3e2c2f7015e1f12435c2e50ee20c8c436886b1106223ca1583aa9db70d5c1ea93129d7b0f7c9684ea9856e0ae47a04ea79e4a42da6dbc3490dae1fd4a7e85311b6d3a068b7902a9cdb39b47fd8fdf099a3fca530cdef0d2526a65318a610049269e4d489a7004939ee26984d11fb939be09a96409cdb39b426784db236539b68c884d52309393635284b29ba30d046e84e418c9618f43674e3b9c763f347e984b71fa138ee71d9157097a455271dc4cf1ff9382e2668e409bcf09d49a9468f8c7e18dc3474dbb8c8a18f43474d8b8c9218ec3634b818c7e522a177c66526410a5e177829684db09b402a819b29550c7e1c6805285270c7c7548e4d06220c141498dba863f39bc6c58e4d29aa0c7c71d8475047608b421b843906060c040cc8e0b1cda0e541c58de7037e3a040cd839f170139be72694d51c7648541808e0a9cc706cc029431f88ea0c7c71d4e438cf60b7433386929c83117c67e84cf09963fe270fc8a111e6527a6fbc3e326d9326636c8c989ba30f1c14490b69b3f1c2c8e0487b9ba23a9c43d8e1f242a367a6e8c87b29ae387a6e6c6170c325a426cfcdd11b3d21eeb4d8dcd10f619a47204dd18c2e186424796911d7921ee43d8dcd9c860c04731487b90f639bc6e6487b90f6398c1878dd71dcd21ee0558ea710f639ec2008e7d2d3521ee6fb8eeb1ba23b6cb4d8579006e197473e83f506da21ec0938851122609fc39d82b30f1237bc9754df79bee398c186969e9d631974758926cad3f3734b4ec0ab1b3b01146ce569b9dce0c3c7314dd1825e04b46e84edb8e261c446e8ce7b1ba23b6ab1cc5272c715a6609785712d2f1c442a35695989a03dcac852458bf20934a0d47f7a9fa49143fb56938452112a374c4390dd21f8a9a5c24d26955a4633d848283bf078c0ef5655807a595267cc38724492e7e67c83d707962e7a67ccbb307a233e2b47c6392b815a36280967923ed5a2eb378506ad131df432884a50bb15a1e11594cc80af0f2c02b56858cf653b2b3fc6630e9159f6373847f0a0d077e0ef8024acf308cc27f85daacef097493e56758a02140c3ec966f847216a2b35c2330bb559a63bc85daa7ff140428187d327fd4e2e0f2938a8efb1df43c08650acc31b7c8fb565981da141ab2bd63f0d1a19ec2835401816a12ca56cc00d15b1156e2cd857d0b865004323855a8ce71d4c33948b9802e05d2251c8b909455936022964cacab02b4012564f814e02b48fb413d827a0092b26c20f2679590638c836a89431a6c25056398fea18925e4c25917910b3e020805f059d545e70c951723ed37fe12780791bfd) (ReplayFast.packedGroup 6 0x2a5253bc9c7014627624e9c2fd23fd230622d845d100922f631d86490d9d1e365d6845708b61e3445e863b0c92108436748bd927e2a1c370853712511e363c686ef0c761924365845708b624fc2108a8c8f1b1bbc5d6863b0c92115c22d87890d9224fc53e89d306aa037c28f86d5251513b62fc85e313b513862fc85f113ad137e4ba8bad14ce298c289864d0c76115c22c845b08ba095c7e585dd118229bc9c58a4b09be138453d87eb0ee218944768839122a22f42768a771ba6273c3028a690e921cd43c684c122e5374e0619342917b3f2c2ee8975175a299c531851304ae138453d87eb0c4a23ac22e845b118229bc9c58a4b297a29dc22c845d0e9e1d3451980a314d5138622e845b118229bc9c58a4b14c647744e78a770fe252aa26fcfcb0bba25d412b8bad14ce298c28980df09be1ef427888c32789137e4ba8bad14ce298c2898fcb0bba037c12b88bd09be13843128ce511d6230c24792a689bf2eb4533897501be298c28982571f96177445e88c114de115c22d80bb0186273c3028a6909be1ad47f744df88c2137a460cfcb0bba25d412b8bad14ce298c28980df093a41f435a88bd018a138a45ec8bd1182230c4788dd309e141f65d68a6308ae116c0e28fef8a6e3f927e5cbad14ce14dc4ba8a630a260084009845b233e29bc38389cf01a23fba7c4c1710b251bd637a89a8975b1bac5d64e1f94961dbc6dcd38b14dd237623c88dd27092eb622c845b01ee1422576c45908b61b7c28440978ff2025a4b1c6df0a0121d63e894048e0f076ca0946fd8bf6179c558468392ea0cf4505465386a20cec4b1451788ae116c49f8a7e89174f9c9cb8db8881f178453f427981ee47f20e2c0210026034a04bce1f2bed010e29386b71c89009e0308459038a1a54a4594b9008603acb408279081e4bd48eb9487012e0104343962d2b2258441ce940b004e16541649271071e4bac7cd859b0b6e159424583111f2a3ba47c4448ba0fa3ba485142c988024892021c1c504f202640dc804284f31a0ca7e9507036f475ca0840439be6071421c86952916103c0308095001a09e404c82c92d02122ca0880f7036e222c3f187e50ff6010c5748c71291a23ac446851718aa1dc437e451788720264b40888b2916101c20740438d2a522c0e284390916504404c968101ee222c8eb847f0592103c0308095001a0104021803d004e52e422c83510a2e18dcac445178a2e1a9c3588f9115d5145eb32865089170b246f981c508721a54a45840f00c2025400682790e0e01bc24395910c6a18fc32092cd2c32036c3bd848b0a2e0d448798aec8a2f2ba428b80c518c5122e0308095008200fc0e2968101321a54a45840f078a16ac3a494ba804f0b240e286952916103c21c8df300c201bc0139411259a4bd424380db045603bc34182790ca60f14245830d0e0e145c85b4653861a194c383d3d515e5194e28b82d395da43cc57442798ffe48f42254027838a1a54a45840f2d0252e403084592d2a475ca7e82d30ca609e401395a1290e025a329c6870ca61a4a169c1c52d02475c1e292250d2a522ca7e9695081e52e4b2095912c220b24186830f2bb239f4a0582ef1fba58b404c8385032a3e042cd81571fed09e634a948b038a10e46f991d729fa06dc3f187ff0fca5a04b4a840f297259041ce95912c220b24377831d00c209e416992710e0e39f41f1841904fe026404b8b71109e03ec021887506be11041c788a111e6166c2db85930bba188a383c30f061a3e047e5812d07ba0e3c7fd42798d2a522c0e284391be6475ca7e81b70fc65644b0882792d022eb4383947e975b57eca0542c9838a5a04b4d969f0d2a522cac89611059210e46f991d729fa06dc3f182ef0e124b84331868724aa52845d682c104f2475c1ce8595061a0c3c7c0947f1fba3fec2bc92711f963ba42cd8ff6a4ab0b0413c809907c651fa0ecc25b03b10b26177869529165a7cb4a9591038a10e46f991d729fa06dc3f1870925c2198ca0587ff0ff61f94b40840f29720644b088687050e0184037845925ae521c72194a104ba09145d6834b08020efc1e282c910be23ccb368d4924aa305ab36d1d10b3659b42db55d9878a57ea96bc40125ae0efa0dbd1d729fa522c20786af036d3e467c895d8ad3f0714a089558836f522c2079681297210e46f98459036d103e91c969523fd06deb4a868723ae0644b2082fd28ae103420781b6ad37071434a948b1be64bac31f86830d0e58643bd8deeac2350448eb94fd264603dcb4094b900c211643b3803d2c215a0e13187ff07ce112ab1bc25b2c6d5a0643b9411195159060308459001a5194b08d5a1290f10e41308089111606f4059948726fd4b36a0892cd06691ea63f185cd2c211e763d4879d0fc5219e1298259176907160e2809928aa2b8c3ff8866ac231c8c2b055f98e1619ec97555e7a9fa0f02addcbdd2b3231f2ab5c36f0785545e2cd8592a9fb1a0c3ad94eca9c70f9c96e54ab838e17dc9a5c0c92695390e07685330245071603084590d2a19ecaac962525d6522ca76869301da3f442998e430c7a47643e794ab0ece071492754ab81da048c130946527de584a9b3c5f9049a4d9aa4fc5cd0b25522e36f956a8d431a8435187e2a7f74fecade547782f20f44a3b548782860092a42c5f518f54fee4ca8c37800a3fca245d41125a2)))) (q (q (ReplayFast.packedGroup 6 0x2ab270fc70713621dbc3c84dff87ae36e620f81c495472a8c0518a3c9a2f345c4764d598bc617d45414d3ba48a506c12989909607118c4cc4a7b88460712539c45908b614d429f8a6f81da1422535cf7723b6142c294851f150d29a624e925294cf0ae415a8f3e94c71dbc3f68790949708dc3f14a338cbe47d243cc39f1cde21e48f68820941714a412b95fc93f34e2c30849f18fd652724e9c6d70daa283c5d68a7c939f1b5c36a8a9713532eb451349758bba17d42f08ab911822ab23fec45b08ba1f1c3fe85d31561208633a8d588fd31a0c5d685368d07095c3fc84f30c4e23c440e868300de13cc0108457002611643f480fd01a63f642478fe08fd3115c22c8f448d07147c3418a7d06a2031408346f5948e028c554468381be0d4408544f38a161474294851f14f9137e35a91ca838b1a0c4e784df14f6118c50580210c92115c009845b08ba0bec0e28a6f271623043018a4b14d2298c06b82e508c203247d541c588c6282c0e28a670d06273c12684f30a16008c00d80210026179431088eb11861fa20e2c683139e09340e28463141611649438a7314c6193e36b833f17dd144e2f093aa89e7071426f8a7b08ae116422d8c0514ce145453184f3139e181c537849d233e45d4304846114d113ce5318459038a116c6028a670a2a118c50580e50db2137c53d84310c9a008c00d84570c86117412685f70c4223ac46184f327a611e45378a6b2716230430189bf01460dec53481c1056228cc230880d218e0e948a6448bacde14220e2c4df14f6144c4608a6f091602ec23181c514e6282c4ba8023003600840098f770bc226a2289c48b01760714539897508c6282c2ee8f7689170714539897508c6282c24585dd1eee25d426f8a7b08ba193c53791dd0a25193e4ba864f0b72118c50581c514e625d426f8a7b14c61834408841d1495193e26f8a7b0c12144e53180c3139d122e4ba86f504ae118c50581c514e61b5c8df85130d6a43c20e2c0230036008400989a909be29ec2318a0b12ea03740e285dd04ae1bd42458a6715da08cc31088f1103a26fc4108a690c12273c061864e937f116c22e966890431594306868389be109453d448b92ea1bd412b84631416116c22e8683018a3b9c245881b05ca230c52593d31b7107160e2846308ae116c34188d08fd34f4c4d446f58a1614c428e8a730a3e299a327c6830211137e26f86bf14c5137e58184de8a3f116422d896289bf298c2fa87eb09be4b9c30f44df88b611743b88e1e88c7118c19984630042192422d845d09be29bc9c5864f14e60bf49a444df89be273c126851f175a299c2f285150c4223b445f86b514c6127406484e28c9f147c31d86492a5d147e22d845714c6008400984df01ae3f944e780c90bee2eb4581824d08c6192422e85352692188417e88ed271620e479c8a6e89bf008432484df08320bf2289c45708b624fc53144df88c60ccc22d845d269e1f4c1d78a6f269229cc5d68a67010229ec011801b0042004c37a446389be193c289851f073a118c5d6801b0c8610843f4841f13aa278c28e87eb13a60abc4df920b104208ac4c883ed2999274e37080210c920fac4e9482180f20f34ad247e98842118c2ee841f13c64e944ee451f8a26137c32784630a3e10845d6845908ba3394051892307be34ec3f489dd13f22a94951807902f62acc3f283d91f964c123f4cbad0fd2208454889f11bfe2a5a410c7e91042107c4df4821849e20823f4c7e50fd24a8c4f1482186b6037c36a88209a770f7c01086490dc2274ea6684130456274a28fc4df0a26108428f8ce5883e271a28fc4df07be248c289864f08c617745d68ce5132227544f189bf04c653344ee851f0daa0d6c7b6890f11e64a0a672c41f09bd221e1d982ae8a27137c32788870a2527ae13183e7030a514c1df451388c62eb428992f9018207a40108013019e09242ee864913d62a643f5841305fa294469d935293d70304124863b0c92115c22d851d13d60d347df8fbb287a2a3436784c11f8d27ae22d845d13fe4f0c476883926863ce44f5938b13ed144e2898463018209242ee8bad296e3c3c54c89ab0fd614b403d949d04423392787c2491e1e037ca5b80c10bba116c22e851d0fd64f0c67288ed10724d0c79c807b13624e2c4d04f0fa96e248c52389bb0a3a2ae43f896348a27118c06081e90042004c06785dd175a18ec32486c90a260d547e386b920f9144e060845b08ba2a5455a85131e1e2aac9c58a590ee250f49b3830511293c3e12481c903e620e44768f0e8a27144c5434f0d83d2183a443c42109bd118e44389870ffe107c00d80210c92190c00980cf1e1a586417e93250456112c8fe87b5298e118a8fec38b26a53c3678688ed083e257422e845b2716261420b898f0fd626ba786c41f12ba117422d938b130a07242ee88391e19221e20f895d049a2eb44bd85dd0fea146c31288ed1072221c4b7845d08b64e2c4c281c90bba3c32443c5dd110d45ce4b380a31301221e44391e69e1b3c34443c0c912f11e363f8861e8c9f137c3c6930d0c9e5a0c22c845d2831193e4c5930d12ce10844c7864f299a0914115825f04c6482c4ae8959050e221c6a1464fa61a104c32483eb0c9e58623c6c4df083e1e32851c7f10fea2aca83ec6bb15193fbe17e83308f1b137c010801301a21e327e5c51d0a62) (q (ReplayFast.packedGroup 6 0x3e22278c45908ba1d3453144ed819e13aeae991a888fb43548348309221d0a5e14b852b156911ee6028c8c8887116422d850b0a5a14544c58c05152d10f6326863b0c92190c22c845d0e9a1d3c4d680a3133907be31d86430d2652dc34640e581d62da2021c04301ca07bc21e83ef08f62eb42d5816d0c9211f4221835106a613ac276898b12f643cc1e5896705364b741b7961889db0fbc0b680210c92004c9c9934f2b4e0bf2275c98715662a54130808f21e65744b3844438c76190c221868c88fb18ecb3d447b87de05b498685ab08b2110c19d8653144e098404792872ba2284c50183cb21e5110e3f5845708ba110c965889d1142177449088f30b2634bc397850b0a2a147c54b94af152110f6021843d01c907be0f78259049a071420f89e283df07bc4f18db9261a010c0f789e304b62ae42d58aa90e9a1fc4072816d052e330c313847b079623bc478898f148e22cc40e91f900de4cb44738a99175a28aa14bc50b0a2a147c54c41ef808616ac5548ab903de2ae43f8804301ca0fbc0b6847b131e523447888f71216228c23e83cb148e3d5c55a82970d0614dc0378aed0456574223ec463038a28aca5b94ad156911ee55c8261011e47e452383cb087b0714a5b930c86d3023c9724297931e5234478881d09e6239c3f48a2a83df09343a6845908b632846538ce31532263c2858c04839b09646618ce30e9e28e2072c63b0c861a4a03ac7ff254501c64c58a9701ba26a2021c07106d2010c07285f90fd6093431188ed107201d40a5961c80eb07a431d864908ae116c22e85930c1e1b3cb188feb049a1fac22d845d26d203243b49645293901c60388369008617e43f5824d0c4623ac44680e508b6117403a81cd08c6283c541938b28c2293a0e6d59907ae2a2203ac1e908ae11742dc8075029626920cec45908ba28dc0518a908257116422e917280eb1fac2fc824d0c4623b441c8f2280e30da402180e50046006c0108013134e17e43f5824d0c4623b441c81e908ae116c22e807112b2374c06189a1271626c430781c903de164a038c24d08b2116c03889ab175a4a1c60289991366142c36b86b72a9901c62fc87eb049a188c4768915107223ac47088c3111a116c22e850f14d226c49c589a126864f04a598d3d05c613244d993d126922662021c3690fd60394011801b0042115c009845d008626440b885930bba18144d389b10ede01c44d5850f093a187c47588e1266208649b44071975a266421889b708b2116c22e85b50a42028c30f899d11d623c43a7881d11fa1b4c28480ed12b2095c0628ee680870da43f580e508ae116422d845d04a601c44ef81710b261774302862315122ab447788eb0ede20c444188c31d0a2a9c0518a4300ea2a5c0958aed0a122acc3698005008504ae22c845d0146290c0bc842f01b620340e9841914b501d6290935902f2254c129844d11c64f4c24e8221039a074451384ef09e2118c23d847d0f860f241d58075052d01c612983690fd6039422b845908b61174038882d1062235c47795b10c46142c2ee859302e210f4276938b2826174c9ff89cb04621f444ea94bd0b5213aca5489d880e30da4072845908ba506403883d119ca31ca038c2530fd6115c22c845d0256164c2ee862311de24840389477034205dc0bd8a390b521d2c3b2412b829605c40ce8179138d01c63f580a10fd601c437a856508ae11744e381710b2617743028a35147a04ac097802b02aa208c4668c350a891bd638a87310ec104ae12987eb0c4623ac470845908b611740ce8e0702ee087c51c93310b5212743ec8a3700f61424076896680e3220c129845708b21174038819d02f2271c0b89031091e40da038c2530fd61594226845708ba052c01585930bba188c47587fd025605544118127128a1bd40e981d11436252c038880294371d3c914916f0ec12516226845b08ba4e2c30289cb128a271c0e78df929051ff647085dd262e1bd4302843d0ec91bd60508a3c86d326ec1298ab90fe20da42ee862311de248422c845d0b6a028c0508a4686d326ec1b48ab904a6039422b845908ba164c0a5817113c635644778831033a0f44a0c8a4686d3116422e817b02f21bd2072c72f06d226ec55c82530fe203942c4870715621ff431185e115191ff647789211bfe29da072c369157226ec39789e30b121fc4129845908ba286c23181c5145610c469d892514ee0f641e889ff148e028c554817b1ab223ac3fe8c4301b60374072898f15324714b1d47fd88622ac43fe94132c7607044c780dd101935663f882530c4617dc5464d3b8fe2094c22c845b08ba23cc4d795b11562142ca0985d327fe070411887d1153253742d4817b155129de3f8845908ba29da50dc7f104a6116422e83d7143629de3b08f0514c71d3c37a4a1b924e228c22043699ab216241b448f988b2117450180a3143510f622c845d0e9a1d3c53b43698e5e298c3f5845908b611742fc84ed1322277c9c594130ba6094c4e581c1046208cc3e887690fa610b428485a913aa27640bd874d06d2270c23188f907ae10f21b4c6d906d1298e53181c508b6117469d87690ee21dbc2e9841314ad298e22d845d04b24bbca0d88ed11ee1da43b789151146174c53189b09ab31cbc2c487071ab2387c9778db89c3f1c1c3f588ed11ee24544518e1f04a636e4531c8f914c6) (ReplayFast.packedGroup 6 0x6740e6c3cb2ad904ae851842d00e2010c22c845d065a04ac53f8a8713a62a0c4bc88d90bbe1dcc94185c1150104ae038804308b2116c22e81ef039a04ac54e8aab11b22a9429f9674825707bc0e68bad068e1dcc5d690a3085a01c422c845b0bc2149c30f88f302562404369853f0a0104ae3a6874f11f220440954347943e36dc4c241efa146010c22b84e70a7607bc23184f30daa14442158a9b143e26142f7834904ae50847bb8e450176246a0f7d0a3008607bc2158a9b155626142f7850f0c3e09641ae942111e2391440e843c865b428c02180df039a0cb41a3851308c603ac0f7842b15362aac4ed85ef0a1e09640e3900d25ee4e744d8835901764e0c4fb4513a14613cc36a842b2956276a279caab1446143c289434781be073419684f3068e1b5436c8a22868f428c021842b15362aac50f85ef084607141a392ca8d07116422e874d0e9e2a8a196d0a3085a01c4021845908ba29fc54389d3150623642ef851b0ee62a042e0832c89e7428c21680710086116422e846309e629fc54389d31506236412c85df0ee62a048e885c1814623ac73f8a3489e7118c06f81cd214601c40f7842b155609648218aab06a6118a215c5e10a1e17020f7c7c10daa2aac12c850f03a6238a0e6d0a3085a01c40218a8f152a2a4c53e88d90a4e177c3b9819d0c3e1d3c47788f31202248436b8a132af6118a06fc04308b2117438a87d9280901c6021845908b6117454f842b151217bc03880df1566428c4e78527065a23ac4768915039a296c69e81ee839b037c021845b08ba4e2c279860b039913ce22e845b27162ab454480df1566149c0218a9f0bde0cb447588c3139e13cc3418a97093a4f4c9af8a27043a118c1a98bee8d07020438a41ef9572181c556877303de23f206fc45900e2117406f8aad08b60ebc3e880432809037e544845909e64a1c54b807100862a7c2f785b901be182c21181c525de23ac470938f083a296a06fc45909e64a1c06f8a9680e313cc5448043153e11643b0860d155a1a0c9438071152d1a0e4ef8683049a010c54f8a890bde2accb1c88f7114610847ab81c48ec3277c544845b08ba4e2c52d8761214652aa3b0ca5b0ec2277c12684f300862a7c54485ef08b24a1c54b850f273d1d864ef80c915111a0e4ef824d09e6010c54f8a890bde116422e8ab90c2656d40e688eb250e238454b8a69155a182643a844289e7262c544852900862a7c2f782570c4223c440e80c51dce289c5d68463152e0d449f3444388b611742ed83db0ba510f626493e6885710ac2188463144d07be3a59404839b010c326863b0e922a245598043153e115c22e8ab91b1617ec35b817fa36a46342b691b881bf010c54f8a8900e3115c22d85e7093a11848bc404382fe07bc4c5804308c6289c06e81cd136e2a244ba807b018a282a021c1ef02fe037c0388a971316010c28585310a3e2aca06fc17f03de262c06f851d008710ac21d817f039a26dc0218683155a116422e87f92aea31cc05184f3154e369c4ef41ef839a05fc21e81ef144e118c21d9575127a05fc0f78a2708c610ec0e6804318e60a6c0408ff283df10f40bf81cd136e094c0f781c50ff234bc19d92c8887b05fc22c845b0a16301454b850f151107be2108042839b010c277817f08861fe469788f7114623bc46d82590b562a9c409834b067600144fd8a27039a0d444c541cd8e2a03ac5b48a97270a290a0bfc43d0b5605fc02181cd0c1226020e6c1cd02fe10f42d5804304c207bc1f4808f02da57420f7c9f309de07bc1ea834b2aa107360bf843d0b5607bc0e68a3883df116c29685150a5626045488fd1154907360f781c50796073221ec17f00861a0c22c845b08ba16d4051930d0ec2142c21e95b111d6230c3f488d71fa259cc40648e7919a532246bc50b2b6223bc490845908ba028c3f880a100f6259a3f4c04302fe116422e85b501464c343b0843d0a161fc4a3987e912ce14dc5768a3501b60314a4b47e98d06142ca398a3d2b6223ac461845b1fa21fa2406ca3d0fd328dc51a93d311f25614231443d80861a0c22c845d0b6a028c98687610fd2256421e8ca7084231ca3fec3cf194d1fa6285845b1fa21fa23b0c043261a11642da845b08ba59d43fd80a30fe205fc341863b08ae190c64686930ec21fa4ad888ef11d6248446180a1147a28dc51a849d27a6464c8ba88f9091e03ac91a8a6d1ed51fa63f880230036008400989b1133a26ac4d385e10c3e23bc475892111861ff23b0c7f10046006c010801301261d8447788eb1242230c3f489b1133a26ac4d387fdaaf64f4c58147e988b6028451e8967146e28d403d849d1ed5122e22c845b08ba1f443e9848a8ec356c469c89588e630f14225447b84a655e20bfc17f08f614b4290897888f711ec02186098fe2523447b88a3084207141a8934c88f705fc0218683130a11ec2ee860912ba4fd44bc447b80863a1422b845d0e8e05b42c9417f88b2116c0bf850b08f513be21081c482ff3a1402187f10d06115c22e874709e610840b68081038a164c12c8d2f0bba23bc47588db11861c543b0817f27ea275424e84fb08f2088c277417f8e2a1fc4130874d152611e40bf873114791d8638a87f104c21d3453e847902fe28d4398d1f900de22d238ac45908b629ba37ac7f1135d1a0e30188c089e7182422b845d0e8e))) (q (ReplayFast.packedGroup 6 0x23b441c845d08b64e2c4e580c903e5008622e80130086116430440138046015c22c92870086030c305863b0042192422b801308b61b3c069893e8187106c0118459250e2eb400d807112de07bc50340578036010c02b8a511526119c03887f103a6010c326863b08ae030c3a48a990e6a1dbc095918e8187006c20d8a5080af01c43f8861f11de248400d849d14ae0ebc51e80df02fe276c20d80710d061fc430f88ef1242008c0e98ab100ae58cc0e283c510da030a0bfc01b14ae074c021864d0c76192420e874915621b3c35f817e81bf28f403887f100861834305957b14f5030e03887f10c3e23c440e898503de031450f81cd27cd008e0e9801b00e2010c22c845b08ba008c52c938b1556179c85180df22f6028c51f842f0e9e0d24285861f11d6030c2de88fd0da629ca061c1d30046117422d801b14b24e2c0218aab0bce1184061845722f21074305434988ae116422d845d2cea2a54287939481bf008c85180c303a6117422d801b14b24e2c55585e700e20d2406f850b0c3e23bc46a857a81bf01c40e980230036296422e845b27162aac2f380c30692010c22b80df230e45dc8bf918b0c161ebc25d918881bf01c40e980230036296406183490086193431d80df08361d221a4c735083a2ad206fc45b08ba469c25b91ae8187008c22e845b003629649c58aab13ba07240e985e700e2010c010845700261fc496a860d11d6230c1ae8a232cbe2a5406f80d1130e0d240618fdb0ade29aa1aec45d08b64e2c5558bad152a143c9fa434988ae116c22e91a3230e130c7fa402383a6006c31d864906ba122c1a480231182295c2f3846280471774245835d03a6006c038845708ba1ecc8c180230886108c23481c508560f2c73c4023829601c43f7801b0086008c009845d23ba26fc4e581750382089c119852723b602ec061896f03660472245c35d0836122c22e845b27161386021860a8917074c31d86490bde118e365846288d3165402181650b61119e20c860c88c7115c22d844da28a3bac898444380861832215c45908ba29540518a2e86bb006c1a48353067e118c0e28417140d0d260e980430c9a18ec22d845d0e92362c1a4938b0dfa182c35d817f88ae11740bf43498c9a18ec021874900e21fbc0e9801b08ae116c52f85f50e6a1adc8d69191237204ac305876908850bfe040870a83a701c417f87f30086117422d801b14a64e2c54d81d313ae07242f5934a83a7010c0e98aa10036107452942ff8086074c550801b14a6105c0e241d38086006c52980710fce1afc22e845b27162a6c2f481d30dea585c47641d38086006c529841913ad006e021834903a601c43f3835d003617d435f89d71b7252cc96792ee852f116c45e91ac825717d425b84c11a2e210200dc35d03a6193431d804302561d241fa80710046006c0108649089a115c321845908b6117439a85fb075e0dec14b846305fe0ac4215807103a60a5c0e280430256107c309443daa623fb48be84c91fbd10ae8d591b7231e46748a990f721a21c6409a846708d219d434f8846875f116422e80a3008616b21aec35d069201c40e9804313ae1cd427087e70ee20ebc6d78791081f08648ea43af869201c40e9804313ae0a5c23182e513850d76021807103a629fc14b8db886b30f4442c42978ee209646d741d382562a34095845908ba074c0518aa900e2010c550829711b22ac214bc12b00862a841a489e306ba116422e81d301462aa421b835900e213c4216845b0c2a0ebc0ed82970fa22a643f8850f0c3e23bc47588f7124223f445186d91456118c20789bb04b60614aaf824313fe03ac76d898e881f09643f883d718ad0d762ee87070df9074e0958a470692278c1ac807109e210b40e987070bba1fc454682971532143c30f88eb11ee23f445186d9081e28aa14bc12b0692278c22d845d075e010c24585ac83a704ac55881d3148e0d244f1835900e2010c55085df052e23ac47b888d07fe0d74451840f88c60f2c452435d85ca28aa14bc7f1052e187a1acc45b08ba1da43b983af15610d261ac80710fce1dc40e3824d18ba527435a80bb06910d66095804306ba103c216807109e22a3455887730fe21bd456988eb0da623849c78a990e2a0d62207c40f0c0217f4550440f951a17fc53f435d8256010c22c845d0c110d66010801303d203441a486b5025601c41ac81c70fe209345f68c5d131d0d660388043151a29fc1268dae8693010c09581e90c2601c422b845b0a2e24fc1268daf151904ae095845d23ba008400980d7069204ac4df8233044e010c31d8643023a16dc0478692869304ac46085dd08ba4774038834912ba1fc412b862311ee228c3f8835c869301c41a4835912f21fc496a88f711460d7621095f703890d6603894ab0fe613ba1a4c12b137e0704038804314fe25f43f88bec868f115c22d845d22f2468c2b7903c839b0d44231412b80e2010c09581cd15362a0c3f894ab0bde276c1a389850a52095c0f78627143e23dc23188a32bed0d1e1fa80210c920bf422c928708464d2454981c5143e143c19d9346839b04ac0e684ee865b1d3c3fe41ef8a52095c69c80c511e2207477341cd80860cb422d92ef11d623840e6938f03de2eb47e8865325950736021832d00e2116422e8a7f11b22a0405181cd14690cb62ef840e83df01c40218a8f11b2) (q (ReplayFast.packedGroup 6 0x4c8e9402580260092328c0130ca10ea644e8899110622341d447078e0e0c047d74707a0c20c0c7c946d98db23e6a37ec01308724edc93294348deb0c341878fdc8db30c341878ffa8da709dc13983e325b91b1e02c82e5145a1b4c20c81cd0826271451d86c714611b4e516841b14891b264a3894f101e2542363c24b0bda203c18588d28d8309c413a8f8a8c8b08d4525463d8c7a191434945c1849a1702341c24d13e1194e2858e0a8c9b0ad4754464b8ef23852324c2590fed190e8c08d788c7703d449b46098dc22da2303c7ff24690f9e1f38bce8c031634a7545ff8ff250e22fed45b00b117eea3d80588bd702aca1645e980260c7402c92fa8bcf145446345c18fd631722dec5e127e915ee21d8b5c8a870f5c5c4453b8fd62c1a28fc3c924fd145e3f9957a8a2700848269069057e3c52288c6570d8113ce82c90ad0572025479944f184e209d482c44ef81da47da24ec99b093a2902276ca49038e2732270cde10b6912ee02c833b067a25c2207c7710fda52cc20793b8893b0f241e589b48917076c302932a88d317ac54544678682092c9dc445d939203044b5401bac52390400d405980b2110e13a827329721f4c3ef87cb247210e431e95ec87030f841dd42eb8bf24d1a00dc27104ea006a0f8c07d00fe255a02cc277003209c431e864b04d209cc3228275129207c45048a0d0886288436583530d761174917820f042a115c0f48a29228a41dc86f90c1220e40842f485fb006e04b450e8a1502aa07344118a05119a0bac1c08803228201642a484892251117622184598c9618f4365843c88af1094917444383e22824221845908ae258412a8dbe88af11642218a0d03e2282400f864b268e17dc2fa85e108ae270222cc459141a09c413a96131c821ed422e89c1019217dc231cfb106023e5a22ec27104ea1164b09845b884a390222cc44303e22824138801f04e609d49178459268e2f241a583c513ca0b8421295271c82119222cd22f2c52283400f864b0bea178422bca29143a53bc258860688871484506443d84e2379a217c52d2aa1107629383fd8bee4d1a0f8c42f132e2894210841f1452270412381f111da350a0f8ca25084228a43f38413140a1dc420f89c103e227941f5843d140210bc4cb83d107fa09c4447891527821e3c184830520d107c621e8a01085e265c1e68271003e09d4008841f03e20e3c20e826509d907c621789970842107c51481f1138110f61ef827704e60ef41dd87c92d2510be13b8273085e538c500442f87da107c4e08413140a10845148771144a098ca668a210fde0ff4138863d0c9609cc36486b90f1e24b444694a3085e415c1cf9080885f289413183ed299a28843f783fd082628142108a290ee21ae43c7892d111a18f432586c9083e10bc2098a0504e62704a5193c1073e0c04860442f84ea43ac180910e883b0acca668dba87fb0ff420f89c087fb10742108a2887530ff41d4442b82da0e6a20ec72f04ee09c45128735142a07c44cb816d07da0e6a0f8c1f10c0228320f8c247144a1f9c2098a050ee2071c13b8271083a27941f5839b029607c435f8a0c883b091c51287e70826281413b827104e60f6420e842b140237841ef8a19073605ec9f0442b8826281451287e7048e10741ec807f27b910763b881c7105a20bc4468839122a4f040f9830b0f250ebe7209352839b07940e6435d8026023caa243598cfa0b5c95d43498b3621da1a3c0390cb64a5a14bc0ed1af907be61a8ed92951074e0e9957f226212dc88d41d3a25a44e425f9116839b09dc13a878508210716125824912e106762ed85d50ef2184a0bfcbe118ce5664644412b83221d6c91540df9f7e445426d9132818719843634071913e10fa02bc7f921e9010e060802385ca3e92010cea91d4d006e78988e88027004c00d8a4f0836008c03880c300ae01c401080230be21e3447789210fe2010c038845908ba50143a5875e8047004c0218a7e8043004c0218a7f004605fc01040c38e6a015e0098a8c80430084326863b00861d24246845908ba015c2b9856d2331015e22c845d2336159c8ce40238026008c54680c30e0e0084095850b0c9a18ec021874900e2115c22c845b08ba17c48ce90cf236e13a40a580570a3e3014b3a917b0a6225e202bc0570a862a4a011c02309c1015e22c8a99033a037c4d5848d092640e40d98f688043004c00d845b08ba0084009807100ae142c326863b00861d24009845708b2116c22e92a9231607142a18a7d2cea2a020e2c013150505fe009801b0086116c22e89f9149d04ae326863b00861d24009807108ae116c095805722f904ae326863b00861d2422d80c308b212348ca40df8e9e0d62061c01300e2015e39a8a8c8047004c00d845b08ba00869c58a4e8027004c011850b0a3e3232009c1d30bde004c0e9801b00e2010c326863b08ae116c22e80210e92030c30586132716297c39a8297234e45f47f6856f04224102010c01b03a6004c02b80c308ae116c22e80df22ee45f42b8902f00423f5c064841b084a272a06fc45b08ba037c8d38579207600847f384db0f6a469206fc45708b615b42b7904100421ed421e40c388ae116c22e9179234615b48d540578026074c3d98399068d008610896308027074c2f780130042117422d938b003647744e5824d137e070403887f10c3e) (ReplayFast.packedGroup 6 0x4c0c01180590512031c12a834300860acc00c827500220adc21f8899111a038c04882e51e65038e1fa843b084e016413882750da6059452282e509be51342078a3b0bba58da063c0c70086263401182b30bfa0164138801f04ea0044172896b039a1064209898312b6033c4b8876f0bda137c23340c780460acc2fe801904e209cc13a80110395010e01182b30bfa010c01182b300b20064138827304ea004420d842513920b94856905905120ae406389c480e31b4c048404380460acc138801f04e600440f48421083617f406781c50086071c276896b08ba038ca1f8f9f103a0adc038404380460acc02c801904e209cc13a8011083617f4021896b05ca072e856905912b20ae4063c6d301223cca021c4210836031c40f801f03d200440678023056617f402c82750086038e02c80dd003e07a400880cf00460acc2fe827104e61174a1f89ef05723e7a063c01f03d200440678023056617f402c827104e6228406380dd287e03044b08f9f14920adc21f40c79142224c01182b30bfa01644b880e312d5008e02c83af00462634210841b084a25c44b5895b0496071c25d80c711262284071d3332759031e01183af131a106c4b5827704e620fc46f80e3018e0d8c09a89651bc21b4c4bf895729362622071c023075e263421084bb00b2106c4b582e504ee09d486940c784d2008c1d7898d084a256c13a827104ee250c00f8011019e10844b8824b00b2106c4b582e5038e072c07180e1039e07b4063880b10fa216c401884b04e607cc112950904fe18ac1b58299239e0e7c859429980460ebc4c684210976016420d896b05ca09d43d890e0844b008c1d7898d084212ec02c841b12d60b9427841f384e209cc13a86b50626412c360839f29ca0a620f6cf851f4e07b40a58037025a4a644018fb303e3212c36e41cf80b2072c07080e30446008c1d7898d084212ec212895b083625ac0e382e512e2092c00f8011019e250c0f8827104d209d41e2838f07c210fc4b2889b075221941b18365039e3e140f981ed1f6a0c5c01b93192361073e01183af131a10944ad80c912ed072e01183af131a108425d842512b6106c4b581c700b225c412581f1086225840e583ef07c2255c4b281790449072e01183af131a10944ad841b12d6071c21084bb12c201641728971049610c413b827304ea072c4b281cf215e438c1d18224839f0164218827304ea08941d283a12161072e01183af131a10944ad841b12d6071c21084bb12c225c41258059086209dc13983bb02ee0892011c05901ba07c400f80110396108420d8425019e073c01187f913a214949da424985ca037443888a10645008e0f881cb0842106c212801f0022033c0e7894700b20304011934d1142207c9e385251499008e06081cb084a007c00880cf128e016413a8022839f073c4a3805901ba10c413b827304ea13b44e68a4901820b944b08fa71f3a08941d28177070228c20e7c255049227320e5c3af039609541248a79083e27820e5c3af128e072c52e81cd0832104c55789e10392030453c8315114220fc0e74315abae1fcc55b41cf88d207ca0e5c3af128e016406e81f105ca0fe40e381cf0396278420f8a79062a206c40e8869113e0c8e19287bd2bed0c5620f8a7900b20b944aa894701ba09a49a68899113621a443283231292218c0818315005a01544ae43f980b20b9406e896100b210c413b8273044a05dc1fc838114890fe6139827507f205e41d083a513720fbc858496180b20b944388893064a1f049d643f980b210c413b827304ea0fe48578893044a05e41d189b907de438a4afd46128064d0a1d7c78904e209d4b1483ae901f0304a1d41f1803200444b0880f012207c400d480f8bfa016413b827104e609d40ca86d313ce203c4de841902ca27a4172901120b242b4869812d073e484c86a865d071e4382407c6d313ce25844fe85fd12be016413b801f04e609d400881e90182033c407841307da27a41728fa71f3a0e7c7d449618bfa257c02c801f04ea004420d842513d2033c02189bc92bb202c42986dc901f07a43c489ed084e203c0e689f492b301644af828912c907c60f8895f00f6264a4a9c4dd2239254629485f5268d253e12b8108887b390421e494b9072581a4a4c0c51515251e19e8058928b08d41168b4a80d301a495e46f986a61be249ec5f52c711fb63f682169273230c10b4937816e1ac417d492da5c2482a48dc7050a69240607a802491fb10441218329261123e6352866b0cf64794005800d091212cc339877d243a1a322a3c12f0a8d23a65ff8b612ce6305a471cbf117fe303464c8c10820b02a408248e18ca21ddc346467f8cfe57ba009c013285523660099414821b004c08648d78026595246ac0132d111df6009877c8ce7004c33941df8026077a469c0132bc5231e00993e29187004c9ef48c1802652fa0acc01302b122f60099544914b004c686488f80262f3243ac013170921660099250908f004c62c43fb80260fea417c01318a120b60098f789027004c79e41d580260752408c01329490dc60098370901b004c9d8415d802605723fec01324811fde00992a08fdf004ca2b437980260de23f6c01327f11fa600992fe8f67004c96f4793802648323c8c01312711e3e00992668ec3004c92e41898026062238cc01323bd1b4600986d08e2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc63b85e517b908de11e87db111e341210ec167039a1f3430a821d078a109412592a3046e0f5c15142499682178c59d41678492059c10ec41f084a073430a8237043a55d2151d4931ad108de69285e31a5508760e686150c322d1464585e321e6352a0b3c1f30bba08f41178237078a087421194b710da0c8c0b3932b037e0a2e01e80d304fb005404a421d839a185410e842505d108761e2821d032a07cc0e685dd047a08bc11b86150c3215940b3932b037e49ac71b803d1be609f4069953d257202746f88ec51c7a3adc34f84250006357441191f308f2127a13ec3c50fbe08f43e687db011e1aac8ec92e10781092610e81f3039a17743ea823d0f9a1f6c112829913a2309412483c50516302c1ea83cb17ba30043a392d907821edc15187e8849308740e68299049210846054249a1e6073a10ec1f3039a177430a81e904fa17940e78225043a34946b086150faa08f43e687db0e8e1edc36186c521e60f541e58c77111e340210ec615039a108413e41f383e608740f4822502da0922145c4210531092610e81e9039e07cc0a581cd0f9a08bc30a8249039617941268d5f177a1fd414583a7078a23dc4518f570896349210ec1f3043a0c540b88323839a18541744315884a0872174c2e90be2177c6b142e99aae178c6a8428b82f611ea125cee5177908760f9814b039a18540e782251846092410e816d16c508760e687f5183e05ec23d82e90516302a0f9c1cd0bba08bc11b861503e6085c0e782490496308c3ea82990f9a17740e786d50fea0c543db86b50c2a073461081cb043a1be46058417180e10b43b98969184908760e681cb039e0874612874d0bcd0c5614c874704490ba63e6822f0e61092e2ee8237045e07cc10b8615039a073c124824b0c3207ac29a8dc68533073430a827b84fa309c2f18c20849707cc6d4824b0cc21b2c3538dda849739dc6fd41f38bba1f543e681f3049637ec13d87b7072e377c6ea427b83e6092c6fd81cd0c2a186494e86b91a9e146c74a424b8c2a07342ee81f3049609ec94e8615039a09f430c82990bc6352c610851b083e0a2c69242998c32353c613851b083e34ac145c353210909f62f285f91ac509ee3ea87cd1b461eda125c1f30c2a186493585dd0faa1f34125827b1d9a09f430a861924d6073494e86b91a9e146c747427b83e6092c13d81cd0c2a18642dd8d5f1a96146c1458d630d7214d476a428b8bba1f543e6827c84f717743ea87cd1dbe09ec13ec7470f6d09ee0e686150c324a7435c8d4f0a363b3a125c1f3039a185413d824b1dbe09f476f81cd0bba1f543e687b71dc61e2c2bb8d5684fb18540e6824b072e386c1878e5e84f7089430a861924d60734764856b1aa2354c2f18d57084634841a98e5683e71b3421281f2849716ec2b58d5083e708940f685dd1d8e185430b81f30ac6375c2c942498a36308c2f28d5e844b073430a82250be64a12112cc210bbe30720f9c6470c721b2a0f6c7b10d99073e0e686150c32352c2f28c1a839b07340e7861903da12e425f8e9303e607340f681cf0c3214d426384b91bae371a0f9c225039b185430c8d7f039a12b20f6c1cf0c3207b474d84cb1d1d07b60e786190a6a07b47628dd709a637120e7c24b0c32185412484ad039e4c3c0f98e9b1d9a132c3828ec4839f073c6e2870509a63b12125c6190c2a092425684b9098e131425f827b0e0a073c9878eaa8493092c12484b9098e12fc13dce9f261e371a124c2490d4a092c76284d31b8a132c9878e9a84d3002c768424b8e0a09260e68225839e4c3c0f98ecd097e3aaa0f9c4d7098a3a6a0f6c1ed09a2131476241ed9d9a12e476a41cf839e373c2638ecc839f13742628dc4839b18dc30a861924d612bc91181cd1d5613746de41cd89ae13646e741cb9856307a0e2c5c9293d05761c78cf8829f34a41a98d64820710cc3ff872281c70f14063c86d127501c6105809a808703c407a815c804700f46658025022a250200fc12f0ade151200dc65b0ae6135c3c58809125d00662bf931e8023038c0118059018e0d0c138801f04e609d4008801b0032010c209841f133e2724067845d07da50fc7cf82b7235100660118059018e0d0c159801904e209cc13a801109e5010e0218071017610f2038c07100b20ba400d80e30046031c1a18043020607140a781ca80e3008c02c80c706860acc13b801904e209cc00890b520ce0a2453380710d8d072e00d80e300460164063834304e2007c13982750022072c067820f083240244cf82890da61b1a0e5cf871f3e3dfc15b838d09d5071600d80e300460164063834304e2007c13982750022071420c80cf1f0e3e7c7e482b7071e13aa0e2c05904e629244cf86d3145a3744144838f2185053e096802300b2031c1a18271003e09a413980110e260db443e887f10520714067821503d2053c001827b0aee41d20e2cf871f3e09f41458848820725344aa81cd08321b2200dc023018e010c15980190022065403c80910035038e0118059018e0d0c159801904e209cc13a8011038a038c17290ad20b23ccc14482b70122435436983ed1461038e01180c7038a01641a180dd04aa038c05d8103103e09220e2c059068609c413a81c505724c0a0e2c05904e609d40e240e380460164063834304e609d407181c585ca42b2071c02300b2031c1a1827104ea) (ReplayFast.packedGroup 6 0x4df405d870720e20c1c86d477b8ffe57c2319c42b06da10041bd45d1a6da19e434944538ba21912112c77d0bb1027e3be8224806304bc0f58031013e208c0aa40078caa1a6c22985bb0e2223ec31988bb119e001a315c4330ffe0e820fcc1e103ba00920d6c52d1231069602281a5035a103c31580d103f20d9a3bbc6611c591dce1e483d71a091cc61d1945c897b3eec88b84bd22291c8e14186ce8e3b4c3c71581208e37468437ed339226612dc88e46f9a81a3d12379c533241d020e12d808303aa08f4073810f101a085a378c52d00ad08be12e80eb045e0472374c22b27211b7621b818504791b2633d93748bd3056c0b485e88d8f0984075823c8d8314ac57885152cb231fa350c4a50f0259ac284469f87c6334a33fc6650d2518e633094748c5700442078045101a0342033c06700c608f200fc711003d186696e92d10abd185e0fc823c8c2b185430b90470ae640c230bc5670ad240d230ad033209117f633e83590e061fbc32887550485177e219826510da03ac2ef842c8bcf1e7c36745dfa692101c0598467ac4a0bf21d8c43307660ec423385c9816608f22c2c11906d5146e3a484f10e361c7438084f38e12090a278d5c10e9101ce03988fc820701cc081406980e601a2276c07327ed008e039802289bf01cc33f44d380e61fb225dc07311c112e603988f8895f01cc37e44a180e646ca24fc0730d4111ee03987a883b301cc0ec446980e61e72233c07324790fde03983f688bb01cc3e2444f80e6242221ec0730dd110ee039961a886301ccaf6415980e60562216c0732b65103e039894087f301cc39143af80e658321d4c07323790e960399328874701cc93b43a180e64f621c0c0730ef50db603993ce86d701cc3fe414180e605021b3c07325350d0e0398776864701cc95b431580e64822174c073243909ee039923e826f01cc09b424380e61f8a11ec073048508be03980cd01961c6412d843901d6090c0ec88c3053a5792112c0730e46558a10ec07300d2121a0b3cc2d04f502fe200836f1d6901ce117822502ce02fc03986192ab212346f64167844a00e405f80730c2e185430c848d02ce32a410e82e91d0e3b0c2bc921f053222bc738882b1b0a3ae409783a882cf186430b8073195202fc112848d0c2a133425b8ec11ae23aca05fc22f017e08f40b38df0847b02fc03992151c2e087474682c11cb5059e0b3887b25c615f405f8ed3025e1594112803900e6485470b82e91dae3ac43c48314817f01cc90a80bf047a0c8c1a18dcf061e36b21a1c323047a01cc90a830d0622388a191c23d017e01cc90a8e051cce36d218ac2250cbe059c43d86151e1a3b72120c05f05ae4d92112c34300e6089490a8e0c847b186448d422f80e6059c735887a844b089405f83a4844b089474d8e9f047a36f425e80731be63a642748241045e18640918e4f01fe2cd211ec23d02ce0c8c43d423d8fbe1f343858e9f1d5608f43798e4e847b3a7c30c80731be63a641128e9b1e023aaa112ce3f1afe3a7c3ef82410f9a08bc0918d9e82a3190431c8690817f38dc039c073078a059c43d823d0c2e08bc05f858b037e16d205fc6170b5e01cc1e2816710f608f430a8cd30c1901ce1b38073017e0d0c70640bf86ce01cc6bd8dcd070101ce1b58225074205441b6845f089e00b4135816710f6185c24785ad0b6a15942c4857d032a373418a8eb91bda04bc0ab8153039e01cc41380bf100d05461d0822502a2123c6e68dc0874305441d083a3074b391c6de43a382ce33bc43d43a182ce21ec97185871b7a0c4c755422582a235cc1868d8282a305440b3887b074235dc1d1857d1b3604bc2c48da50e2238946c6822506ce35ec01d865f074a1cec48b8829075337f40a943a582ce21ec30a8789042a183a1d1c1671bea21ea112c16710f615e42b78da50b0a366a0a8c22506d60d9c0a843a182ce3a7443d415182ce21ec7128dcd02a238341c0c48f1c2105461b6816710f6389430b8619070237a474f85351b9216b47278705032a15942c4857d058649ec0a88ea287030db46e6816710f6185c2478dc90b5a37b40ca857d1d72394c161815686db059c707887a844b142c0b3887b1c4a37341b682251d310c8e10a832286db3734285816710f6389424982251b210dae117823d06da052c0df8d890c2e0dac2d7436d9b1237946e691ef1d0e123c741436b82ce21ec2c38e831b9a123c74343679b920d9c1c5816710f6162c961436782ce21ec30b861506d60d9c2d7436b871608f430b822f037e16ba1b3c1650c190d0e0b3887b0b0e4b8a192c2d506cd0c8e0b3887b0c2a3a4218acda51d5e123c76142e982ce21ec2c492e2813f47cc466809e854700b41628eb08533487c4538127025a1c4ca78865b243e073c45583d12a390a3e1cf8e6e846f02ac3594225844a3a7c2478d96844b12342488d8c843b06f46e440078942001cb4b41f38cba384a0e7d21f00720a3a0e6ca330cbe4e6c37841cb87aa34220b3c21d039618540e68167046e05ec14c81cf03e60904117842104961fe4112932f2aea01bc285851d0546049459d42a3843a073c14c8615039a108412581cb02ce08dc0f982252aea147428587f902f64cbc0378241045e17940928ad68497313c60542379b962d8a112c2990f9a1f542ee82250e8e1edc36286c3039a18541e483d707a6)) (q (ReplayFast.packedGroup 6 0x1a42444a5f97f233844448ce694bb002cad4806694b7019c1544a59849a4da2529c5eb080e294a52bca4b081e079a528c30d2aad233e12e821686a70d4c19f8a51119e222465c4a559002090a529c3230751267e528899f182929461a9833f17e1293e2bf8670949b57a4467486f90de0c3cae247ad8f421eb2525c119022208f2524d4fb08324722523d5352a7253ec12e93db0c7e0ea218ac7fb148e1e7c18a4a478dc20c7402c84390d861fec362879f148b1d6412144058fa210141df4a4380c60aba520d41113c90ec622383b0947f104c62f44ed8dc210e41f9893b28fe4bcc020958b066a4bd411584ec947b109c200937a9477109c51cc6130c1e15f49c54a37848628d63ad85b49463519408e4a2f8792314a516c5211a5528ae29095748f2b2fac6388b7f19261e5463e4a29ab9e417241acf8f0606417a401c8030aee15d48c8830f211d200e40188352371289e2ba8614944b18542bc90ce81ff03fc0808eef06023bc24f9c9f30b25288e1f789b294431a8c50fc77f0ca11d5e41b87570ca128769dd957511d60f2c4468b0b26e62c4a50dcb3328f22cb24f0c0bf13c11dce5dd87731689262e4c58d488a3b147468f4a198b6e164c2ce85b4942b28541a88c0f1a4216f46994a1595b62d242de8b368ab3285459445538ab2154c2d64a15969a0f2c5884a13958616da507cf25141b106404d4a0b9396090a504c59d0f0e090a335c66b0e79281e1fc85928a9b0c7402c843905e210240128243029215342a9875c940b059cab64a0387de16da3c1c7830ca1280621c84df24e525c6a0892888283050495847ad8f5a090a0a7c971029e27ecaba967319e927ee3b989fa93ff052442c49fd91122e7a4fdc3d119e927e6106826693ef0c7402c93b700e20fea4fac40703fe109a4f9c3f90eb927c64f885750aee457a4f8d15b0af245c24f7c4df090d1d663ac87550ca127b618e805908720bc420389e98e3208f24f3c9470661279629e91c11065278e2ce85a5047a101ca6381e7254a180c2e941df8efa077c2ec45bfa5d216fa4f0c2fd0c8e0dea4efc0f7065214f48e0846493bb1ab412149c7938e16d24edc2f30ca11bd637a95d493b341940a449d7918e3d54323875c93ab0c7402c843905e6101c32889cd847a20dc0c949859f023df41889004910b20f464a48358af215dc8c6451f96a6261c4c2851f139a4324a418179165e221441a942e93a740ac19849d18d4e1942452cff30fa61f64042808b01d60c7402c84392afa045438a88a502821cb24e7c8370b692736586835519f5147e1a883530a3d272e2d285b49393090c208836d0eb9271e18e805908720bf436889c2938b101c0598e7c9387101c11e49c18f3e1eac12149bf808e46124ded4110a6d26ee91285b49373325c19e8b0c92f725ec4dbd50b19e926d68ae849322d126ce11582390bd206fa4d8ccfb067e325a4d7cef51f9a123c7e749ad8102592a4d5c39f1dd126a6116823f0249269e79a90e90926439a07cc0af01f12696118884708b9268e96885b493430ceca8c8c9f07922e4a4cfc33b17f126760d4840e933716d4a8b85b692ef25dc28c49999b8605523bac6cf0eea19424cbc1a7035e08f2234c49f08d21b3a4c9cce917f217046554991838e1a0a4c7cadd163e2d5429d8b048c5f0cd446c8239015e4dbc17e40b5816a18ba4c6c95906a20cf4b018bf1194617dc956498b99fe0f445dc48878d0a221a4c4c33b06e9261e4c383531591261e56283551769261609e8355198d260e66383d707a20cf464b4981850e11d41b683b7093e19424acc95906a20cf465844b1815a12c406b863f24d225e24bfc60f0c261df4b15497d8eb60644207837092ef04f41a9897692f72ebc19d8b8692ef233c19f897692f30a1c23a823d03120ea24bbc3d1192d25d615788c3031208f24b8cbaf06a62efa4aecf21213a124c4ae496f8b42090a4b5c0d32a86035a257c11912d5024601e82d700be50d4257809092d701142c2810500cd12be12d84ae8a3f147c58a496984b6222a4b3c8370fd12596075811500be1d9c95d88d303ba1b724b0c04901a52576987908c92b757741a9833f1961246e1d786508f8b1f1448d4959964a0cec57e49578b42120a4aac705024125361328122929309840914947807a54f24a1d53b128306a40dc823c923730ec63249198dba0ea2484c6612a521a3247ec323056123ee20780d291f3198436748e18d4e43b2467ccbd067e351245dc00b008a574415848a1918608f244fcbdb06762f5243fc87f0061226e83c91c7229121fe43f8892806341bc83a907300623e1a449d14522663f1c018914090ff196418994cf025e3f0a43ec83326a244ea43dcf9728d641d2438c1df0bad21a63cf83a090c708b411f8122893b127453a89a307a228c242dc86d0d2921263be85d2907f1f243ec870a903f005c0a481811995206e2bd88e8827b2e2c5c6813c90172fec5c94809878219e434648078fae1762401c30f060a418a3fed0d922511fbe83a90dd061245123f6d215289213aa3f1c5a90f921f443ec87dd0e1610c23efc65d29c11f6e3c58eb08fab3ffc7bf83132041114683683131f7909ae22884552249001e1358313238e3efc7e180071f891f36b1282fa8f8b0d2c19c8cb28f7b41fc88682b521891ea615d82c120a51e7623293068e0f) (q (ReplayFast.packedGroup 6 0x255a2ecc7030e0a5174917868b0d1226a40fb87911fe60b84a25837d12ce299a229c5b5000a12ac763922f0f0a114c16b82df022e1c547f992d10156593c4c1846513422d12229c0050b6e12ac763922f0f0a1a2c3448453151610d42ec87090a6604640888a1304f61f444e586730d66292c0f2926a84f710d4121827b143d284e2f580ab13c7278c12145d9800a0b547f983c528ba4c3c385951303ee1fec1be8411142647ec9558a3b0bb229445028b4494a31bb4187909288a70b84143847528ba3b1c917868b0d1216dc4ed8227046207dc05482970e12564421d865114a24d3c158875b0146114c13d81e694a308c411389f5080e295ca21864a93b70a1c23a945d13b64d3c158819114961c2c3fd95fb0b81276e2db828708ea517491785eb0156035c02289db0ff61c2c12189cb1495276e2e084012bf60e6c158874113b5259e46089668f231c0c3458689144217043c889669443288452882e895170b547f994d1261e02ec345922f0b820e3c1c688c10ff6192c02986f3048629f693586b30ce52946339875b05620bcc9a44a1381da14ccb27951303ee4fbc20849af944220da3eec127119a1f74388883d0a8a04bc81247dda08a540c8a847d7892600bc83d909f213624bc9608c948f0b12ac1ca8047072e00143c287050b6a16dc3ee87d68f0b12ac00292150d1226a457f81f70f0a26bc11b483d992a20f4a6449afa42a26a40fb8aff0e62011ca06825d2556593c06b498f8fa229f23eec59b0fb9221654688850926452c813915922be04b43899601192922167ac8f0b1ea63d747b08885003d1f769878593042a4cf4a2e8fd1255508de94385b5008e1a2c168921504e21a24acd87d715fe544c3f18bc528da284c550926b046e19423ebc0472b364c3c345839505a248541cb82710d121c244c78a4b178a1f7421a87d7154248ac06592330b81263e2db85b50476272c368859f048602b406585930ec225fa4c5d2150e0a26a457f81f70f0b1c0c34585b50f0a16844abc2e9093e179a3c2c5b505a23fcca2587030d160e0c90a82710d122f1421d8aa10fd2032c53344ab800a1a2c344878502421c1425580eb26924bd4b16860905a20a7416a92030b6e23d443dd1e508e2003400789e10b1a0e6a255c785024214cc384870514d2001434484ab2c2629b412189570f0a048438284ab240623d43c281210e12001453487052c2629b412189370b6e54e42da859d0eb6176c43d838f071a161c86588cf152123d637a848f14a21bd42478f8d061e3f8a43dd613126e0b84a3f94ff148e268420d898b1476059c3f5887b061e2a2a255c785024214cc3848a692a722c84002868b0d1209c4a6b84ab25560e8c1cb839511d3120c2db85a10b36090c2c9876111ea28ea255c78502421c141c594d712f60b445908bc504e21c2453480050d161a242da84ab087623a4328497b935e0c448ae8f5f091e4582474c93714da1e14a9c81210b6a1c240028a69048616742ed838b05a24b44a6b850b164226841ca83971542286407382f50bba53ec5b888e90c4223b441c89fd019225ea255c2710d121a2c3c28a691642048438480050b6a10ec32885b70aca0e2c16892d1178a535c29987050a1654e44c789a107060e541cb8aa101ce02e4a7d84ab11ea2dc44748411048628642ee862111da20e44fe83030622032487c901321de0a6487249fd93fa479c68a498f931e26ba550c383072a276442c47858f0a48542db800505ae3fccb0989371fa202149558a6d05be51fc2da92d113422a7c5a288330e122a7608d811315392a7e3ee8435047616a42c18e330b020e6a54ec275134a282a3c2c7051576218c35a800505ae3fcc16f92150d162a74aac96852bce3f44721893704ba13ac4d085a105d21e7c2e0898b0f0a1fac5454a9d8e0a218c90a8e2b106a09d453686a705d22a6e33985b4906b20d4514848d0e0d27a60878115007a075406589e89387270c22e4a99a8922714a6a80e70479267601e80d501a6082c4ce953a94e71fec5398242952f51244e286a727b6250a54ac37d08212a4e367873d0d4a02e2463c0cb1c82231a544d4d515112a460b38a8f90f60c3c1868ff89417282c11e4a8b96e22684545898b0bf234c2546d02922ce45ac8ab921f2636007a545c9a11316188c476891528522e7c6a04a89950e0c041818000950f38041868db094bf016419f8a5e950729343084a818196231a53fc41305ed14ee5b38bab172214ec5e84a6d8d5e29b253ec6b30eb129c6832859f0045211e42386d10479297e02c833b14e129363c290a6906b20d4180830d1f590d4e1a98a5f0676293253dca190485260e4c190eb060242024c1c30f255d07864988983163107761c1841103c2077442c4a79881e035a50dc93f12b123761a8833d1966325c46e8cb686eb286c19d83752ae9286e4718b2d14360c44444409b813602ac20c82f694ef0d4419e8257197e577c65c4a758b4216d2504c7ff0866104caf8838d0b6e16d42c9854902062822539c4df09121d4c3f44a2994520c041868faa94db102417c4a6b8822109a534c22d047e0472533c5c11bde288420845c1884e531c436435586aa170435f86b9167a0cf46644355abb60d5419f8b08932710cc132905a931f0c0c18890ea8b8317044c7833d132517061aa833f15a22c242e08af894c7) (ReplayFast.packedGroup 6 0x20441d4813b13d504de19f838d00b255a43e387e508420994a66833f041e0ccc1c28395017600142198b81027a3a844c185b5244a04dc05480ad08224e1c1d482e1022e1194b278d6b0b3230a209bc05904ca5334ae584332ad21f2419f8333072a04dc1708385041e01142da92250efd04de08781370e291dfe36883a92a0204e4a4a85a8867f1dfc02c84210d9a001419f878304ca10cc5c095cb13264854b09893727b626944a6823d0a6a1b2428447839fa648ea3bfc05907cf1ffc6b6433f80b200141328433067e023ca5b83f107ce599c37492c51026403c3bf833307511dfe9e582e10d1a011c50f433f80b20fac19f43e58cb6197c1f290aa8ddb10443bf8782867f0cfc1998058867f016413294cd067e572c5c08ea1242a10cc09e811708ca16d4ab487c9000a1bb4b278d4c8ddb043c045808514e21b442d4823d0cf620bc29dc68d0cc60e6a19fc05908420994a66966711120b8433e833f019607fc20a80cd0d9a53444bc87e3022203b46ec8464867f222402c95690fca108413294cd017614eca68833f0d9a1f8a29dc41300b10cfe29d86ed067e2e545c1824d0bf21ae449a488980b20994a6680050cce011c20f895b0222287c3464599911228ac1e88598945733c43418d0a943f19ec06b8a138a6a267e056850892b7016420f804704ca10cc57f8a788b33166419f8b8e8ddb14ec19f8b5a80b301644cf81b500b2256c9c180e70dda297c074899f011e098447149b591ea480a4cfc05912b64e0c07586ed27260b6c4848b8112ef4f6cb09495b80b20fbc02c808f12b60e54170828708ea083c022826112e3069c53c495b8dda0164130808f0dd257441b481810306256c4da82e1053e26d4002868d269e4edc3318a1292b701641b48183030208ec04782612ba24b1437483a912b60b821d4c67d0751256e3768059011e403c002866710b21a34056867b28d11bb602c8261011e1a2400286ed27060484590953914d203ac07387050e12246416d83e92c2609d453682fb08ba090c32384010eba06d4047859d0b56052498f80511021246604782612706039c07496672726238e0b483fa8ddb0164376870510130fbc40448bba1260c0479b480984c2023c57f89a9081e403c6ce86e88ddb001402c808f04c21a2c34486ed087203ac9a487bb045e4bd4304900f05a20b5414e87090b0a4b14923888b0a320ebc1b6842a8ddb016404782610d121bb440488a582220fbc1708287117611d4acd891890131bb40028059011e0984344870b1352403c0fb8aff0f92103c074878587de599c17083a911760dc2376c005017601640478261052e1a2c344827107160e5c168804707060e5496e835d0dd24b14923881306d202b480785ab02ee08ec987850b0e1214641fc85930bba25fc3d6841b2cc61d2c0e4833b277623bc46d86ed2aee33145fb85bd19bd1bb66608bf50b7a33420e4c8e3283a4ab40e48d108a3319443ae834304f61702255c88b0eb90d4e2b99026829f127c365413d8cc257d4a9987ab0f3e10c202cc05912120d4c09e82d7186d04f6255835301d6047412281210a1653ec02c851924060acc0028ff305aa0a6ca3f881b027a053c1d385b701921aec2fb88ed1f323fe441c88bf0afa068c2728ff70a47066c0ab4519a42a0b444b8435389560d4c3c285b486a712ac28c80592a72584c49b8a6d12b600145c093db29f64a244cf8509019216d42cd85db06a5146602c84ab05a2485459086670716535c404868d12ee19ec4bd44ab80b2297c37682d709563fcc01987f7169e2292255c6ed00b2256c28c811705be0b5c90a80052a9212ac5c092d11d425a144c1879d2cb20f5c2914a1393c20e6a4dac2d12afa2162376c6ed000a4d3c7f982d5053e0b44075843900b2284c34684af170226d2509c6ed000a4edc4b58045000a3fcc16a829f05a24d3c02c8b810d1a26d67aa89b18cc652ea4d3cb811d41148e28685231a591bb602c85190dda55243f889a70a165614ad88b810b6a23bc750892110de02844da83e1136126d628c898312ee066c91283850b7d269e02c85190dda26d44ad8a2b134d26d6aa483d7134f2e0484a89a19d421e724b3c3bf06de109a376c05905a2259a04fc09f04850c1637683051e6d259e3338047118e0e0c1c58a5f000a255c4bb930f000a199c02388c7072a0e5c1c5895b17021a342db85210cf6573408885350a1202b492780d728da18140e2935c92af0eec1de81890fa21d6405686b2918f02acad394d086570cac17047e390de260c0cd85be8f230df41c681488f0b001402c921505ae0b7c9688ff312ee51fa255c059000a2e047f98ea112ee260a229c9a7060a26d47af405989561e14987845304ba085410781ff128a16d402c870508b60214087823d118e272c3cf82e888b708540ff820f0196033457f873108b616dc012906502920e1c2c940598956114c10a85b50f0a4c3c107894503fe032c066825d0f22021408b810f0f1e08f413a80590b46119419d928714c91e462558453042a16dc2da8785261e083c4a281ff0196033412e868b0d120a5c10e87911496167c3688593071e599a3c8c5b515fe1cc43f19065004a09d402c846506762992229c7850956001422985b500471c14763922f0d161a242ec82d705be1c54968964f2a0e5174763922f0b6e2a7c38180231396)))) (q (q (ReplayFast.packedGroup 6 0x56ea041c03300e64bd433e80590d26199c3328121240658b447a407380660164039825d010619843828121157659740138e2b0355020e039825d0066016400281a30c7a589418c808301c61c2490a811303aa584c36e8a6d05f210d41d084ab0485068e039803300b258940d196130cce485493a8693164254e41ca91e10cf219ec91541a385f64f6ca3294fa80e700cc02c80730cc21c140908abb2cba009c71581a304c206ae54c8834834701640198121004e5974a3287cd1069065e1c59215072a1ba49c0407380660164002807304c2589418c80830e12038c90a81132c2629b417c8407086a090c1d0888b0dba1d72071c261006604749ed961307160e543744083806604844a4921512ed01ce019805900e6142c29987092c4a020c42d82650716584c17d93db1461020e0028b6d2c4e2dc43e295b12b0a1fc447788db1242522405081a30106065c19c83d900fe32c45f89463019217dc0714197913e318c62494ab0eb60e0462a4083ab6223bc46d948903461fc449080a12b0a3294213843501060ce41ec807f19622fc4a3185f50192038e10f941c8107318c62487170eb61da41214073800a00cc02c8121157624a4385921504821f2404183c101c651fa019c19700e60fb4019417785860af482a4073832e0984019805902ee56f421c80050d1e4fec9a78f550cfa48042f58407080201ca0bbc1ab032e01640bb41ab832e09840198059035610e40759349085a02ac20384668357016400283250ff61c2cb128ea106be3b1ca2e93650066065c02c926f2c4a3a840d5930f017606d40298a4b0382045c437835f0a160014130838f0836295c32587790b5a23143db86450b3a1774805941d057a227a192c325019a231c1afc19700b217ec06580cd0e3207fc107821504c249bc987894514963dec3b5432580b2065c0198427071e0df41c68ec707e22934307926f0b7e0c649878803118a16aca0b419780b2065c1af8325000a1a3c9a793b70e6d0d7e0cb8333064a065c0198059087200149fd83f3269e0ecc2f58a54864b065c3dd8439006601649a492f50dc217ac05583250cc2497c38282e91cfa17f43ac925b07e50c9602c8197087203ac3dd92f5269202ac33e803324020d7c2f586e128ba0c9444387fb04850d7e12e81ff019a0e8c4ba4325806601640cb84390dc24d242f580eb25ea19f4a2e82af07620e3c44382430e1202ac06b8049008a00f41e2926f0b6e0c942c9946d06924a1c1af834b168a29421afca0518c62f6c5a285bd18d50c960cb843900661b849a485eb0b6a16542db856501d64bd433e805928ba0abc1d8842707ea0e3c44382430e121f9405580d70092011401e83250dde0c741e2926f017617742be835f078613ec78e830f1ee113ee1a582c300fe421c4ae87d70d7e2ee21e1c34b145a2dc4311852111de302c5d788310d0601fc10f81a086bf109c1fa805901f61e54ab68c6f18c62dcc1af86bf109a1f74439419780b2065c34a433f88661dfa0cbc33f0866065c38180590efd0cfe0cb8033071a20ba0cbc3c3083e0cfc299945d255601649b2962524ae0f0c219926f07e2045c43787010e12044408c930f0a1600cc05d841308420e3c1c683df0b7e28242ee8599047a07040cb84fb283a2d622ccc9cb04861da40cb846509f70ce415e905105862e1c82b848f212111965bf8b7514b22d620cbc19700fe1884477892108ca1fc43f58c9288cb11940508be918f652ac630446597ae312ca558c4687870cfc0888119006601641f985b506fa10dc0c88de1047a567c9b2433f867e0014494433faa260fc40198059000a020c385837d0cfa4dac98587fb03ee0974535408380b22db4002870b06fa1f943e4825300b22db4b1383f3078a4fcc1e181a324222bfa019c03300b2216a019c08301d610e402c85fb08ca0cfc12e80cb03fe033427d833525ea00ca27dc67d00ce25d2232c0eb0cc2316c9708334867f020c02c833f0d2900ce0199642867f10e49a492f50dc217ac055867d22aa517401e82af020a1c2412183b92c4a56245254105a46a2bfc3e487fb12cd020e02c95bd067e49bc2fd930f010605dc082433b821e25020d1c33b06961d420bbc7030e0a4c3c93780bb0efe398c4d440838196085410780cd128a22f438c8082820b0164a2e936508ca045c93795bd0a661f14088850b067e098405d96272c4a1fc4750898310de0b1c44f95110c4e23bc47688db107205dc972814b008a04140d186dd0bee1aaa0bbc177030e13ec19dcc3f067631a2232c059067e56f493780052c4a1c2c75087c9130611949b685210d550cfe02c95bd067e083c02280d728ca166438287030e2b26a43bf4599867e083ca2e80592b7a011406b80ad1fa251943e29365073202ac573838502962db493780bb130621bc03f858b113e14545668ca521960ef449d433f905e016438a81ff04ba2db402c926f01764c3c029833f24de1f8c1b385988e2b20bc38a4869a10607da417c0592b7a1c0c93780bb261e1e0e029877f8cc2589434988690d9d1c56a2e805916da0fc42ccd26f0ece1f8a1f8c059067f02ac3e6413786da0e6a02cc059071a0cfa02cc05904ca533400281370f060cfc2198b81027a0e542099614826f0cfc02c8433008a0e5409b808f07e2599c17083330b32069c0828a4a8b330994219900f03ee) (q (ReplayFast.packedGroup 6 0x51fc170898505c6331c143829d0652066c1a881c317321fc4a46874f11de23ac4418921111a1d7c397839b06c202fc1d68f3b1905040601982d12416026eac5823901de03cc550406d82020fbc0198027000a4edc765810100da1a2417086e905364c9498785eb004e00149db8ecb087201641058215256a491c9ba809b0e120c44121409b804e514404d43118b561d74164c3af140d04060368027000a00cc9db8ecb08721a2408082d52416504491c88ff261e17ac002802701aa085418682430e120b22186c38f14310b26013809a82031a2c96380590d1200cc03682e10536009c1649325264621bc4c188ff198e040429b8a50859307fc2db85b5004e335c00293b7087217ac1949379047a272c2d18bb704861424384809ba5722942036c027000a26fc019c03300da4854b09809b004e52dca9d8a7e813700cc03692152c260b7ca3f809b035206cc0dc8e2b061a0b24182c41908b90b2690a961328fe026c0dc81b3035224dc186845d08360c1204dc0272a76078416485b480db026c1f7806c861b014c18683111c4101b6019806d013652dc1c09203000a1a2c344947f05c20c841ba8e888703026c1f7803300da026ca5b961314da480c002868b0d120b841ba85ad10ee26d42c3858d2466109c200842a86eb584ca9a8a6d0b560cf48f4800b001a0ac4164c2c905ed0cf637a88f509261684279883280db026ca5b80330d120e2c1ca92c503821ba4036825b042e25a45318fe912f60c8612d95d1084a106496282170bba009c58c92470fe218144ac852114ee187c475888d1312009c57d8b2d289a2c6a036c38b01360e5437481c1258a0b4401394b7163200cc002868900220e0438580730486142c03686710b0e16342bf85ab070648cc96e84270eba2724323832080db026c1c58395038200140138011296e00cc962838100e61c2c28586e905a21a2403685ad000a090c3a5802716321fc41c58383072e4b743ae864707f2164c2ee878d11de24843b283210822109cb318959131a26240138ad50b7a2cb2190c027126e0bec17c85db002a106c244850911ba0dd412c95c880db026c1c5868b072a07040028027002252dc01992c5070201cc121874b0e16142c58c87f10dd20b440c385ab111616842ce92d10ce609144bd806d0c4e23bc4758921111a1d7c3978321070627fa190c50b004e0c8405c84a90a6d0c860138b1905c624dc17a85db06420d4419e8ca326e632e2190c7f10ab228748058afb15aa2cb458d832118710e063e387fb084e0e0c208893729ae0c160138a3b1435026e019868b0d12026c18292032c2629b400285b5070210cc3ff841504be090c4e5845c8703584c53685b726f20b8c002802700222c64498807b0fe20e0441995852b621c2459688ef11d6248444680a126e62c3458d875b04f50e0601381a2860b026c013838b00ea068c192409b80660c14b098a6d000a009c2da809b126210cc3ff82430eb60fac20994ff05c1026e0198305240601ec2da802707020fac1be83e10346009c58c809b2b0a58ba1c0d20328fe0b840cd898523de0e1447a92252a010c16a6b838b0d160e5418285b50b6e53341158229044e00143ff870b08660b443448027002210841cb8537070228642c982430206166c32886ad0a110e064bf860f09ea129c1afc06d15410ce63be85db0b4e090a182d4d700660b44182850b064b009c4988b1905a20e2c2da96732b0a4b444dc4305804e0e2c002870b0ff616dc2da84270aca165496883f507060e5c0f0897b1faa166c4424033806638ac01394f703520164107820b007a485405d805311f501c63598650806700cc01395a2806700cc038930f004e02ec182847500a60a1c18ac1b505c10c1606a820b041e07fc18283ef0dd101ce34586890fa2230413d8426806701c40198027000a0e2c1cb82d1072a0e0c96e8073038308b411d81be80e74b143748709261e1a2c344801100e61f44460827b084e082c10a8969248e027e04f859280e74b14374824301aa082c10a896913e6491a038c0330e12142c013868b0d1224c4038807310de01ec01389311632001400885b50fe256c4ac288ef11d62bec490888d01422c3421b875b04f6090c58d877d05ca4dcc59641ab8832035204dc02712622c641299587078a26ec0f04071804e2c6449880330a1602ec002868b00220e2c16880470706026c4ab81e12b0a59cc64d8b0c8067009c00286892a261c2c3fd8033038206ac3449513000a1c2c3fd80330382009c3e787c929a227d40388419043d0c1636e83f703a9087e51e83ef03ab0ea4170407184b601c451e800b07de594a0e0c027000a00441c58047072a0e0cad4809b0822109c95a871926ea593c98792b9060900ce013803300e606ae3ce81a38a422562071ca95084d0226024859280e7534420c8059804e0352019c027000a1c2c3e4838b05a2011c1c1809b077a0784a6b8452804f009c02c8694804f00cc02c8073087203ac3dd92f50dc2009c330870524be4c4409081230bfa0c5412e8426804f01cc97a867d269203ac21c803300b2009c13093811ce6589404486c713da020e05982fc804f01cc97a867d269203ac21c803300b2177cb1286930cce19942db808309da009c02f9465250e0bf420385b52bf6028c20c841b078a10b42a4811b0c5a20cc7f28b450696) (ReplayFast.packedGroup 6 0x16dc164865100b20c3424f405980661bfc04d802700b253dc1708705276e3b2c21c81ab28a21a244b086610022004c19492b91175026e01395a3013505ae2198103075e164a04dc0bb0066009c5718dd7013605ac23a828704a20e5412fc1b30629094611d822d00a60e2c90a81be82d7026c013816b04a23b2c0d3840e84a3009c4ce802700661c14381956528962b8c0b5809b1bae1a2437f86610022094404f82db034622ea04fd2c52ba21ba411282e1248e222c1cb8311013d09469ba83ef037d026e01980271bae2b8c05d94f7013611d4149828704a20c7c1704251804e2b8c21b81e107160c940ddc4931b0d026e0138ae30d1200cc37f870502d606ec04d81ab2c9e3b2a0ddc0270066512ca7b8dd70346009c57180330e0a0c9445d41ab9bae1a24ab286ff0e06198400885b70b6a16842cd849f1236164a0b5c20b01a902fe2f5923881370874ad692aa80b30b440238a0f247100ce01980590d29024611c92010669016604d877b017e0164b09809b012206f4019802715c610e4b12819d07ee03bc07b942d2c1e26d433286930cf210f4384810110650166048809b037600cc0138ae30872016452e83e3291d0166019802715c65894b0c9411020214dc019802715c648e4a08960f013602440de80bf00b22942080c027035a14b428a834b164d024605f80270066026c57180912c26040419484392c4a4b84332819d132e25040b5419d816656220b5c0bf0dea00cc33e93450db226142bc8027013639cc57192c524064ad44da84932c1e01ac244859b106613d42d5819d14290406019802715c6026c04880bf28220402048c6e100224edc765816b241619f40488e73256a03520b5c0f30dd200f404a40bf813600cc013838b0cce485493a83950dd2003405f9455132a104c96993a0817f48541c583950dd21dec571931d2415026e0198695017e06acb09809b04a200ccb12816b08260f7c198416b817e06ac128809b0c0e16d401996250a16009c04c92032c26001421c947f299a05ac163825f0cca0d344c2819b067a10843b48464869b104c1c2922506630bf4b0c867d2c4106ae002809b04a200cc1c5866724ea104c006816b0d1e4b4c7f7416ba99a08ac496409b82d600cc1be83f3078a02fc19880270132480c1288995013601ec03f929f15d2150c3a581ab25c2199437a84932ae905ae05f83310066026c0138099240651fc0cd898523de09444ca86e1127605ac4da867b2b2a1222198c0330706485433392910716009c4ca8251017e1a4c97086790cf606ac49d897a84a300cc0138ae328aa1ffc05f801104a2584c1c586670896104c21085b504525894169c6930ce619ec315928f28da16a2128c02700662b8cb12947c817f009cad180be835750c490540bf806602fc1e2802715c6026c04c926f03564c8c437807b00fe0b4a0d5d62503563d5205fc02700660264937800515c64edc765809b0fc658947aa8401137600cc04d8027127602fc03d807f253e2ba45728251199d026e04d8351069a2dca04dc027158a0d2c55e405980922832019c0590066009c04d82db05aa50444f2809b07de009c02c800501360b5419a80f30472504416f82db078a00cc955853d23820fac0138b53130e094c52895870cca01248f4874b1805026e04d8355066200cc0138059082657cc4f24355800a0164013835505ae279a1aac09b004e0cc41708355082a03521aac00500b200cc0138b8113be3d548ff433181360164019802706620d5416b8a4086ab026c19882e1240619f401980270d1a199437a84930a7e20ca198c09b000a0164019802706aa0dd416b91f1066210645c08f5486eb4edc76582e1144619f414d829d23fe27dc00789e10a750d5604d800500b200cc013835513ce0b821aac027050e0a6c28f43398182264204dd215072a016400282d1066a1ba402c800505a2026c19a4225a58a57441d440598066009c6d0841f004e3684209842106a900ce019805905ae504490a82250203009c080430f85e6100432885530291073e2bc81ce844b48e40138946838722c423c821b116904de16883950dd2482a036c3af026d0166019802700da181c02c82d5137901660368033116e0b4402c9203299a089c03a8607296e1ffc21c80050d161a240138011044a26142da81c323de2a3c4da833d178e0ce44608166844b01b401988b705a252dc02c947f240653341159325044e01d43458689004e00440cd81c3151e104c21092a5044a21120e1c06d296e16d401988b705a201642db9203299a089c03a8607087200143458689004e00442c389b5067a2f1c460897e80b301b403a8058817f3c5c1878f5e80db00cc013806d017e0b6c16a9411020314dc01392b9106502fe03680330202070c3748609017d070e0198439004e00440d783952c260b8414e8329132e02cc47140bf80da00cc00281010dd20cd4168829d258a10e434480270022070c05f870906ea16ac2c3858d265601cc12181370eb90dd60368101263e070a05fc005066a1c2c3fd931f0b0e1634995839b017e109a0e1c033000a1ba419a82d1240610e4344802700221bd44da849326ea21dc41992b5067a1c24039410180da00cc21c8005004e00442da85b706ea04040e1920323de05c419e87c700e50dd63ad93fc838701b401980050d12009c08096132406))) (q (ReplayFast.packedGroup 6 0xac42858709148e53fc00a847108360bec3238519270e183c4688101108a4d1c5d7410193f6543205fc43702424dc43848a36806700cc53680bf01ff24dc7e88e2b01fe3ee4aac82d70b6a16dc9688a9f02021c243808a9c82033f943b9887c81ff022c13a8e2f0156534408a810f108e16d205fc0330d121a2c49b8fd114da0acc01382e12a6a564405f812126e23ee45248709048616d42db859d0eb6159415894ff0016106c8f28a3b0faa1b9443f80310626066c77940bf85c21a24345964729a2101c20c89db0b690166a9a82752c8e5344203870b04f6046452583b914a500ce1689215126e3f445368027072e0e0c01987fb010248cc20d84250e161774a6882f70a162c84534801529ae0eec4f785b70c9625b45b8881b00b201b601392cb03ea2ec45d98baf27562e9a02cc02725961884476883913fa03244db4033872e485449b8a6d006604845908a6926e21c24a6b8243009e28ec50c404f84ba0c12019c281118d009e027803300b2013c01980271b4210e409e4059886604f2027c0ff017e009c04c805900da00cc38280bf242a1c1c02784330dfe1c0c01382df089608ac2da809b06da040c1d787530e8a50941cd409b8d121bfc38286610022026c32840bf817e03fe019804f296e1c0c19f40bf817e013c21980330e061dfa05fc04f07d61a24036804f0866016401986ff0e061c1433080270022112c114822b264a16d405f82d10e0e026c328867306da10ec1df9500817f013c2da80330e06112c1158229044e1a2421980590dfe1984013801105c202fc1a68650817f16d438186610d86127c54985a106bd026e35291f7257101b6019804f0cc210cc03680bf138a111c21680af013639f2036c04f017e53341318027002200cc115920b0cfa08a433086a70ca2482c33e804f086600cc37f8703004e00440d1806c817f00cc0278661277a026e20b873c809f00cc02783950136016438280bf03c24c8c0808706817f00cc0278395013601643828027017e4c9491c870705aa0b5c14d95d301fe17a466340bf809e0e3401989c5009e0e5404d8439017e06cc4cb832905c102fe01380330dfe026c02780110cc21a24353865108721c0c2db85b502e20c32027c09b00661984180804f013602fc9929239045608e416a93b2817f026c02780bf0d1210e401986ff0e06198401380110d4e19441b683af07de0e6a05fc38b242a04da027c09b00661984180809b004e02fc715805900661c14027923905a20b5414d87072ba603fc663404f8d12026c21c80330dfe1c0c330802700221a9c32881a3009e0244036c43b0b69013e01380110066026c05f804f0d12198435386510e0610e437f806c809f1c0c37f84390cc21a24353865106da27141c582d1009e19c44e9920b0c5e08e4079854c817f026c0198661017e0c060f092e12471078637f866103c2102497089d283c310e40d5c70307424baa05fc09b00b200cc38280bf03564c8cb07883483571a2404d843900661bfc3818661004e0044353830f0ca1068e21c86ff0e061c14330960f01ee502c4d78162817f1a2404d80330dfe1c0c330802700220b444e9923905e62a6c13d409b80b200cc330802715c6026c05f839508e22a2401983950d12016437f87030e0a19840138011034620d40d981b505c254044c088770eb64dfa0d1c9c50d4e4f6c4cb40bf8136016401980bf29aa064c5438301060636aa0c9c38b242a070205fc059035600cc38280270cc21c0c37f8ae30d12026c05f819303c2068c38341e18c8e004454b89c528924ef49ed801504f60fdc3aa96528357535c05f4193804e2b8c344805900661c1400887e912b2535c3358324817f009c5718033002202fc38186ff0c8e23e446087b5035502fe05f802715c61a2402c80330e061c1433080110ca22564352849f03c220d40c985a12d09078601980270022198457186890ca21a9435189590fd2026c02c8705071648549628e3b064206ee1a78426817f026c0138ae30d1200cc37f87030cc2004454b89c50d4e51249de93db0ca2005413d83f70eaa0ac4170841b0e45026e013805900661c14330809b072a47bc05f81bb0e0e28a44ac84cb099e118a0ddd3bd08361cf205fc7b50b16084c56c8385084e5124541409b804e0164019870501360d2c05f843703c20cf402c80330e0a2a24149838b03763a2a1a5c09b004e2b8c02c80330e0a485416b82df2a761fb40f092d12d0a38ac41a40bf81360d2c05f434d8bce20da1a5c02700b200cc382833d92b2535c192c5210e0d02fe01986ff0e0602fc187d547059216da186c073106d02fe04d802715c61a2402c80330e061c1433080110ca22564352849f03260e2c05f419380b200cc3828707145212dc24984cf1ded02fe71d8a3503c1026e0138ae30d1200cc37f87030cc20044a6a89c50d4e51249de93db14da19440068015003a09ec1d783f9106e1d542d98193047a27e48f2859280b3016404d80330e06198497592e10cf202fc21e4059804e00cc37f809b276e3b2c4b095650e061984008868900b20c34119822b047203dc19281bf05ae00f44e99239061e234a192c68908721bfc381866105aa0fa44e9923905e609ec3398315862216b2186c439264a004c2f581ab906e0b242d640598d12009c01986ff01364edc76589610872559438186610022) (q (ReplayFast.packedGroup 6 0x45c9a98271086a101c209811b022608f400382971f72565c1f94271822e4d4c0038113023609c2179d62105f108de299962d046d0a5e0d49597127509c6b12819d05f20bf421c961928ca3e0c11e423785f20bdc31f8b22843f059440941dd891e3ef20e4cf15092641aa0c9d5911e89027e78a906d091e41aa039d4d50609008e3cf86a30d9d001e10f81dd072e09c4011808f04c20a5ca5b80bb000e4d24013868b0d120e2c1ca81932ba21ba41b48813261e04940c3850b0e0a1c0438485ad00e6027c325841b0bba42140e441dd8046087c34481dd2a6e20220eec023011e077480780e9043e26a41308aff081e07dc344800726920c3c3e4878483bb1a24011808f04c2087c00393491149008e10f82f30046001c1c181dd03ee08dc17f86ff13150bfea8982ff0822170211bcaff135207dc06583a315410776179821f008e1a2c1c1838b10da0b4434482710046001c01387050a66044408c8701261e1c24acd8957060201cc10a81dd043a392c73282931cc2135c05f41dd843e0bcc3808705046d01ce1c5886d04e251742e0807303b90c06acd86890d16009c460842528ba3b1c99e84870d6619444e68d810526123c72842f385e6087c6eb8023060226a422d82f30046087c37f85d90b690bce011830105e61a2410f80072a2626a40fb80270e3a0c3c3ff87fb01c6097437c430f95fe07dc4d487310e3a544c01386f313de3d12180c2f3043e001c2da85b707d60c02186c027264d0c061808709261e1c04299870501760e341c7837d00a60c3410a81ff0b26167c525430d8d121a2ca63922f00e6293453e827a86031c04382842508362a2a179c02305e62bfc0fb82e1050e11d4b3386890d16087c0039349004e1c7439882b106021c0c37f8981244a21dc7a2430180460b84344800726920ac41798aff050e11d4b33821f2a2616d4344868b0eb64894180830d06de1702186c25d019a25f2180c7fb06861bcc4f7941e85e7008c170966710da1a24345821f000e4d2438285330222046438087090b6a0bcc03980cb03fe03344bc42f3850e11d412186730eb61acc47e800b0961008e90a82df000e4d2412089a30116087cacd830d0dfe1c0c16f886d0d16043c08b8115004e008c36786a30d4a3f445058e4b05e63962011c30d0dfe087c6eb86890f62115c2da85b70046083c180430d85be001c9a48241043e043c08b81150116021417a879d10da16d4968830c85ff1fec17f430d893a0bcc36f86f32c9e1f3c3c780d685eb009c23e421f843e0bd4047895485eb087c4aa921505e90c160138e35289e36ca180c7b50fd2152c2c942f5843e001c9a4802705be090443691a906020bd2181c4bd099e12dc7df430185be21b434495371576218c37f87030d164a1c7e88e432d0a579c352825d093a0c3432842f5804e0b7c8d486892a6e1c1c4d182f3968a2eec1e483d7017e1434683429f804e492214ec27107de0a041fd421f843e0484299800726a61a2c344870107160b44384886d26a60e549c981f329ae04842858a692a722c84138802707060e5c14083bb017e276440894fb103623a4064822f9f763ef42478ef2843f001c90a935283eb009c5e941f3804e43549c6910e809f2ebc69494a91a45001e003804f289607cc07581f50e0a403a0fac04f000e512c97a829d053e3c94a6a82750d1628842da41f3a89603ac05586a7011e022c08a89c6809f001c4aa82df009d03fe01c8ffe80b3165488f90fd0b3620f488c404f800e1a9ca6a82750d161a24a9b87030dfe1944090891905ae3fcc53689ce800f001c97a82d5000e4bd402782d70bd60a7414f80eb0c121b8421c82750d164bc402c8261045e403c1b592c70e120da49238ec70486061c1888bcb0c65016600392f501d61824978868b009e0b5c055829f04ea016491a95430ff6170417984010ca225ac022839b0e8216da02cc04f0bd602ac00392f5053a0a7c07586090dc210e413a81190e12090c02c841913ad016638480070872013c97a829d01d6161408c868b0c124bc42f580ab053e1b8476389d513c21704a21839a809f001c97a82d510da001c075938325ea0a7414f86090dc2013c09094fb0a6647ec28580270d164bc47dc85b710f6206c05f80df01923f1c2608fba809f001c16b92f4800f0f9c003804f07de02ac13a8059072a011c1ae4059a9a2106420d84071d4218dc31f8e2f04c2023c170821f0f920162027c00707de2462019cf6f1a41001e019893714da0b7c0038e2f2c8e534420385b50b6e106402780fe83c3419c839883d20f1068e79f8f51107a3d2a09bd105228e20f489f4103a27a440441e913681ff2bfc7e880270e3a1cc4036d2ab1e89013e0558e2f0e1204640888ec713c5001e01982df05aa0e2c344868b078a24dc7e88a6d04ea0acc0138121164254e453493710a161c242db82430aca16d42ce85a10ce6176c5e2838d071e0df402787911dda226c003806d08da432c0b3872680db16d42ce927914323e4413f897f10a21e244828eb103e6440a003c5b50b4216742db8565126e009c3ea806d08da00c444984510626001c33a8f9e80db1d2c13a802700a2286401285dd05ea01b47b78e1d1a5102fea878101239a2eba019c033017e0e5453680fe817f1a2c01983952d3a3ee4344893714da09d401382e1024254e45349371017e) (ReplayFast.packedGroup 6 0xd1a27dd4b911b113ce3ad88748823009c7b6440b88861e4a18bc027062d0c6e013831a87f71044205435187f60d42276c24d24c112f637186a0896f061434f44b18d8a1b0c00380110ca107e614381f884db00ac13644af804e21aa216c439085912ae0039288893b009c4484371ac920dc2243c58129b505ceac9817289073ffc80883071efd11f628e8b2486070c0c25e912d09863f0223cc3d9166111c6835911d06263eea233c0270fa901c6003801100e1072e0e58cf7079e34da232c7ff2529118e8ab90290af245aa22dc03d01a209f6006827c880748dc2014457a2164424246910c88a7135c89c44519a5617e460544418fe21fac6a4443f8ad6289c8c5443d887a3f1c99d8fc0887b10f488b84db227510f626a84cf22390b0e7ad82c320fd10ae643868118cd050e0a1823c882311d415f82bb1b01102e23a8e4b057a361a201cbaf078e2e6a1fdc475056e0aec70143f19cca136c6d9434188820d04931435186a211d2190c32117710f9e5178b7e878757fc3d943bd8c8e1abc180824287730fe442440718f6601c21c2c5f5070905de0bb8f4d217e0ae483a43b1a19e28949768614875b502430743a98bea17dc60c43858fd64b9c420421f811e599c10f4381a01e039c07488e30dd10dd636287fb0fd21d8441b436bab2219ec968848286d34aacaac937686bf1d5c121435d804241a478b82bd209d0086010864d05860b0479443558736106c1bd43519c960ad470442a78f7a1ea4153434f80ce0ab21a6c0cb019a00920bbc1771e5e0ad478f434b8b8a182a1a1c3d300ad0cfe0b4815b00490c8e3cb86ce8207230c08141f988ea0c8a019c4df14c5001e003803303f219b4382965c867b19ec7a24331846a201a192c5e10bee2f92190cc71079a33fa18fc7eb26290c3e1878bdd0bde2f82187c5f310750c361d7874886131b84a404305a0f20c1c87042ffab76318a178cfc1222e44f480d9101125644e2153d07121760adc88641f983f200cc330800714c109168288f4283f300cc3818007067e00cc0fc8245041e1c1405d8703000e1c543818e2b0f05091601987050e06001c38a81f900661c14434922f1d8e51743da80bb0e06001c0138115021e38ac46b81d30ece1b743bf86ab063e392a11bc0271f76557483541f980661c144318703000e1dfa0f0cbe917ae0f2c5ed41a38c6a18fc58e80d882e7109c1b78410820707e421340a381662504a324061804e511a02cc42706fa2932019c0070066028c937805900c2009c3ce812b0922124c3fe82ef0209018602c8007014649bc019879d1c560414030886d02050186013848d0ffa06f40308766820b009c0b9410380b2001c051926f02ba00cca898105074238ac081410580b2001c051926f00661e74013867f0206483ca8387fd091a05ca081c0a3000e49bc17a815d004e00cc9a48241007a18f43e49227046e27a406b86ab015a1c6a02cc0072c4a028c019802701563a847aa86e10c0e03ac97a83f50cfa4b84331866503c2403c7a2954323ae21dc2ca85b706921594082837d00b2040c24981a283c300f44b2417f8d5e0be2091cef51e2e0c4c7af40a385fe00cc090921526a621f4037886315765284a898007004e58941789311246a03ac97a82a7054a1b1c2da87e50ff6048c14392e10cfe5194122825d0cc60bf4afd83c501463f44943935305fa10041fa85b70aca16d42ca8287004e18b4a3680590bae07842ee817f0596217c479862282ff009c0bf81cd0d7e133c7e340a380de5564051946d08522d147f5843f2ade56ea17fc033024248549a9800706b24bd4178c1212c4a0bec9ed894928c90a468428c7084e342146314197804e36cc73283131c0505fe20d8794818f0e0c1c583be806700cc13880070cce589493a926f25c21a4c0068b2125ea19e417d838b032e0e0c0f983bf018d05ce186911c8257009c9ab4033825609c429980070e121c049878173269200cc20f945d2556058601387fd0dca0c3424793548067057401383190c7a4c3c01983f508361064a2e92ab26ca1ff41488305046202a4205959b03ca100c0b083a1048605a430783c5071e0f8c3ae901f0b2a16ac2ce81a302fe123c82842918b6a08dc0c8875b2ad505760138e351cca0c24701403382ba009cb1292570c7a4c3c08c850b060a08c405481ff2b365174763842714ae05a495581610ef247e417f838f0f6e0a442ee85c7230600cc01382f10ff90c16b129257261e044408c8a4b0dba222c0c1848505fe0fdc17a43018cf21d7217fc0270ffa1aac178c6e5061a130414bc48f1e8d05762da85b7046e06440ae84370523046452581ff1d8e109c3258a56846f24ec1f982f482e7001cb128111023238bc7508f5525ea4b842578663033a1004216839a82c3098447192e482574d4c13880072c4a0a4409584130bbe0be2095c0070e1209c45349353025610241d086930cc61c0412184010b6e08dc9a98401000e4bd4178816107660fca0b0d35304ea3ee41cd893b02e605841528024846f001cb12935304e22c8417d801526ca08dc51a83f2846f3ee41dd893a8257001cb1287090a664d4c8fd8271164254e4534850b004e08dc17c961906621b1c9708a490b6e198c33284270c9616d4095893f210a092c6318baf00fe3d32138d215022e4d4c1388435080e046c089823d0352))))) (q (q (q (ReplayFast.packedGroup 6 0x56041cb8383222243ec09681ce85e306ec38286e31f7106ee191839500464b1437481c10376096c4b48717045d06ee013802306460e0c96e833d0d1210fc374920b03824b143338465000e00447a281bb0dfe1c0c178842713821ed41ba831485e3001c00886ed04f624dc140c5a107cd06ee1c183970cce001c008883f2a2606ec3fd84bb241e1c2c140872c8377544c1c18397000e109c0dd89372cc24ae451c82f0887f008c19e86890dc6334c9ba822f804e3d120f9c22f03e50cf6191866700461ab4374800708ca10fc19e86928647008c191815b02d2179c0b282e108ca001c57180d50db90c8e01186e924160b842328007087e0c8c36ec6dd0dfe1c0cafc8f448dbb119441f936d0b321c8a191c02303821ba4962800701aa366466984b712d2060c36e86ff0cc21c0c37983af0602127c19182e88de70e6c20c844e8dbb0b84003802308ca1ba421f8021107e4db43c78f450cf612249a285ab0b36460c21545c98e324ad22dfc0af0b91143e9ed89c289530f44676447b8ae61e2c14c447988f21b7221dcaeb00f62dd2206c8c124650f0e2ce847a852f1b947759115052e44821b5c4931e810d3e3a39232868f548c4b642d38b121d2a163c56525623a0215fc2bf07a60f3467642bf974e0f1c5cb42bb881a0d3a150c6f317ba0304575422f8a1e0b1c11741f38a1e16fc15f81f2831f063c3c242818b362d0a117c2bb1e063c9c1a38f3083e73d4479f83471e0d04c6013878c804707cc003801105a60b849e58689004616dc2da85650b2a4b443b9802702621c1437f87031cb23d1485d859b0b4244dc24f865106da0ebc88089ab227904c61408027000e331c3b985b70aca16d41ca8383072e0f0c09882a1017e14dc06f80c509ea08ba0eec1dd1f750a8600385b50b6e55942c9859b01a614dc053899e82633d2485d91172036440489e807b026102e6968836b091213f427a801505424fa44c7402385a64f2c219802701721c147a280230b690a663a1892e817316d42db879305a653341158229044e0b849e5839500ea22dc3ff84330d12001c008842107060e5c4ec83c30e1614dc3c28859053202e427a84a90876194214cc433126e29b41d68a7a84db009c136830b20220a64869426d9efe0a647db426b84d61b1c85c911904da405a1e1c00700220f0a363c48f203244ac14c90fe85a707ccb1285b525a21b1c49d8421083e1ffc225841304520be416986670cc21e56371935285a716d4b12800700220b4a011c5a100460ba23c9c0750dc51e36810901106163dfa0f9c02703e61c143c7478581ea32720f9c7930e021c243c680271c9616d43c281f28f27009c3c7478d800e1e341708395072e16dc2da95650b26166c3c8c02712d91e3e8848f41092644323c6d62524de009c17a8ea10f0b5044b07896c83e7009c0f98a6d12de25b23c1c0c10af715ec5ff8b6107a2305a058c0b109651dce2968cc68ed702c411e476797aa0b945ec475f818a03248428ad48ebb421465882e51a1d1d5e2c58612875b0eb43078a3903c60bda1d6ca3902fe0eb23a9c45504db04bc13645518aa24d723a1c8a90a210e1635f877107091cfe39f87430ca11d4620780d08e970ebcb3f44798e960f4c23c474b958a0f54565450f8a1e0aec1638f2a8a1f3d0c15f90b888fb143c23e474585820b1c78e45e78dc213ea1f3d5ab2d210c8619085e707cd1cf625f9132869f1abc3c341f983f20d3a39bd3ed0a111c9e00385368e47009c7dc80df0d5518ce32883010c651c7685b8af28e2f19ec5314715a2ca3e4416080de877b0ef417c46f98a0e144e07a936486bb41c47a482c522190086289835d00423c4237ac3a10ca10f063ac83c08de703240628ace866f1bac19b46e3800e035219bc0f7066d1b7655e8af307ae2ba236cc71b2a451b1e968920b2d0e24ea26fc24309be1d72362cb5f120e2d6a354cf4f1e2a0c4c77944b58d522efa1bdc4b51a4d04fe09f837a8d873d3c16290768d8352ec7aa46b38d9a443a356c04b01b11aa635c8bc28d4f009c35c86f68d431b5c878469f81d64f6a347d58f2a35194e952850489ab33f432984d48a1f14a42878b2689ab39ec8c684d51fb51a0e8019000862f032418b420d841a080c11e4681800e1a5233fc79b0741050e10581ff047904fe09f81428c2b001c366414f829e1b3221fc99524162b8a1d8c3b10c2a15dc21f44ad8c6612b233ad0170ace4072335c633096519363268fbb12a6446a326c64d09ae13647e3464da28a136c7e244c988024d4a06fc4c901bd18f62b781cc8c671aa44ee462f81da2532315c52b18f1188641696588abb170c2ae45bd8b7a24da2fec2f726a517ee264859901bd17ae04086cc8bd310dc52245e787a60f1c5d244c989924f5c7e344c9898213220dbc1b728a113262648fba87cf0f9c19045df9bba39242edc5790531173e2e785928bb30bf49a945c1a6464a9413c45bfa16a42e48048347218516f6a2891fa8b4f142c36040e38fa602040714599926e4d4a2a1c5430d2916162a788488ab3402485c856f2179100e20195528aa701cc4e0454d8cc254ac348454b8fee0cd20a7c6690f46053a2a1c007013114f60168d748a771b6444d4533804e1fba28fc0270ff9004e221801282b3096c0ac421f87de087a28ec0272109146600389ac8a1b009c7f843478af2) (ReplayFast.packedGroup 6 0xb5402c80811fe6106c0038b81027a0be49a94089811201649878081011e009c7a285b501d2266a044c11905b60b5402c930f01023fcc20d94d1000e04f40b0808f0b6a020421283eb01121e844cd4059800e2e04061837d07d60b5416d808f00b2009c25580ed282253ec224842723fa16641fa85b7075a16d4204856526b616542188167026e19942cd816880db1f0cac34059800e2e041f582d5261e063c0fb8aff0a96009c03680591d4203ac9668f4480db2bfc0fb825d1ef60da47a2405983ee4c3c02c80e3249e13bc036418f800e044408c8535000e0b6c16a87611702030cae583eb011e16d40c78a8100b21c8c3b9433b8a56308a055c0ab27dd0b2635d8d468577023c0039467011e001c25a4089811e001c2d08a550b4616842cd8a790f5a02242db426186263f120adc0071a9905062cf814081d316843d640e786da0aec12140ad8b6e023e0ad8165011e02b407380e901764fc412840e981ce023c90a819681cf023c11d815b015a4ad43a180bb019a11bc1c58052811f056c0b2808f02b607fc19d815b011e1b1c06580cd0ed5023e0038695011e056c00394fb01ce03a41308459101909860ad808f2a72048459088cf02b60984003820316ad0af615e8f2c843b0b24162821c87cb148431543819c96177c734415b8eb2056a0f9c65303e5056e003869504c20fbcb338381000e173c333868d0cf61d0c08882d12c7e0f940d3815b178a284c42c45cf87de0b8414384750e8609841f28465808a25c21f2c3ef015a4cd214ec3e524f50a5614a9216850709cc0358024844b0e1c376421f8ce616a2056c0070d2a087c003875f0159070621485cb0b9d02b60b686c725ca2bfc3ae816d0d8e51742d58681000e4b140e08261044a0a0c14e80ad2c7e1192112d2c50382098438b82248ee7059c299476b800e572c45e4465800e1c5c2324225800e098429a82e10cfa08943469323136217023b0d411134d1d7e04786948ebb1d0c3acc08f0d011d16003850b24fa35323a1c261000e1d0c09045d3a94e4a9417e87810ba51d0e508811c8d8f001caa043178d7e0c5a125c24b0bee1b1a39dc23902920c52398cb2d0bc62cca265c4cb22390ad673c8b24848b09148288f19056a3caa2a8c011004a1544067472d8ae6159c8a141b18362150a391c0590c1d1c66334830c86bb165447342c386ba1d1416146e7a84e1b9c6b4470d8bf217dc5a046f395ae17d457045e18bea17dc5f542498bc20922373d4270bee30c22f0c5f50bc22d4236ed13f0ada451a363c5e11825154646181488907009c2414471804e11c2112c2410449152e39882688377009c0dd44438886152a29ec65d0a79146e3028550832f01cc0cb427584ea2742188c7c9062108960e082248137001c04d416b8ffe05aa0b7c277130102be331851a814702bc051415f82de057c01246ada386457a33fd1bb126d07d60fa876b1c990fa61f495d08c670a6c96845e78c821d54b2d44f784ae57221e1c4f707850b261648f648b7706143ac888e8a6f16ec59d43b9847e1f848fb41e184560782198c64106620ee2281d1f70a061b9c2444337a3ae09e419b442b8a0a313421541bd85be06f2103c20703f60d9a27ec00f232d137e18a8506896f0c5446b8502837b06f42a144858b4616d20ebd12b03ae3d42224c4491001102e2b981cc82c74c8c20540f382c603cc07b84848817102cac886351e350af615e82b51e391196088946888a3324c2fc8be8887f446488f8569223509aeac1856b2b7107f60fe826a87530ea4228442b8a06140407a950488174c8cac8840b2ab60cba1dec3bd268244e21ded5611f76132c7e04337989a0aa415580630a110c8e3f887eb0fea35ba18ac0f112010bc62cd85b48413553c6b841fd841207f411e421d85e20874844908e85e342a4850908a85933dd47b185691ecd09b60ed85d484d7002c45c423180ae319a0a2c145200d08762b98567214907d6352940083e751448eb833682b30a940c281592569072e0e5842a83c308cc11f803283bb14b457541bb84ae203a0d1d4112c1d060e27e821c830319fc9a24169a2363d3424791268173199c1cd4023804602e4669823b03761c2438084b7000e1c140b28187083208e490583bd084a096c1188717248e14dc0b485090c7e19041d0878702c20e5c0e24169832a059466981870476096c1188717096e10641de8181089e1e440138183047207a400892470a6e1594284816906464c04098829f0cce0e5c2be80030d2618cc0fa882910b21c3448b809d0dca09ac32a86bf0e7505a60089565015a0c44164866b048618cc33181c4817302e401181bb0e0a056c0b485e70dc60e541709625034e06bc9a981970a1d02e60dd82f1000e008c28587090e0a1194374920b0dc60c8c1cb838303e64b7433381c1258a1c04008802703461a2429b81e10ec2106c121843f02620a7c0fa80b903ba1d7486b85790d8d0776013875f03b902e60fa80270a1613d405c80df07f21d748c190df04da435a0f0c0070022109c13d86ed126e14241d685a10629068e01386670d261c740f0867b034603040ee829e8173090c2d084df25ba0dbc05c432383820b84b1283230cc60e6cb04935286471a4c1d08a6d26a50bc6178839505e206ec3828027064510fe49b83bd067b168428443238046065480a91090dc6)) (q (ReplayFast.packedGroup 6 0x445a11ac25b1271082e047845883c314b40efd4c1129d05b6a08868728a105ae333872282cf13d40c740d9808e199c987826101b10456134836c822719f497540b5a8220bea052c7050a9901ce0139022806700cc03980072ac901ce01980730b161a2405a84b10426184a039c7050cc200cc6f580a500e502d6aa38032814b009c18186a51c5101ce01987391bd619840398815046d01ce0198739056601cc01387431efe3e1c0898fc880e700cc39c870500e6198440a870680e701cc01987390d12198437f87050e060acc0038011004e11a43a195470ca209d43528483060a487c45388af23e621543ef906f20b20294274828120d901ce39c8072813712348364033806600343308739002a1a243828703000e004404d84bf016a194413a84b10d4a077c0b38115093e1c1c053820b041e0c040a140b58e0a1bfc019800d0cc2479400380110d121a8c04d8ea50e06191c2f4811506ea0ba42da85ad02da0c4204dc0070022198434486a30066003439c801d002a1bfc38292b90136593c26f8ea500e629ca019c6890cc21bfc3828703000e004401986a30e720c7c3238ea5016a12cc0b592b9077247dc4b1867303c105ae752800701aa1c1425f80270e0e39f420b9085049502d638186610d120c7c323827b1d4a1ce401986ff0e0a001c00883312cc602d42a794a70ad208cc11a8507097205aa18fc0070066035439c80110cc21a24351870504ea026c383427b8e72001c00886610d121a8c019827b04ea0c7c04dc09b047e1cf218fc00701aa1ab213dc00700660354323827a83b3446c0e69074827f1dbc2f1831e80671a2433086ff0e06001c00886a30e720fa42db85ad263e096c0c385a5128a0dd438c883705d200cc3ad81d9027e280c1cd45a5a9ea0fa60b886890c8a198413a8739000e004435187050e4e251439e85a5045208ac1f445a5800e004433086890d46191439c8727128a1cf417482750e0a00cc18083e982861c1a180c5a5139606a41f483008067001c00886610d121a8c39c894505d21c1438182330066085c069803d045d1cf6174800700221a2433086510d4a1c14381809b257208cc115803312c51c9e330868904ea375c393809b046608ac10b47279bae1ce4356c7050e0d19162128ea48ad3160c3be80b50bae15a411986730a0e16d443b825e87731bfc38289c109660ee20b5c16b298a164a13dc00700221a2433086ff0e0616dc2d68585271219cc13d8553084d161633882608ad31df4322924c897f009c89c40b58c82493405a858487f708e41df8a4284df09bca96435189ae1cf2108c2110d5a45c2108c21122da15b48ad4211a38615a48ac41b1800201140b28726834b00040d240d79cd215b472e40018002084402280d701aa0074047858b02e9000605d91ef05260e640d883950002009c7348e610ae6073425f964d1ca906c615981b1072216641fd41b18566190c0d883508157009c055475f8b1e4fc23aec03902aa4a4c23545e7969e198c38f87b2863b03ac18e40f381e651421b9c3730bcd1d663888ebe8ea314b43a843578fe60f541ab8ac08ea31fc403e93988e871ebc2c48ea52a3d1ce6a6b8260835b510423e83d503591a8e35187748e6f17e418f472d8cfa0082393c08f035e069c3a8472385a24b4a291c2c50a451bf6331868c83df1c440978827120a49b40a987390fce066c0f746f58d2a4b84011427f8cba00b4162827e8ddb00fc0d98c3c8dbb0b5c368c05f007a0252232c1af08c91b1e33382db26410b6616c80588307082c0c181428d771dc49b3462b8cc61624315967e8ca71b5c95f462f82e216da315c7a50f320ebc37a45fb8a5a2cda130c2db04c1177e1c980228b9f001c97085a38132008a2ccc1b30a8514d6008800f002e366449c45038cca4b82019c5a10065140601e811707490d4e1a9902c887f10fc39686dc89e308e439b430d871a085a15ec663048623041864285857a0a1225ac00701a512ae1119436890b1c4c096899882f705ec5b2446f8d4a232a042c08f010a150a22cc54302410c76047854302490c1e3fa95e083e310cc21b893a82bb2274989411b804e037a08ac0271cb1044e2bc81cc811338ac0038b81011e150c16b808505ba0acc876811301120c74a0880eb259a35340139123227641c485d9117173a00ec42b81f08113044c0038b8121da38acae5808f0a860b5c04282dd01160b7c013811b1a9a03b4044935305ea057408a959b047a16d40c5830711ae1bf2183d2d10da202fca2f964e811303b404789370112140c7f28fb90c5e4b4405f411b934221f2089c007170243b4715808f0a860b5c16e81170a6a504401385fb011e150c16b8007022e2e0487682dd05be044c7dc89a3017d044e013808f0a860b5c00385352822046c08981170a162e0487682dd05be01bc219842108961f943e584591f8e41dc18390df126e270c2428a6e88b3166415d8a6f04a611dc45a44498cc613c2218d3db26a510268f18106875b001cb02437b802a003404ac543011e02521b6c67b17450b262ba84d7039907d62808507047207d2130c2d105ba008a0c7c7270a6904f63828908826f003c00b8094823b111c4fc41199ee6013477d40e986f61afc16440e396420474075845c8187539c88e40aba0ea09848a24059871a0162044c0ed282202aa02cc2db0112) (q (ReplayFast.packedGroup 6 0x8960478011011a021c11241a180f6093c47788f1106220740d0822304dd110e002828086af009c9a3425584aa0d5a1a2c44319b20d1466d80ad16021fc4a4688f1121614b4353842119b90d160568b010a5a0d148428cb48887110c0568b01012e32d2221c77b0b6d10e609080070d9a10de06b8124886b00942ab887087c314ac28e432f800e022402c86948657009c464429b81d60a6c96d83e11fe60cbc22180890cce0caa219c783198d05fe0bf84cf09b643320bfcfa3099a3e82000c00102fd103e000959c87f300044a142078002081a0c1c00103050fde00085be85b3000416c43f1800218aa0d5c00103550af600082bc80b3000402c41f5800207d2057c001015d038e00080e2828300040a040e78002039a0eac00103a907f600081fc879f00043a542d380020b4a0fcc00103f10f0e000871687830004335420d80020832198c0010661050e0008142875f0004256414f8002053a1afc00106bd028e00080a2875b00043d643a58002265a1d1c0010efd0e860008a5a870300044b440678002019a1b4c0010a9501a6000806886cf00042694361800212ea1acc00107ed0d4e000844e8613000420742e980020fe2167c001075d0b1e00083a48583000444542b780020e8a121c001074109060008366847b000417441c38002090a0e0c001047901be2c08448808302640d48ae900222cc4b1280410e5e0eb458683cf0ec62494479806f1649060600087fb0ef20e82037c0010a4221040c08b32808300040de8ae9013207040e185991c5609042c982b70b565a1434a806f0dbe58940dc813704fa004459284b312c614243828233062a14040208714856f2cc42d58b2b0e9a180c9d78b3315aa0dd459284ed0a4223acac3888d079e2c3496e836106de528c58d42418132070c2d58b2b0d2a01bc36f81c1166238ac57481bd0a8215f412083cf161a17449b692dd0cc2432c1b78b3316360adc285838516490adeadb803d09aa2c92120c74d0fe21d9449288df0b2e086cac385211649070e03781c12c4a0c6434a8b310b3204dc7158ae9037a2ca42d692d1161a0f3c740856106d20e044f8835280df070418c8b310132166409b8e2b15d206f403781c31652090495882c720160f3c15b8b0d0d06199c2e8424180de026459881c3165207042cc8e2b15d206f4968847d161a0f3c0c7846283831a5459880991c5601bc33e83090dba4b8497581c103862ca412087fb0e122ccc39a8e6d164909060c791d883872c9c2d5847d16561fc43a681c28383000433e82410132166471580f712820b042d594ed04f2070499142c181320b3c34a83590632166409b8e2b15d206f459483c11d021a0c1609182878300040de870f2562186412081d104f21c241e143ad837a198c9f283c08703166400381372c4a0c640de93f116520da48ad846116490da600081bd0dbe001c008862b1d020b1c38785c50b3a170c121870912c50c0618c967e85cf560c0ec4293811e0354b3f864708323d52039c57500e509d611c8cd484df093c9d44269aa4637dc35542519e9e066c810423f975e01e4631423b84ea3532116c2d5022501b6821852b00d90896000825b114107c62be8b6e83df089421341d18dbe514437c41bf8cce0b4497040738ae601ca0ccc66528e9065e000850e821f1b7c180896281c30b4493740d781da0444115836901ae535c013810f02223d1206bc00701ae2e0434f40d7821e04ac088879d01da08ac1b484910a3d0276249810480ab0eb429f405380f62bba000c027013a392c1c580011cd2014ca5881968003380c0008ddd0cba00dc04e8e4b08ea035caa587df1b02212c4288857119a241402a8e4929b23974388812f0ae23ac43ac8545299e1f9c0f782691041015670180011bba035c3ef8851120a214c414884b119a049c42b8475013a392caa58d8100aa197401b812d0e2653c40cc8e5d0ae23ac413785472992486c3ac94cf0fce07440f7824708ba03845ce419980a615fc9d1819681af014c7158642813b014c1e280d7000237740298e2b1b020f1423a823b045a052c0cd81bf013a293c3388e5d0aca1d4a04ec43708ea0a1c21a823f087202749f48e351c620b9c40540d788ea0a1c00080d71c560b8206bc3c500a608ec1168e2b037e07c2029c02700020a4c6ee803901ae0e046d9819900a638bc7248397071638d4734921504a2392c32d857929a6537c6c04381852602ec26783f11cb21c1425840d78002377425b80bb07020a4c21a843329b20e1c72e80d71cd204bc32d921f115624143ae8e2724d90e060cb8381052512de149819900a60e061cb838b070112c614984d90986398472a87b50eed00061ca8001032d127e03e807f158d1216003808f16f500762cd857d0aba00742ad44838056121223dc1ef0a890a56097829488bb210c49380a087d318e47a2417f926e11740bf8e1907d2090a234c659119a244c35f926c88ab0c74985426f88aa09ba232c00108c9116636985ba87d31f6427843e7800e23821dcc45f0e35033e02280cf040b0814000861686eb09645b8808f09ed0db601e84b683031e9c0c0433184ba2a0218fc55326a50c4614095f8860b135c23d43018cf60f9a17dc24d0bee0324af59638850300cc385427b8c52419c88383131f6d09d600392b884d3481c914424b8112048211bd071039a) (ReplayFast.packedGroup 6 0x33e0cd8152815f00dc078404da3de029c34580330d120acc00380110e7247ac987931f003211b43008eed0aca1034067804d01f203dc9a980af01fa0d4c0138b4122861e2c8a040fd800e00449a980af109214ec08180fd09ba1e2c5a04103898e14da07ed09901e240fa057c007002210a43be80ae81ef029c8f78739261e006430080cf1dda03dc019931f0aca4c3c39c82b301fa009c7e440fd821a03c4233404d9dda013477e8ef91dfe1f6c777404d809a009c7a540f9a61e47bc39c803308ce033c0198601263e159498791ef014e1ce477680190a760acc07c810301fa04360138f8681fb03f40f590770f16195471c4103a0e603f47ca40f981e203dc07e8313228103de0138fc281e31f7c42988291096233475896990bda486a067c73908da4c3c01980aa815f09249ae80a98e1a1bca053c007015200cc053883f015e54940868eba814f029c054c1b3015d029e16b82df000e54ec16e80330152029c00380a905ae0b7c2da92d11c560b740198fb9017e009c9a9867f01bd02ce2d6859d05d20d841a581c2815f38ac16b873900660acc013800526a6119c238867f01be000429d921f0af2229c0e691f31f0e41bc83b82ed09ce5564836818f091a018201acffd00690016003800480c30184013803322761ce4838930f168d0186013873920e200cc159800700c221f406a953d008a0854ae3823680cf41c431e901a8087110c38587330e3500a616b868b2c1647bc014818f004e064a014c029015e053400380110086019c11981e503b6078c344868b0dbe00a40d380b3028a129410f806b067d02ce284859b1091019e11981db0dbe162c3ab85cb0b5a0cf41d64043800e0044344868b0efa1b7c01481af074a019c02180f101ee203415885ad0eb6070c3fd87570efa175c2aa88d4815f00a40d7868b2c161a240038011015e0e94033804301ee0ac4aca85ac815f00cc05782d1027207ec059840726a502ce0f380b326a502be0148007034e06bc184801108ca033c031880c8053001c014808d9d2e16da014c5b723de0b44345960b05ae00cc2c8858b004e00a2043c469299100a62b286ef1f72193414e804108e202ac29d8493005211ac43e88af10aa09fc83b809f060a2f1c34d906e8083009c3544025831e12f43064005807a0ada000d3e5037a000496885b5070e4b72000c0010e8e198c00380010b0216440028033004a01043448589037a11cc043808d00ea009c32680be811b001c33181bd0002001434485810b2200cc01280872a76010416e858927ca11cc1598565000e0234053c8b7082617f2046c433004e11c47c3864d0399021e2c885810b12001c008808d010e06e40d494b7044a040c0e08741070e07bc3d981490e760fdc46980f8804b004401e80a72b5224341208025070e207a020c00500660b740de8fb8800b06f4003827d072e0a2c0028fb909d650b40d54005800e0a2c23981bd0cc6173c9f285d1072e1dec13e80050a5a01040d58705285a1c1a020c87d26a650b410240058e3a01041e383d5162d00060038001268a04dc18086790cf60604910940480031a2416e93e5000e004433185ad0b6e02bc0c3808d04be00043908005079e121c3e494052a0e53a4099c2030e760832057c133000302bc1c3800082670b749f285b704be52dc043808d0b5a061c34480070cc61c842438133000250140d181b900220fc40818197046a07ba057c689000e004433187fb06c20af438f948b2809000616e93e50b6e097c0dc8087011a16b40c38033000e1f243ec85a1107e16741e7841b07e2063c2e0800126a500161c78004813707248384005813616141708e2b0009026e331960b0dc204cc1e680050a72002c6c940058dbe001433194db0e4202bc019858505660e640c982d72916115c21c809b0e361ccc21e4439a1fa446485c88792225026e21c809b20e110e60e68a330ab2212c42b8439091a20841cf9100887344942b7901887e3029c2a841938326008a1adcb4f17025a3c1f8407986b614c43f8807907b212aca314353898e13748d242af876e1a14157801706a5109e3d3879b03850fe68108575228903fe1fc80ff20d50fe601d8037202d0f4e1e9913b099645121e9c3d3222e134488d43d3899a114a1e6c4f308b216c2112c25b042e4c04119822525890eee0e69070870b405c88f848321f90dd6019890884d709ac33a958286d314842fd4321aaca162c02842818dfe0a041d142c78286109a0ffc663059e19420c1c1ff03050afe0cd812f0ad6533a0fcc1f928490ade05380d2840f109406a40a9aa4e029e05380a907f10816331870904861a4a0fcc05d00b60812086c0110dda06cca9d82070219031e84280e880430acc063926f018e032c06682b3011e150c1e282bf04ba1cb4010827308aa06240888142818f0afc159808f0a8609741e28b212a7253ec15b80eb018e4d9401040c7818e0e0c3e487d103f20eea160c08f0a86097421c42bf883e0acc047854304ba0f1415f850b02422bfc0fb9543024a03341b482a901ae559c01042bf8832023c15f82b308060b041c28320858310941ba808f0566100c16087f5057e0b1c1e683d3266e2ffa163c08f0566100c16087f5057e1474a558b608583023c0039555011e001c1e983c71741093e0ed825b2d1a501424484ff0581080601e8201058d)))) (q (q (ReplayFast.packedGroup 6 0x33cc68a401380120f1404b85430136008c33e80070022004c37086db0dfe541420c83730ca20be40c680630cce029a009c009078a025c2a1809b004619f400982ad001600540c6806324ea027c1b782f7014e1984381816e813f00242a183c50136008c33e8013055a002c93a8063012e063403a80270c5e10941df839b0f921f44169814301720ef4a9140138012150c1e280970c5e026c011867d013e1f243e88755076e02e48ec870b002600241e285430136008c04b809f0f9218bc3e883b701721d6c0138a011e8902e6004820501724b8204fc009012e150c1e2809b00460a9403a80270c5e19f400380cf23fe4c8c06d80ef07f60dc404f842501ce03c63fc844081cf11e405d81ad03bd033e0048543078a026c0118075004e0ca4067823d0386106438492a50db1033e0048543078a025c317809b004619f40038011084a1f1c35781ff08324a9417e800d24ea0e6c1da80e7041a51b413640a782864d4a04fc38300a1026e00483c5012e199400492e11345025e20f893a80e7002400386650b4501c661280731816025c1eb807116c5025e61280731816009caa886f10676001c56b4073984a01cc56b8007011e308c04d809f16c501ce61280a701360f140398c01004e1fc404b82570a5a5234a668b6311e208ac03d83d9103a042c5ee80dd0c122fca053c0731802309401387f104ae14b4a46806d0342308cb418b6280e7033c5b18073014e033c5b1808f15ae309401383cb085d01ce0678b63011e2b5c612874f184601cc2978c0b0796330a067cc2507a205e461287f1274e027c56b80071845029e3bd8c0a813f009c129806c8137308c013809716c6094c1ec83d120862f7460086d712462fca04bc263078a5334039cc230842309c3f8808f15ae5234478890b0a5a1a9a038c08f012e2b5a02ed11d1dd6445202dc1b300b601740fe404da21a3d2480d91170a4644da01ac4091a7100ce28482790a2500a617982fc804b06940fc922c801300cc15980a7009a0984012807100520024039802708ce02ac0208fb90c9a15d40e6819b20ee3e1c0f5803480e70e3c0394009801200a6039804d014e00a42ef400980660134004883f013e009401383d300e20acc13581cd0135027e03980070022179c2c080f0813701c4026802704c20024053907109263c52004c02700e601c4012804d04c2029c34580330d120acc00380110dde1c24380839903fe03fc34c809b00123c5483b8fff0cae135c2ba846b053222bc3c4882b090e41cc1c7812f019e41a2004c6ef056600cc345804d04c20094038807307321a2400380110e021c240ff809b0d320b3c01380a714660024427856507f2240cb3f84d70f12144204dc699004e14cc83a91450d6228cc898884f0982240c17385110f12121a039c071004a013413080a700660acc003802700e602ac29991451dc2407c0ec84c107a605a4a79913080e7009c0388025009a098405380330566001c04d807301ee002480f843f0052097c04f40099466214c456803b004e07340048351022a1b9207bc027056614ec326840a80e7026c0138033004a01c4026826105660f4c039840b0a7501ce0268025004e00cc1e9809b00e20acc02180730399026e0138033000e00440128071009a0984053868b0d121bbc78a907720f200bc18286990d361a74328906f20b2026c49b86e1016e1c2417485d3176d027e2c185b6811b001c103407180e2052c012804d04c2029c34580330566001c0138471020a035488d906b223a3d0c0f484250cb20234b0591090336538415f8853223220a4243901f00050236835865903d23d0c88d814b004619fc88a84c5011a121c1c3826b229e03f2046d06b0cb207a488d911f203e1e2c1be838480e301341308033000e009c23881051dc2405a021c04d04c2001c014825f01190096019804d04c20094003956508e100960038033009a0984012858b00860186ab28466808701c402180250b1215f42b2804d04c2029c01982b3004e00ec14e91f51096214c42888cd105222b40c7806109ea075c04f9125091e3d2a04fc7110a8e3ac490d85b91bc5018601d846b013e03dc26086e51e9e450423b806081ef3d1c897848f00c1027e8a49423226901c60218033009a098401285890afa162c2b280a7004e03fc83590771ffe41e4839812f00e241bc2609423114e233400f85950b6a06540e7407182ce027a021c02700850186388812f08f5010e02680a71e8a00cc026883f004a162400380430ff6192c90792b9075e1c6c03040438d1200cc026802504c2029c345804300e221dc2da83ef004501c69ba80f701f201c427f820c80e3001c008966100e20c8418a40718a0a544c0038d9906ee01c426488e481fb3b743ae906a81f3001c2be858b00220c8409940f7800e15f4a8993750dbe483c3ff85ab0c1e02ce302968d2cf2099c2e581c080871a24019804d26ea001c95588ff041a4ae4a7c843d00c1009602680330d12001c012818f2572018405987fb0886010c21e40b3831e20fc2db85ad0c26182c1ed838104ea170c013871a804b03e42d6868b00661a2400380110dbe03dc38480b303860d7c2d08025097a109430540f98d161a2400380110efa230430540f78dbe16b42db883f2a26483c31d87fb0c26182c127859b0b86258a078c68b000e004415e87fb29b5) (q (ReplayFast.packedGroup 6 0x9dc094804b009a157c2cf805b16f2516411892e1078a4b440e5405b86fa0b0a026c02d003e15fc7a2404b8cf6166ca3a86510ac65a44252810e8087007c7a4802b001e209c01c907102a604b4880802d0086166c2af857f0afa445c03f91390cc249c489d82850591010e00f86651e89003e01c802d008644f42c0871f004a19bc6c986950e92003c06781812441010e8388851003e00b43ef82850a060d247a24039805a293c016801f1e8a199c1a486c7004651d2016c043005a44f42c8858d2036039c033402d8086007c025804d20e200b42c7901b0fbe0acc2818284805b013402591370e221cbc021802d0072406a016c58b2272007c7a4907104fe443488b802d1466006c142822d2275013639794d70072021a025c04d29ae013442581270e5e44dc01c804b2035013642988ad0e5e010c2b2801f1e9241c4016865d009a445c01c846b2036162c1de964d03a5013632e801f1e9200b4428890510a620a442588cd226e1c4402185650b1e161c80d8d8f2271010e89b801f1e92016c89e871100de41c4016865d0086406c0978571009a212c4298851119a20a4482854702aa49b42dc81e90bda1e243089138809b010c80d806f20e2016c89e801f0fbe0acc14285030071010e00f8f4900de41c4016805b227a44dc8f791170ada010c8808135009a42ec142853d07ba212c1cf88cd221a5484a64404d803e44dc02d913d00de47bc0219101009a06d42db404da22e15b48388f49221a09fc7a2884b06ba21da021d13700b644f48f791170ada01bc00f80930cfa010c026823706fe0b0a026c27723de10f418186610d4a19443928729047a492a021c13b23de007c0228f45009a01acac8828300864d94375964e812744f48f791170ada41c400f8f49050a0dfc886823700460b841518c850d6e0fa489d404b87224434025927507120b44880828f217501be0378087872a406a037c05b0ce200e202dc05b263e445a02dc45f004b007c0738f44803f38ac012801f2035009604481b3007e024c3af81b30a86021c16e9071007e005c0ba842500b644e41599117004a07342b38573001244dc037913c810f016c0d985430aca163c88b802505ba150c15983ba804b00941de405b8b16016a03fd11700fe08dc00e83490e1e198401182e128e901fe38782c2803b0ee400e83d2809b445c081866122763d2433d80cf227a41c401d946f2b220d2488682c3226e01342b687110546006c11b878922720ee421e858b042618442538d9c80cf007c7a24039a26e007c03380af0cc244ec7a2913d0716445c00f8039056601fa01cd13d20e2445c2b78039046e1afc758407fa0e215bc0978f49050a01fc9388877039e44042ca8086815f007c0818f4480cf052c02690711e8a199c081401f8296007c89b8067227a445c2b7812f011200e409980af0a8609f40ca81b9052a073c2dc84b303a60c0c100845a815f445c89e865b226e15bc044814b0566002416e8237015e41c489c962302ae48c40f48195245a10f2033c0890022445c000835b0d2a0acc16e806703da0f4a00fc01f0cc6033c33b8679084e121a00fd215037a007c15982a70da219f40a6887c803f41c488b913d0af206f4886870f2246052c519801f039a212c31a863f0c8219f442b90bb02ce2084880839d028e38cc1aa84190d9e052200fd071222e28cc42988ad1052212c466910d019e44f490f8579003e448c0bc9137028a06547568129025a4404395814d07a607c41dc4145a22e41c488680cf227a28cc42588cd003e448c0bc913710a622b490f88570112052c0a2854309fa42ec0b7800910421cac1ce83550d9a53dc21e41799466214c456921f0af22144482884b10ae022432f96230eb2055c0f4819507a248b40a68145104205fa00fd6850e1e165400f913682df00dc16b90ba81f300dc85d9101025a0acc7a4819b01f241c4004867d02de445c32f94cf0af21bf489e416f878a03e40b4c0090cca570a07cc03705a242ea01bd101078a04b41598287073e00dc7a493cb05c20024015819b01f2208c0a985650ce256fa01bd101073e04b415982dd20e200dc1ee913d08e6059e1cf91171466212c42b8127104239bc891870f226d05363308096829310f499f871a828b0b5c2a14137893e10ea08fc25319c50036987866523ca535c006813d023e1c2409b81398486025a08fc11f027218040a1c32f0a7d04e633280970e12090c8f2813d001a535c9878137a85a4d4a08fd4d70cca530cae14119aa2a1f7a058d31f014f08ec08f80270b0e163c2bf858d020a1b7ca288507046603d405885d70fa25a2c11985d70fa24814987822b042e08e400381051c5647ac00493652432029c1e2877b02321b9c054852507520bfc086874d04a9046608c8521056a01f417f40b1820a047c36f850712c602c4099c63f0c6e025a08fd1c1261e15fc2c3810504763014b2c87d90f961f4c71591eb023e00342eb83c0815f44dc89e9071015e406a08ad61f1275032e0658189028504362968b38820b1994081c67b012d03fe21286cc81fb26cc19a40978d2600243464015812e005207cc857024e5394a1940f787ea03fc264846704f614ea077d4710895039e33d80cf8dfa00249a2409b8aca026c1d840b9a5221bd2053c6e923de008a04fc52b074d026e2cd85ac812f320c1eb84a8802b) (ReplayFast.packedGroup 6 0x41c0628d2881a7510401383c500ad02e61b1817d279902c698780228157470400740618476005a017c667071602e200dc01b071e050a00dc38f001a001c09981bd01a6039c0ce801b065202c421683590239006e1c58007001a1c14013801b005e04cc0de80d301ce067438080912c32068c20080f50a7602ac1c6806100a215e427d80f7032a276207acee12aca19fc80f907502ee0a5c0e6402f88e2559488d401b826606f400680d301ce06740138705000e0e2c2ee80b12c32100400d906b21fa11c488f911d048a1c4c7708119202d006e0de800d01a6039c099819d0bba02c40d180270e0a1bbc1c5802f0dca075c00d83048163002418c8709001a1c040038133065210b41ac84470b6e16d41f98267016215241d9842508321e1c0e1402f805e00ec78a40e78e0a0e2c0b18160803718c400d40d38716034c3829353037a003407381610d9219ec0c140e78e0a1e52069c009004e1c140068007071604cc0de819d27b624dc750835901be04dc02040b1871a0e3c2c940af8f920aba054c0890a7d029e00481d0803f007c42d409384ca0c72042c02704e101fe2e7869480d30dd41d14067849a1cda024c27302b1011634a8703074500ae29081dc803301a401580070032108484a40198a42009c015808f000e14ac5df80690092019c2ee80191a060f240ae802b000e148429585dd00ce012403480191a06186c490808f000e2efc0508d64803314842958779000e2a1411d80ed0a1601fc6ad85490eb659f40c885d7100a16a497e8019044e129424084350e7e164c01f80450e8901fe2908027011e001c2958bbf12223592034c0690056001c295852116ed01a60158007150a012411d80ed00ce177428581db04ba01fc25380692cb21f4c28d8093010a0492034c23b0a161774033802b01da01fc12e81db00d2129c0038a85014e0f0a03fd1f70fa64d82024c02b000e019c11d850b0092076c03f965909de129c542825d00d2177404780a70b5d024e1a68092814f103c076818b0662024a03fc5dd00ce00ac02481db011e1f4c9ae807f0aaa16ba049c25d06ce59da03fc25d047603b40a0840e8093148401580070a563202015c0670476177428591c1009201fc1b485f30bde00aa03fc7790dbe501c03f84a50022060439f407f8ff60a043db40498a5a148403380a9238208ec2ee850b168217c459b804902e20094008807f004e029c0ed86df0022141c049822b0a69029e33d808681271b7c283822b01ea085c1b68f44810f53b443b802280ff076c36f863b0a924de42ea87d1094e5a2c0af847f0efa198c08281c48093187430d850b047647040548067168217c459b841f164a009c1e28445113a20c4024822b04b65984025800915d604dc0bd819f021a052c00c838f038a4de2024d1c10092002457540498a16177411d91c10dbe02a403381db168217c459b802705660e341c7830d2c9e034c14580491e8a164c2cd83c280cf01fc033852d000e092203fc087000e1484295807f1abd021e290852d167601fe2f2802a80cf1484295929c80b703140648ade809b013402d845119262fa403f8c8f000e2bcc03381bb278608844a588ec80ff016c649804d17d2009c34b8c7a80b701345f4805b0bee31ea02dc07f00b60c1c647804d17d2093404388f70c45021e4518f57082e31ba03fcc6100b6323c0268be905f631ea02dc00715e631ec294804d17d217dc0608027049a016c9e4810880b701345f48221283901360268c6f004e016c579842500fe324a02dc04d18de009c02d8425192652149a3404d98f610542118c6119261dc43f586bf0bea52cc49988f3010e2bcc047805b16fa094c026408784ae14a49b4407f92a231ea037c5f51865019e02d8af30a5231ea02dc007191e149c63d404d8fd63c22025c05b004e012c8428bae809701345e1804b177e016c032841f00e1019612685f90d720cac3e0936680b7012c2958bbe80a710dc090404d88422ebc02583e1177d012e0258007158e108420f8413178601c419c8ba880972ebc0048007158e009c5e09523085d010e28580b0804b009c006931f08da029c0124039800e03fa01bc53f001d00b635286cf0d961eac140402b884a01c200fc3eb0d01007662682ab0a0d006628580a6802f009c007c01f001e005c8f78f44802f00b400780250afa166c6ca85c7256619049ba94cb00ca0e940fe400f805a0074527802d004a15f480d800f003e006488680f9002e157a00ec01f005a00942be901b001e006488680f90abe166c7a2801f001e05a400cc019203600ac8388025001e0acc016801f222e00245198853115a0e3c89e921f1e8a48c400e402b85b6003a012c0250056406c00782d105b642ec8868383006d009601c913d004a00e489e802d0b024c7a01cc0390033006401640398056406c89c8577001e0acc00f823707a63d1433081028057003c00f8009072a00ac89e86630726570a015c39523de445c01685832272007c2b9802b036a16cc00bc59b1e89003e00f802d001e159400b931f1e89005e2cd94cb002e0c64958402b805a007c03f8f44801f007c007901b23de00b47a283192565003e016800f032a0bc400f8f49001e066c886838b003e3d24007802d1e8a15fc9d1850302420a14029400f808600b400f8f490056003c41380390296054c09691010e56))) (q (ReplayFast.packedGroup 6 0x142c02e804d2b5e42144768c151072219445f89150bf2019ca14876d0a16349c0c780c9017a139424e84e709c6128c519409b8a16026c9a385f9014717d4038409b800e30bc1fe8d6680bb001c8428d4680b3142c842404d8a16023c0038b6705d62ed2001c01b000500e6003809300430e3c02c4003884a18540138039084a008412e81e9001a0224026841901c64d4c14f8395072e04c40cd82bb223a030c001404d883e00e402e804c8007001c07d8003104a209c40b885127d628cc860816b20ed0176013800d0112023c04d8419041e0854952825100ba012a026c0cd0222009c20f8039004209740f4800d0112023c07d809b1e9e4474107959b042a40841289145009603cc1a8804d104a2afcb338817269e032c9f581d505a2430204dc027084a022a01cc41f004e109401c808b221d008600d80270042142c0038039084a107c887805701d1022e2858007018d020e047800710ce351c09f8d3e80e70874108406983ee49640ea4045804e4422018c13305f100061c78001072e198c05495c28003033c33e8000805300a433e814d00d100a6014800900621fec022870a806300c40048007084a4c3c0598009000e4d8c018930f0052511411740018002180401140318062022c034c02700521fec003920f2572003a018c7fb00d200a43fd870b107e544c00481390cca01cc011877b2916009c21e826908ad00a6046802900360024003800d004609f40998705083648542ec4029800e109406a800925c2199c38293530e0a19f4067841b00361084004802725c2199c006813305fa020c95291c9005200c405180df244a0e6c43b83a5068d00c600d84210012009c97086670cfa033c0068133084a1c14380850b000e0bf404192a5239200a405780a301be0ed41fb8267074a063c13880331f72119c02083ad0692026c16280308167116c01140ad85ca52ac94081c70f72126a045c0450012022c013813d0155022e05686690116063c076808f08de053cb1e8a750a1102b604583e7011e011416c80592922045c3668081063e1ed41c68a188117022c02280f100b1022e1258045011600e499e801702b617ac27740a58b6a0414ac64091814a082c6eb8027011e150c00383e8805700ac00383e480f31c0c0344063815a018c6a9852b004e03ec01b4063801231d46aa806300f2001c59b807d004e1fc412b87510c4e036c06e88ef11ee0d1442e88a324163b6c1438d2105961dec1ec804a80f3018c003836880c7354c63a8079011e2cdc0318d2101221922031cc751aa601e4af88c7500c6354c07a8079011e02ca03ccd55009601e4056c0ad166d03d6031852b1aa5018e6aa8027000e1ffc59b8d21012210ba00ec1b70552018c00e40f38aea000a078c00903d9017602e844c8177009c21e40a98112470401380a9001d01761a8805c8127024c8e080b38a7e005a049c0b318da03cc0498c41090a03c45f382470176324463c804d0192104c4af8c5e81e703c45f380bb192202cc636850b278623b441c8c79250228fa078c0bb192202cc6368485082a317c3b880f10a16094c9b48c7881e30b0405dc0b3084231b2059c02707ca4212048cc7507aa3552030c06101761b840488009000e03cca08932328a214140b6863b022602dc177862d019e544c303838d0b6e0d2405985928177002405d83f306fa009c007823b01ce138205dc7ff088e018436f920f062202ec11e81f512c616d42e6968a81cf0024069cc4d014d02ee33c814c817352ac69340a1811e001c5c88cbb07ae339a04fd40f28c501de31f8e72809b013421285f5013e013420f8af50a5201da04fc0070bea3244293808f16fe001c64887f52b5e23c448580270d1e1bda03bc027052101362f085dd0bee0c94187877900ee2d64129809f009a1fc41a78be70a4e0e9c47788b3124202ec05c811f0142135c5f18bd7092a152469a40bb87ae10845ed409f96b2027c0038acf004e0a8406a800700f60264779409f8d6a2d641298be70a4e027c05cc8f112162f9c01386f680ef0c3c2fb808f159e095c02687f101761ad405c8be7013e55cc47886d50b56242c03b8bde8173023c05d82a1004e177419285f7061e2b3c294804d0fe2095c0f086270172088c47785410a92236ca4c8be281771774192830f0ef20d3c34a40b9900a0824a5392fd011a009c15085d326461d9c7d24077959e2f9c29f94ad01e62f5201dc41907de009c1f183c5011e034c01d807700ae009c3f99243113a248428b850b0fe6009c5858ae52626096428a8899161e285c44681f30f7e1f0c57b93ad05ca08841a040778076009c1e286f08077034c1f183ef07da0f1404780e7007601dc624807d161901de04780e702ca1d3c0788ae9163625cc03b87f12b0e425c10d8219124a247448f88f311022234432861f01720eac9e685dd05720d942128b330e621dc4b1b83ff01760a3435e831a81e31d3c65340e78a1611f40f98425296a1d3c073852d15d20a2457d40e78a5a2c6c57d84af166500ee06983ef004e0f8c1f683c5011e1fc40738ae916362c344b9874f212e561c492891d124e086c10c88971102223443093cd0756126405c82cd06ca197c01d828d011e10949df8b3281cf009c01a80c518c60cb467a40d387de0fb4047804d01a62cc403e852d01ce2074478948d084a03c2073c0271662) (q (ReplayFast.packedGroup 6 0x13436f87ff084200ec000802700c2011c00680ef0ef601d402b8229002226ec1db81c30b6a1bd42db8405251a00b40e2803901be00c4779403bab2a009c001877b0b6900b601d83df1d7a0acc2a18047005a05ac161404780d2034c026403b87be104c030875b0566011c2a1818f008a10843ff80750386009c00885b7014a01fc017928d2c3e13d406f8031008100d601280228033006429680271a52012c0278c6300fa0cb401a803b19ea019402e8070809f009c0048002807700642968d3911e2207412b80270216037465887f11cea347c01d8d2680970064694852d1a7223c440e88ef11b61fc412b80270096015403d805904de39d41e2810101b6037468f8cb10c1218cc37580472a7e013a02ac04b0032095c01380550a5a34a4a9180588077125c23b803a80cb030400c402f80ca00ba00ac079002901a603c860680ab08fc00c400782ca001a00fc05500e2030400f406180f2017e01380028077011ca284037a8ba4d9200ac38d001216648f780230cfa005404b8667006e02ec01881232a46181c073804c806f00fc2db8015801216648f781b5034e06bc011804d0856029c073806b094200ea007c0270036003c00a823a8007000c01b405b8006017a02ac00300b5001e00385c8808b000c02a403f80063a5a01dc007067d00e600182a08063000c09b402d80064702015c00301a100860018266803f000c59f401980062c9200ac011083e1064a058003002a3684055401580760182008c00301a9001e008800380060224010868080070054016801f0112000c003826500d1001e013803f000e006484a4015804a005200fc02d0112001c01f80fb003e19940cc95710d221cb42d3401f80620244013803f011200ac00f86c300da133401c4031807e08ec04480071b7600c43328027221201147a0406da21241ac1628f42805700ac01f4031800e0544a3a803080cf02341634065804e0014044803680bf016c15080c501920f5456a405d87c6014a02cd5b111e2207404f4053830a00146694037a38200da023c0030a7d00c60018620805b00b40448003024210940238081267a13bc02e402d8112000c090802d00a600c41cb80d70112000c57f82c707ea0e541c18089007e0384987802700be01940228f071e9e016479f4065811203ec87e8f432172405c096916f10324faa02fc0891ea2447c022c493007d00c61c58031261e011401f8089004e0daa029c02d0112000c1328052805b0174001866d0a3200b4277405d847600fa01cc08f080600560138003001e001c34a83750112000c6a680ed2cae00543338039011202740954059899a176a01fc003002d001602b8195000e01e400492151c5609f4002813300b2017c33e8095019e00fc013935308e2119c29d82fd0af203da02cc0050266001c004827d242a01e402680b526a5015e00380090131013611d818f002d00e6001812102663a8200cc019259500c6001824a802b1bac07240038d0200540138003011e01645b8850b006200e402b806d197a193c6944039802a00e41f3804d010203ac14d833502660b54978841b1eaa3ee2018c059000e142c013801500ae35143f88003182a013469394ab00c9005601380590006142c003801500ba42146a28d13182a1fc405c40158006023c02c805d00620a6c2bd80150fea52ac05f4031807200c402ec41b009900e60268081269e009c02e80390a16015c001808f00b22dc40368653197900e6013805d01120acc01c90d5009a02049a780590a16001c02b8cbb05ca019620d8d1280bb009c0268081269e0164001850b000e0174050841b210a305468980ad1a4d01760268081269e0164001808f00ba106c0328b8319460f5c65640658a161fd428e8bf1295632c202ec003011e016428586d7004e2dc495f4059884201360268059003d0136285805d0006016403393c311de20c403285f906ae001c013804d01264d6467d850b278623b443285f906ae01940478b71000e349c074831726d2020c171876902e5019e0478b71004e142c0038067182a1ae403891631279019e28580a3268d017602c80270006142c047805d00ce022c0378b6b06863062045c0070136351a037c00300ba023c5b88027000e17fc285862711e223dc48588a31eae03a437b4067804e001c0498beb18e2107463e405d80b2009c001850b000e0ccc02e809317d63114126868f0d41017619980030a16023c003805d185e2dac5fe82530ca50176199808f000e01740548bd080bb0ccc02e83330006104c033405d8a16093400383230c4e23c4485805d0dae33ac1ec806c80bb142c28686fb1ad10166013805907d6104c1998003011e0174033808b16d62ff4129806e8117000c199841300ce0facab487e5011632bc36b850d1a3502a60478b950dae1434025408b849a01bca558ccc80df1b5c28592be80cf001c6178ce91a3a02b46b3405d8a16023c003805d00de2d9c0338baa80df142c003825300de30243b8936900e101be044850b000e019c03780c90d7e1b3456686b302960942033c0670d7501be0038d1880cf4f0c47688390bf2479c185889480bb142c04780650d8a094c02e87c100de01c202ec50b0822243c47982532b62509c1954059804e000c045805d00b2001c2ff808f16e2142c1d491630c49017600385ff0116000c0478b710566) (ReplayFast.packedGroup 4 0x9c00180790016001c000838b00360134b308505026610c2000c005006a001c03c8001037e0102000c00f0016001401a8009009a01140198009001a00c4002800d006a21dc007804d0016002419b80530a1600b40128001005206fc2d58349010a018c3098072801b002c003807902360034007c00b0012003c215804c801f005c00280430045002e004802f000e01e49a9800f001647ec2de92a5126e10a427f806903ca0d6436481c108320082007c0050016001c0048015001e02dc8fd85bd254a24dc082867b00460144043801d06f24892005c00b001200bc007c00700f24d4a005c00b000e002403c801b005e3ee2005c00b23f64a9421481e509f253cc2098009000a0f140038115074a003c2459650801f00e402d801f07aa0062005c02729e600140038ef31f7a123c0068fba800f0024003803d06f612d2003c00f002600dc01f92c5000e011c00840078026002401b803f0dd21b849db920b000e002ca4780490021001e003802a8027004c98780230cfa00dc00492e10266033c333807905ea00fc360401380261b8a01bc5b7001200ec0d892c5008e4c3c01b8022808f0024029825b074202c201dc6e1276e1dec046800901fa26cc992829300760364a5d806700ee0bf201dc6e1276e0c9a016c02d13461dec02f402d80be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39714 : (runProg 6 (evenMask 217) (s39714,get4 s39714 0) p39714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h48 h86 h88 h90 h94 h100 h102 h108 h112 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3316 u112 112) u124 124),Z7043,(R u1 Z3 1)⟩,⟨Z706,Z4318,Z706,Z706⟩,⟨(R u94 Z1478 94),(R Z5118 u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2368,Z6174,Z2368,Z2368⟩⟩,⟨⟨Z162,Z3572,Z7236,Z162⟩,⟨(R u90 Z904 90),(R Z4600 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1809,(R Z5290 u124 124),Z1809,Z1809⟩,⟨(R u113 Z2633 113),Z6454,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z372,Z3774,(R Z7494 u88 88),Z372⟩,⟨(R u22 Z1077 22),Z4806,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2024,(R Z5620 u102 102),Z2024,Z2024⟩,⟨(R u116 Z2891 116),Z6731,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z539 79),Z4028,Z7750,(R u79 Z539 79)⟩,⟨(R u90 Z1318 90),Z4953,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2165 108),(R Z5974 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3164 127),Z6899,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,(R Z7093 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z732 15),Z4358,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5160 u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z6226,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩⟩,⟨⟨(R u1 Z206 1),Z3618,Z7279,(R u1 Z206 1)⟩,⟨Z951,Z4672,Z951,Z951⟩,⟨Z1896,Z5442,Z1896,Z1896⟩,⟨(R u113 Z2727 113),Z6546,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3860,(R Z7531 u88 88),(R Z402 u88 88)⟩,⟨Z1136,(R Z4847 u124 124),Z1136,Z1136⟩,⟨(R u48 (R u36 Z2041 36) 48),(R Z5718 u102 102),(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨(R u113 Z2947 113),Z6762,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z590 u44 44),Z4076,Z7801,(R Z590 u44 44)⟩,⟨Z1344,Z4988,Z1344,Z1344⟩,⟨(R u108 Z2223 108),Z6022,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u94 Z3213 94),Z6925,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z7151,(R u65 Z64 65)⟩,⟨(R u79 Z755 79),(R Z4462 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1629 u30 30),Z5219,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2531 113),Z6334,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3675,(R Z7318 u88 88),(R u22 Z261 22)⟩,⟨Z981,Z4738,Z981,Z981⟩,⟨Z1930,(R Z5473 u102 102),Z1930,Z1930⟩,⟨Z2774,Z6596,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R Z7555 u88 88),(R u65 Z447 65)⟩,⟨Z1187,(R Z4875 u102 102),Z1187,Z1187⟩,⟨Z2083,(R Z5745 u124 124),Z2083,Z2083⟩,⟨(R u90 Z3001 90),(R Z6794 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,⟨Z1392,(R (R Z5027 u102 102) u124 124),Z1392,Z1392⟩,⟨(R Z2319 u47 47),Z6068,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3238 63),(R Z6952 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3515,Z7195,(R u65 Z118 65)⟩,⟨(R u79 Z789 79),(R Z4518 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u36 Z1723 36),(R Z5256 u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6386 u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u15 Z314 15),Z3733,(R Z7410 u88 88),(R u15 Z314 15)⟩,⟨(R Z1017 u88 88),Z4767,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1946,Z5500,Z1946,Z1946⟩,⟨(R u127 Z2841 127),Z6670,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3990,Z7658,(R u90 Z495 90)⟩,⟨Z1235,Z4910,Z1235,Z1235⟩,⟨Z2134,(R (R Z5809 u102 102) u124 124),Z2134,Z2134⟩,⟨(R Z3094 u44 44),Z6828,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4186,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1422 90),Z5066,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u48 Z2350 48),Z6118,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3261 127),Z7002,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,(R Z7054 u88 88),(R u1 Z18 1)⟩,⟨Z710,Z4326,Z710,Z710⟩,⟨(R u94 Z1482 94),Z5135,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2393,Z6186,Z2393,Z2393⟩⟩,⟨⟨Z178,Z3582,Z7251,Z178⟩,⟨Z922,(R (R Z4616 u102 102) u124 124),Z922,Z922⟩,⟨(R Z1815 u100 100),Z5297,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2680 116),Z6462,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z377,Z3827,(R Z7502 u88 88),Z377⟩,⟨(R u22 Z1083 22),Z4812,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2029,(R Z5636 u124 124),Z2029,Z2029⟩,⟨(R u116 Z2902 116),Z6735,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4042 u124 124),Z7757,(R u79 Z550 79)⟩,⟨(R u90 Z1322 90),Z4958,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2174 108),Z5984,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3177,Z6904,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,Z7111,(R u1 Z36 1)⟩,⟨(R u79 Z743 79),Z4366,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,Z5169,Z1553,Z1553⟩,⟨(R u49 Z2509 49),(R Z6238 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3635,Z7289,(R u65 Z225 65)⟩,⟨Z964,Z4692,Z964,Z964⟩,⟨Z1913,Z5447,Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z6562,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z406,Z3866,(R Z7537 u88 88),Z406⟩,⟨Z1167,Z4852,Z1167,Z1167⟩,⟨(R u48 Z2045 48),(R (R Z5723 u102 102) u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2956 113),Z6767,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4088 u102 102),Z7813,(R u108 Z600 108)⟩,⟨Z1364,(R Z4993 u102 102),Z1364,Z1364⟩,⟨Z2241,Z6032,Z2241,Z2241⟩,⟨Z3217,Z6934,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,Z7169,(R u65 Z68 65)⟩,⟨(R u15 Z760 15),Z4470,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u94 Z1645 94),Z5236,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2535 113),(R Z6350 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3684,Z7356,(R u22 Z267 22)⟩,⟨(R Z994 u52 52),Z4748,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1934,(R Z5478 u102 102),Z1934,Z1934⟩,⟨(R Z2801 u86 86),Z6608,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z455,Z3915,(R Z7566 u88 88),Z455⟩,⟨Z1192,Z4884,Z1192,Z1192⟩,⟨Z2110,(R Z5752 u124 124),Z2110,Z2110⟩,⟨(R Z3012 u124 124),(R Z6799 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4142,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1400,Z5048,Z1400,Z1400⟩,⟨Z2329,Z6078,Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z6958 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R Z7203 u88 88),(R u65 Z129 65)⟩,⟨Z811,Z4528,Z811,Z811⟩,⟨Z1730,Z5262,Z1730,Z1730⟩,⟨(R u113 Z2572 113),(R Z6398 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3756,Z7427,(R u79 Z331 79)⟩,⟨(R u22 Z1027 22),Z4773,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1978,Z5507,Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6698,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4001,Z7671,(R u90 Z499 90)⟩,⟨(R Z1257 u26 26),(R Z4919 u124 124),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2142,(R (R Z5816 u102 102) u124 124),Z2142,Z2142⟩,⟨Z3124,Z6855,Z3124,Z3124⟩⟩,⟨⟨Z671,Z4206,Z671,Z671⟩,⟨Z1428,(R Z5071 u124 124),Z1428,Z1428⟩,⟨Z2356,Z6132,Z2356,Z2356⟩,⟨(R u63 Z3266 63),Z7012,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R Z7068 u88 88),(R u65 Z22 65)⟩,⟨Z715,Z4338,Z715,Z715⟩,⟨Z1499,Z5142,Z1499,Z1499⟩,⟨(R Z2399 u102 102),Z6200,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z188,Z3593,Z7257,Z188⟩,⟨Z935,Z4628,Z935,Z935⟩,⟨(R u36 Z1825 36),Z5311,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6478,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z383,Z3832,(R Z7511 u88 88),Z383⟩,⟨(R u22 Z1092 22),Z4831,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2033,Z5658,Z2033,Z2033⟩,⟨(R u49 Z2920 49),Z6748,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4052,Z7768,(R u79 Z557 79)⟩,⟨(R u90 Z1328 90),Z4963,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2178 108),Z5996,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3200 u30 30),Z6909,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,Z7131,(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4426,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5192 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6286,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3652,Z7295,(R u65 Z233 65)⟩,⟨Z969,Z4708,Z969,Z969⟩,⟨(R Z1920 u102 102),(R Z5455 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6570,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3875,(R Z7542 u88 88),(R u1 Z420 1)⟩,⟨(R Z1177 u88 88),(R Z4857 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u48 Z2050 48),Z5731,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2966,Z6778,Z2966,Z2966⟩⟩,⟨⟨Z605,Z4104,Z7828,Z605⟩,⟨Z1375,Z5004,Z1375,Z1375⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z6042,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨(R u94 Z3221 94),Z6942,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨Z87,Z3493,Z7178,Z87⟩,⟨(R u15 Z764 15),Z4484,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5245 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6366 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3704,Z7394,(R Z295 u102 102)⟩,⟨(R u116 Z1000 116),Z4753,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1938,Z5483,Z1938,Z1938⟩,⟨(R (R Z2805 u86 86) u102 102),Z6630,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z482 u26 26),Z3955,Z7621,(R Z482 u26 26)⟩,⟨(R u22 Z1196 22),Z4897,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2116,(R Z5797 u102 102),Z2116,Z2116⟩,⟨(R u63 Z3037 63),(R Z6805 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4154 u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1404,Z5055,Z1404,Z1404⟩,⟨Z2340,Z6098,Z2340,Z2340⟩,⟨(R u127 Z3253 127),Z6974,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3542,(R Z7208 u88 88),(R u36 Z150 36)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4542,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5267,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2577 113),Z6416,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3761,Z7454,(R u79 Z341 79)⟩,⟨Z1063,Z4781,Z1063,Z1063⟩,⟨(R Z2001 u47 47),Z5593,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2874,Z6716,Z2874,Z2874⟩⟩,⟨⟨(R u90 Z504 90),Z4006,Z7684,(R u90 Z504 90)⟩,⟨(R u90 Z1264 90),Z4925,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2146,Z5954,Z2146,Z2146⟩,⟨(R u63 Z3128 63),Z6867,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4224,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1437,Z5091,Z1437,Z1437⟩,⟨(R u48 Z2360 48),Z6144,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7020,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R Z7086 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z726 15),Z4346,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5147,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6210,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z192 u100 100),Z3614,Z7270,(R Z192 u100 100)⟩,⟨Z941,Z4648,Z941,Z941⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5434 u102 102),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2700,Z6536,Z2700,Z2700⟩⟩,⟨⟨Z394,Z3849,(R Z7525 u88 88),Z394⟩,⟨(R (R u22 Z1101 22) u30 30),Z4837,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u36 Z2037 36),(R Z5677 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2932 49),Z6754,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z577,Z4064,Z7783,Z577⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4980,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6006,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3209,Z6915,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,Z7144,(R u1 Z44 1)⟩,⟨(R u79 Z751 79),Z4448,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5213 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6302,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z244,Z3661,(R Z7310 u88 88),Z244⟩,⟨Z973,(R Z4732 u124 124),Z973,Z973⟩,⟨Z1926,Z5459,Z1926,Z1926⟩,⟨(R u22 Z2768 22),Z6580,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R Z7548 u88 88),(R u65 Z437 65)⟩,⟨(R u22 Z1183 22),(R Z4870 u102 102),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5738,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2989 u26 26),Z6789,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u108 Z609 108),Z4118,Z7851,(R u108 Z609 108)⟩,⟨Z1387,Z5011,Z1387,Z1387⟩,⟨Z2295,Z6054,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z6947 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R Z7188 u88 88),(R u1 Z104 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4504,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5250,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6374 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3718,(R Z7402 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1010,Z4760,Z1010,Z1010⟩,⟨Z1942,Z5491,Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z6658,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z486,Z3976,Z7646,Z486⟩,⟨Z1200,Z4904,Z1200,Z1200⟩,⟨Z2125,(R Z5802 u102 102),Z2125,Z2125⟩,⟨(R u127 Z3062 127),Z6819,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4168,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1414,Z5061,Z1414,Z1414⟩,⟨Z2345,Z6110,Z2345,Z2345⟩,⟨(R u127 Z3257 127),Z6994,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z158,Z3555,(R Z7214 u88 88),Z158⟩,⟨Z864,Z4550,Z864,Z864⟩,⟨(R u36 Z1770 36),(R Z5282 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6434,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z349,Z3765,Z7488,Z349⟩,⟨(R Z1071 u86 86),Z4801,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2007,Z5603,Z2007,Z2007⟩,⟨Z2883,Z6725,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z518 15),(R Z4016 u102 102),Z7744,(R u15 Z518 15)⟩,⟨Z1273,Z4930,Z1273,Z1273⟩,⟨Z2156,Z5962,Z2156,Z2156⟩,⟨(R u127 Z3153 127),Z6880,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z702,Z4244,Z702,Z702⟩,⟨(R Z1468 u30 30),Z5099,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u48 Z2364 48),Z6162,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7032,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7047,(R u1 Z5 1)⟩,⟨(R u94 Z707 94),Z4320,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1479 94),(R Z5125 u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2380,(R Z6178 u88 88),Z2380,Z2380⟩⟩,⟨⟨Z172,Z3575,Z7248,Z172⟩,⟨(R u90 Z905 90),(R Z4604 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1812 u100 100),Z5291,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),Z6456,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z374,Z3813,(R Z7495 u88 88),Z374⟩,⟨(R u22 Z1079 22),Z4808,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2025,(R Z5622 u102 102),Z2025,Z2025⟩,⟨(R u116 Z2896 116),Z6732,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z543 79),Z4030,Z7752,(R u79 Z543 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4954,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2166 108),(R Z5976 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3165 127),Z6901,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R Z7094 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z735 15),Z4360,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u94 Z1542 94),(R Z5162 u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6228,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩⟩,⟨⟨(R u1 Z207 1),Z3619,Z7281,(R u1 Z207 1)⟩,⟨Z952,Z4676,Z952,Z952⟩,⟨Z1897,Z5443,Z1897,Z1897⟩,⟨(R u113 Z2731 113),Z6548,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3861,(R Z7532 u88 88),(R Z403 u88 88)⟩,⟨Z1150,Z4848,Z1150,Z1150⟩,⟨(R u36 Z2042 36),(R Z5719 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2952 113),Z6763,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z591 u44 44),Z4078,Z7804,(R Z591 u44 44)⟩,⟨Z1349,(R Z4989 u124 124),Z1349,Z1349⟩,⟨(R u108 Z2224 108),Z6026,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3214,Z6930,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,Z7159,(R u65 Z65 65)⟩,⟨(R u79 Z757 79),(R Z4464 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1630 u30 30),(R Z5220 u124 124),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2532 113),Z6336,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z262,Z3680,(R Z7319 u88 88),Z262⟩,⟨Z982,Z4739,Z982,Z982⟩,⟨Z1931,(R Z5474 u102 102),Z1931,Z1931⟩,⟨Z2781,Z6600,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z449 65),Z3895,(R Z7556 u88 88),(R u65 Z449 65)⟩,⟨Z1188,Z4880,Z1188,Z1188⟩,⟨Z2084,Z5746,Z2084,Z2084⟩,⟨Z3008,(R Z6796 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z619 15),Z4132,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1393,(R Z5028 u102 102),Z1393,Z1393⟩,⟨Z2326,Z6070,Z2326,Z2326⟩,⟨(R u63 Z3241 63),(R Z6953 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,Z7198,(R u65 Z126 65)⟩,⟨(R u79 Z790 79),(R Z4520 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u36 Z1724 36),(R Z5259 u102 102),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6388 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u15 Z317 15),Z3735,Z7411,(R u15 Z317 15)⟩,⟨Z1023,Z4769,Z1023,Z1023⟩,⟨Z1948,(R Z5501 u124 124),Z1948,Z1948⟩,⟨(R u127 Z2846 127),Z6672,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z496,Z3992,Z7660,Z496⟩,⟨Z1247,(R Z4912 u102 102),Z1247,Z1247⟩,⟨Z2135,(R Z5810 u102 102),Z2135,Z2135⟩,⟨(R (R Z3095 u44 44) u52 52),Z6842,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z659 79),Z4188,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1423 90),Z5067,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u48 Z2351 48),Z6122,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3263 127),Z7007,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7058,(R u65 Z19 65)⟩,⟨(R u94 Z711 94),Z4328,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1483 94),(R Z5139 u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6194,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩⟩,⟨⟨Z179,Z3587,Z7253,Z179⟩,⟨Z924,(R Z4618 u102 102),Z924,Z924⟩,⟨Z1817,Z5302,Z1817,Z1817⟩,⟨(R u116 Z2686 116),Z6466,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z378,Z3829,(R Z7503 u88 88),Z378⟩,⟨(R u22 Z1086 22),Z4826,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2030,Z5646,Z2030,Z2030⟩,⟨(R Z2909 u88 88),Z6736,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4044 u124 124),Z7758,(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4959,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2175 108),Z5990,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3194,Z6905,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,Z7112,(R u1 Z37 1)⟩,⟨(R u79 Z744 79),Z4368,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5178,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),Z6242,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,Z7292,(R u65 Z226 65)⟩,⟨Z965,Z4700,Z965,Z965⟩,⟨Z1917,Z5451,Z1917,Z1917⟩,⟨(R u113 Z2739 113),Z6564,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R Z7538 u88 88),(R u1 Z411 1)⟩,⟨Z1168,Z4853,Z1168,Z1168⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z5724 u102 102),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R u113 Z2958 113),Z6769,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 Z601 108),Z4092,Z7814,(R u108 Z601 108)⟩,⟨Z1366,Z4999,Z1366,Z1366⟩,⟨(R u108 Z2272 108),Z6034,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u94 Z3218 94),Z6936,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,Z7173,(R u65 Z69 65)⟩,⟨(R u15 Z761 15),Z4472,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),(R Z5238 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2536 113),(R Z6354 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z275,Z3686,Z7361,Z275⟩,⟨(R Z995 u52 52),(R Z4749 u124 124),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1935,(R (R Z5479 u102 102) u124 124),Z1935,Z1935⟩,⟨(R (R Z2802 u86 86) u102 102),Z6622,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z459,Z3922,Z7568,Z459⟩,⟨(R u22 Z1193 22),Z4886,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2112,(R Z5791 u102 102),Z2112,Z2112⟩,⟨Z3018,(R Z6800 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z630 15),Z4144,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1401,(R Z5049 u124 124),Z1401,Z1401⟩,⟨Z2330,Z6086,Z2330,Z2330⟩,⟨(R u127 Z3250 127),Z6969,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,(R Z7205 u88 88),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4532,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1737,Z5263,Z1737,Z1737⟩,⟨(R u113 Z2573 113),Z6402,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3758,Z7432,(R u79 Z334 79)⟩,⟨(R u22 Z1031 22),(R Z4775 u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1983,(R Z5508 u124 124),Z1983,Z1983⟩,⟨(R u127 Z2852 127),Z6700,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z500,Z4002,Z7672,Z500⟩,⟨(R Z1259 u26 26),Z4920,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2143,(R Z5835 u124 124),Z2143,Z2143⟩,⟨(R u63 Z3125 63),Z6856,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z689,Z4208,Z689,Z689⟩,⟨(R u90 Z1431 90),Z5072,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2357,Z6134,Z2357,Z2357⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7014,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,Z7080,(R u65 Z23 65)⟩,⟨(R u94 Z716 94),Z4340,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5143,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6202,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩⟩,⟨⟨(R Z189 u100 100),Z3595,Z7258,(R Z189 u100 100)⟩,⟨Z938,Z4632,Z938,Z938⟩,⟨(R u36 Z1831 36),(R Z5312 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6486,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨Z386,Z3842,(R Z7522 u88 88),Z386⟩,⟨(R u22 Z1095 22),Z4833,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2034,Z5660,Z2034,Z2034⟩,⟨(R u49 Z2921 49),Z6749,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z562,Z4054,Z7769,Z562⟩,⟨(R u90 Z1330 90),(R Z4964 u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2187,Z5998,Z2187,Z2187⟩,⟨(R Z3201 u30 30),Z6910,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3436,Z7133,(R u1 Z41 1)⟩,⟨(R u79 Z748 79),Z4428,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5209,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z6290,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3654,Z7305,(R u65 Z237 65)⟩,⟨Z970,(R Z4724 u124 124),Z970,Z970⟩,⟨(R Z1922 u102 102),Z5456,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2750,Z6572,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z423 1),Z3878,(R Z7544 u88 88),(R u1 Z423 1)⟩,⟨(R Z1179 u88 88),Z4858,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2066,Z5733,Z2066,Z2066⟩,⟨Z2976,(R Z6779 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u108 Z606 108),Z4112,Z7832,(R u108 Z606 108)⟩,⟨Z1376,Z5007,Z1376,Z1376⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),(R Z6046 u88 88),(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,⟨(R u94 Z3222 94),Z6944,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7181,Z88⟩,⟨(R u48 (R u15 Z765 15) 48),Z4488,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5246,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,(R Z6368 u88 88),Z2541,Z2541⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3706,(R Z7398 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1004,Z4755,Z1004,Z1004⟩,⟨Z1939,Z5485,Z1939,Z1939⟩,⟨Z2806,Z6632,Z2806,Z2806⟩⟩,⟨⟨(R Z483 u26 26),(R Z3966 u124 124),Z7629,(R Z483 u26 26)⟩,⟨(R u22 Z1197 22),(R Z4901 u124 124),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2119,(R Z5799 u102 102),Z2119,Z2119⟩,⟨(R u127 Z3056 127),Z6806,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4156 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1411,(R Z5056 u124 124),Z1411,Z1411⟩,⟨Z2342,Z6102,Z2342,Z2342⟩,⟨(R u127 Z3254 127),Z6975,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3545,(R Z7209 u88 88),(R u36 Z151 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4544,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1762 u100 100),(R Z5277 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2594,Z6418,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z343 79),Z3762,Z7459,(R u79 Z343 79)⟩,⟨Z1064,(R Z4782 u124 124),Z1064,Z1064⟩,⟨(R Z2002 u47 47),(R Z5596 u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2875,(R Z6717 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u90 Z505 90),Z4007,Z7740,(R u90 Z505 90)⟩,⟨(R u90 Z1265 90),Z4926,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2153,Z5956,Z2153,Z2153⟩,⟨(R u63 Z3140 63),Z6870,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4232,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1445 u124 124),(R Z5093 u102 102),(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R u48 Z2361 48),Z6146,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3271 63),Z7021,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3392,(R Z7088 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z727 15),Z4348,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5157 u102 102),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u48 Z2468 48),Z6212,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z193 u100 100),Z3615,Z7272,(R Z193 u100 100)⟩,⟨Z948,Z4656,Z948,Z948⟩,⟨Z1871,Z5436,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6540,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z397,Z3854,(R Z7527 u88 88),Z397⟩,⟨(R (R u22 Z1102 22) u30 30),Z4838,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u48 Z2038 48),(R Z5679 u102 102),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2940 113),Z6756,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z579,Z4070,Z7786,Z579⟩,⟨(R u90 Z1338 90),(R Z4982 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u108 Z2217 108),Z6008,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u94 Z3210 94),Z6916,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,Z7146,(R u1 Z45 1)⟩,⟨(R u79 Z752 79),Z4450,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1606,Z5214,Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z6310,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z247,Z3665,(R Z7313 u88 88),Z247⟩,⟨Z975,Z4733,Z975,Z975⟩,⟨Z1927,Z5461,Z1927,Z1927⟩,⟨(R u22 Z2769 22),Z6586,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R Z7550 u88 88),(R u65 Z440 65)⟩,⟨(R u22 Z1184 22),(R Z4871 u102 102),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5740,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2990 u26 26),Z6791,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u108 Z610 108),Z4120,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1388,(R Z5021 u102 102),Z1388,Z1388⟩,⟨Z2300,Z6062,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z6949 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,Z7190,(R u65 Z115 65)⟩,⟨(R u79 Z785 79),(R Z4508 u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5251,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6376 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z300,Z3719,(R Z7404 u88 88),Z300⟩,⟨(R u116 Z1011 116),Z4761,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1943,(R Z5492 u124 124),Z1943,Z1943⟩,⟨(R u127 Z2834 127),Z6660,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z488 90),Z3978,Z7648,(R u90 Z488 90)⟩,⟨Z1201,Z4906,Z1201,Z1201⟩,⟨Z2130,(R Z5804 u102 102),Z2130,Z2130⟩,⟨(R u127 Z3063 127),Z6822,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4172,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1415 u26 26),Z5062,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2347,Z6112,Z2347,Z2347⟩,⟨(R u127 Z3258 127),Z6997,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3559,Z7220,(R u36 Z159 36)⟩,⟨(R u22 Z876 22),Z4552,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u36 Z1771 36),(R (R Z5283 u102 102) u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6436,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z353,Z3769,(R Z7489 u88 88),Z353⟩,⟨(R Z1072 u86 86),Z4802,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2009,Z5605,Z2009,Z2009⟩,⟨(R Z2884 u52 52),Z6727,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u15 Z519 15),Z4020,Z7746,(R u15 Z519 15)⟩,⟨Z1287,Z4934,Z1287,Z1287⟩,⟨(R Z2157 u44 44),Z5964,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3154 127),Z6883,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4248 u124 124),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1469 u30 30),(R Z5100 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2365,Z6164,Z2365,Z2365⟩,⟨(R u127 Z3292 127),Z7036,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,Z7051,(R u1 Z6 1)⟩,⟨Z708,Z4322,Z708,Z708⟩,⟨(R u94 Z1480 94),Z5127,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2381,(R Z6180 u88 88),Z2381,Z2381⟩⟩,⟨⟨Z173,Z3578,Z7249,Z173⟩,⟨(R Z913 u86 86),(R Z4610 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1813 u100 100),Z5295,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),Z6458,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z375,Z3823,(R Z7497 u88 88),Z375⟩,⟨(R u22 Z1080 22),Z4810,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2027,(R (R Z5623 u102 102) u124 124),Z2027,Z2027⟩,⟨(R u116 Z2897 116),Z6733,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u79 Z544 79),Z4032,Z7753,(R u79 Z544 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4955,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2168,Z5978,Z2168,Z2168⟩,⟨(R u127 Z3166 127),Z6902,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z7105,(R u65 Z34 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4362 u124 124),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5163 u102 102) u124 124),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6230,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩⟩,⟨⟨(R u1 Z213 1),Z3620,Z7282,(R u1 Z213 1)⟩,⟨Z960,Z4684,Z960,Z960⟩,⟨Z1911,(R Z5445 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2732 113),Z6554,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3863,(R Z7533 u88 88),(R Z404 u88 88)⟩,⟨Z1153,(R Z4850 u102 102),Z1153,Z1153⟩,⟨(R u36 Z2043 36),(R Z5720 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2953 113),(R Z6765 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z593,Z4080,Z7806,Z593⟩,⟨Z1355,Z4990,Z1355,Z1355⟩,⟨(R u108 Z2225 108),Z6028,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3215,(R Z6932 u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,Z7161,(R u65 Z66 65)⟩,⟨Z758,Z4466,Z758,Z758⟩,⟨Z1631,Z5221,Z1631,Z1631⟩,⟨(R u113 Z2533 113),Z6342,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3682,Z7336,(R u22 Z263 22)⟩,⟨Z984,Z4740,Z984,Z984⟩,⟨Z1932,(R Z5475 u102 102),Z1932,Z1932⟩,⟨Z2790,Z6604,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z450 65),Z3902,(R Z7562 u88 88),(R u65 Z450 65)⟩,⟨Z1190,(R Z4881 u124 124),Z1190,Z1190⟩,⟨Z2107,(R Z5750 u124 124),Z2107,Z2107⟩,⟨(R u90 Z3009 90),(R Z6797 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z620 15),Z4138,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1394,Z5033,Z1394,Z1394⟩,⟨Z2327,Z6072,Z2327,Z2327⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6955 u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,Z7200,(R u65 Z127 65)⟩,⟨(R u79 Z792 79),Z4522,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1725 36),Z5260,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6394 u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3738,Z7421,(R u15 Z320 15)⟩,⟨(R u22 Z1025 22),Z4771,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1950,Z5502,Z1950,Z1950⟩,⟨(R u127 Z2847 127),Z6694,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3998,Z7665,(R u90 Z497 90)⟩,⟨Z1248,Z4916,Z1248,Z1248⟩,⟨Z2136,(R (R Z5814 u102 102) u124 124),Z2136,Z2136⟩,⟨(R (R Z3096 u44 44) u52 52),Z6844,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z660 79),Z4194,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1425,Z5068,Z1425,Z1425⟩,⟨(R u48 Z2352 48),Z6124,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,Z7009,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,Z7062,(R u65 Z20 65)⟩,⟨(R u94 Z713 94),(R Z4334 u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1491,Z5140,Z1491,Z1491⟩,⟨(R (R Z2396 u102 102) u112 112),Z6196,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩⟩,⟨⟨Z181,Z3589,Z7255,Z181⟩,⟨Z925,(R Z4620 u102 102),Z925,Z925⟩,⟨(R u36 Z1819 36),Z5306,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6468,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨Z379,Z3830,(R Z7505 u88 88),Z379⟩,⟨(R u22 Z1088 22),Z4827,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u36 Z2031 36),(R Z5650 u124 124),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2912,Z6746,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z4046,Z7764,(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4960,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2176 108),Z5992,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3198,Z6907,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,Z7117,(R u1 Z38 1)⟩,⟨(R u79 Z745 79),Z4422,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5186,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6246,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R Z7293 u88 88),(R u65 Z227 65)⟩,⟨Z966,(R Z4704 u124 124),Z966,Z966⟩,⟨(R Z1918 u102 102),(R Z5452 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z6566,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R Z7539 u88 88),(R u1 Z414 1)⟩,⟨Z1171,Z4854,Z1171,Z1171⟩,⟨(R u48 (R u36 Z2048 36) 48),Z5729,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨Z2961,Z6772,Z2961,Z2961⟩⟩,⟨⟨Z602,Z4098,Z7817,Z602⟩,⟨Z1367,(R Z5000 u124 124),Z1367,Z1367⟩,⟨(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),Z6036,(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124)⟩,⟨(R u94 Z3219 94),Z6937,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R Z7174 u88 88),(R u65 Z70 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4478 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1659,Z5240,Z1659,Z1659⟩,⟨(R u113 Z2537 113),(R Z6362 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z284,Z3697,Z7381,Z284⟩,⟨(R Z996 u52 52),Z4750,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1936,(R Z5480 u102 102),Z1936,Z1936⟩,⟨(R (R Z2803 u86 86) u102 102),Z6624,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z472,Z3927,Z7590,Z472⟩,⟨(R u22 Z1194 22),(R Z4887 u124 124),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2113,(R Z5793 u102 102),Z2113,Z2113⟩,⟨(R u63 Z3024 63),(R Z6802 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4146,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1402,Z5050,Z1402,Z1402⟩,⟨Z2338,Z6088,Z2338,Z2338⟩,⟨(R u127 Z3251 127),Z6972,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z139,Z3539,(R Z7206 u88 88),Z139⟩,⟨(R u49 (R u1 Z827 1) 49),Z4534,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5265,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2574 113),Z6410,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3759,Z7446,(R u79 Z335 79)⟩,⟨(R u22 Z1032 22),Z4776,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1989,Z5587,Z1989,Z1989⟩,⟨Z2855,Z6713,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z501 90),Z4003,Z7674,(R u90 Z501 90)⟩,⟨(R Z1260 u26 26),Z4922,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2144,Z5836,Z2144,Z2144⟩,⟨(R u63 Z3126 63),Z6861,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4210,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u90 Z1432 90),Z5089,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2358,Z6136,Z2358,Z2358⟩,⟨(R u63 Z3268 63),Z7015,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R Z7083 u88 88),(R u65 Z24 65)⟩,⟨(R u94 Z717 94),Z4342,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1529 94),Z5145,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6206,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z190 u100 100),Z3596,Z7263,(R Z190 u100 100)⟩,⟨Z939,Z4640,Z939,Z939⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5431,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6490,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨Z390,Z3847,(R Z7523 u88 88),Z390⟩,⟨(R (R u22 Z1097 22) u30 30),Z4835,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z5661 u124 124),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R u49 Z2926 49),(R Z6750 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z565,Z4056,Z7775,Z565⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4965,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨(R Z3203 u30 30),Z6911,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,Z7136,(R u1 Z42 1)⟩,⟨(R u79 Z749 79),(R Z4436 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5210,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6294 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3656,(R Z7307 u88 88),(R u65 Z238 65)⟩,⟨Z971,Z4728,Z971,Z971⟩,⟨Z1923,Z5457,Z1923,Z1923⟩,⟨Z2753,Z6574,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R Z7545 u88 88),(R u1 Z426 1)⟩,⟨(R Z1180 u88 88),(R Z4868 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5735,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2977,Z6781,Z2977,Z2977⟩⟩,⟨⟨(R u108 Z607 108),(R Z4114 u124 124),Z7838,(R u108 Z607 108)⟩,⟨Z1381,Z5009,Z1381,Z1381⟩,⟨(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R Z6048 u88 88),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124)⟩,⟨(R u94 Z3223 94),Z6945,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,Z7184,(R u1 Z91 1)⟩,⟨(R u15 Z766 15),Z4492,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5247,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6370 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3710,(R Z7399 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨(R u116 Z1005 116),Z4757,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1940,(R Z5486 u124 124),Z1940,Z1940⟩,⟨(R u63 Z2814 63),Z6648,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3971,Z7644,(R Z484 u26 26)⟩,⟨(R u22 Z1198 22),Z4902,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2121,(R (R Z5800 u102 102) u124 124),Z2121,Z2121⟩,⟨(R u127 Z3057 127),Z6814,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4160,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1412,Z5058,Z1412,Z1412⟩,⟨Z2343,Z6104,Z2343,Z2343⟩,⟨(R u127 Z3255 127),Z6980,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3547,(R Z7211 u88 88),(R u36 Z156 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4546 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1763 u102 102),(R Z5278 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2610 49),Z6422,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3763,Z7472,(R u79 Z344 79)⟩,⟨Z1069,Z4783,Z1069,Z1069⟩,⟨Z2004,(R Z5599 u102 102),Z2004,Z2004⟩,⟨(R Z2880 u52 52),Z6719,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z507,Z4008,Z7741,Z507⟩,⟨(R u90 Z1268 90),(R Z4928 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2154,Z5958,Z2154,Z2154⟩,⟨(R u127 Z3151 127),Z6873,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4234,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1447,Z5094,Z1447,Z1447⟩,⟨(R u48 Z2362 48),Z6154,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7023,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,(R Z7089 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z728 15),Z4350,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u94 Z1536 94),(R Z5158 u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u48 Z2469 48),Z6218,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z194,Z3616,Z7276,Z194⟩,⟨Z949,Z4664,Z949,Z949⟩,⟨Z1873,Z5440,Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z6542,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3858,(R Z7529 u88 88),(R Z400 u88 88)⟩,⟨Z1129,Z4841,Z1129,Z1129⟩,⟨(R u48 Z2039 48),Z5706,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2943 113),Z6757,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z588 u44 44),Z4072,Z7793,(R Z588 u44 44)⟩,⟨Z1341,Z4984,Z1341,Z1341⟩,⟨(R u108 Z2218 108),Z6014,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3211,Z6917,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,Z7148,(R u65 Z62 65)⟩,⟨(R u79 Z753 79),Z4452,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1623,Z5215,Z1623,Z1623⟩,⟨(R u113 Z2529 113),Z6324,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z256,Z3671,(R Z7314 u88 88),Z256⟩,⟨Z976,Z4734,Z976,Z976⟩,⟨Z1928,(R Z5462 u124 124),Z1928,Z1928⟩,⟨(R u22 Z2771 22),Z6588,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R Z7551 u88 88),(R u65 Z441 65)⟩,⟨(R u22 Z1185 22),(R Z4873 u102 102),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5741 u124 124),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z2991 u26 26),Z6792,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u108 Z611 108),Z4122,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1389,(R Z5024 u102 102),Z1389,Z1389⟩,⟨Z2312,Z6064,Z2312,Z2312⟩,⟨(R u63 Z3234 63),(R Z6950 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,Z7192,(R u65 Z116 65)⟩,⟨(R u79 Z786 79),Z4510,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5253,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6378 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3721,(R Z7407 u88 88),(R u15 Z308 15)⟩,⟨(R u116 Z1012 116),Z4765,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1944,Z5493,Z1944,Z1944⟩,⟨(R u127 Z2837 127),Z6666,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z489,Z3980,Z7650,Z489⟩,⟨Z1202,Z4908,Z1202,Z1202⟩,⟨Z2131,(R Z5806 u102 102),Z2131,Z2131⟩,⟨(R Z3068 u124 124),Z6823,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4180,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1418 u26 26),(R Z5064 u102 102),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2348,(R Z6114 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3259 127),Z6999,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3560,Z7225,(R u36 Z160 36)⟩,⟨(R u22 Z877 22),(R Z4592 u102 102),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u36 Z1772 36),(R Z5284 u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6442,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z365,Z3771,(R Z7491 u88 88),Z365⟩,⟨(R Z1074 u86 86),(R Z4804 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2010,(R Z5606 u124 124),Z2010,Z2010⟩,⟨(R Z2885 u52 52),Z6729,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u15 Z524 15),Z4024,Z7747,(R u15 Z524 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4935 u124 124),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 Z2163 108),Z5966,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3162 127),Z6884,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,Z4250,Z704,Z704⟩,⟨(R Z1470 u30 30),Z5101,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2366,Z6166,Z2366,Z2366⟩,⟨(R u127 Z3294 127),Z7038,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3323,Z7052,(R u1 Z12 1)⟩,⟨(R u94 Z709 94),Z4324,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1481 94),(R Z5129 u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2384,Z6182,Z2384,Z2384⟩⟩,⟨⟨Z175,Z3579,Z7250,Z175⟩,⟨Z917,(R Z4612 u102 102),Z917,Z917⟩,⟨(R Z1814 u100 100),(R Z5296 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),Z6460,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z376,Z3826,(R Z7499 u88 88),Z376⟩,⟨(R u22 Z1082 22),(R Z4811 u124 124),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2028,(R Z5630 u124 124),Z2028,Z2028⟩,⟨Z2899,(R Z6734 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z545 79),Z4040,Z7755,(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4957 u102 102),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u108 Z2173 108),Z5982,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3175,(R Z6903 u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z7108,Z35⟩,⟨(R u79 Z742 79),(R Z4364 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5164 u102 102),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z6234,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,Z7288,(R u65 Z221 65)⟩,⟨Z961,(R Z4688 u124 124),Z961,Z961⟩,⟨Z1912,Z5446,Z1912,Z1912⟩,⟨(R u113 Z2733 113),Z6556,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3864,(R Z7535 u88 88),(R Z405 u88 88)⟩,⟨Z1155,Z4851,Z1155,Z1155⟩,⟨(R u48 Z2044 48),(R Z5722 u102 102),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2955 113),Z6766,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4086 u102 102),Z7807,(R u108 Z595 108)⟩,⟨Z1356,Z4991,Z1356,Z1356⟩,⟨Z2229,Z6030,Z2229,Z2229⟩,⟨(R u94 Z3216 94),Z6933,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,Z7162,(R u65 Z67 65)⟩,⟨(R u15 Z759 15),Z4468,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u94 Z1644 94),Z5235,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2534 113),Z6346,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3683,Z7355,(R u22 Z264 22)⟩,⟨Z987,(R Z4742 u102 102),Z987,Z987⟩,⟨Z1933,(R Z5476 u102 102),Z1933,Z1933⟩,⟨(R Z2800 u102 102),Z6606,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3903,(R Z7563 u88 88),(R u65 Z452 65)⟩,⟨Z1191,Z4882,Z1191,Z1191⟩,⟨Z2108,Z5751,Z2108,Z2108⟩,⟨(R u90 Z3010 90),(R Z6798 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4140,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1399,(R Z5034 u124 124),Z1399,Z1399⟩,⟨Z2328,Z6076,Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R Z6957 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R Z7202 u88 88),(R u65 Z128 65)⟩,⟨(R Z810 u112 112),Z4524,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1729,Z5261,Z1729,Z1729⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6396 u88 88),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3739,Z7424,(R u79 Z328 79)⟩,⟨(R u22 Z1026 22),Z4772,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1977,(R Z5506 u124 124),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6696,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z498,Z4000,Z7667,Z498⟩,⟨(R Z1256 u26 26),Z4918,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2141,(R Z5815 u102 102),Z2141,Z2141⟩,⟨(R (R Z3097 u44 44) u52 52),Z6847,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z669,Z4202,Z669,Z669⟩,⟨Z1426,Z5070,Z1426,Z1426⟩,⟨Z2353,Z6130,Z2353,Z2353⟩,⟨(R u63 Z3265 63),Z7010,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,Z7067,(R u65 Z21 65)⟩,⟨(R u94 Z714 94),(R Z4336 u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1493,Z5141,Z1493,Z1493⟩,⟨(R (R Z2398 u102 102) u112 112),Z6198,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩⟩,⟨⟨Z184,Z3591,Z7256,Z184⟩,⟨Z926,Z4624,Z926,Z926⟩,⟨(R u36 Z1822 36),(R Z5310 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6470,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z380,Z3831,(R Z7510 u88 88),Z380⟩,⟨(R u22 Z1089 22),Z4830,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u48 Z2032 48),(R Z5654 u102 102),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u49 Z2917 49),Z6747,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4048,Z7765,(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4961,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u108 Z2177 108),Z5994,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3199 u30 30),Z6908,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,Z7129,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4424,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5191,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6254,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,Z7294,(R u65 Z232 65)⟩,⟨Z967,Z4706,Z967,Z967⟩,⟨(R Z1919 u102 102),Z5453,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),Z6568,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R Z7540 u88 88),(R u1 Z415 1)⟩,⟨(R Z1176 u88 88),Z4856,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2049 36),(R Z5730 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2965,Z6775,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z604 108),Z4100,Z7822,(R u108 Z604 108)⟩,⟨Z1369,(R Z5003 u102 102),Z1369,Z1369⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6038,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3220,Z6939,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,Z7176,(R u65 Z71 65)⟩,⟨(R u15 Z763 15),(R Z4480 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5244,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6364 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3703,Z7387,(R Z294 u86 86)⟩,⟨Z999,Z4751,Z999,Z999⟩,⟨Z1937,Z5481,Z1937,Z1937⟩,⟨(R (R Z2804 u86 86) u102 102),Z6626,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z480 u26 26),Z3931,Z7591,(R Z480 u26 26)⟩,⟨(R u22 Z1195 22),Z4888,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2115,(R Z5795 u102 102),Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R Z6804 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4148,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1403,(R Z5054 u124 124),Z1403,Z1403⟩,⟨Z2339,Z6096,Z2339,Z2339⟩,⟨(R u127 Z3252 127),Z6973,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z141,Z3540,(R Z7207 u88 88),Z141⟩,⟨(R u49 (R u1 Z831 1) 49),Z4536,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5266 u124 124),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),Z6414,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3760,Z7451,(R u79 Z340 79)⟩,⟨Z1037,Z4777,Z1037,Z1037⟩,⟨(R Z1999 u47 47),Z5591,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2859,Z6714,Z2859,Z2859⟩⟩,⟨⟨Z503,Z4004,Z7677,Z503⟩,⟨(R u90 Z1262 90),Z4924,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2145,(R Z5872 u124 124),Z2145,Z2145⟩,⟨(R u63 Z3127 63),Z6862,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z693,Z4212,Z693,Z693⟩,⟨(R u90 Z1434 90),Z5090,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u48 Z2359 48),Z6138,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3269 63),Z7018,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R Z7085 u88 88),(R u65 Z25 65)⟩,⟨Z719,Z4343,Z719,Z719⟩,⟨(R u94 Z1530 94),(R Z5146 u124 124),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6208,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z191 u100 100),Z3613,Z7268,(R Z191 u100 100)⟩,⟨Z940,(R Z4644 u124 124),Z940,Z940⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5432,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6534,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨Z392,Z3848,(R Z7524 u88 88),Z392⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z4836 u124 124),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u36 Z2036 36),Z5662,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2930 49),Z6752,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z576,Z4062,Z7780,Z576⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4979,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6004,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3208,Z6913,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,Z7139,(R u1 Z43 1)⟩,⟨(R u79 Z750 79),Z4440,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5211,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6298,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3658,(R Z7308 u88 88),(R u65 Z239 65)⟩,⟨Z972,(R Z4730 u124 124),Z972,Z972⟩,⟨Z1925,Z5458,Z1925,Z1925⟩,⟨Z2767,Z6576,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R Z7546 u88 88),(R u65 Z434 65)⟩,⟨Z1181,(R Z4869 u102 102),Z1181,Z1181⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5736 u124 124),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z2987 u26 26),Z6786,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z608,(R Z4116 u124 124),Z7839,Z608⟩,⟨Z1382,(R Z5010 u124 124),Z1382,Z1382⟩,⟨(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),Z6050,(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124)⟩,⟨Z3224,(R Z6946 u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z7186,(R u1 Z100 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4496,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5249 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6372 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3716,(R Z7401 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨(R u116 Z1006 116),(R Z4759 u102 102),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1941,Z5487,Z1941,Z1941⟩,⟨(R u63 Z2815 63),Z6652,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z485 u26 26),Z3974,Z7645,(R Z485 u26 26)⟩,⟨Z1199,(R Z4903 u124 124),Z1199,Z1199⟩,⟨Z2122,(R Z5801 u102 102),Z2122,Z2122⟩,⟨(R u127 Z3061 127),Z6817,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4164,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1413,Z5060,Z1413,Z1413⟩,⟨Z2344,Z6106,Z2344,Z2344⟩,⟨(R u127 Z3256 127),Z6993,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3553,(R Z7213 u88 88),(R u36 Z157 36)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4548 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,(R Z5280 u102 102),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6426,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3764,Z7485,(R u79 Z346 79)⟩,⟨(R Z1070 u86 86),Z4800,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2006,Z5601,Z2006,Z2006⟩,⟨(R Z2882 u52 52),Z6723,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z512,(R Z4014 u102 102),Z7742,Z512⟩,⟨(R u90 Z1271 90),Z4929,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2155,Z5960,Z2155,Z2155⟩,⟨(R u127 Z3152 127),Z6879,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4236,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1464,Z5096,Z1464,Z1464⟩,⟨(R u48 Z2363 48),Z6156,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3273 63),Z7025,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3397,(R Z7091 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z731 15),Z4352,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5159 u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z6220,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3617,Z7277,(R u1 Z201 1)⟩,⟨Z950,(R Z4668 u124 124),Z950,Z950⟩,⟨Z1894,(R Z5441 u124 124),Z1894,Z1894⟩,⟨(R u49 Z2719 49),Z6544,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z401,Z3859,(R Z7530 u88 88),Z401⟩,⟨Z1130,Z4846,Z1130,Z1130⟩,⟨Z2040,(R Z5717 u102 102),Z2040,Z2040⟩,⟨(R u113 Z2946 113),Z6760,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z589 u44 44),Z4074,Z7799,(R Z589 u44 44)⟩,⟨Z1343,Z4986,Z1343,Z1343⟩,⟨(R u108 Z2219 108),Z6016,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u94 Z3212 94),(R Z6918 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,Z7150,(R u65 Z63 65)⟩,⟨(R u79 Z754 79),Z4460,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1627 u30 30),Z5216,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2530 113),Z6326,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u22 Z257 22),Z3672,(R Z7316 u88 88),(R u22 Z257 22)⟩,⟨Z978,Z4736,Z978,Z978⟩,⟨Z1929,Z5463,Z1929,Z1929⟩,⟨(R u22 Z2773 22),Z6594,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R Z7553 u88 88),(R u65 Z446 65)⟩,⟨(R u22 Z1186 22),(R (R Z4874 u102 102) u124 124),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5744,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2997,(R Z6793 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z612,Z4124,Z612,Z612⟩,⟨Z1390,(R Z5026 u102 102),Z1390,Z1390⟩,⟨(R Z2318 u47 47),Z6066,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3237 63),(R Z6951 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3514,Z7193,(R u65 Z117 65)⟩,⟨(R u79 Z787 79),Z4512,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1712,Z5255,Z1712,Z1712⟩,⟨(R u49 Z2551 49),(R Z6380 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3722,(R Z7409 u88 88),(R u15 Z309 15)⟩,⟨(R u116 Z1016 116),(R Z4766 u124 124),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1945,Z5494,Z1945,Z1945⟩,⟨(R u127 Z2840 127),Z6668,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z492,Z3982,Z7651,Z492⟩,⟨Z1207,Z4909,Z1207,Z1207⟩,⟨Z2133,(R Z5808 u102 102),Z2133,Z2133⟩,⟨(R (R Z3092 u44 44) u52 52),Z6827,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4184 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1421 90),Z5065,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u48 Z2349 48),(R Z6116 u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3260 127),Z7000,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3561,Z7231,(R u36 Z161 36)⟩,⟨(R Z888 u26 26),(R Z4596 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1808,Z5289,Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6446,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z369,Z3773,(R Z7492 u88 88),Z369⟩,⟨Z1075,Z4805,Z1075,Z1075⟩,⟨Z2016,Z5607,Z2016,Z2016⟩,⟨(R u116 Z2886 116),Z6730,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4026,Z7748,(R u15 Z531 15)⟩,⟨(R u90 Z1317 90),Z4936,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2164 108),Z5970,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3163 127),(R Z6887 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4252,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1471 u30 30),Z5116,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2367,Z6170,Z2367,Z2367⟩,⟨(R u127 Z3299 127),(R Z7039 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39714 ok39714)
